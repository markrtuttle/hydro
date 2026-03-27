# Verus Extractor & Sliced! Determinism Proofs

This directory contains:

1. A `syn`-based source transformer that lambda-lifts `sliced!` bodies into explicit functions
2. A generic proof framework for proving `sliced!` bodies are deterministic
3. A quorum instantiation as the driving example

## Proof Architecture

The proof has three layers:

### Layer 1: Abstract determinism (`verification/proof.rs`)

An abstract proof that *any* state machine with the right invariant is deterministic.
Models a generic `step`/`run_seq` state machine and proves that the emitted set
depends only on the cumulative input, not on how it's batched.

```bash
verus verus_extractor/verification/proof.rs
# Expected: verification results:: 16 verified, 0 errors
```

### Layer 2: Generic sliced! determinism pattern (`verification/sliced_determinism.rs`)

Documents the proof pattern for any `sliced!` body:

1. **Define a reference function** `ref_fn(all_input) -> Output` that computes the
   correct output from the cumulative input (independent of batching).
2. **Model the tick** as a spec function `tick(batch, state) -> (output, new_state)`.
3. **Define a state invariant** relating carried state and cumulative output to
   `ref_fn(all_so_far)`.
4. **Prove the invariant is preserved** by each tick.
5. **Determinism follows**: cumulative output = `ref_fn(all)` for any batching.

The quorum example is instantiated here as a worked example.

### Layer 3: Bridge to actual code (`verification/bridge.rs`)

Connects the concrete `sliced!` body (operating on Hydro Streams) to the
spec-level tick model. This is where the lambda-lifted extracted code is useful:
it makes the data flow explicit so the correspondence is visible.

## Running the Extractor

The extractor lambda-lifts `sliced!` bodies, expanding `sliced!`, `q!`, `nondet!`,
and `manual_proof!` macros. Free variables are passed by shared reference (`&T`)
to ensure the compiler rejects any mutation (which would be silently lost).

```bash
cargo run --package verus_extractor -- hydro_std/src/quorum.rs verus_extractor/output/quorum_extracted.rs
```

## How to Prove a New sliced! Body is Deterministic

Follow the pattern in `sliced_determinism.rs`:

1. **Extract** the `sliced!` body using the extractor to see the data flow.
2. **Identify the reference function**: what should the cumulative output be,
   as a pure function of all input seen so far? For quorum, this is
   `{ k | success_count(all, k) >= min }`.
3. **Model the tick state**: what does the `sliced!` body carry across ticks?
   For quorum: `not_all` (responses for keys below max) and `min_but_not_max`.
4. **Write the invariant**: relate the carried state and cumulative output to
   the reference function applied to all input so far.
5. **Prove tick preservation**: show one tick maintains the invariant.
   This is the domain-specific work — it requires understanding why the
   `sliced!` body's logic is correct.
6. **Determinism is free**: once the invariant holds, determinism follows
   from the generic argument (Step 4 in the proof file).

## Key Insight: Bounded Responses Precondition

The quorum function is only deterministic under the precondition that each key
has at most `max` total responses. Without this, different batch partitions can
produce different results. This reflects real-world usage where `max` is the
number of replicas and each request gets exactly one response per replica.

## What Remains

The tick preservation lemma (`lemma_quorum_tick_preserves`) has a detailed proof
sketch but uses `assume(false)`. The main technical challenge is reasoning about
`Seq::filter` in Verus — showing that counts over filtered sequences equal counts
over the original for keys matching the filter predicate. The abstract proof
(proof.rs) avoids this by using count-based maps instead of filtered sequences,
which is more SMT-friendly.
