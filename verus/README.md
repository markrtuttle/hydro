# Sliced! Determinism Proofs with Verus

This directory contains two complementary tools for proving that `sliced!`
macro bodies in Hydro are deterministic:

1. **`extractor/`** — A `syn`-based source transformer that lambda-lifts
   `sliced!` bodies into standalone pure functions, making implicit state
   explicit and enabling both testing and formal verification.

2. **`proof/`** — A Verus proof framework that formally verifies the extracted
   functions are deterministic: iterated application produces the same output
   regardless of how input is batched.

The quorum function serves as the driving example for both.

**This is a work in progress.** Neither the extractor nor the proof is complete.

## Goal

When both tools are finished, the workflow for proving a `sliced!` body
deterministic will be:

1. **Run the extractor** on a Hydro source file. It produces a compilable
   standalone tick body function that can replace the `sliced!` body.
2. **Run the existing tests** to confirm the extracted function is behaviorally
   equivalent to the original.
3. **Run Verus** on the proof files to formally verify that iterated application
   of the tick body function produces the same output regardless of how input
   is partitioned into batches.

The extractor is complete when its output compiles and passes tests without
manual editing. The proof is complete when all `assume(false)` are discharged
and Verus verifies the full chain from executable code to the determinism
theorem with no remaining assumptions.

## Current Status

### Extractor (`extractor/`)

The extractor produces a readable lambda-lifted rendering of `sliced!` bodies.
It correctly identifies inputs, carried state, and free variables. The output
is not yet compilable — a manually-written compilable version exists at
`hydro_std/src/quorum_lifted.rs` and passes all 7 original quorum tests.

See CONTRIBUTING.md § "Contributing to the Extractor" for what's needed to
make the output directly compilable.

### Proof (`proof/`)

| File | Verified | Errors | Assumes |
|------|----------|--------|---------|
| `abstract_proof.rs` | 16 | 0 | 0 |
| `sliced_determinism.rs` | 16 | 0 | 0 |
| `quorum_exec.rs` | 31 | 0 | 9 |

**Total: 63 verified, 0 errors, 9 assumes remaining.**

The 9 assumes are structural sub-lemmas about no-duplicate-key sequences.
See CONTRIBUTING.md § "What Needs to Be Done" for details.

## How Extraction Connects to the Proof

The extraction makes the **implicit state** of the `sliced!` macro **explicit**.
Inside `sliced!`, the closure captures cycle variables (`not_all`, `min_but_not_max`)
— but this is hidden by the macro. The extractor lambda-lifts the closure, exposing:

- What the tick body receives (new inputs + carried state)
- What it produces (output + new carried state)
- That free variables are passed by `&T` (compiler-enforced immutability)

This explicit structure is what makes the Verus proof possible.

### Trust Chain

```
quorum.rs (original, uses sliced! macro)
    |
    | [extractor: lambda-lifts the closure]
    v
quorum_lifted.rs (compilable, explicit tick body as standalone fn)
    |
    | [testing: same 7 tests pass → behavioral equivalence]
    v
quorum_tick_exec (Verus exec fn, Vec-based)
    |
    | [ensures clause: vec@ == seq_quorum_tick(old_vec@, batch)]
    v
seq_quorum_tick (Verus spec fn, Seq-based)
    |
    | [lemma_seq_tick_refines_spec: Seq → Map/Set refinement]
    v
quorum_tick (Map/Set spec fn, in sliced_determinism.rs)
    |
    | [quorum_determinism: fully proved, no assumes]
    v
emitted set is partition-independent ∎
```

### Correspondence between lifted code and proof

| Lifted (Stream) | Exec (Vec) | Spec (Map/Set) |
|-----------------|------------|----------------|
| `not_all` stream | `counts: Vec<(i64, usize, usize)>` | `success_map`, `total_map` |
| `min_but_not_max` stream | `emitted: Vec<i64>` | `emitted: Set<int>` |
| `new_inputs` stream | `batch: Vec<ExResponse>` | `batch: Seq<Response>` |

### The one unformalized assumption

Within a single tick, a Hydro Stream is semantically a finite collection of
elements — the same as a Vec. This "Stream ≈ Vec within a tick" assumption is
validated by testing (both pass the same 7 tests) but not machine-checked.

## Running the Proofs

```bash
# From the verus/ directory:
make verify

# Or individually:
verus proof/abstract_proof.rs
verus proof/sliced_determinism.rs
verus proof/quorum_exec.rs
```

## Running the Extractor

```bash
# From the verus/ directory:
make extract

# Output: extractor/output/quorum_extracted.rs
```

## Running the Lifted Tests

```bash
# From the workspace root (hydro/):
cargo test -p hydro_std -- quorum
```

## How to Prove a New sliced! Body is Deterministic

1. **Extract** the `sliced!` body using the extractor to see the data flow.
2. **Identify the reference function**: what should the cumulative output be,
   as a pure function of all input seen so far? For quorum: `{ k | success_count(all, k) >= min }`.
3. **Model the tick state**: what does the `sliced!` body carry across ticks?
4. **Write the invariant**: relate the carried state and cumulative output to
   the reference function applied to all input so far.
5. **Prove tick preservation**: show one tick maintains the invariant.
6. **Determinism is free**: once the invariant holds, determinism follows
   from the generic argument in `abstract_proof.rs`.

## Key Insight: Bounded Responses Precondition

The quorum function is only deterministic under the precondition that each key
has at most `max` total responses. Without this, different batch partitions can
produce different results. This reflects real-world usage where `max` is the
number of replicas and each request gets exactly one response per replica.

---

## Appendix A: What `abstract_proof.rs` Proves

`abstract_proof.rs` contains the **abstract determinism theorem**. It models a generic
state machine that:

1. Maintains per-key success and total count maps
2. Processes responses one at a time via a `step()` function
3. Emits a key when its success count reaches a threshold `min`
4. Removes a key from tracking when its total count reaches `max`

The theorem proves:

> For any input sequence and any two partitions of that sequence into batches,
> the emitted set after processing all input is identical and equals
> `{ k | success_count(all_input, k) >= min }`.

This is **independent of the quorum code** — it's a general result about this
class of state machines. It establishes that *if* the quorum code implements
this state machine pattern, *then* it's deterministic.

### Connection to extraction

The extraction reveals that the quorum `sliced!` body *does* implement this
pattern: it folds responses per key, counts successes and totals, emits when
success ≥ min, and drops tracking when total ≥ max. Without extraction, this
correspondence is obscured by the `sliced!` macro, Stream combinators, and
closure captures.

---

## Appendix B: What `sliced_determinism.rs` Proves

`sliced_determinism.rs` **instantiates** the abstract framework for the quorum
case specifically. It provides:

1. **Concrete types**: `Response { key: int, is_ok: bool }`, `QuorumTickState`
   with `success_map`, `total_map`, `emitted`

2. **Concrete step function** (`quorum_step`): processes one response, updates
   counts, emits if threshold reached, removes if max reached

3. **Concrete tick function** (`quorum_tick`): folds `quorum_step` over a batch

4. **State invariant** (`quorum_invariant`): relates the carried state to the
   cumulative input — "the maps track exactly the counts for keys below max,
   and the emitted set equals the reference function applied to all input so far"

5. **Invariant preservation proofs**:
   - `lemma_quorum_step_preserves`: one response preserves the invariant
   - `lemma_quorum_tick_preserves`: one batch preserves the invariant (induction)
   - `lemma_quorum_invariant_holds`: invariant holds after any sequence of batches

6. **The determinism theorem** (`quorum_determinism`): for any two partitions
   of the same input, the emitted sets are identical

### Connection to extraction

The `quorum_step` spec function is a hand-written model of what the extracted
tick body does. The Makefile's `make gap` target shows the two side by side:

```
Extracted code                    Verus model
─────────────                     ───────────
not_all.chain(new_inputs)     <-> state carries success_map, total_map
.fold(|| (0,0), |accum,val|)  <-> get_or_zero + increment in quorum_step
.filter(success >= min)       <-> new_sc >= min check
.filter(total >= max)         <-> new_tc >= max check
.anti_join(reached_min)       <-> remove from maps when tc >= max
.filter_not_in(min_but_max)   <-> !st.emitted.contains(r.key)
```

The extraction makes this correspondence **visible and auditable**.

### Why Map/Set instead of Seq/filter?

The spec uses per-key count Maps rather than filtered Sequences because Z3
(the SMT solver underlying Verus) handles map lookups well but struggles with
nested `Seq::filter` reasoning. The count-map model is equivalent but more
SMT-friendly.

### Connection to `quorum_exec.rs`

`quorum_exec.rs` bridges the gap between executable code (Vec-based) and the
spec model (Map/Set-based) defined in `sliced_determinism.rs`:

```
Vec (exec) --@--> Seq --boundary lemma--> Map/Set (spec)
```

Once the boundary lemma is fully proved, the entire chain is machine-checked.
