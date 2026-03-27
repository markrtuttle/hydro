# Verus Extractor & Quorum Determinism Proof

This directory contains two things:

1. A `syn`-based source transformer that expands Hydro macros into plain Rust
2. A Verus proof that the Hydro quorum function is deterministic

## Running the Verus Proof

Install Verus from https://github.com/verus-lang/verus/releases/latest and ensure `verus` is on your PATH.

```bash
verus verus_extractor/verification/proof.rs
```

Expected output:

```
verification results:: 16 verified, 0 errors
```

## Running the Extractor

The extractor expands `sliced!`, `q!`, `nondet!`, and `manual_proof!` macros from Hydro source into plain Rust.

```bash
cargo run --package verus_extractor -- hydro_std/src/quorum.rs verus_extractor/output/quorum_extracted.rs
```

This produces `quorum_extracted.rs` with the Hydro macros expanded but standard Rust left intact.

## What the Proof Covers

The proof in `verification/proof.rs` establishes the **determinism theorem** for the Hydro `collect_quorum` function:

> For any input sequence of responses where each key has at most `max` total responses, and any two partitions of that sequence into batches, the set of keys that reach quorum is identical and equals `{k | success_count(all, k) >= min}`.

The proof models the quorum state machine using per-key count maps (`Map<int, nat>`) rather than sequence filtering. It maintains an invariant across response processing steps:

- Keys below `max` total responses have their cumulative success and total counts tracked in the maps
- Keys at `max` total responses have been removed from the maps
- The emitted set equals the reference function at every point

Key lemmas:
- `l_tc_push` / `l_sc_push`: counting unfolds correctly for `push`
- `lemma_gz_insert_other` / `lemma_gz_remove_other`: map operations don't affect other keys
- `ls`: the invariant is preserved when processing one response
- `lr`: the invariant is preserved when processing a sequence of responses
- `lb`: the invariant holds after processing any sequence of batches

An important discovery during the proof: the quorum function is only deterministic under the precondition that each key has at most `max` total responses (`bounded_responses`). Without this, different batch partitions can produce different results. This reflects the real-world usage where `max` is the number of replicas and each request gets exactly one response per replica.

The proof avoids `Seq::filter` in the state model because the Z3 SMT solver cannot reason about nested filter applications on sequences. The count-based map model is equivalent but SMT-friendly.

## What Needs to Be Done Next

The proof verifies a hand-written model (`cstp`/`crn`/`crb` in `proof.rs`) that captures the semantics of the quorum logic. The connection to the actual Hydro code (`hydro_std/src/quorum.rs` → `output/quorum_extracted.rs`) is not yet formalized.

To close this gap, the approach would be:

1. **Define Verus specs for the dataflow operators** used in the extracted code: `chain` (sequence concatenation), `into_keyed` + `fold` (per-key aggregation), `anti_join` (remove elements whose key is in another set), `filter_not_in` (remove elements present in another stream), and `filter_map`.

2. **Prove a refinement**: show that the extracted tick body — which combines `chain`, `fold`, `anti_join`, and `filter_not_in` — computes the same per-key counts and emitted set as the `cstp`/`crn` functions in the proof. This is a simulation argument: for each step of the extracted code, the count-based model takes a corresponding step that maintains the same observable state.

3. **Automate in CI**: run the extractor on `quorum.rs`, then run Verus on both the model proof and the refinement proof. If either fails, the CI step fails.

The refinement proof is the main remaining work. The dataflow operator specs should be straightforward (they're standard set/multiset operations), but the simulation argument requires showing that the Hydro operators compose in a way that matches the step-by-step count updates in `cstp`.
