# Proof Status Summary

## What Has Been Proved

### proof.rs (16 verified, 0 errors — fully verified by Verus)

The abstract determinism theorem. Proves:

> For any state machine that processes responses one at a time via `step()`,
> maintaining per-key success/total count maps and an emitted set, the emitted
> set after processing all input equals `{ k | success_count(all, k) >= min }`
> regardless of how the input is partitioned into batches.

Complete, machine-checked proof. No `assume(false)`.

### sliced_determinism.rs (no assume(false) — awaiting Verus verification)

The generic framework and quorum instantiation. Contains:

- **`quorum_step`**: Process one response (same logic as `step` in proof.rs).
- **`quorum_tick`**: Process a batch by folding `quorum_step` over it.
- **`quorum_invariant`**: Count maps track cumulative counts; emitted = ref_quorum.
- **`lemma_quorum_step_preserves`**: One response preserves the invariant.
- **`lemma_quorum_tick_preserves`**: One batch preserves the invariant (induction
  over batch length, calling step_preserves for each element).
- **`lemma_quorum_invariant_holds`**: Invariant holds after any sequence of batches.
- **`quorum_determinism`**: For any two partitions of the same input, the emitted
  sets are identical and equal `ref_quorum(all, min)`.

No `assume(false)`. The proof is structurally complete and should verify in Verus.
It has not yet been run through Verus (no Verus installation in this environment).

### bridge.rs

Superseded by sliced_determinism.rs. Contains an older proof sketch with
`assume(false)` that used `Seq::filter` in the concrete model.

## Proof Architecture

```
proof.rs                    Abstract determinism (VERIFIED)
                            16 verified, 0 errors

sliced_determinism.rs       Generic pattern + quorum instantiation
                            No assume(false)
                            Awaiting Verus verification

bridge.rs                   Older sketch (superseded)
```

## Extractor Tool

The `verus_extractor` lambda-lifts `sliced!` bodies into explicit functions:
- Free variables passed by `&T` (compiler-enforced immutability)
- Syntactic mutation check warns at extraction time
- Output is readable pseudocode showing data flow (not yet valid Rust)
