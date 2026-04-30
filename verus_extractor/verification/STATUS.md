# Proof Status Summary

## What Has Been Proved

### proof.rs (16 verified, 0 errors)

The abstract determinism theorem is **fully verified** by Verus. It proves:

> For any state machine that processes responses one at a time via `step()`,
> maintaining per-key success/total count maps and an emitted set, the emitted
> set after processing all input equals `{ k | success_count(all, k) >= min }`
> regardless of how the input is partitioned into batches.

This is a complete, machine-checked proof with no `assume(false)`.

### sliced_determinism.rs (quorum instantiation)

The generic framework and quorum instantiation prove:

- **`lemma_quorum_invariant_init`**: The invariant holds for the initial state. (No assume.)
- **`lemma_quorum_invariant_holds`**: If the tick preserves the invariant, then the
  invariant holds after any sequence of batches. (No assume — but depends on tick preservation.)
- **`quorum_determinism`**: If the invariant holds, determinism follows. (No assume — but
  depends on invariant_holds.)
- **`lemma_quorum_tick_preserves`**: One tick preserves the invariant. **`assume(false)` — NOT YET PROVED.**

### bridge.rs

Contains a more detailed proof sketch for tick preservation. Also uses `assume(false)`.

## What Remains

The single `assume(false)` in `lemma_quorum_tick_preserves` is the only gap.
Everything else is either fully proved (proof.rs) or structurally complete
pending this one lemma.

The tick preservation lemma requires showing that the concrete tick function
(fold/filter/anti_join over sequences) produces the same counts and emitted
set as processing responses one at a time. The main technical challenge is
reasoning about `Seq::filter` in Verus.

## Proof Architecture

```
proof.rs                    Abstract determinism (COMPLETE)
  |                         State machine with count maps
  |                         16 verified, 0 errors
  |
sliced_determinism.rs       Generic pattern + quorum instantiation
  |                         Framework: COMPLETE
  |                         Quorum tick preservation: assume(false)
  |
bridge.rs                   Detailed proof sketch for tick preservation
                            assume(false) with case analysis
```

## Extractor Tool

The `verus_extractor` lambda-lifts `sliced!` bodies into explicit functions:
- Free variables passed by `&T` (compiler-enforced immutability)
- Syntactic mutation check warns at extraction time
- Output is readable pseudocode showing data flow (not yet valid Rust)
