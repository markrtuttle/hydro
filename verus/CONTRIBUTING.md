# Making project contributions

## Contributing to the Verus Proof

### Prerequisites

1. **Verus** must be installed. It should be at `~/tools/verus/verus`.
2. **Rust** (nightly, as required by Verus).

### Running the Proofs

```bash
# From the verus/ directory:
verus proof/abstract_proof.rs
verus proof/sliced_determinism.rs
verus proof/quorum_exec.rs

# Or verify all three at once:
make verify
```

All three files should report `0 errors`. The `quorum_exec.rs` file uses
`assume(false)` in 9 places — these are the remaining proof obligations.

### File Architecture

```
abstract_proof.rs           Abstract determinism (COMPLETE, 16 verified)
sliced_determinism.rs       Quorum instantiation (COMPLETE, 16 verified)
quorum_exec.rs              Exec bridge via Seq (31 verified, 9 assumes)
```

**Do not modify `abstract_proof.rs` or `sliced_determinism.rs`** — they are fully
verified and should remain unchanged.

### What Needs to Be Done

All remaining work is in `quorum_exec.rs`. There are 9 `assume(false)` to discharge.

#### Priority 1: Six structural sub-lemmas (independent, parallelizable)

These prove how `counts_contains`, `counts_success`, and `counts_total`
(recursive spec functions on `Seq<(i64, usize, usize)>`) behave after
swap_remove (for the "remove" case) and update/push (for the "upsert" case).

Each lemma has a clear `requires`/`ensures` contract. The proof pattern is:
1. Case split on whether `counts_find` returns `Some(idx)` or `None`
2. For swap_remove: show elements are preserved/moved but not lost
3. For update: show only the target index changes
4. For push: show the new element is at the end

**Key helper lemmas already proved** (use these in your proofs):
- `lemma_counts_find_at_index(s, idx, k)` — if `s[idx].0 == k` and no-dups, then `counts_find(s, k) == Some(idx)`
- `lemma_counts_find_none(s, k)` — if no element has key k, then `counts_find(s, k) == None`
- `lemma_swap_remove_preserves_no_dups(s, idx)` — swap_remove maintains no-dups
- `lemma_update_same_key_preserves_no_dups(s, idx, val)` — update with same key maintains no-dups
- `lemma_push_preserves_no_dups(s, val)` — push of new key maintains no-dups

#### Priority 2: `lemma_seq_step_refines_spec`

Once the 6 sub-lemmas are proved, this lemma needs a proof body that:
1. Shows `get_or_zero(old_st.success_map, r_key) == counts_success(counts, r_key)`
2. Shows the emitted Set after push/no-push matches Set::insert/identity
3. Shows the success/total Maps after swap_remove/upsert match Map::remove/insert
4. Uses `=~=` for extensional equality on Map and Set

The main subtlety: `Map::new(|k| pred(k), |k| val(k)).contains_key(k2) == pred(k2)`
and `Set::new(|k| pred(k)).contains(k2) == pred(k2)`. Verus should handle these
automatically, but you may need explicit `assert` statements to trigger unfolding.

Also note: `k2 as i64` casts from `int` to `i64` may need care — ensure all keys
in the sequence are valid `i64` values (they are, since they came from `i64` fields).

#### Priority 3: `lemma_seq_tick_preserves_invariants`

Induction over batch length. Each step preserves no-dups and bounds.
This mirrors what's already proved in the exec loop body — the same
helper lemmas apply.

#### Priority 4: `exec_determinism_bridge`

This just needs to call `quorum_determinism(all, p1, p2, min, max)`.
Options:
- Inline the spec-level proof chain from `sliced_determinism.rs`
- Wait for Verus multi-file support
- Copy the relevant lemmas into this file

### Tips for Working with Verus

- Use `--multiple-errors N` to see more errors at once
- `assert(x =~= y)` is extensional equality (for Map, Set, Seq)
- `Map::new(pred, val)` creates a map where `contains_key(k) == pred(k)` and `map[k] == val(k)`
- `Set::new(pred)` creates a set where `contains(k) == pred(k)`
- `counts_find` is defined recursively from the end of the sequence
- `Vec::swap_remove(i)` produces `old@.update(i, old@.last()).drop_last()` at the spec level
- `Vec::set(i, v)` produces `old@.update(i, v)` at the spec level
- `Vec::push(v)` produces `old@.push(v)` at the spec level

## Contributing to the Extractor

### Goal

The extractor's purpose is to transform a `sliced!` macro body into a
**standalone pure function** that:

1. **Can replace the original** — the function is called from the same
   `sliced!` expansion site, and all existing Hydro tests pass unchanged.
2. **Can be verified by Verus** — iterated application of the function
   (as happens during Hydro execution) is provably deterministic.

### Current State

The extractor (`extractor/src/extract.rs`) currently:

- Parses `sliced!` bodies and identifies `use(...)` inputs, `use::state`/`use::state_null` carried state, and the tick body
- Lambda-lifts the body into a function `__sliced_tick_body_N`
- Passes free variables by `&T` (compiler-enforced immutability)
- Strips `q!(...)`, `nondet!(...)`, and `manual_proof!(...)` macros
- Warns if free variables appear syntactically mutated
- Outputs formatted Rust via `prettyplease`

**What it produces today** (`extractor/output/quorum_extracted.rs`):
- A readable pseudocode rendering of the tick body
- Type placeholders (`_`) instead of concrete types
- NOT compilable — cannot be plugged back into the Hydro codebase

**What was done manually** (`hydro_std/src/quorum_lifted.rs`):
- A compilable version that expands `sliced!` into explicit `tick`/`batch`/`cycle`/`all_ticks` calls
- Passes all 7 original quorum tests
- Required understanding the `sliced!` macro's expansion pattern

### Running the Extractor

```bash
# From the verus/ directory:
make extract

# Or manually:
cargo run --manifest-path extractor/Cargo.toml -- ../hydro_std/src/quorum.rs extractor/output/quorum_extracted.rs
```

### Running the Lifted Tests

```bash
# From the workspace root (hydro/):
cargo test -p hydro_std -- quorum
```

All 7 quorum tests should pass for both the original and lifted versions.

### What Needs to Change

To close the gap between "readable pseudocode" and "compilable replacement":

#### 1. Emit concrete types instead of `_`

The current output uses `_` for all type parameters. To be compilable, the
extractor needs to either:
- Propagate type annotations from the surrounding context
- Or emit the function with the same generic parameters as the enclosing function

For the quorum case, the tick body function needs generics like
`<'a, L: Location<'a>, Order: Ordering, K: Clone + Eq + Hash, V: Clone, E: Clone>`.

#### 2. Generate the `sliced!` expansion plumbing

The `sliced!` macro expands into calls to `.tick_batch()`, `.cycle()`,
`.complete()`, and `.all_ticks()`. The extractor should generate this plumbing
so the tick body function is actually *called* from the expansion site.

The pattern (from `quorum_lifted.rs`) is:
```rust
responses.tick_batch().map(q!(|batch| {
    // call the extracted tick body function here
    let (result, new_state1, new_state2) = tick_body_fn(batch, state1, state2, &free1, &free2);
    (result, new_state1, new_state2)
}))
```

The exact plumbing depends on how `sliced!` expands — see the Hydro source for
`sliced!` macro definition.

#### 3. Handle the `q!()` wrapper correctly

Inside `sliced!`, closures are wrapped in `q!(...)` which is Hydro's quotation
macro for staged computation. The extracted function body should NOT be wrapped
in `q!()` — it's a regular Rust function. But the *call site* (the plumbing)
needs `q!()` around the closure that invokes the function.

#### 4. Validate with tests

The acceptance criterion is:
```bash
# Replace the sliced! body with the extracted function + plumbing
# Then run:
cargo test -p hydro_std -- quorum
# All 7 tests must pass
```

### Architecture of the Extractor

```
src/main.rs      — CLI: read file, parse, extract, format, write
src/extract.rs   — Core logic:
  extract_file()      — entry point, walks the token stream
  transform_tokens()  — recursive macro expansion (q!, nondet!, manual_proof!)
  expand_sliced()     — the main transformation:
    1. Parse uses, states, body
    2. Identify free variables
    3. Check for syntactic mutation
    4. Generate tick body function
    5. Generate call site
```

### How to Test Changes

```bash
# Build and run the extractor:
make extract

# Compare output to the manual lifted version:
diff extractor/output/quorum_extracted.rs ../hydro_std/src/quorum_lifted.rs

# The goal: the extractor output should be close enough to quorum_lifted.rs
# that it compiles and passes tests when placed in hydro_std.
```

### Stretch Goal: Generate Verus-Compatible Output

Once the extractor produces compilable Rust, a further step would be to also
emit a Verus-annotated version of the tick body function — with `requires`,
`ensures`, and loop invariants — that can be directly verified. This would
eliminate the manual translation step between `quorum_lifted.rs` and
`quorum_exec.rs` in the proof.

---
