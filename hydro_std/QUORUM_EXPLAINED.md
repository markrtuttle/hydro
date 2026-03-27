# Quorum Functions in `hydro_std`

The quorum implementation lives in `hydro_std/src/quorum.rs` and provides two functions for collecting quorum responses in distributed protocols.

## The Two Functions

### `collect_quorum_with_response`
Works with `Result<V, E>` responses where `V` can be any type. When a key hits the `min` success threshold, it emits all the individual successful response values as `(K, V)` pairs. Use this when you need the actual data from each responder (e.g., values returned by replicas).

The success stream preserves the original `Order` type parameter — if your input is `TotalOrder`, the output is too.

### `collect_quorum`
Works with `Result<(), E>` — the success case carries no payload. When a key reaches quorum, it just emits the key `K` once. Use this when you only care that enough nodes acknowledged something, not what they returned (e.g., confirming a write was replicated).

The success stream always returns `NoOrder` since it's just emitting keys.

Both functions share the same error stream behavior: all `Err` responses are passed through as `(K, E)` regardless of quorum status.

## How `collect_quorum` Works

### Key Constructs

- **`q!(...)`**: Hydro's macro for writing closures that will be compiled into the distributed dataflow. Read the Rust code inside as a normal closure.
- **`sliced!`**: Lets you process batches of a stream while maintaining state across iterations. Think of it like a loop that runs every time new data arrives.
- **`use(collection, nondet!(...))`**: "Slices" a live collection inside `sliced!`. For a `Stream`, gives you a bounded batch of elements that arrived since the last iteration. For a `Singleton`, gives you a snapshot of the current value.
- **`nondet!(...)`**: A required non-determinism acknowledgment. Slicing is inherently non-deterministic (batch boundaries depend on network timing), so this macro forces you to document why that's acceptable.
- **`use::state_null`**: Creates mutable state that persists across slice iterations, starting empty.

### Step-by-Step Walkthrough

```rust
let new_inputs = use(responses.clone(), nondet!(...));
```
Slices the `responses` stream into a bounded batch of whatever responses arrived since the last iteration. `responses` is cloned because it's also used outside the `sliced!` block for the error stream.

```rust
let mut not_all = use::state_null::<Stream<_, _, Bounded, Order>>();
let mut min_but_not_max = use::state_null::<Stream<K, _, Bounded, NoOrder>>();
```
Mutable state variables persisting across iterations:
- `not_all`: responses for keys that haven't received `max` total responses yet (the buffer)
- `min_but_not_max`: keys that already reached `min` successes but haven't hit `max` total responses (prevents re-emitting)

```rust
let current_responses = not_all.chain(new_inputs);
```
Combine buffered leftovers with the new batch — the full working set for this iteration.

```rust
let count_per_key = current_responses.clone().into_keyed().fold(
    q!(move || (0, 0)),
    q!(move |accum, value| {
        if value.is_ok() { accum.0 += 1; }
        else { accum.1 += 1; }
    }, commutative = manual_proof!(...)),
);
```
- `.into_keyed()` groups the `(K, Result)` stream by key
- `.fold(init, f)` aggregates per key into `(success_count, error_count)`
- `commutative = manual_proof!(...)` tells Hydro that incrementing counters doesn't depend on order

```rust
let reached_min_count = count_per_key.clone().entries()
    .filter_map(q!(move |(key, (success, _error))| if success >= min {
        Some(key)
    } else {
        None
    }));
```
Extract keys where `success_count >= min` — these have reached quorum.

#### When `min == max` (simpler case)
```rust
not_all = current_responses.anti_join(reached_min_count.clone());
reached_min_count
```
- `anti_join` keeps only responses whose key is NOT in `reached_min_count` — buffer responses for keys that haven't reached quorum
- Emit `reached_min_count` as output

#### When `min != max` (tracking the gap)
```rust
let received_from_all = count_per_key
    .filter(q!(move |(success, error)| (success + error) >= max))
    .keys();
```
Keys where total responses hit `max` — done tracking these.

```rust
not_all = current_responses.anti_join(received_from_all.clone());
```
Buffer responses only for keys that haven't hit `max` total.

```rust
let out = reached_min_count.clone().filter_not_in(min_but_not_max);
```
Emit keys that reached `min` but weren't already emitted in a previous iteration.

```rust
min_but_not_max = reached_min_count.filter_not_in(received_from_all);
```
Update the "already emitted" set: keys that reached min but haven't hit max yet.

### The Error Stream
```rust
responses.filter_map(q!(move |(key, res)| match res {
    Ok(_) => None,
    Err(e) => Some((key, e)),
}))
```
Completely independent of quorum logic — passes through every error response as-is.

## Dataflow Method Reference

| Method | What it does |
|---|---|
| `into_keyed()` | Groups `(K, V)` stream by key |
| `fold(init, f)` | Aggregates values per key |
| `entries()` | Flattens keyed stream back to `(K, V)` pairs |
| `keys()` | Extracts just the keys from a keyed stream |
| `anti_join(other)` | Keeps elements whose key is NOT in `other` |
| `filter_not_in(other)` | Keeps elements not present in `other` (for flat streams) |
| `chain(other)` | Concatenates two streams |
| `filter_map(f)` | Maps + filters in one step (keeps `Some`, drops `None`) |

## `use` Inside `sliced!`

The `use` call inside `sliced!` always takes two arguments:

1. **The live collection** to slice (`Stream`, `Singleton`, etc.)
2. **A `nondet!(...)` marker** — always required, no alternatives

Variants:
- `use(collection, nondet!(...))` — regular slice (non-atomic)
- `use::atomic(collection, nondet!(...))` — atomic snapshot with consistency guarantees
- `use::state(init)` / `use::state_null::<Type>()` — internal mutable state (no collection or `nondet!`)

## Determinism Proof Obligations

To prove `collect_quorum` is deterministic, two explicit non-determinism points must be justified:

### 1. The `nondet!` on `use(responses.clone(), nondet!(...))`

Must prove: no matter how the input responses are split into batches, the final set of keys emitted as "reached quorum" is the same.

The argument: the `not_all` state buffer carries forward all responses for keys that haven't hit `max` total responses. If a key's responses are split across multiple batches, they accumulate in `not_all` until the threshold is met. The `min_but_not_max` state prevents re-emitting a key that already reached quorum in a previous batch. So regardless of batching, each key is emitted exactly once when it first accumulates `min` successes.

More formally: for any two possible batch partitions of the same input stream, the multiset of output keys is identical.

### 2. The `commutative = manual_proof!(...)` on the `fold`

The fold accumulator increments independent counters for successes and errors. Must prove this is commutative — that the order in which responses for a given key are folded doesn't affect the final `(success_count, error_count)`. This is straightforward: processing `Ok, Err, Ok` gives the same `(2, 1)` as `Err, Ok, Ok`.

### What the type system guarantees

Everything else uses safe Hydro APIs that are deterministic by construction. The `anti_join`, `filter_not_in`, `filter_map`, `chain`, `keys`, `entries` operations all preserve determinism as long as their inputs are deterministic.

### Output ordering caveat

The success stream returns `NoOrder`, meaning the order in which keys are emitted is not guaranteed to be deterministic — only the set of keys is. Which key reaches quorum "first" depends on batch boundaries. But the eventual set of all emitted keys is deterministic, which is what Hydro's eventual determinism model cares about.
