//! Pure Rust model of the quorum state machine for Verus verification.
//!
//! This models the `collect_quorum` function as a state machine that processes
//! batches of responses. The key types are:
//!
//! - `QuorumState`: the carried state between ticks (not_all buffer + already-emitted set)
//! - `quorum_tick`: processes one batch, returns emitted keys + new state
//! - `run_all_ticks`: runs the tick function over a sequence of batches
//! - `reference_quorum_keys`: the ground-truth set of keys that should reach quorum
//!
//! The main theorem: for any partition of the input into batches,
//! `run_all_ticks` produces the same set of keys as `reference_quorum_keys`.

use vstd::prelude::*;

verus! {

/// A response is a (key, is_success) pair.
/// We simplify Result<(), E> to just a bool for verification purposes.
pub struct Response<K> {
    pub key: K,
    pub is_ok: bool,
}

/// The state carried between ticks.
pub struct QuorumState<K> {
    /// Responses for keys that haven't received `max` total responses yet.
    /// This corresponds to `not_all` in the Hydro code.
    pub not_all: Seq<Response<K>>,
    /// Keys that have already reached `min` successes but haven't hit `max` total.
    /// This corresponds to `min_but_not_max` in the Hydro code.
    /// Used to prevent double-emission.
    pub already_emitted: Set<K>,
}

/// Count successes and total responses for a given key in a sequence of responses.
pub open spec fn count_for_key<K: Eq>(responses: Seq<Response<K>>, key: K) -> (nat, nat) {
    let successes = responses.filter(|r: Response<K>| r.key == key && r.is_ok).len();
    let total = responses.filter(|r: Response<K>| r.key == key).len();
    (successes, total)
}

/// Count only successes for a given key.
pub open spec fn success_count<K: Eq>(responses: Seq<Response<K>>, key: K) -> nat {
    count_for_key(responses, key).0
}

/// Count total responses (success + error) for a given key.
pub open spec fn total_count<K: Eq>(responses: Seq<Response<K>>, key: K) -> nat {
    count_for_key(responses, key).1
}

/// The set of all distinct keys in a sequence of responses.
pub open spec fn keys_in<K: Eq>(responses: Seq<Response<K>>) -> Set<K> {
    Set::new(|k: K| exists|i: int| 0 <= i < responses.len() && responses[i].key == k)
}

/// The ground-truth reference: which keys should reach quorum?
/// A key reaches quorum if it has >= min successes in the full input.
pub open spec fn reference_quorum_keys<K: Eq>(
    all_responses: Seq<Response<K>>,
    min: nat,
) -> Set<K> {
    Set::new(|k: K| success_count(all_responses, k) >= min)
}

/// Initial (empty) quorum state.
pub open spec fn initial_state<K>() -> QuorumState<K> {
    QuorumState {
        not_all: Seq::empty(),
        already_emitted: Set::empty(),
    }
}

/// Process one tick (one batch of responses).
///
/// This mirrors the body of the `sliced!` block in `collect_quorum`:
/// 1. Combine carried-over responses (`not_all`) with new batch
/// 2. Count successes and totals per key
/// 3. Emit keys that just reached `min` successes (and weren't already emitted)
/// 4. Update state: buffer responses for keys not yet at `max` total,
///    track newly-emitted keys in `already_emitted`
pub open spec fn quorum_tick<K: Eq>(
    state: QuorumState<K>,
    batch: Seq<Response<K>>,
    min: nat,
    max: nat,
) -> (Set<K>, QuorumState<K>) {
    // Combine carried state with new batch
    let current = state.not_all + batch;

    // Keys that have reached min successes
    let reached_min = Set::new(|k: K| success_count(current, k) >= min);

    // Keys that have received max total responses
    let reached_max = Set::new(|k: K| total_count(current, k) >= max);

    // Keys to emit this tick: reached min, not already emitted
    let emit = reached_min.difference(state.already_emitted);

    // New not_all: responses for keys that haven't reached max
    let new_not_all = current.filter(|r: Response<K>| !reached_max.contains(r.key));

    // New already_emitted: keys that reached min but not max
    // (keys that reached max are removed since they're fully resolved)
    let new_already_emitted = reached_min.difference(reached_max);

    let new_state = QuorumState {
        not_all: new_not_all,
        already_emitted: new_already_emitted,
    };

    (emit, new_state)
}

/// Run the tick function over a sequence of batches, collecting all emitted keys.
pub open spec fn run_all_ticks<K: Eq>(
    batches: Seq<Seq<Response<K>>>,
    min: nat,
    max: nat,
) -> Set<K>
    decreases batches.len(),
{
    if batches.len() == 0 {
        Set::empty()
    } else {
        let prev_batches = batches.drop_last();
        let prev_emitted = run_all_ticks(prev_batches, min, max);
        let prev_state = run_all_ticks_state(prev_batches, min, max);
        let (tick_emitted, _new_state) = quorum_tick(prev_state, batches.last(), min, max);
        prev_emitted.union(tick_emitted)
    }
}

/// Run the tick function over a sequence of batches, returning the final state.
pub open spec fn run_all_ticks_state<K: Eq>(
    batches: Seq<Seq<Response<K>>>,
    min: nat,
    max: nat,
) -> QuorumState<K>
    decreases batches.len(),
{
    if batches.len() == 0 {
        initial_state()
    } else {
        let prev_state = run_all_ticks_state(batches.drop_last(), min, max);
        let (_emitted, new_state) = quorum_tick(prev_state, batches.last(), min, max);
        new_state
    }
}

/// A partition is valid if concatenating all batches yields the original sequence.
pub open spec fn is_partition_of<K>(
    batches: Seq<Seq<Response<K>>>,
    all_responses: Seq<Response<K>>,
) -> bool {
    flatten(batches) =~= all_responses
}

/// Flatten a sequence of sequences into a single sequence.
pub open spec fn flatten<T>(seqs: Seq<Seq<T>>) -> Seq<T>
    decreases seqs.len(),
{
    if seqs.len() == 0 {
        Seq::empty()
    } else {
        flatten(seqs.drop_last()) + seqs.last()
    }
}

// ============================================================================
// Key invariant: the not_all buffer + all previous batches = all responses so far
// ============================================================================

/// Invariant: after processing batches[0..n], the not_all buffer contains exactly
/// the responses for keys that haven't reached `max` total responses,
/// from the concatenation of all batches[0..n].
pub open spec fn state_invariant<K: Eq>(
    state: QuorumState<K>,
    all_so_far: Seq<Response<K>>,
    min: nat,
    max: nat,
) -> bool {
    // not_all contains exactly the responses for keys not yet at max
    &&& state.not_all =~= all_so_far.filter(
        |r: Response<K>| total_count(all_so_far, r.key) < max
    )
    // already_emitted is exactly the keys that reached min but not max
    &&& state.already_emitted =~= Set::new(
        |k: K| success_count(all_so_far, k) >= min && total_count(all_so_far, k) < max
    )
}

// ============================================================================
// Main theorem: determinism
// ============================================================================

/// The determinism theorem: for any two partitions of the same input,
/// the set of emitted quorum keys is identical and equals the reference.
///
/// This is the key property we want to prove. The proof strategy is:
/// 1. Show that `state_invariant` holds after each tick (by induction)
/// 2. Show that the emitted keys depend only on the cumulative responses,
///    not on how they were batched
/// 3. Conclude that any partition produces the same output
pub proof fn determinism_theorem<K: Eq>(
    all_responses: Seq<Response<K>>,
    partition1: Seq<Seq<Response<K>>>,
    partition2: Seq<Seq<Response<K>>>,
    min: nat,
    max: nat,
)
    requires
        is_partition_of(partition1, all_responses),
        is_partition_of(partition2, all_responses),
        min <= max,
        max > 0,
    ensures
        run_all_ticks(partition1, min, max)
            == run_all_ticks(partition2, min, max),
        run_all_ticks(partition1, min, max)
            == reference_quorum_keys(all_responses, min),
{
    // Proof sketch:
    // By the state invariant, after processing all batches in either partition,
    // the set of emitted keys is exactly {k | success_count(all_responses, k) >= min},
    // which is reference_quorum_keys(all_responses, min).
    //
    // This is because:
    // - Each key is emitted exactly once (the first tick where it reaches min successes)
    // - The already_emitted set prevents re-emission
    // - The union of all tick emissions = all keys that ever reached min successes
    //
    // The full proof requires induction on the number of batches,
    // maintaining the state_invariant at each step.
    //
    // TODO: Fill in the detailed inductive proof steps.
    // The SMT solver may need help with:
    // - Seq::filter commutativity (filter order doesn't matter for counting)
    // - Set extensionality for the emitted keys
    assume(false); // placeholder — to be replaced with actual proof
}

} // verus!
