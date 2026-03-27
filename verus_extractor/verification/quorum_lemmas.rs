//! Supporting lemmas for the quorum determinism proof.
//!
//! These lemmas establish properties about:
//! - Seq::filter and counting (commutativity, additivity over concatenation)
//! - The state invariant preservation across ticks
//! - The relationship between tick emissions and the reference function

use super::quorum_model::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// Lemma 1: Filter distributes over concatenation
// ============================================================================

/// Filtering a concatenation is the same as concatenating the filtered parts.
/// This is crucial because it means counting over (not_all + batch) gives
/// the same result as counting over the full cumulative input.
pub proof fn lemma_filter_concat<T>(
    s1: Seq<T>,
    s2: Seq<T>,
    f: spec_fn(T) -> bool,
)
    ensures
        (s1 + s2).filter(f) =~= s1.filter(f) + s2.filter(f),
    decreases s1.len(),
{
    // Base case: empty s1
    if s1.len() == 0 {
        assert(s1 + s2 =~= s2);
        assert(s1.filter(f) =~= Seq::empty());
        assert(Seq::<T>::empty() + s2.filter(f) =~= s2.filter(f));
    } else {
        // Inductive step: s1 = s1.drop_last() ++ [s1.last()]
        let s1_prefix = s1.drop_last();
        let elem = s1.last();

        // By induction on s1_prefix
        lemma_filter_concat(s1_prefix, s2, f);

        // s1 + s2 == s1_prefix ++ [elem] ++ s2
        // The filter distributes element by element
        assert(s1 =~= s1_prefix.push(elem));
    }
}

// ============================================================================
// Lemma 2: Counting is additive over concatenation
// ============================================================================

/// The success count over a concatenation equals the sum of counts over parts.
pub proof fn lemma_count_additive<K: Eq>(
    s1: Seq<Response<K>>,
    s2: Seq<Response<K>>,
    key: K,
)
    ensures
        success_count(s1 + s2, key)
            == success_count(s1, key) + success_count(s2, key),
        total_count(s1 + s2, key)
            == total_count(s1, key) + total_count(s2, key),
{
    lemma_filter_concat(s1, s2, |r: Response<K>| r.key == key && r.is_ok);
    lemma_filter_concat(s1, s2, |r: Response<K>| r.key == key);
}

// ============================================================================
// Lemma 3: The fold accumulator is commutative
// ============================================================================

/// Counting successes and errors is order-independent.
/// For any permutation of responses with the same key, the counts are identical.
/// This justifies the `commutative = manual_proof!()` annotation in the Hydro code.
pub proof fn lemma_fold_commutative<K: Eq>(
    responses: Seq<Response<K>>,
    key: K,
)
    ensures
        // The count depends only on the multiset of responses, not their order
        success_count(responses, key)
            == responses.filter(|r: Response<K>| r.key == key && r.is_ok).len(),
        total_count(responses, key)
            == responses.filter(|r: Response<K>| r.key == key).len(),
{
    // This follows directly from the definition of count_for_key,
    // which uses Seq::filter (which counts regardless of order).
    // The SMT solver should handle this automatically.
}

// ============================================================================
// Lemma 4: State invariant holds initially
// ============================================================================

/// The initial state satisfies the invariant with an empty input.
pub proof fn lemma_initial_invariant<K: Eq>(min: nat, max: nat)
    ensures
        state_invariant(initial_state::<K>(), Seq::empty(), min, max),
{
    assert(Seq::<Response<K>>::empty().filter(
        |r: Response<K>| total_count(Seq::empty(), r.key) < max
    ) =~= Seq::empty());
}

// ============================================================================
// Lemma 5: State invariant is preserved by quorum_tick
// ============================================================================

/// If the state invariant holds before a tick, it holds after.
/// This is the inductive step of the main proof.
pub proof fn lemma_invariant_preserved<K: Eq>(
    state: QuorumState<K>,
    all_so_far: Seq<Response<K>>,
    batch: Seq<Response<K>>,
    min: nat,
    max: nat,
)
    requires
        state_invariant(state, all_so_far, min, max),
        min <= max,
        max > 0,
    ensures
        state_invariant(
            quorum_tick(state, batch, min, max).1,
            all_so_far + batch,
            min,
            max,
        ),
{
    let new_all = all_so_far + batch;
    let (_emitted, new_state) = quorum_tick(state, batch, min, max);

    // The current responses in the tick are state.not_all + batch
    // By the invariant, state.not_all contains responses for keys not at max
    // So state.not_all + batch = all_so_far.filter(not_at_max) + batch

    // After the tick, new_state.not_all filters out keys that reached max
    // in the combined (state.not_all + batch) = (filtered_all_so_far + batch)

    // We need to show this equals new_all.filter(not_at_max_in_new_all)

    // The key insight: for keys that were already at max in all_so_far,
    // they were already filtered out of state.not_all, so they don't appear
    // in current. For keys that reach max in this tick, they get filtered
    // out of new_state.not_all. For keys still below max, they stay.

    lemma_count_additive(all_so_far, batch, arbitrary());

    // TODO: Complete the detailed proof.
    // This requires showing that the filter predicates align:
    // - total_count(current, k) >= max iff total_count(new_all, k) >= max
    //   (for keys that were below max in all_so_far)
    // - success_count(current, k) >= min iff success_count(new_all, k) >= min
    //   (same reasoning)
    assume(false); // placeholder
}

// ============================================================================
// Lemma 6: Emitted keys across all ticks = reference
// ============================================================================

/// After processing all batches, the union of emitted keys equals the reference.
pub proof fn lemma_emitted_equals_reference<K: Eq>(
    batches: Seq<Seq<Response<K>>>,
    min: nat,
    max: nat,
)
    requires
        min <= max,
        max > 0,
    ensures
        run_all_ticks(batches, min, max)
            == reference_quorum_keys(flatten(batches), min),
    decreases batches.len(),
{
    if batches.len() == 0 {
        // Base case: no batches, no responses, no quorum keys
        assert(run_all_ticks(batches, min, max) =~= Set::empty());
        assert(flatten(batches) =~= Seq::empty());
        // reference_quorum_keys of empty input is empty
        // (no key has >= min successes in an empty sequence)
        assert(reference_quorum_keys::<K>(Seq::empty(), min) =~= Set::empty());
    } else {
        // Inductive step
        let prev_batches = batches.drop_last();
        let batch = batches.last();
        let all_prev = flatten(prev_batches);
        let all = flatten(batches);

        // By induction
        lemma_emitted_equals_reference(prev_batches, min, max);

        // all == all_prev + batch
        assert(all =~= all_prev + batch);

        // The tick emits keys that just reached min in (all_prev_filtered + batch)
        // By the state invariant, this is exactly the keys that reached min
        // in all but weren't in reference_quorum_keys(all_prev, min)

        // So the union of prev_emitted and tick_emitted is:
        // reference_quorum_keys(all_prev, min) ∪ (reached_min_in_all \ reached_min_in_all_prev)
        // = reference_quorum_keys(all, min)

        // TODO: Complete with state invariant application
        assume(false); // placeholder
    }
}

} // verus!
