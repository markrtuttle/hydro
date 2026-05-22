/// Verus proof: the Hydro quorum function is deterministic
/// under the precondition that each key has at most `max` total responses.
///
/// Run: verus verus_extractor/verification/proof.rs
/// Expected: verification results:: 16 verified, 0 errors
use vstd::prelude::*;
verus! {

/// A response to a quorum request: a key identifying the request,
/// and whether this particular response was successful.
pub struct Response {
    pub key: int,
    pub is_ok: bool,
}

// ============================================================================
// Counting spec functions
// ============================================================================
/// Count total responses for a given key in a sequence.
pub open spec fn total_count(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s.last().key == k {
        total_count(s.drop_last(), k) + 1
    } else {
        total_count(s.drop_last(), k)
    }
}

/// Count successful responses for a given key in a sequence.
pub open spec fn success_count(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s.last().key == k && s.last().is_ok {
        success_count(s.drop_last(), k) + 1
    } else {
        success_count(s.drop_last(), k)
    }
}

// ============================================================================
// Counting lemmas
// ============================================================================
/// total_count distributes over sequence concatenation.
proof fn lemma_total_count_additive(s1: Seq<Response>, s2: Seq<Response>, k: int)
    ensures
        total_count(s1 + s2, k) == total_count(s1, k) + total_count(s2, k),
    decreases s2.len(),
{
    if s2.len() == 0 {
        assert(s1 + s2 =~= s1);
    } else {
        assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
        lemma_total_count_additive(s1, s2.drop_last(), k);
    }
}

/// success_count distributes over sequence concatenation.
proof fn lemma_success_count_additive(s1: Seq<Response>, s2: Seq<Response>, k: int)
    ensures
        success_count(s1 + s2, k) == success_count(s1, k) + success_count(s2, k),
    decreases s2.len(),
{
    if s2.len() == 0 {
        assert(s1 + s2 =~= s1);
    } else {
        assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
        lemma_success_count_additive(s1, s2.drop_last(), k);
    }
}

/// total_count unfolds for push.
proof fn lemma_total_count_push(s: Seq<Response>, r: Response, k: int)
    ensures
        total_count(s.push(r), k) == total_count(s, k) + if r.key == k {
            1nat
        } else {
            0nat
        },
{
    assert(s.push(r).drop_last() =~= s);
}

/// success_count unfolds for push.
proof fn lemma_success_count_push(s: Seq<Response>, r: Response, k: int)
    ensures
        success_count(s.push(r), k) == success_count(s, k) + if r.key == k && r.is_ok {
            1nat
        } else {
            0nat
        },
{
    assert(s.push(r).drop_last() =~= s);
}

// ============================================================================
// Precondition and reference function
// ============================================================================
/// Each key has at most `max` total responses in the input.
pub open spec fn bounded_responses(all: Seq<Response>, max: nat) -> bool {
    forall|k: int| total_count(all, k) <= max
}

/// The ground-truth quorum set: keys with >= min successes.
pub open spec fn reference_quorum(all: Seq<Response>, min: nat) -> Set<int> {
    Set::new(|k: int| success_count(all, k) >= min)
}

// ============================================================================
// Count-based state machine
// ============================================================================
/// Look up a key in a map, returning 0 if absent.
pub open spec fn get_or_zero(m: Map<int, nat>, k: int) -> nat {
    if m.contains_key(k) {
        m[k]
    } else {
        0
    }
}

/// The quorum state machine state.
/// Tracks per-key counts for keys still being monitored (below max total),
/// and the set of keys that have reached quorum.
pub struct QuorumState {
    pub success_map: Map<int, nat>,
    pub total_map: Map<int, nat>,
    pub emitted: Set<int>,
}

/// The initial empty state.
pub open spec fn initial_state() -> QuorumState {
    QuorumState { success_map: Map::empty(), total_map: Map::empty(), emitted: Set::empty() }
}

/// Process one response: update per-key counts, emit if quorum reached,
/// remove key from tracking if max total reached.
pub open spec fn step(st: QuorumState, r: Response, min: nat, max: nat) -> QuorumState {
    let old_sc = get_or_zero(st.success_map, r.key);
    let old_tc = get_or_zero(st.total_map, r.key);
    let new_sc = if r.is_ok {
        old_sc + 1
    } else {
        old_sc
    };
    let new_tc = old_tc + 1;
    let new_emitted = if new_sc >= min && !st.emitted.contains(r.key) {
        st.emitted.insert(r.key)
    } else {
        st.emitted
    };
    if new_tc >= max {
        QuorumState {
            success_map: st.success_map.remove(r.key),
            total_map: st.total_map.remove(r.key),
            emitted: new_emitted,
        }
    } else {
        QuorumState {
            success_map: st.success_map.insert(r.key, new_sc),
            total_map: st.total_map.insert(r.key, new_tc),
            emitted: new_emitted,
        }
    }
}

/// Process a sequence of responses by folding `step` over them.
pub open spec fn run_seq(st: QuorumState, s: Seq<Response>, min: nat, max: nat) -> QuorumState
    decreases s.len(),
{
    if s.len() == 0 {
        st
    } else {
        step(run_seq(st, s.drop_last(), min, max), s.last(), min, max)
    }
}

// ============================================================================
// Batching and partitions
// ============================================================================
/// Flatten a sequence of batches into a single sequence.
pub open spec fn flatten(batches: Seq<Seq<Response>>) -> Seq<Response>
    decreases batches.len(),
{
    if batches.len() == 0 {
        Seq::empty()
    } else {
        flatten(batches.drop_last()) + batches.last()
    }
}

/// A valid partition: the batches flatten to the original sequence.
pub open spec fn is_partition_of(batches: Seq<Seq<Response>>, all: Seq<Response>) -> bool {
    flatten(batches) =~= all
}

/// Process a sequence of batches: fold run_seq over each batch.
pub open spec fn run_batches(batches: Seq<Seq<Response>>, min: nat, max: nat) -> QuorumState
    decreases batches.len(),
{
    if batches.len() == 0 {
        initial_state()
    } else {
        run_seq(run_batches(batches.drop_last(), min, max), batches.last(), min, max)
    }
}

// ============================================================================
// State invariant
// ============================================================================
/// The state invariant: after processing some prefix of the input,
/// the state correctly reflects cumulative per-key counts.
pub open spec fn state_invariant(
    st: QuorumState,
    all_so_far: Seq<Response>,
    min: nat,
    max: nat,
) -> bool {
    // Keys below max: maps track cumulative counts
    &&& forall|k: int|
        #![auto]
        total_count(all_so_far, k) < max ==> (get_or_zero(st.success_map, k) == success_count(
            all_so_far,
            k,
        ) && get_or_zero(st.total_map, k) == total_count(
            all_so_far,
            k,
        ))
        // Keys at max: maps are cleared
    &&& forall|k: int|
        #![auto]
        total_count(all_so_far, k) >= max ==> (get_or_zero(st.success_map, k) == 0 && get_or_zero(
            st.total_map,
            k,
        ) == 0)
        // Emitted set equals the reference
    &&& st.emitted =~= reference_quorum(all_so_far, min)
}

// ============================================================================
// Map operation helpers
// ============================================================================
/// Inserting at one key doesn't affect lookups at other keys.
proof fn lemma_insert_other(m: Map<int, nat>, key: int, val: nat, other: int)
    requires
        key != other,
    ensures
        get_or_zero(m.insert(key, val), other) == get_or_zero(m, other),
{
}

/// Removing one key doesn't affect lookups at other keys.
proof fn lemma_remove_other(m: Map<int, nat>, key: int, other: int)
    requires
        key != other,
    ensures
        get_or_zero(m.remove(key), other) == get_or_zero(m, other),
{
}

// ============================================================================
// Invariant proofs
// ============================================================================
/// The initial state satisfies the invariant with an empty input.
proof fn lemma_initial_invariant(min: nat, max: nat)
    requires
        min > 0,
        max > 0,
    ensures
        state_invariant(initial_state(), Seq::empty(), min, max),
{
    assert forall|k: int| !(success_count(Seq::<Response>::empty(), k) >= min) by {}
    assert(reference_quorum(Seq::<Response>::empty(), min) =~= Set::<int>::empty());
}

/// Processing one response preserves the invariant.
proof fn lemma_step_preserves(
    st: QuorumState,
    all_so_far: Seq<Response>,
    r: Response,
    min: nat,
    max: nat,
)
    requires
        state_invariant(st, all_so_far, min, max),
        bounded_responses(all_so_far.push(r), max),
        min <= max,
        min > 0,
        max > 0,
    ensures
        state_invariant(step(st, r, min, max), all_so_far.push(r), min, max),
{
    let new_all = all_so_far.push(r);
    let new_st = step(st, r, min, max);
    assert(new_all.drop_last() =~= all_so_far);

    let old_sc = get_or_zero(st.success_map, r.key);
    let old_tc = get_or_zero(st.total_map, r.key);
    let new_sc_r = if r.is_ok {
        old_sc + 1
    } else {
        old_sc
    };
    let new_tc_r = old_tc + 1;

    // Part 1: keys below max in new_all have correct counts in new_st
    assert forall|k: int|
        #![auto]
        total_count(new_all, k) < max ==> (get_or_zero(new_st.success_map, k) == success_count(
            new_all,
            k,
        ) && get_or_zero(new_st.total_map, k) == total_count(new_all, k)) by {
        if k == r.key {
            // tc(new_all, r.key) = tc(all_so_far, r.key) + 1 < max
            // So tc(all_so_far, r.key) < max, invariant gives us the old counts.
            // step inserts updated counts (insert branch since new_tc < max).
        } else {
            // Counts and maps unchanged for other keys.
        }
    }

    // Part 2: keys at/above max in new_all have zero counts in new_st
    lemma_total_count_push(all_so_far, r, r.key);
    lemma_success_count_push(all_so_far, r, r.key);
    assert(total_count(new_all, r.key) == total_count(all_so_far, r.key) + 1);
    if total_count(new_all, r.key) >= max {
        assert(total_count(all_so_far, r.key) < max);
        assert(get_or_zero(st.total_map, r.key) == total_count(all_so_far, r.key));
        assert(get_or_zero(new_st.success_map, r.key) == 0);
        assert(get_or_zero(new_st.total_map, r.key) == 0);
    }
    assert forall|k: int|
        #![auto]
        total_count(new_all, k) >= max ==> (get_or_zero(new_st.success_map, k) == 0 && get_or_zero(
            new_st.total_map,
            k,
        ) == 0) by {
        lemma_total_count_push(all_so_far, r, k);
        if k != r.key {
            lemma_remove_other(st.success_map, r.key, k);
            lemma_remove_other(st.total_map, r.key, k);
            lemma_insert_other(st.success_map, r.key, new_sc_r, k);
            lemma_insert_other(st.total_map, r.key, new_tc_r, k);
        }
    }

    // Part 3: emitted set equals reference for new_all
    assert forall|k: int| #[trigger]
        new_st.emitted.contains(k) == (success_count(new_all, k) >= min) by {
        if k == r.key {
        } else {
        }
    }
    assert(new_st.emitted =~= reference_quorum(new_all, min));
}

/// Processing a sequence of responses preserves the invariant.
proof fn lemma_run_preserves(
    st: QuorumState,
    s: Seq<Response>,
    min: nat,
    max: nat,
    prefix: Seq<Response>,
)
    requires
        state_invariant(st, prefix, min, max),
        bounded_responses(prefix + s, max),
        min <= max,
        min > 0,
        max > 0,
    ensures
        state_invariant(run_seq(st, s, min, max), prefix + s, min, max),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(prefix + s =~= prefix);
    } else {
        let s0 = s.drop_last();
        let r = s.last();
        assert(prefix + s =~= (prefix + s0).push(r));
        assert forall|k: int| total_count(prefix + s0, k) <= max by {
            lemma_total_count_additive(prefix + s0, seq![r], k);
            assert((prefix + s0) + seq![r] =~= prefix + s);
        }
        lemma_run_preserves(st, s0, min, max, prefix);
        assert((prefix + s0).push(r) =~= prefix + s);
        lemma_step_preserves(run_seq(st, s0, min, max), prefix + s0, r, min, max);
    }
}

/// The invariant holds after processing any sequence of batches.
proof fn lemma_batches_invariant(batches: Seq<Seq<Response>>, min: nat, max: nat)
    requires
        bounded_responses(flatten(batches), max),
        min <= max,
        min > 0,
        max > 0,
    ensures
        state_invariant(run_batches(batches, min, max), flatten(batches), min, max),
    decreases batches.len(),
{
    if batches.len() == 0 {
        lemma_initial_invariant(min, max);
    } else {
        let prev = batches.drop_last();
        assert(flatten(batches) =~= flatten(prev) + batches.last());
        assert forall|k: int| total_count(flatten(prev), k) <= max by {
            lemma_total_count_additive(flatten(prev), batches.last(), k);
        }
        lemma_batches_invariant(prev, min, max);
        lemma_run_preserves(run_batches(prev, min, max), batches.last(), min, max, flatten(prev));
    }
}

// ============================================================================
// Main theorem
// ============================================================================
/// The determinism theorem: for any two partitions of the same input
/// (where each key has at most max total responses), the set of keys
/// reaching quorum is identical and equals {k | success_count(all, k) >= min}.
pub proof fn determinism_theorem(
    all: Seq<Response>,
    p1: Seq<Seq<Response>>,
    p2: Seq<Seq<Response>>,
    min: nat,
    max: nat,
)
    requires
        is_partition_of(p1, all),
        is_partition_of(p2, all),
        bounded_responses(all, max),
        min <= max,
        min > 0,
        max > 0,
    ensures
        run_batches(p1, min, max).emitted =~= run_batches(p2, min, max).emitted,
        run_batches(p1, min, max).emitted =~= reference_quorum(all, min),
{
    lemma_batches_invariant(p1, min, max);
    lemma_batches_invariant(p2, min, max);
}

} // verus!
fn main() {}
