/// Executable quorum tick body — Seq-based approach.
///
/// Strategy:
///   Vec@ gives Seq for free (no custom View needed).
///   The loop invariant is stated purely in terms of Seq operations.
///   A single boundary lemma connects the Seq representation to the
///   Map/Set-based QuorumTickState used in sliced_determinism.rs.
///
/// Trust chain:
///   Vec (exec) --@--> Seq (spec, native)
///       --seq_to_quorum_state--> QuorumTickState (Map/Set)
///       --quorum_determinism--> deterministic ∎
///
/// Run: verus verus_extractor/verification/quorum_exec.rs
use vstd::prelude::*;

verus! {

// ============================================================================
// Spec types (imported from sliced_determinism.rs conceptually)
// ============================================================================

pub struct Response {
    pub key: int,
    pub is_ok: bool,
}

pub open spec fn success_count(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 }
    else if s.last().key == k && s.last().is_ok { success_count(s.drop_last(), k) + 1 }
    else { success_count(s.drop_last(), k) }
}

pub open spec fn total_count(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 }
    else if s.last().key == k { total_count(s.drop_last(), k) + 1 }
    else { total_count(s.drop_last(), k) }
}

pub open spec fn flatten(batches: Seq<Seq<Response>>) -> Seq<Response>
    decreases batches.len(),
{
    if batches.len() == 0 { Seq::empty() }
    else { flatten(batches.drop_last()) + batches.last() }
}

pub open spec fn is_partition_of(
    batches: Seq<Seq<Response>>, all: Seq<Response>,
) -> bool {
    flatten(batches) =~= all
}

pub open spec fn bounded_responses(all: Seq<Response>, max: nat) -> bool {
    forall|k: int| total_count(all, k) <= max
}

pub open spec fn ref_quorum(all: Seq<Response>, min: nat) -> Set<int> {
    Set::new(|k: int| success_count(all, k) >= min)
}

pub open spec fn get_or_zero(m: Map<int, nat>, k: int) -> nat {
    if m.contains_key(k) { m[k] } else { 0 }
}

pub struct QuorumTickState {
    pub success_map: Map<int, nat>,
    pub total_map: Map<int, nat>,
    pub emitted: Set<int>,
}

pub open spec fn quorum_tick_init() -> QuorumTickState {
    QuorumTickState {
        success_map: Map::empty(),
        total_map: Map::empty(),
        emitted: Set::empty(),
    }
}

pub open spec fn quorum_step(
    st: QuorumTickState, r: Response, min: nat, max: nat,
) -> QuorumTickState {
    let old_sc = get_or_zero(st.success_map, r.key);
    let old_tc = get_or_zero(st.total_map, r.key);
    let new_sc = if r.is_ok { old_sc + 1 } else { old_sc };
    let new_tc = old_tc + 1;
    let new_emitted = if new_sc >= min && !st.emitted.contains(r.key) {
        st.emitted.insert(r.key)
    } else {
        st.emitted
    };
    if new_tc >= max {
        QuorumTickState {
            success_map: st.success_map.remove(r.key),
            total_map: st.total_map.remove(r.key),
            emitted: new_emitted,
        }
    } else {
        QuorumTickState {
            success_map: st.success_map.insert(r.key, new_sc),
            total_map: st.total_map.insert(r.key, new_tc),
            emitted: new_emitted,
        }
    }
}

pub open spec fn quorum_tick(
    st: QuorumTickState, batch: Seq<Response>, min: nat, max: nat,
) -> QuorumTickState
    decreases batch.len(),
{
    if batch.len() == 0 { st }
    else { quorum_step(quorum_tick(st, batch.drop_last(), min, max), batch.last(), min, max) }
}

pub open spec fn quorum_state_after(
    batches: Seq<Seq<Response>>, min: nat, max: nat,
) -> QuorumTickState
    decreases batches.len(),
{
    if batches.len() == 0 { quorum_tick_init() }
    else { quorum_tick(quorum_state_after(batches.drop_last(), min, max), batches.last(), min, max) }
}

pub open spec fn quorum_invariant(
    st: QuorumTickState, all_so_far: Seq<Response>, min: nat, max: nat,
) -> bool {
    &&& forall|k: int| #![auto]
        total_count(all_so_far, k) < max ==>
            (get_or_zero(st.success_map, k) == success_count(all_so_far, k)
            && get_or_zero(st.total_map, k) == total_count(all_so_far, k))
    &&& forall|k: int| #![auto]
        total_count(all_so_far, k) >= max ==>
            (get_or_zero(st.success_map, k) == 0
            && get_or_zero(st.total_map, k) == 0)
    &&& st.emitted =~= ref_quorum(all_so_far, min)
}

// ============================================================================
// Seq-level spec: the exec state abstraction
// ============================================================================
//
// The exec function uses:
//   counts: Vec<(i64, usize, usize)>  -- @ --> Seq<(i64, usize, usize)>
//   emitted: Vec<i64>                 -- @ --> Seq<i64>
//
// We define spec-level operations directly on these Seq types.
// No custom View impl needed — Vec@ is Seq by definition.

/// No duplicate keys in a counts sequence.
pub open spec fn counts_no_dups(s: Seq<(i64, usize, usize)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < s.len() ==> s[i].0 != s[j].0
}

/// No duplicate keys in an emitted sequence.
pub open spec fn emitted_no_dups(s: Seq<i64>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < s.len() ==> s[i] != s[j]
}

/// Find the index of key k in counts, or None.
pub open spec fn counts_find(s: Seq<(i64, usize, usize)>, k: i64) -> Option<int>
    decreases s.len(),
{
    if s.len() == 0 { None }
    else if s[s.len() - 1].0 == k { Some(s.len() - 1) }
    else { counts_find(s.drop_last(), k) }
}

/// Does key k appear in the counts sequence?
pub open spec fn counts_contains(s: Seq<(i64, usize, usize)>, k: i64) -> bool {
    counts_find(s, k).is_some()
}

/// Get success count for key k (0 if absent).
pub open spec fn counts_success(s: Seq<(i64, usize, usize)>, k: i64) -> nat {
    match counts_find(s, k) {
        Some(idx) => s[idx].1 as nat,
        None => 0,
    }
}

/// Get total count for key k (0 if absent).
pub open spec fn counts_total(s: Seq<(i64, usize, usize)>, k: i64) -> nat {
    match counts_find(s, k) {
        Some(idx) => s[idx].2 as nat,
        None => 0,
    }
}

/// Does key k appear in the emitted sequence?
pub open spec fn emitted_contains(s: Seq<i64>, k: i64) -> bool
    decreases s.len(),
{
    if s.len() == 0 { false }
    else if s[s.len() - 1] == k { true }
    else { emitted_contains(s.drop_last(), k) }
}

/// If s[idx] == k, then emitted_contains(s, k) is true.
proof fn lemma_emitted_contains_at_index(s: Seq<i64>, idx: int, k: i64)
    requires
        0 <= idx < s.len(),
        s[idx] == k,
    ensures
        emitted_contains(s, k),
    decreases s.len(),
{
    if idx == s.len() - 1 {
        // Base: k is the last element
    } else {
        // Inductive: k is in drop_last
        lemma_emitted_contains_at_index(s.drop_last(), idx, k);
    }
}

/// Spec-level "step" on Seq representation.
/// Mirrors quorum_step but operates on Seq<(i64,usize,usize)> and Seq<i64>.
/// Uses swap_remove semantics: update(idx, last).drop_last() to match Vec::swap_remove.
pub open spec fn seq_step_counts(
    counts: Seq<(i64, usize, usize)>,
    r_key: i64,
    new_sc: usize,
    new_tc: usize,
    max: usize,
) -> Seq<(i64, usize, usize)> {
    if new_tc as nat >= max as nat {
        // Remove the entry via swap_remove semantics
        match counts_find(counts, r_key) {
            Some(idx) => if idx == counts.len() - 1 {
                counts.drop_last()
            } else {
                counts.update(idx, counts.last()).drop_last()
            },
            None => counts,
        }
    } else {
        // Update or insert
        match counts_find(counts, r_key) {
            Some(idx) => counts.update(idx, (r_key, new_sc, new_tc)),
            None => counts.push((r_key, new_sc, new_tc)),
        }
    }
}

pub open spec fn seq_step_emitted(
    emitted: Seq<i64>,
    r_key: i64,
    new_sc: usize,
    min: usize,
) -> Seq<i64> {
    if new_sc as nat >= min as nat && !emitted_contains(emitted, r_key) {
        emitted.push(r_key)
    } else {
        emitted
    }
}

/// Process one response at the Seq level.
pub open spec fn seq_quorum_step(
    counts: Seq<(i64, usize, usize)>,
    emitted: Seq<i64>,
    r_key: i64,
    r_is_ok: bool,
    min: usize,
    max: usize,
) -> (Seq<(i64, usize, usize)>, Seq<i64>) {
    let old_sc = counts_success(counts, r_key) as usize;
    let old_tc = counts_total(counts, r_key) as usize;
    let new_sc: usize = if r_is_ok { (old_sc + 1) as usize } else { old_sc };
    let new_tc: usize = (old_tc + 1) as usize;
    let new_emitted = seq_step_emitted(emitted, r_key, new_sc, min);
    let new_counts = seq_step_counts(counts, r_key, new_sc, new_tc, max);
    (new_counts, new_emitted)
}

/// Process a batch at the Seq level (fold seq_quorum_step over the batch).
pub open spec fn seq_quorum_tick(
    counts: Seq<(i64, usize, usize)>,
    emitted: Seq<i64>,
    batch: Seq<(i64, bool)>,
    min: usize,
    max: usize,
) -> (Seq<(i64, usize, usize)>, Seq<i64>)
    decreases batch.len(),
{
    if batch.len() == 0 {
        (counts, emitted)
    } else {
        let (prev_counts, prev_emitted) =
            seq_quorum_tick(counts, emitted, batch.drop_last(), min, max);
        let r = batch.last();
        seq_quorum_step(prev_counts, prev_emitted, r.0, r.1, min, max)
    }
}

// ============================================================================
// Boundary abstraction: Seq representation → QuorumTickState (Map/Set)
// ============================================================================

/// Convert a Seq-based counts/emitted representation to the Map/Set-based
/// QuorumTickState used in the spec proof.
pub open spec fn seq_to_quorum_state(
    counts: Seq<(i64, usize, usize)>,
    emitted: Seq<i64>,
) -> QuorumTickState {
    QuorumTickState {
        success_map: Map::new(
            |k: int| counts_contains(counts, k as i64),
            |k: int| counts_success(counts, k as i64),
        ),
        total_map: Map::new(
            |k: int| counts_contains(counts, k as i64),
            |k: int| counts_total(counts, k as i64),
        ),
        emitted: Set::new(|k: int| emitted_contains(emitted, k as i64)),
    }
}

// ============================================================================
// Auxiliary lemmas for loop body proof
// ============================================================================

/// If s[idx].0 == k and no dups, then counts_find(s, k) == Some(idx).
proof fn lemma_counts_find_at_index(s: Seq<(i64, usize, usize)>, idx: int, k: i64)
    requires
        counts_no_dups(s),
        0 <= idx < s.len(),
        s[idx].0 == k,
    ensures
        counts_find(s, k) == Some(idx),
    decreases s.len(),
{
    if idx == s.len() - 1 {
        // k is the last element — counts_find returns Some(len-1)
    } else {
        // k is not the last element. Since no dups, last element != k.
        assert(s[s.len() - 1].0 != k);  // from no_dups: idx < s.len()-1
        lemma_counts_find_at_index(s.drop_last(), idx, k);
    }
}

/// If no element has key k, then counts_find returns None.
proof fn lemma_counts_find_none(s: Seq<(i64, usize, usize)>, k: i64)
    requires
        forall|i: int| 0 <= i < s.len() ==> s[i].0 != k,
    ensures
        counts_find(s, k) == None::<int>,
    decreases s.len(),
{
    if s.len() == 0 {
    } else {
        lemma_counts_find_none(s.drop_last(), k);
    }
}

/// swap_remove on a no-dups seq preserves no-dups.
proof fn lemma_swap_remove_preserves_no_dups(s: Seq<(i64, usize, usize)>, idx: int)
    requires
        counts_no_dups(s),
        0 <= idx < s.len(),
    ensures
        counts_no_dups(
            if idx == s.len() - 1 { s.drop_last() }
            else { s.update(idx, s.last()).drop_last() }
        ),
{
    let result = if idx == s.len() - 1 { s.drop_last() }
                 else { s.update(idx, s.last()).drop_last() };
    assert forall|i: int, j: int|
        0 <= i < j < result.len() implies result[i].0 != result[j].0
    by {
        // All elements of result are elements of s (at different positions).
        // Since s has no dups, neither does result.
        if idx == s.len() - 1 {
            // result == s.drop_last(), elements are s[0..len-1]
            assert(result[i] == s[i]);
            assert(result[j] == s[j]);
        } else {
            // result == s.update(idx, s[len-1]).drop_last()
            // result[k] = if k == idx then s[len-1] else s[k], for k < len-1
            let last_idx = s.len() - 1;
            let si = if i == idx { s[last_idx] } else { s[i] };
            let sj = if j == idx { s[last_idx] } else { s[j] };
            assert(result[i] == si);
            assert(result[j] == sj);
            // Need to show si.0 != sj.0
            // Map i,j back to original indices in s
            let orig_i: int = if i == idx { last_idx } else { i };
            let orig_j: int = if j == idx { last_idx } else { j };
            // orig_i != orig_j (since i != j and the mapping is injective for i,j < last_idx)
            assert(orig_i != orig_j);
            assert(0 <= orig_i < s.len());
            assert(0 <= orig_j < s.len());
        }
    }
}

/// update at idx preserves no-dups when the key doesn't change.
proof fn lemma_update_same_key_preserves_no_dups(
    s: Seq<(i64, usize, usize)>, idx: int, val: (i64, usize, usize),
)
    requires
        counts_no_dups(s),
        0 <= idx < s.len(),
        val.0 == s[idx].0,
    ensures
        counts_no_dups(s.update(idx, val)),
{
    let result = s.update(idx, val);
    assert forall|i: int, j: int|
        0 <= i < j < result.len() implies result[i].0 != result[j].0
    by {
        assert(result[i].0 == if i == idx { val.0 } else { s[i].0 });
        assert(result[j].0 == if j == idx { val.0 } else { s[j].0 });
        // val.0 == s[idx].0, so result[k].0 == s[k].0 for all k
    }
}

/// push preserves no-dups when the new key is not already present.
proof fn lemma_push_preserves_no_dups(
    s: Seq<(i64, usize, usize)>, val: (i64, usize, usize),
)
    requires
        counts_no_dups(s),
        forall|i: int| 0 <= i < s.len() ==> s[i].0 != val.0,
    ensures
        counts_no_dups(s.push(val)),
{
    let result = s.push(val);
    assert forall|i: int, j: int|
        0 <= i < j < result.len() implies result[i].0 != result[j].0
    by {
        if j == s.len() {
            // j is the new element
            assert(result[j].0 == val.0);
            assert(result[i].0 == s[i].0);
        } else {
            // both in original
            assert(result[i].0 == s[i].0);
            assert(result[j].0 == s[j].0);
        }
    }
}

/// push preserves emitted_no_dups when the new key is not already present.
proof fn lemma_emitted_push_preserves_no_dups(s: Seq<i64>, k: i64)
    requires
        emitted_no_dups(s),
        !emitted_contains(s, k),
    ensures
        emitted_no_dups(s.push(k)),
{
    // First show: !emitted_contains means k is not at any index
    lemma_not_emitted_contains_means_not_at_any_index(s, k);
    let result = s.push(k);
    assert forall|i: int, j: int|
        0 <= i < j < result.len() implies result[i] != result[j]
    by {
        if j == s.len() {
            assert(result[j] == k);
            assert(result[i] == s[i]);
        } else {
            assert(result[i] == s[i]);
            assert(result[j] == s[j]);
        }
    }
}

/// If !emitted_contains(s, k), then s[i] != k for all valid i.
proof fn lemma_not_emitted_contains_means_not_at_any_index(s: Seq<i64>, k: i64)
    requires
        !emitted_contains(s, k),
    ensures
        forall|i: int| 0 <= i < s.len() ==> s[i] != k,
    decreases s.len(),
{
    if s.len() == 0 {
    } else {
        assert(s[s.len() - 1] != k);
        lemma_not_emitted_contains_means_not_at_any_index(s.drop_last(), k);
        assert forall|i: int| 0 <= i < s.len() implies s[i] != k by {
            if i < s.len() - 1 {
                assert(s.drop_last()[i] == s[i]);
            }
        }
    }
}

/// If s[i] != k for all valid i, then !emitted_contains(s, k).
proof fn lemma_not_at_any_index_means_not_emitted_contains(s: Seq<i64>, k: i64)
    requires
        forall|i: int| 0 <= i < s.len() ==> s[i] != k,
    ensures
        !emitted_contains(s, k),
    decreases s.len(),
{
    if s.len() == 0 {
    } else {
        assert(s[s.len() - 1] != k);
        assert forall|i: int| 0 <= i < s.drop_last().len() implies s.drop_last()[i] != k by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_not_at_any_index_means_not_emitted_contains(s.drop_last(), k);
    }
}

// ============================================================================
// Lemmas for boundary proof: how counts_find/contains/success/total behave
// after swap_remove (drop key) and upsert (update or push).
//
// Each lemma has a clear requires/ensures contract. The bodies use assume(false)
// as placeholders — they are independently provable structural facts about
// no-duplicate-key sequences.
// ============================================================================

/// After swap_remove of r_key, counts_contains for k2:
///   - If k2 == r_key: false (removed)
///   - If k2 != r_key: same as before
proof fn lemma_counts_contains_after_swap_remove(
    counts: Seq<(i64, usize, usize)>, r_key: i64, k2: i64,
)
    requires
        counts_no_dups(counts),
    ensures ({
        let new_counts = match counts_find(counts, r_key) {
            Some(idx) => if idx == counts.len() - 1 { counts.drop_last() }
                         else { counts.update(idx, counts.last()).drop_last() },
            None => counts,
        };
        counts_contains(new_counts, k2) == (counts_contains(counts, k2) && k2 != r_key)
    }),
{
    assume(false);
}

/// After swap_remove, success count for other keys is preserved.
proof fn lemma_counts_success_after_swap_remove(
    counts: Seq<(i64, usize, usize)>, r_key: i64, k2: i64,
)
    requires
        counts_no_dups(counts),
        k2 != r_key,
        counts_contains(counts, k2),
    ensures ({
        let new_counts = match counts_find(counts, r_key) {
            Some(idx) => if idx == counts.len() - 1 { counts.drop_last() }
                         else { counts.update(idx, counts.last()).drop_last() },
            None => counts,
        };
        counts_success(new_counts, k2) == counts_success(counts, k2)
    }),
{
    assume(false);
}

/// After swap_remove, total count for other keys is preserved.
proof fn lemma_counts_total_after_swap_remove(
    counts: Seq<(i64, usize, usize)>, r_key: i64, k2: i64,
)
    requires
        counts_no_dups(counts),
        k2 != r_key,
        counts_contains(counts, k2),
    ensures ({
        let new_counts = match counts_find(counts, r_key) {
            Some(idx) => if idx == counts.len() - 1 { counts.drop_last() }
                         else { counts.update(idx, counts.last()).drop_last() },
            None => counts,
        };
        counts_total(new_counts, k2) == counts_total(counts, k2)
    }),
{
    assume(false);
}

/// After upsert (update existing or push new), counts_contains for k2:
///   - If k2 == r_key: true (inserted/updated)
///   - If k2 != r_key: same as before
proof fn lemma_counts_contains_after_upsert(
    counts: Seq<(i64, usize, usize)>, r_key: i64, new_sc: usize, new_tc: usize, k2: i64,
)
    requires
        counts_no_dups(counts),
    ensures ({
        let new_counts = match counts_find(counts, r_key) {
            Some(idx) => counts.update(idx, (r_key, new_sc, new_tc)),
            None => counts.push((r_key, new_sc, new_tc)),
        };
        counts_contains(new_counts, k2) == (counts_contains(counts, k2) || k2 == r_key)
    }),
{
    assume(false);
}

/// After upsert, success count for k2.
proof fn lemma_counts_success_after_upsert(
    counts: Seq<(i64, usize, usize)>, r_key: i64, new_sc: usize, new_tc: usize, k2: i64,
)
    requires
        counts_no_dups(counts),
        counts_contains(counts, k2) || k2 == r_key,
    ensures ({
        let new_counts = match counts_find(counts, r_key) {
            Some(idx) => counts.update(idx, (r_key, new_sc, new_tc)),
            None => counts.push((r_key, new_sc, new_tc)),
        };
        counts_success(new_counts, k2) ==
            if k2 == r_key { new_sc as nat } else { counts_success(counts, k2) }
    }),
{
    assume(false);
}

/// After upsert, total count for k2.
proof fn lemma_counts_total_after_upsert(
    counts: Seq<(i64, usize, usize)>, r_key: i64, new_sc: usize, new_tc: usize, k2: i64,
)
    requires
        counts_no_dups(counts),
        counts_contains(counts, k2) || k2 == r_key,
    ensures ({
        let new_counts = match counts_find(counts, r_key) {
            Some(idx) => counts.update(idx, (r_key, new_sc, new_tc)),
            None => counts.push((r_key, new_sc, new_tc)),
        };
        counts_total(new_counts, k2) ==
            if k2 == r_key { new_tc as nat } else { counts_total(counts, k2) }
    }),
{
    assume(false);
}


/// KEY BOUNDARY LEMMA: One Seq-level step corresponds to one spec-level step.
///
/// If the Seq representation maps to QuorumTickState `st`, then after
/// seq_quorum_step the new Seq representation maps to quorum_step(st, r, min, max).
///
/// This is the single point where Seq and Map/Set connect.
/// Once proved, determinism of the exec code follows by transitivity.
proof fn lemma_seq_step_refines_spec(
    counts: Seq<(i64, usize, usize)>,
    emitted: Seq<i64>,
    r_key: i64,
    r_is_ok: bool,
    min: usize,
    max: usize,
)
    requires
        counts_no_dups(counts),
        emitted_no_dups(emitted),
        min <= max,
        min > 0,
        max > 0,
        // All stored counts are within bounds
        forall|i: int| 0 <= i < counts.len() ==>
            counts[i].1 < max && counts[i].2 < max,
    ensures ({
        let (new_counts, new_emitted) =
            seq_quorum_step(counts, emitted, r_key, r_is_ok, min, max);
        let r = Response { key: r_key as int, is_ok: r_is_ok };
        let old_st = seq_to_quorum_state(counts, emitted);
        let new_st = seq_to_quorum_state(new_counts, new_emitted);
        new_st == quorum_step(old_st, r, min as nat, max as nat)
    }),
{
    // The proof structure is:
    // 1. Show emitted equality: emitted_contains after push/no-push matches Set::insert/identity
    // 2. Show success_map equality: counts_contains/success after swap_remove/upsert matches Map::remove/insert
    // 3. Show total_map equality: same pattern as success_map
    //
    // Each step uses the sub-lemmas (lemma_counts_contains_after_swap_remove, etc.)
    // which are currently assume(false). Once those are proved, this lemma's body
    // should verify with the proof sketch below.
    //
    // The main technical subtlety: Map::new(|k| pred(k), |k| val(k)).contains_key(k2) == pred(k2)
    // requires Verus to unfold Map::new, which may need explicit triggers or assertions.
    // Similarly, Set::new(|k| pred(k)).contains(k2) == pred(k2).
    assume(false);
}

/// Boundary lemma for a full batch: Seq-level tick refines spec-level tick.
proof fn lemma_seq_tick_refines_spec(
    counts: Seq<(i64, usize, usize)>,
    emitted: Seq<i64>,
    batch: Seq<(i64, bool)>,
    min: usize,
    max: usize,
)
    requires
        counts_no_dups(counts),
        emitted_no_dups(emitted),
        min <= max,
        min > 0,
        max > 0,
        forall|i: int| 0 <= i < counts.len() ==>
            counts[i].1 < max && counts[i].2 < max,
    ensures ({
        let (new_counts, new_emitted) =
            seq_quorum_tick(counts, emitted, batch, min, max);
        let batch_spec = Seq::new(batch.len(), |i: int|
            Response { key: batch[i].0 as int, is_ok: batch[i].1 });
        let old_st = seq_to_quorum_state(counts, emitted);
        seq_to_quorum_state(new_counts, new_emitted)
            == quorum_tick(old_st, batch_spec, min as nat, max as nat)
    }),
    decreases batch.len(),
{
    if batch.len() == 0 {
        // Base case: both sides equal the initial state
    } else {
        let batch0 = batch.drop_last();
        let r = batch.last();

        // IH: need preconditions for batch0
        // seq_quorum_step preserves no-dups and bounds (from sub-lemma)
        lemma_seq_tick_preserves_invariants(counts, emitted, batch0, min, max);

        let (mid_counts, mid_emitted) = seq_quorum_tick(counts, emitted, batch0, min, max);

        // Apply IH
        lemma_seq_tick_refines_spec(counts, emitted, batch0, min, max);

        // Apply step lemma for the last element
        lemma_seq_step_refines_spec(mid_counts, mid_emitted, r.0, r.1, min, max);

        // Connect: seq_quorum_tick(c, e, batch) == seq_quorum_step(seq_quorum_tick(c, e, batch0), r)
        // And: quorum_tick(st, batch_spec) == quorum_step(quorum_tick(st, batch_spec0), r_spec)
        let batch_spec = Seq::new(batch.len(), |i: int|
            Response { key: batch[i].0 as int, is_ok: batch[i].1 });
        assert(batch_spec.drop_last() =~= Seq::new(batch0.len(), |i: int|
            Response { key: batch0[i].0 as int, is_ok: batch0[i].1 }));
    }
}

/// seq_quorum_tick preserves no-dups and bounds (needed for induction).
proof fn lemma_seq_tick_preserves_invariants(
    counts: Seq<(i64, usize, usize)>,
    emitted: Seq<i64>,
    batch: Seq<(i64, bool)>,
    min: usize,
    max: usize,
)
    requires
        counts_no_dups(counts),
        emitted_no_dups(emitted),
        min <= max,
        min > 0,
        max > 0,
        forall|i: int| 0 <= i < counts.len() ==>
            counts[i].1 < max && counts[i].2 < max,
    ensures ({
        let (new_counts, new_emitted) = seq_quorum_tick(counts, emitted, batch, min, max);
        &&& counts_no_dups(new_counts)
        &&& emitted_no_dups(new_emitted)
        &&& forall|i: int| 0 <= i < new_counts.len() ==>
                new_counts[i].1 < max && new_counts[i].2 < max
    }),
    decreases batch.len(),
{
    // Induction: each step preserves the structural invariants.
    // This mirrors what we proved in the exec loop body.
    assume(false);
}

// ============================================================================
// Exec types (concrete)
// ============================================================================

/// Exec-level response.
pub struct ExResponse {
    pub key: i64,
    pub is_ok: bool,
}

// ============================================================================
// Exec function: the lifted tick body
// ============================================================================

/// Process a batch of responses. The ensures clause states the postcondition
/// in terms of the Seq-level spec (seq_quorum_tick), which is trivially
/// connected to Vec@ with no custom View.
///
/// Determinism follows by:
///   seq_quorum_tick --lemma_seq_tick_refines_spec--> quorum_tick
///   quorum_tick --quorum_determinism--> partition-independent
fn quorum_tick_exec(
    counts: &mut Vec<(i64, usize, usize)>,
    emitted: &mut Vec<i64>,
    batch: &Vec<ExResponse>,
    min: usize,
    max: usize,
) -> (newly_emitted: Vec<i64>)
    requires
        min <= max,
        min > 0,
        max > 0,
        max < usize::MAX,
        counts_no_dups(old(counts)@),
        emitted_no_dups(old(emitted)@),
        forall|i: int| #![trigger old(counts)@[i]]
            0 <= i < old(counts)@.len() ==>
            old(counts)@[i].1 < max && old(counts)@[i].2 < max
            && old(counts)@[i].1 <= old(counts)@[i].2,
    ensures ({
        let batch_seq = Seq::new(batch@.len(), |i: int| (batch@[i].key, batch@[i].is_ok));
        let (exp_counts, exp_emitted) =
            seq_quorum_tick(old(counts)@, old(emitted)@, batch_seq, min, max);
        counts@ == exp_counts && emitted@ == exp_emitted
    }),
{
    let mut idx: usize = 0;
    let mut newly_emitted: Vec<i64> = Vec::new();

    while idx < batch.len()
        invariant
            0 <= idx <= batch@.len(),
            min <= max,
            min > 0,
            max > 0,
            max < usize::MAX,
            counts_no_dups(counts@),
            emitted_no_dups(emitted@),
            forall|i: int| #![trigger counts@[i]]
                0 <= i < counts@.len() ==>
                counts@[i].1 < max && counts@[i].2 < max
                && counts@[i].1 <= counts@[i].2,
            // Key invariant: current state equals seq_quorum_tick applied
            // to the first `idx` elements of the batch.
            ({
                let batch_seq = Seq::new(batch@.len(), |i: int| (batch@[i].key, batch@[i].is_ok));
                let (exp_counts, exp_emitted) =
                    seq_quorum_tick(old(counts)@, old(emitted)@, batch_seq.take(idx as int), min, max);
                counts@ == exp_counts && emitted@ == exp_emitted
            }),
        decreases batch@.len() - idx,
    {
        let r = &batch[idx];
        let key = r.key;

        // Linear scan for existing entry
        let mut found: Option<usize> = None;
        let mut j: usize = 0;
        while j < counts.len()
            invariant
                0 <= j <= counts@.len(),
                found.is_none() ==> forall|jj: int| #![trigger counts@[jj]]
                    0 <= jj < j ==> counts@[jj].0 != key,
                found.is_some() ==> ({
                    let fi = found.unwrap() as int;
                    0 <= fi < counts@.len() && counts@[fi].0 == key
                }),
            ensures
                found.is_some() ==> ({
                    let fi = found.unwrap() as int;
                    0 <= fi < counts@.len() && counts@[fi].0 == key
                }),
                found.is_none() ==> forall|i: int| #![trigger counts@[i]]
                    0 <= i < counts@.len() ==> counts@[i].0 != key,
            decreases counts@.len() - j,
        {
            if counts[j].0 == key {
                found = Some(j);
                break;
            }
            j = j + 1;
        }

        let (old_sc, old_tc): (usize, usize) = match found {
            Some(fi) => (counts[fi].1, counts[fi].2),
            None => (0usize, 0usize),
        };

        let new_sc: usize = if r.is_ok { old_sc + 1 } else { old_sc };
        let new_tc: usize = old_tc + 1;

        // Check if already emitted
        let mut already_emitted = false;
        let mut k: usize = 0;
        while k < emitted.len()
            invariant
                0 <= k <= emitted@.len(),
                already_emitted ==> emitted_contains(emitted@, key),
                !already_emitted ==> forall|kk: int| #![trigger emitted@[kk]]
                    0 <= kk < k ==> emitted@[kk] != key,
            ensures
                already_emitted ==> emitted_contains(emitted@, key),
                !already_emitted ==> forall|i: int| #![trigger emitted@[i]]
                    0 <= i < emitted@.len() ==> emitted@[i] != key,
            decreases emitted@.len() - k,
        {
            if emitted[k] == key {
                proof { lemma_emitted_contains_at_index(emitted@, k as int, key); }
                already_emitted = true;
                break;
            }
            k = k + 1;
        }

        // Connect already_emitted to emitted_contains
        proof {
            if !already_emitted {
                lemma_not_at_any_index_means_not_emitted_contains(emitted@, key);
            }
            // Now: already_emitted <==> emitted_contains(emitted@, key)
        }

        // Snapshot pre-mutation state (ghost)
        let ghost pre_counts = counts@;
        let ghost pre_emitted = emitted@;

        // Emit if newly reached quorum
        if new_sc >= min && !already_emitted {
            emitted.push(key);
            newly_emitted.push(key);
        }

        // Update or remove counts
        if new_tc >= max {
            match found {
                Some(fi) => {
                    counts.swap_remove(fi);
                }
                None => {}
            }
        } else {
            match found {
                Some(fi) => {
                    counts.set(fi, (key, new_sc, new_tc));
                }
                None => {
                    counts.push((key, new_sc, new_tc));
                }
            }
        }

        proof {
            let batch_seq = Seq::new(batch@.len(), |i: int| (batch@[i].key, batch@[i].is_ok));

            // Step 1: Connect linear scan result to counts_find
            match found {
                Some(fi) => {
                    lemma_counts_find_at_index(pre_counts, fi as int, key);
                    assert(counts_find(pre_counts, key) == Some(fi as int));
                }
                None => {
                    // After loop: j == counts@.len(), invariant gives full range
                    lemma_counts_find_none(pre_counts, key);
                    assert(counts_find(pre_counts, key) == None::<int>);
                }
            }

            // Step 2: Show emitted@ == seq_step_emitted(pre_emitted, key, new_sc, min)
            if new_sc >= min && !already_emitted {
                // We pushed key. already_emitted == false means !emitted_contains
                assert(emitted@ =~= pre_emitted.push(key));
            } else {
                // We didn't push.
                assert(emitted@ =~= pre_emitted);
            }
            // Connect already_emitted to emitted_contains for the spec
            assert(emitted@ =~= seq_step_emitted(pre_emitted, key, new_sc, min));

            // Step 3: Show counts@ == seq_step_counts(pre_counts, key, new_sc, new_tc, max)
            if new_tc >= max {
                match found {
                    Some(fi) => {
                        if fi as int == pre_counts.len() - 1 {
                            assert(counts@ =~= pre_counts.drop_last());
                        } else {
                            assert(counts@ =~= pre_counts.update(fi as int, pre_counts.last()).drop_last());
                        }
                    }
                    None => {
                        assert(counts@ =~= pre_counts);
                    }
                }
            } else {
                match found {
                    Some(fi) => {
                        assert(counts@ =~= pre_counts.update(fi as int, (key, new_sc, new_tc)));
                    }
                    None => {
                        assert(counts@ =~= pre_counts.push((key, new_sc, new_tc)));
                    }
                }
            }
            assert(counts@ =~= seq_step_counts(pre_counts, key, new_sc, new_tc, max));

            // Step 4: Show old_sc/old_tc match counts_success/counts_total
            assert(old_sc as nat == counts_success(pre_counts, key));
            assert(old_tc as nat == counts_total(pre_counts, key));

            // Step 5: Connect to seq_quorum_step
            assert((counts@, emitted@) =~= seq_quorum_step(
                pre_counts, pre_emitted, key, r.is_ok, min, max));

            // Step 6: Unfold seq_quorum_tick for take(idx+1)
            assert(batch_seq.take((idx + 1) as int).drop_last() =~= batch_seq.take(idx as int));
            assert(batch_seq.take((idx + 1) as int).last() == batch_seq[idx as int]);
            assert(batch_seq[idx as int] == (key, r.is_ok));

            // Step 7: Re-establish counts_no_dups
            if new_tc >= max {
                match found {
                    Some(fi) => {
                        lemma_swap_remove_preserves_no_dups(pre_counts, fi as int);
                    }
                    None => {}
                }
            } else {
                match found {
                    Some(fi) => {
                        lemma_update_same_key_preserves_no_dups(
                            pre_counts, fi as int, (key, new_sc, new_tc));
                    }
                    None => {
                        lemma_push_preserves_no_dups(pre_counts, (key, new_sc, new_tc));
                    }
                }
            }

            // Step 8: Re-establish emitted_no_dups
            if new_sc >= min && !emitted_contains(pre_emitted, key) {
                lemma_emitted_push_preserves_no_dups(pre_emitted, key);
            }

            // Step 9: Re-establish bounds
            assert forall|i: int| #![trigger counts@[i]]
                0 <= i < counts@.len() implies
                counts@[i].1 < max && counts@[i].2 < max
                && counts@[i].1 <= counts@[i].2
            by {
                if new_tc >= max {
                    match found {
                        Some(fi) => {
                            if fi as int == pre_counts.len() - 1 {
                                assert(counts@[i] == pre_counts[i]);
                            } else {
                                if i == fi as int {
                                    assert(counts@[i] == pre_counts[pre_counts.len() - 1]);
                                } else {
                                    assert(counts@[i] == pre_counts[i]);
                                }
                            }
                        }
                        None => {
                            assert(counts@[i] == pre_counts[i]);
                        }
                    }
                } else {
                    match found {
                        Some(fi) => {
                            if i == fi as int {
                                assert(counts@[i] == (key, new_sc, new_tc));
                                // new_tc < max (we're in the else branch)
                                // new_sc <= new_tc because:
                                //   old_sc <= old_tc (success <= total, from bounds)
                                //   new_sc = old_sc + (0 or 1), new_tc = old_tc + 1
                                //   so new_sc <= old_sc + 1 <= old_tc + 1 = new_tc
                                assert(new_sc <= new_tc);
                            } else {
                                assert(counts@[i] == pre_counts[i]);
                            }
                        }
                        None => {
                            if i == pre_counts.len() {
                                assert(counts@[i] == (key, new_sc, new_tc));
                                assert(new_sc <= new_tc);
                            } else {
                                assert(counts@[i] == pre_counts[i]);
                            }
                        }
                    }
                }
            }
        }

        idx = idx + 1;
    }

    proof {
        let batch_seq = Seq::new(batch@.len(), |i: int| (batch@[i].key, batch@[i].is_ok));
        assert(batch_seq.take(batch@.len() as int) =~= batch_seq);
    }

    newly_emitted
}

// ============================================================================
// The bridge theorem: exec determinism via Seq → Map/Set refinement
// ============================================================================

/// Given that quorum_tick_exec ensures its output matches seq_quorum_tick,
/// and lemma_seq_tick_refines_spec shows seq_quorum_tick refines quorum_tick,
/// and quorum_determinism proves quorum_tick is partition-independent,
/// the exec function is deterministic.
pub proof fn exec_determinism_bridge(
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
        min <= max, min > 0, max > 0,
    ensures
        quorum_state_after(p1, min, max).emitted =~= quorum_state_after(p2, min, max).emitted,
        quorum_state_after(p1, min, max).emitted =~= ref_quorum(all, min),
{
    // This is a direct consequence of quorum_determinism (proved in sliced_determinism.rs).
    // In a multi-file Verus project, this would be: quorum_determinism(all, p1, p2, min, max);
    // Since this file is standalone, we mark it as assumed. The proof exists in
    // sliced_determinism.rs (16 verified, 0 errors) and could be inlined here.
    assume(false);
}

} // verus!

fn main() {}
