use vstd::prelude::*;
verus! {
pub struct Response { pub key: int, pub is_ok: bool }

// Count by recursion on the sequence
pub open spec fn tc(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 }
    else if s.last().key == k { tc(s.drop_last(), k) + 1 }
    else { tc(s.drop_last(), k) }
}
pub open spec fn sc(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 }
    else if s.last().key == k && s.last().is_ok { sc(s.drop_last(), k) + 1 }
    else { sc(s.drop_last(), k) }
}

proof fn lemma_tc_additive(s1: Seq<Response>, s2: Seq<Response>, key: int)
    ensures tc(s1 + s2, key) == tc(s1, key) + tc(s2, key),
    decreases s2.len(),
{
    if s2.len() == 0 { assert(s1 + s2 =~= s1); }
    else { assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
           lemma_tc_additive(s1, s2.drop_last(), key); }
}
proof fn lemma_sc_additive(s1: Seq<Response>, s2: Seq<Response>, key: int)
    ensures sc(s1 + s2, key) == sc(s1, key) + sc(s2, key),
    decreases s2.len(),
{
    if s2.len() == 0 { assert(s1 + s2 =~= s1); }
    else { assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
           lemma_sc_additive(s1, s2.drop_last(), key); }
}

// Now model the state machine using counts directly (no filter in the model)
pub open spec fn bounded_responses(all: Seq<Response>, max: nat) -> bool {
    forall |k: int| tc(all, k) <= max
}

// State: per-key success count and total count for keys below max
// Instead of storing the actual responses, store the counts.
// This avoids the filter problem entirely.
pub struct CountState {
    pub sc_map: Map<int, nat>,  // key -> success count in not_all
    pub tc_map: Map<int, nat>,  // key -> total count in not_all
    pub already_emitted: Set<int>,
}

pub open spec fn count_initial() -> CountState {
    CountState {
        sc_map: Map::empty(),
        tc_map: Map::empty(),
        already_emitted: Set::empty(),
    }
}

pub open spec fn get_sc(st: CountState, k: int) -> nat {
    if st.sc_map.contains_key(k) { st.sc_map[k] } else { 0 }
}
pub open spec fn get_tc(st: CountState, k: int) -> nat {
    if st.tc_map.contains_key(k) { st.tc_map[k] } else { 0 }
}

// Process one response: update counts
pub open spec fn process_one(st: CountState, r: Response, max: nat) -> CountState {
    let cur_tc = get_tc(st, r.key) + 1;
    let cur_sc = if r.is_ok { get_sc(st, r.key) + 1 } else { get_sc(st, r.key) };
    if cur_tc >= max {
        // Key reached max, remove from tracking
        CountState {
            sc_map: st.sc_map.remove(r.key),
            tc_map: st.tc_map.remove(r.key),
            ..st
        }
    } else {
        CountState {
            sc_map: st.sc_map.insert(r.key, cur_sc),
            tc_map: st.tc_map.insert(r.key, cur_tc),
            ..st
        }
    }
}

// Process a batch: fold over responses
pub open spec fn process_batch(st: CountState, batch: Seq<Response>, min: nat, max: nat) -> (Set<int>, CountState)
    decreases batch.len(),
{
    if batch.len() == 0 {
        (Set::empty(), st)
    } else {
        let (prev_emit, prev_st) = process_batch(st, batch.drop_last(), min, max);
        let r = batch.last();
        let new_st = process_one(prev_st, r, max);
        let cur_sc = if r.is_ok { get_sc(prev_st, r.key) + 1 } else { get_sc(prev_st, r.key) };
        let cur_tc = get_tc(prev_st, r.key) + 1;
        let newly_emitted = if cur_sc >= min && !prev_emit.contains(r.key) && !prev_st.already_emitted.contains(r.key) {
            prev_emit.insert(r.key)
        } else {
            prev_emit
        };
        (newly_emitted, new_st)
    }
}

// This count-based model avoids Seq::filter entirely!
// Now we can prove properties about it more easily.

proof fn test_basic()
{
    let s = CountState { sc_map: Map::empty(), tc_map: Map::empty(), already_emitted: Set::empty() };
    assert(get_sc(s, 42) == 0);
    assert(get_tc(s, 42) == 0);
}
} // verus!
fn main() {}
