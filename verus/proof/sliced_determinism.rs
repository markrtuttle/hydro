/// Generic proof framework for sliced! determinism.
///
/// Every sliced! body has the shape:
///   fn tick(batch: Seq<T>, state: S, ctx: C) -> (output: Seq<U>, new_state: S)
///
/// The determinism question: if we partition an input sequence into batches
/// in two different ways, is the cumulative output the same?
///
/// This framework provides:
///   1. A generic definition of "running batches" through a tick function
///   2. A sufficient condition for determinism (the tick invariant)
///   3. A proof that the sufficient condition implies determinism
///
/// Users instantiate this by:
///   - Defining their concrete tick function
///   - Defining a reference function (the "ground truth" output for any input)
///   - Proving that their tick function's cumulative output equals the reference
///
/// Run: verus verus_extractor/verification/sliced_determinism.rs
use vstd::prelude::*;

verus! {

// ============================================================================
// Generic framework
// ============================================================================
// We parameterize over:
//   T - input element type
//   S - carried state type
//   U - output element type
//
// A sliced! body is modeled as a tick function:
//   tick: (batch: Seq<T>, state: S) -> (output: Set<U>, new_state: S)
//
// (We use Set<U> for output since we're proving output equality ignoring
// chunking of the output. For ordered output, use Seq<U> instead.)
//
// The framework is stated abstractly using Verus spec functions.
// Users instantiate it by defining concrete versions of these functions.
//
// The determinism theorem pattern:
//
//   THEOREM: There exists a reference function
//     ref_output: Seq<T> -> Set<U>
//   such that for any partition of input into batches:
//     cumulative_output(batches) =~= ref_output(flatten(batches))
//
//   Since ref_output depends only on the flattened input (not the partition),
//   determinism follows immediately:
//     cumulative_output(p1) =~= ref_output(all) =~= cumulative_output(p2)
//
// To prove this, the user typically defines a state invariant:
//
//   invariant(state, cumulative_output, all_so_far) =
//     state is correct given all_so_far
//     AND cumulative_output =~= ref_output(all_so_far)
//
// And proves:
//   1. invariant holds for initial state and empty input
//   2. if invariant holds before a tick, it holds after
//
// The framework below provides the scaffolding for this pattern.
// ============================================================================

// ============================================================================
// Quorum instantiation
// ============================================================================
// Below we instantiate the generic pattern for the quorum sliced! body.
// This serves as the reference example for how to use the framework.
//
// The concrete model uses per-key count maps (success_map, total_map)
// rather than filtered sequences. This is equivalent to what the sliced!
// body computes (fold counts per key, filter by count thresholds) but is
// SMT-friendly: Z3 can reason about map lookups but struggles with
// nested Seq::filter.
// ============================================================================

pub struct Response {
    pub key: int,
    pub is_ok: bool,
}

/// Count successful responses for key k.
pub open spec fn success_count(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 }
    else if s.last().key == k && s.last().is_ok { success_count(s.drop_last(), k) + 1 }
    else { success_count(s.drop_last(), k) }
}

/// Count total responses for key k.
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

// --- Reference function (ground truth) ---

/// The reference output: depends only on cumulative input.
pub open spec fn ref_quorum(all: Seq<Response>, min: nat) -> Set<int> {
    Set::new(|k: int| success_count(all, k) >= min)
}

// --- Count map helpers ---

pub open spec fn get_or_zero(m: Map<int, nat>, k: int) -> nat {
    if m.contains_key(k) { m[k] } else { 0 }
}

// --- Concrete tick state (count-map based) ---

/// The quorum tick state, using per-key count maps.
///
/// This models what the sliced! body tracks across ticks:
/// - success_map / total_map: the fold's per-key (success, total) counts
///   for keys that haven't yet reached max total responses
/// - emitted: the cumulative set of keys that have reached quorum
///
/// The sliced! body uses two state variables:
///   not_all: responses for keys below max (here: tracked via count maps)
///   min_but_not_max: keys at min but below max (here: derivable from maps)
///
/// Using count maps instead of sequences avoids Seq::filter in the proof.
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

/// Process one response: update per-key counts, emit if quorum reached,
/// remove key from tracking if max total reached.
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

/// One tick: process a batch by folding quorum_step over it.
pub open spec fn quorum_tick(
    st: QuorumTickState, batch: Seq<Response>, min: nat, max: nat,
) -> QuorumTickState
    decreases batch.len(),
{
    if batch.len() == 0 { st }
    else { quorum_step(quorum_tick(st, batch.drop_last(), min, max), batch.last(), min, max) }
}

/// State after processing a sequence of batches.
pub open spec fn quorum_state_after(
    batches: Seq<Seq<Response>>, min: nat, max: nat,
) -> QuorumTickState
    decreases batches.len(),
{
    if batches.len() == 0 { quorum_tick_init() }
    else { quorum_tick(quorum_state_after(batches.drop_last(), min, max), batches.last(), min, max) }
}

// --- State invariant ---

pub open spec fn quorum_invariant(
    st: QuorumTickState,
    all_so_far: Seq<Response>,
    min: nat,
    max: nat,
) -> bool {
    // Keys below max: maps track cumulative counts
    &&& forall|k: int| #![auto]
        total_count(all_so_far, k) < max ==>
            (get_or_zero(st.success_map, k) == success_count(all_so_far, k)
            && get_or_zero(st.total_map, k) == total_count(all_so_far, k))
    // Keys at max: maps are cleared
    &&& forall|k: int| #![auto]
        total_count(all_so_far, k) >= max ==>
            (get_or_zero(st.success_map, k) == 0
            && get_or_zero(st.total_map, k) == 0)
    // Emitted set equals the reference
    &&& st.emitted =~= ref_quorum(all_so_far, min)
}

// --- Counting lemmas ---

proof fn lemma_success_count_additive(s1: Seq<Response>, s2: Seq<Response>, k: int)
    ensures success_count(s1 + s2, k) == success_count(s1, k) + success_count(s2, k),
    decreases s2.len(),
{
    if s2.len() == 0 {
        assert(s1 + s2 =~= s1);
    } else {
        assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
        lemma_success_count_additive(s1, s2.drop_last(), k);
    }
}

proof fn lemma_total_count_additive(s1: Seq<Response>, s2: Seq<Response>, k: int)
    ensures total_count(s1 + s2, k) == total_count(s1, k) + total_count(s2, k),
    decreases s2.len(),
{
    if s2.len() == 0 {
        assert(s1 + s2 =~= s1);
    } else {
        assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
        lemma_total_count_additive(s1, s2.drop_last(), k);
    }
}

proof fn lemma_total_count_push(s: Seq<Response>, r: Response, k: int)
    ensures total_count(s.push(r), k) == total_count(s, k) +
        if r.key == k { 1nat } else { 0nat },
{
    assert(s.push(r).drop_last() =~= s);
}

proof fn lemma_success_count_push(s: Seq<Response>, r: Response, k: int)
    ensures success_count(s.push(r), k) == success_count(s, k) +
        if r.key == k && r.is_ok { 1nat } else { 0nat },
{
    assert(s.push(r).drop_last() =~= s);
}

// --- Map operation helpers ---

proof fn lemma_insert_other(m: Map<int, nat>, key: int, val: nat, other: int)
    requires key != other,
    ensures get_or_zero(m.insert(key, val), other) == get_or_zero(m, other),
{}

proof fn lemma_remove_other(m: Map<int, nat>, key: int, other: int)
    requires key != other,
    ensures get_or_zero(m.remove(key), other) == get_or_zero(m, other),
{}

// --- Proofs ---

/// STEP 1: The invariant holds initially.
proof fn lemma_quorum_invariant_init(min: nat, max: nat)
    requires min > 0, max > 0,
    ensures quorum_invariant(quorum_tick_init(), Seq::empty(), min, max),
{
    assert forall|k: int| !(success_count(Seq::<Response>::empty(), k) >= min) by {}
    assert(ref_quorum(Seq::<Response>::empty(), min) =~= Set::<int>::empty());
}

/// STEP 2: Processing one response preserves the invariant.
proof fn lemma_quorum_step_preserves(
    st: QuorumTickState,
    all_so_far: Seq<Response>,
    r: Response,
    min: nat,
    max: nat,
)
    requires
        quorum_invariant(st, all_so_far, min, max),
        bounded_responses(all_so_far.push(r), max),
        min <= max,
        min > 0,
        max > 0,
    ensures
        quorum_invariant(quorum_step(st, r, min, max), all_so_far.push(r), min, max),
{
    let new_all = all_so_far.push(r);
    let new_st = quorum_step(st, r, min, max);
    assert(new_all.drop_last() =~= all_so_far);

    let old_sc = get_or_zero(st.success_map, r.key);
    let old_tc = get_or_zero(st.total_map, r.key);
    let new_sc_r = if r.is_ok { old_sc + 1 } else { old_sc };
    let new_tc_r = old_tc + 1;

    // Part 1: keys below max in new_all have correct counts
    assert forall|k: int| #![auto]
        total_count(new_all, k) < max ==>
            (get_or_zero(new_st.success_map, k) == success_count(new_all, k)
            && get_or_zero(new_st.total_map, k) == total_count(new_all, k))
    by {
        if k == r.key {
        } else {
        }
    }

    // Part 2: keys at/above max in new_all have zero counts
    lemma_total_count_push(all_so_far, r, r.key);
    lemma_success_count_push(all_so_far, r, r.key);
    assert(total_count(new_all, r.key) == total_count(all_so_far, r.key) + 1);
    if total_count(new_all, r.key) >= max {
        assert(total_count(all_so_far, r.key) < max);
        assert(get_or_zero(st.total_map, r.key) == total_count(all_so_far, r.key));
        assert(get_or_zero(new_st.success_map, r.key) == 0);
        assert(get_or_zero(new_st.total_map, r.key) == 0);
    }
    assert forall|k: int| #![auto]
        total_count(new_all, k) >= max ==>
            (get_or_zero(new_st.success_map, k) == 0
            && get_or_zero(new_st.total_map, k) == 0)
    by {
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
        new_st.emitted.contains(k) == (success_count(new_all, k) >= min)
    by {
        if k == r.key {
        } else {
        }
    }
    assert(new_st.emitted =~= ref_quorum(new_all, min));
}

/// STEP 3: Processing a batch (sequence of responses) preserves the invariant.
proof fn lemma_quorum_tick_preserves(
    st: QuorumTickState,
    batch: Seq<Response>,
    all_so_far: Seq<Response>,
    min: nat,
    max: nat,
)
    requires
        quorum_invariant(st, all_so_far, min, max),
        bounded_responses(all_so_far + batch, max),
        min <= max,
        min > 0,
        max > 0,
    ensures
        quorum_invariant(quorum_tick(st, batch, min, max), all_so_far + batch, min, max),
    decreases batch.len(),
{
    if batch.len() == 0 {
        assert(all_so_far + batch =~= all_so_far);
    } else {
        let batch0 = batch.drop_last();
        let r = batch.last();
        assert(all_so_far + batch =~= (all_so_far + batch0).push(r));

        // bounded_responses for the prefix
        assert forall|k: int| total_count(all_so_far + batch0, k) <= max by {
            lemma_total_count_additive(all_so_far + batch0, seq![r], k);
            assert((all_so_far + batch0) + seq![r] =~= all_so_far + batch);
        }

        // Inductive step: tick preserves invariant for batch0
        lemma_quorum_tick_preserves(st, batch0, all_so_far, min, max);

        // Then one more step preserves it for the last response
        assert((all_so_far + batch0).push(r) =~= all_so_far + batch);
        lemma_quorum_step_preserves(
            quorum_tick(st, batch0, min, max),
            all_so_far + batch0,
            r, min, max,
        );
    }
}

/// STEP 4: The invariant holds after any sequence of batches.
proof fn lemma_quorum_invariant_holds(
    batches: Seq<Seq<Response>>,
    min: nat,
    max: nat,
)
    requires
        bounded_responses(flatten(batches), max),
        min <= max,
        min > 0,
        max > 0,
    ensures
        quorum_invariant(
            quorum_state_after(batches, min, max),
            flatten(batches),
            min, max,
        ),
    decreases batches.len(),
{
    if batches.len() == 0 {
        lemma_quorum_invariant_init(min, max);
    } else {
        let prev = batches.drop_last();
        let batch = batches.last();
        assert(flatten(batches) =~= flatten(prev) + batch);
        assert forall|k: int| total_count(flatten(prev), k) <= max by {
            lemma_total_count_additive(flatten(prev), batch, k);
        }
        lemma_quorum_invariant_holds(prev, min, max);
        lemma_quorum_tick_preserves(
            quorum_state_after(prev, min, max),
            batch, flatten(prev), min, max,
        );
    }
}

/// STEP 5 (GENERIC): Determinism follows from the invariant.
///
/// This step is the same for every sliced! body. Once you've proved
/// that the state after processing equals ref_fn(all_so_far) for any
/// batching, determinism is immediate.
pub proof fn quorum_determinism(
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
        quorum_state_after(p1, min, max).emitted
            =~= quorum_state_after(p2, min, max).emitted,
        quorum_state_after(p1, min, max).emitted
            =~= ref_quorum(all, min),
{
    lemma_quorum_invariant_holds(p1, min, max);
    lemma_quorum_invariant_holds(p2, min, max);
}

} // verus!

fn main() {}
