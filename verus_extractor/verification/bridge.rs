/// Bridge proof: the concrete sliced! tick body refines the abstract QuorumState machine.
///
/// The abstract proof (proof.rs) shows that `run_seq` / `run_batches` is deterministic:
/// no matter how the input is partitioned into batches, the emitted quorum set is the same.
///
/// This bridge shows that one tick of the concrete sliced! body — which processes a
/// whole batch at once using fold/filter/anti_join — produces the same result as
/// `run_seq(state, batch, min, max)` which processes one response at a time.
///
/// Together, these two proofs establish that the actual Hydro quorum code is deterministic.
///
/// Run: verus verus_extractor/verification/bridge.rs
use vstd::prelude::*;

verus! {

// ============================================================================
// Shared definitions (duplicated from proof.rs; in a real setup, these would
// be in a shared module)
// ============================================================================

pub struct Response {
    pub key: int,
    pub is_ok: bool,
}

pub open spec fn total_count(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 }
    else if s.last().key == k { total_count(s.drop_last(), k) + 1 }
    else { total_count(s.drop_last(), k) }
}

pub open spec fn success_count(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 }
    else if s.last().key == k && s.last().is_ok { success_count(s.drop_last(), k) + 1 }
    else { success_count(s.drop_last(), k) }
}

pub open spec fn get_or_zero(m: Map<int, nat>, k: int) -> nat {
    if m.contains_key(k) { m[k] } else { 0 }
}

pub struct QuorumState {
    pub success_map: Map<int, nat>,
    pub total_map: Map<int, nat>,
    pub emitted: Set<int>,
}

pub open spec fn initial_state() -> QuorumState {
    QuorumState {
        success_map: Map::empty(),
        total_map: Map::empty(),
        emitted: Set::empty(),
    }
}

pub open spec fn step(st: QuorumState, r: Response, min: nat, max: nat) -> QuorumState {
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

pub open spec fn run_seq(st: QuorumState, s: Seq<Response>, min: nat, max: nat) -> QuorumState
    decreases s.len(),
{
    if s.len() == 0 { st }
    else { step(run_seq(st, s.drop_last(), min, max), s.last(), min, max) }
}

pub open spec fn reference_quorum(all: Seq<Response>, min: nat) -> Set<int> {
    Set::new(|k: int| success_count(all, k) >= min)
}

pub open spec fn bounded_responses(all: Seq<Response>, max: nat) -> bool {
    forall|k: int| total_count(all, k) <= max
}

pub open spec fn state_invariant(
    st: QuorumState, all_so_far: Seq<Response>, min: nat, max: nat,
) -> bool {
    &&& forall|k: int| #![auto]
        total_count(all_so_far, k) < max ==>
            (get_or_zero(st.success_map, k) == success_count(all_so_far, k)
            && get_or_zero(st.total_map, k) == total_count(all_so_far, k))
    &&& forall|k: int| #![auto]
        total_count(all_so_far, k) >= max ==>
            (get_or_zero(st.success_map, k) == 0
            && get_or_zero(st.total_map, k) == 0)
    &&& st.emitted =~= reference_quorum(all_so_far, min)
}

// ============================================================================
// Concrete tick model
// ============================================================================
// This models what the sliced! body computes in one tick, expressed as
// pure spec functions over sequences rather than Hydro Stream operations.
//
// The sliced! body carries two pieces of state across ticks:
//   not_all:         responses for keys that haven't reached max total
//   min_but_not_max: keys that reached min success but not max total
//
// We model these as a ConcreteState.
// ============================================================================

pub struct ConcreteState {
    /// Responses for keys that haven't yet reached max total responses.
    /// This is the `not_all` state variable in the sliced! body.
    pub not_all: Seq<Response>,
    /// Keys that have reached min successes but not max total.
    /// This is the `min_but_not_max` state variable in the sliced! body.
    pub min_but_not_max: Set<int>,
}

pub open spec fn initial_concrete() -> ConcreteState {
    ConcreteState {
        not_all: Seq::empty(),
        min_but_not_max: Set::empty(),
    }
}

/// Count successes for key k in a sequence (models the fold).
pub open spec fn count_success(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 }
    else if s.last().key == k && s.last().is_ok { count_success(s.drop_last(), k) + 1 }
    else { count_success(s.drop_last(), k) }
}

/// Count total responses for key k in a sequence (models the fold).
pub open spec fn count_total(s: Seq<Response>, k: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 }
    else if s.last().key == k { count_total(s.drop_last(), k) + 1 }
    else { count_total(s.drop_last(), k) }
}

/// Has key k reached min successes in the current responses?
pub open spec fn reached_min(current: Seq<Response>, k: int, min: nat) -> bool {
    count_success(current, k) >= min
}

/// Has key k reached max total responses?
pub open spec fn received_all(current: Seq<Response>, k: int, max: nat) -> bool {
    count_total(current, k) >= max
}

/// The set of keys emitted by one concrete tick.
/// A key is emitted if it reached min successes AND was not already in
/// min_but_not_max (i.e., it wasn't already known to have reached min
/// in a previous tick without having reached max).
pub open spec fn tick_emitted(
    current: Seq<Response>, prev_min_but_not_max: Set<int>, min: nat, max: nat,
) -> Set<int> {
    Set::new(|k: int|
        reached_min(current, k, min) && !prev_min_but_not_max.contains(k)
    )
}

/// The concrete tick function: process a batch of new_inputs given the
/// carried state, and return (emitted_keys, new_state).
///
/// This directly models the sliced! body logic:
///   current_responses = not_all.chain(new_inputs)
///   count per key via fold
///   reached_min_count = keys with success >= min
///   received_from_all = keys with total >= max
///   emit = reached_min_count minus prev min_but_not_max
///   new not_all = current_responses for keys not in received_from_all
///   new min_but_not_max = reached_min_count minus received_from_all
pub open spec fn concrete_tick(
    cst: ConcreteState, new_inputs: Seq<Response>, min: nat, max: nat,
) -> (Set<int>, ConcreteState) {
    let current = cst.not_all + new_inputs;
    let emitted = tick_emitted(current, cst.min_but_not_max, min, max);
    let new_not_all = current.filter(|r: Response| !received_all(current, r.key, max));
    let new_min_but_not_max = Set::new(|k: int|
        reached_min(current, k, min) && !received_all(current, k, max)
    );
    (emitted, ConcreteState {
        not_all: new_not_all,
        min_but_not_max: new_min_but_not_max,
    })
}

/// Process a sequence of batches using the concrete tick function.
pub open spec fn concrete_run_batches(
    batches: Seq<Seq<Response>>, min: nat, max: nat,
) -> (Set<int>, ConcreteState)
    decreases batches.len(),
{
    if batches.len() == 0 {
        (Set::empty(), initial_concrete())
    } else {
        let (prev_emitted, prev_state) =
            concrete_run_batches(batches.drop_last(), min, max);
        let (new_emitted, new_state) =
            concrete_tick(prev_state, batches.last(), min, max);
        (prev_emitted.union(new_emitted), new_state)
    }
}

// ============================================================================
// Refinement: concrete state maps to abstract state
// ============================================================================

/// The abstraction function: map a ConcreteState to a QuorumState.
///
/// The concrete `not_all` sequence contains all responses for keys below max.
/// We can derive the abstract success_map and total_map by counting over not_all.
/// The concrete doesn't track emitted directly — that's accumulated externally.
pub open spec fn abstract_of(cst: ConcreteState, emitted: Set<int>) -> QuorumState {
    QuorumState {
        success_map: Map::new(
            |k: int| count_total(cst.not_all, k) > 0,
            |k: int| count_success(cst.not_all, k),
        ),
        total_map: Map::new(
            |k: int| count_total(cst.not_all, k) > 0,
            |k: int| count_total(cst.not_all, k),
        ),
        emitted: emitted,
    }
}

// ============================================================================
// Refinement lemma
// ============================================================================

/// The main bridge theorem: for any sequence of batches, the concrete tick
/// computation produces the same emitted set as the abstract run_batches.
///
/// Specifically, if we process the same batches through both:
///   - abstract: run_batches (from proof.rs) using step/run_seq
///   - concrete: concrete_run_batches using concrete_tick
/// then the emitted sets are identical.
///
/// Combined with the determinism_theorem from proof.rs, this establishes
/// that the actual sliced! body is deterministic.
///
/// NOTE: This is stated as the theorem to prove. The proof body is a
/// placeholder — completing it requires showing that concrete_tick
/// refines run_seq for each batch, which involves showing that the
/// fold/filter/anti_join operations on sequences correspond to the
/// step-by-step count updates in the abstract model.
proof fn bridge_theorem(
    batches: Seq<Seq<Response>>,
    min: nat,
    max: nat,
)
    requires
        bounded_responses(flatten(batches), max),
        min <= max,
        min > 0,
        max > 0,
    ensures ({
        let (concrete_emitted, _) = concrete_run_batches(batches, min, max);
        let abstract_state = run_batches(batches, min, max);
        concrete_emitted =~= abstract_state.emitted
    }),
    decreases batches.len(),
{
    // TODO: The proof proceeds by induction on batches.len().
    //
    // Base case: both produce empty emitted set.
    //
    // Inductive case: assume the theorem holds for batches.drop_last().
    // Then we need to show that concrete_tick(prev_concrete_state, last_batch)
    // produces the same new emissions as run_seq(prev_abstract_state, last_batch).
    //
    // The key lemma needed is tick_refines_run_seq (below).
    assume(false);
}

/// Helper: one concrete tick refines run_seq.
///
/// If the concrete state corresponds to the abstract state (via abstract_of),
/// then processing a batch through concrete_tick produces a state that
/// corresponds to processing it through run_seq.
proof fn tick_refines_run_seq(
    cst: ConcreteState,
    emitted: Set<int>,
    batch: Seq<Response>,
    all_so_far: Seq<Response>,
    min: nat,
    max: nat,
)
    requires
        // The concrete state corresponds to the abstract state
        state_invariant(abstract_of(cst, emitted), all_so_far, min, max),
        bounded_responses(all_so_far + batch, max),
        min <= max,
        min > 0,
        max > 0,
    ensures ({
        let (new_emitted, new_cst) = concrete_tick(cst, batch, min, max);
        let new_abstract = run_seq(abstract_of(cst, emitted), batch, min, max);
        // The new concrete state maps to the new abstract state
        abstract_of(new_cst, emitted.union(new_emitted)) =~= new_abstract
    }),
{
    // TODO: This is the core of the bridge proof.
    //
    // The argument is:
    // 1. current = cst.not_all + batch contains exactly the responses for
    //    keys below max (from not_all) plus the new batch.
    // 2. The fold counts (success, total) per key over current, which equals
    //    the cumulative counts in all_so_far + batch for keys below max.
    // 3. Filtering by success >= min gives the same keys as the abstract
    //    emitted set for all_so_far + batch.
    // 4. The anti_join / filter_not_in operations correctly compute the
    //    new not_all and min_but_not_max state.
    //
    // Each of these steps requires showing that the sequence operations
    // (filter, fold, anti_join) correspond to the map operations in step().
    assume(false);
}

// ============================================================================
// Flatten (needed for bounded_responses precondition)
// ============================================================================

pub open spec fn flatten(batches: Seq<Seq<Response>>) -> Seq<Response>
    decreases batches.len(),
{
    if batches.len() == 0 { Seq::empty() }
    else { flatten(batches.drop_last()) + batches.last() }
}

pub open spec fn run_batches(batches: Seq<Seq<Response>>, min: nat, max: nat) -> QuorumState
    decreases batches.len(),
{
    if batches.len() == 0 { initial_state() }
    else { run_seq(run_batches(batches.drop_last(), min, max), batches.last(), min, max) }
}

} // verus!

fn main() {}
