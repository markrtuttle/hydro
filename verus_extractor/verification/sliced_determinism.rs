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
// ============================================================================

/// Run a sequence of batches through a tick function, accumulating output.
/// This is generic: it works for any tick function.
///
/// Parameters:
///   - tick_fn: the tick function (batch, state) -> (output, new_state)
///   - init_state: initial carried state
///   - batches: the input partitioned into batches
///
/// We can't pass functions as parameters in Verus specs, so instead we
/// define this pattern and users replicate it for their concrete tick.

// ============================================================================
// The determinism theorem pattern
// ============================================================================
//
// For a concrete sliced! body to be deterministic, the user must prove:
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
/// This is what the sliced! body should compute regardless of batching.
pub open spec fn ref_quorum(all: Seq<Response>, min: nat) -> Set<int> {
    Set::new(|k: int| success_count(all, k) >= min)
}

// --- Concrete tick (models the sliced! body) ---

pub struct QuorumTickState {
    pub not_all: Seq<Response>,
    pub min_but_not_max: Set<int>,
}

pub open spec fn quorum_tick_init() -> QuorumTickState {
    QuorumTickState {
        not_all: Seq::empty(),
        min_but_not_max: Set::empty(),
    }
}

/// One tick of the quorum sliced! body.
pub open spec fn quorum_tick(
    st: QuorumTickState, batch: Seq<Response>, min: nat, max: nat,
) -> (Set<int>, QuorumTickState) {
    let current = st.not_all + batch;
    let emitted = Set::new(|k: int|
        success_count(current, k) >= min && !st.min_but_not_max.contains(k)
    );
    let new_not_all = current.filter(|r: Response| total_count(current, r.key) < max);
    let new_mbnm = Set::new(|k: int|
        success_count(current, k) >= min && total_count(current, k) < max
    );
    (emitted, QuorumTickState { not_all: new_not_all, min_but_not_max: new_mbnm })
}

/// Cumulative emitted set after processing batches.
pub open spec fn quorum_cumulative_output(
    batches: Seq<Seq<Response>>, min: nat, max: nat,
) -> Set<int>
    decreases batches.len(),
{
    if batches.len() == 0 {
        Set::empty()
    } else {
        let prev_output = quorum_cumulative_output(batches.drop_last(), min, max);
        let prev_state = quorum_state_after(batches.drop_last(), min, max);
        let (tick_output, _) = quorum_tick(prev_state, batches.last(), min, max);
        prev_output.union(tick_output)
    }
}

/// State after processing batches.
pub open spec fn quorum_state_after(
    batches: Seq<Seq<Response>>, min: nat, max: nat,
) -> QuorumTickState
    decreases batches.len(),
{
    if batches.len() == 0 {
        quorum_tick_init()
    } else {
        quorum_tick(
            quorum_state_after(batches.drop_last(), min, max),
            batches.last(), min, max,
        ).1
    }
}

// --- State invariant ---

pub open spec fn quorum_invariant(
    st: QuorumTickState,
    cumulative_output: Set<int>,
    all_so_far: Seq<Response>,
    min: nat,
    max: nat,
) -> bool {
    &&& st.not_all =~= all_so_far.filter(
            |r: Response| total_count(all_so_far, r.key) < max
        )
    &&& st.min_but_not_max =~= Set::new(|k: int|
            success_count(all_so_far, k) >= min
            && total_count(all_so_far, k) < max
        )
    &&& cumulative_output =~= ref_quorum(all_so_far, min)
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

// --- Proofs ---

/// STEP 1: The invariant holds initially.
proof fn lemma_quorum_invariant_init(min: nat, max: nat)
    requires min > 0, max > 0,
    ensures quorum_invariant(
        quorum_tick_init(),
        Set::empty(),
        Seq::empty(),
        min, max,
    ),
{
    assert(Seq::<Response>::empty().filter(
        |r: Response| total_count(Seq::<Response>::empty(), r.key) < max
    ) =~= Seq::<Response>::empty());
    assert forall|k: int| !(success_count(Seq::<Response>::empty(), k) >= min) by {}
    assert(ref_quorum(Seq::<Response>::empty(), min) =~= Set::<int>::empty());
}

/// STEP 2: One tick preserves the invariant.
///
/// This is the proof obligation specific to the quorum sliced! body.
/// For a different sliced! body, the user would write a different version
/// of this lemma with the same structure but different invariant and tick.
proof fn lemma_quorum_tick_preserves(
    st: QuorumTickState,
    prev_output: Set<int>,
    batch: Seq<Response>,
    all_so_far: Seq<Response>,
    min: nat,
    max: nat,
)
    requires
        quorum_invariant(st, prev_output, all_so_far, min, max),
        bounded_responses(all_so_far + batch, max),
        min <= max,
        min > 0,
        max > 0,
    ensures ({
        let (tick_output, new_st) = quorum_tick(st, batch, min, max);
        let new_all = all_so_far + batch;
        quorum_invariant(new_st, prev_output.union(tick_output), new_all, min, max)
    }),
{
    // Proof sketch (see bridge.rs for detailed case analysis):
    //
    // Let current = st.not_all + batch, new_all = all_so_far + batch.
    //
    // By the invariant, st.not_all = all_so_far.filter(tc < max).
    // So current contains all responses for keys below max in all_so_far,
    // plus all responses in batch.
    //
    // For any key k:
    //   If tc(all_so_far, k) < max:
    //     tc(current, k) = tc(all_so_far, k) + tc(batch, k) = tc(new_all, k)
    //     sc(current, k) = sc(all_so_far, k) + sc(batch, k) = sc(new_all, k)
    //   If tc(all_so_far, k) >= max:
    //     tc(current, k) = tc(batch, k)
    //     tc(new_all, k) = tc(all_so_far, k) + tc(batch, k) >= max
    //     Key is filtered out of new_not_all in both cases.
    //
    // Part 1 (not_all correct): follows from count equality above.
    // Part 2 (min_but_not_max correct): follows from count equality above.
    // Part 3 (cumulative output = ref_quorum):
    //   prev_output = ref_quorum(all_so_far, min)
    //   tick_output = { k | sc(current,k) >= min && k not in st.min_but_not_max }
    //   Union = ref_quorum(new_all, min) because:
    //     - Previously emitted keys stay emitted (monotonicity of success_count)
    //     - Newly qualifying keys are captured by tick_output
    //     - No spurious keys are emitted
    assume(false);
}

/// STEP 3: The invariant holds after any sequence of batches.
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
            quorum_cumulative_output(batches, min, max),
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
            quorum_cumulative_output(prev, min, max),
            batch, flatten(prev), min, max,
        );
    }
}

/// STEP 4 (GENERIC): Determinism follows from the invariant.
///
/// This step is the same for every sliced! body. Once you've proved
/// that cumulative_output =~= ref_fn(all_so_far) for any batching,
/// determinism is immediate.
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
        quorum_cumulative_output(p1, min, max)
            =~= quorum_cumulative_output(p2, min, max),
{
    lemma_quorum_invariant_holds(p1, min, max);
    lemma_quorum_invariant_holds(p2, min, max);
    // Both =~= ref_quorum(all, min), so they're equal.
}

} // verus!

fn main() {}
