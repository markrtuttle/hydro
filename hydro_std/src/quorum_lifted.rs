//! Lifted version of the quorum functions.
//!
//! This is semantically identical to `quorum.rs` but manually expands the `sliced!`
//! macro into explicit tick/batch/cycle/complete/all_ticks calls. This makes the
//! dataflow structure explicit and amenable to formal verification.

use std::hash::Hash;

use hydro_lang::live_collections::stream::{NoOrder, Ordering};
use hydro_lang::location::{Location, NoTick};
use hydro_lang::prelude::*;

/// Tick body for `collect_quorum_with_response`.
///
/// Given a batch of new inputs and the carried state (not_all, min_but_not_max),
/// computes the quorum output and updated state.
fn quorum_with_response_tick_body<'a, L: Location<'a>, Order: Ordering, K: Clone + Eq + Hash, V: Clone, E: Clone>(
    new_inputs: Stream<(K, Result<V, E>), Tick<L>, Bounded, Order>,
    not_all: Stream<(K, Result<V, E>), Tick<L>, Bounded, Order>,
    min_but_not_max: Stream<K, Tick<L>, Bounded, NoOrder>,
    min: usize,
    max: usize,
) -> (
    Stream<(K, V), Tick<L>, Bounded, Order>,
    Stream<(K, Result<V, E>), Tick<L>, Bounded, Order>,
    Stream<K, Tick<L>, Bounded, NoOrder>,
) {
    let current_responses = not_all.chain(new_inputs);

    let count_per_key = current_responses
        .clone()
        .into_keyed()
        .fold(
            q!(move || (0usize, 0usize)),
            q!(move |accum, value| {
                if value.is_ok() {
                    accum.0 += 1;
                } else {
                    accum.1 += 1;
                }
            }, commutative = manual_proof!(/** increment counters is commutative */)),
        );

    let not_reached_min_count = count_per_key
        .clone()
        .filter(q!(move |(success, _error)| success < &min))
        .keys();

    let reached_min_count = count_per_key
        .clone()
        .filter(q!(move |(success, _error)| success >= &min))
        .keys();

    let (just_reached_quorum, new_not_all, new_min_but_not_max) = if max == min {
        let new_not_all = current_responses.clone().anti_join(reached_min_count);
        let just_reached = current_responses.anti_join(not_reached_min_count);
        (just_reached, new_not_all, min_but_not_max)
    } else {
        let received_from_all = count_per_key
            .filter(q!(move |(success, error)| (success + error) >= max))
            .keys();

        let new_not_all = current_responses
            .clone()
            .anti_join(received_from_all.clone());

        let out = current_responses
            .anti_join(not_reached_min_count)
            .anti_join(min_but_not_max);

        let new_min_but_not_max = reached_min_count.filter_not_in(received_from_all);

        (out, new_not_all, new_min_but_not_max)
    };

    let result = just_reached_quorum.filter_map(q!(move |(key, res)| match res {
        Ok(v) => Some((key, v)),
        Err(_) => None,
    }));

    (result, new_not_all, new_min_but_not_max)
}

#[expect(clippy::type_complexity, reason = "stream types with ordering")]
pub fn collect_quorum_with_response<
    'a,
    L: Location<'a> + NoTick,
    Order: Ordering,
    K: Clone + Eq + Hash,
    V: Clone,
    E: Clone,
>(
    responses: Stream<(K, Result<V, E>), L, Unbounded, Order>,
    min: usize,
    max: usize,
) -> (
    Stream<(K, V), L, Unbounded, Order>,
    Stream<(K, E), L, Unbounded, Order>,
) {
    // Step 1: Create a tick
    let tick = responses.location().tick();

    // Step 2: Batch the input at the tick
    let new_inputs = responses
        .clone()
        .batch(&tick, nondet!(/** Quorum persists all sub-max responses, so batching is deterministic. */));

    // Step 3: Create cycles for carried state
    let (not_all_handle, not_all) =
        tick.cycle::<Stream<(K, Result<V, E>), Tick<L>, Bounded, Order>>();
    let (min_but_not_max_handle, min_but_not_max) =
        tick.cycle::<Stream<K, Tick<L>, Bounded, NoOrder>>();

    // Step 4: Run the tick body
    let (result, new_not_all, new_min_but_not_max) =
        quorum_with_response_tick_body(new_inputs, not_all, min_but_not_max, min, max);

    // Step 5: Complete cycles
    not_all_handle.complete_next_tick(new_not_all);
    min_but_not_max_handle.complete_next_tick(new_min_but_not_max);

    // Step 6: Unslice the result
    let quorums = result.all_ticks();

    (
        quorums,
        responses.filter_map(q!(move |(key, res)| match res {
            Ok(_) => None,
            Err(e) => Some((key, e)),
        })),
    )
}

/// Tick body for `collect_quorum`.
fn quorum_tick_body<'a, L: Location<'a>, Order: Ordering, K: Clone + Eq + Hash, E: Clone>(
    new_inputs: Stream<(K, Result<(), E>), Tick<L>, Bounded, Order>,
    not_all: Stream<(K, Result<(), E>), Tick<L>, Bounded, Order>,
    min_but_not_max: Stream<K, Tick<L>, Bounded, NoOrder>,
    min: usize,
    max: usize,
) -> (
    Stream<K, Tick<L>, Bounded, NoOrder>,
    Stream<(K, Result<(), E>), Tick<L>, Bounded, Order>,
    Stream<K, Tick<L>, Bounded, NoOrder>,
) {
    let current_responses = not_all.chain(new_inputs);

    let count_per_key = current_responses
        .clone()
        .into_keyed()
        .fold(
            q!(move || (0usize, 0usize)),
            q!(move |accum, value| {
                if value.is_ok() {
                    accum.0 += 1;
                } else {
                    accum.1 += 1;
                }
            }, commutative = manual_proof!(/** increment counters is commutative */)),
        );

    let reached_min_count = count_per_key
        .clone()
        .entries()
        .filter_map(q!(move |(key, (success, _error))| {
            if success >= min { Some(key) } else { None }
        }));

    let (just_reached_quorum, new_not_all, new_min_but_not_max) = if max == min {
        let new_not_all = current_responses.anti_join(reached_min_count.clone());
        (reached_min_count, new_not_all, min_but_not_max)
    } else {
        let received_from_all = count_per_key
            .filter(q!(move |(success, error)| (success + error) >= max))
            .keys();

        let new_not_all = current_responses.anti_join(received_from_all.clone());

        let out = reached_min_count.clone().filter_not_in(min_but_not_max);

        let new_min_but_not_max = reached_min_count.filter_not_in(received_from_all);

        (out, new_not_all, new_min_but_not_max)
    };

    (just_reached_quorum, new_not_all, new_min_but_not_max)
}

#[expect(clippy::type_complexity, reason = "stream types with ordering")]
pub fn collect_quorum<
    'a,
    L: Location<'a> + NoTick,
    Order: Ordering,
    K: Clone + Eq + Hash,
    E: Clone,
>(
    responses: Stream<(K, Result<(), E>), L, Unbounded, Order>,
    min: usize,
    max: usize,
) -> (
    Stream<K, L, Unbounded, NoOrder>,
    Stream<(K, E), L, Unbounded, Order>,
) {
    // Step 1: Create a tick
    let tick = responses.location().tick();

    // Step 2: Batch the input at the tick
    let new_inputs = responses
        .clone()
        .batch(&tick, nondet!(/** Quorum persists all sub-max responses, so batching is deterministic. */));

    // Step 3: Create cycles for carried state
    let (not_all_handle, not_all) =
        tick.cycle::<Stream<(K, Result<(), E>), Tick<L>, Bounded, Order>>();
    let (min_but_not_max_handle, min_but_not_max) =
        tick.cycle::<Stream<K, Tick<L>, Bounded, NoOrder>>();

    // Step 4: Run the tick body
    let (just_reached_quorum, new_not_all, new_min_but_not_max) =
        quorum_tick_body(new_inputs, not_all, min_but_not_max, min, max);

    // Step 5: Complete cycles
    not_all_handle.complete_next_tick(new_not_all);
    min_but_not_max_handle.complete_next_tick(new_min_but_not_max);

    // Step 6: Unslice the result
    (
        just_reached_quorum.all_ticks(),
        responses.filter_map(q!(move |(key, res)| match res {
            Ok(_) => None,
            Err(e) => Some((key, e)),
        })),
    )
}

#[cfg(test)]
mod tests {
    use hydro_lang::live_collections::stream::{NoOrder, TotalOrder};
    use hydro_lang::prelude::*;

    use super::{collect_quorum, collect_quorum_with_response};

    #[test]
    fn lifted_collect_quorum_with_response_preserves_order() {
        let mut flow = FlowBuilder::new();
        let node = flow.process::<()>();

        let (in_send, input) = node.sim_input();
        let out_recv = collect_quorum_with_response(input, 3, 3).0.sim_output();

        flow.sim().exhaustive(async || {
            in_send.send((1, Ok::<(), ()>(())));
            in_send.send((1, Ok(())));
            in_send.send((1, Ok(())));
            in_send.send((2, Ok(())));
            in_send.send((2, Ok(())));
            in_send.send((3, Ok(())));
            in_send.send((3, Ok(())));
            in_send.send((3, Ok(())));

            assert_eq!(
                out_recv.collect::<Vec<_>>().await,
                vec![(1, ()), (1, ()), (1, ()), (3, ()), (3, ()), (3, ())]
            )
        });
    }

    #[test]
    fn lifted_collect_quorum_with_response_no_order() {
        let mut flow = FlowBuilder::new();
        let node = flow.process::<()>();

        let (in_send, input) = node.sim_input::<_, NoOrder, _>();
        let out_recv = collect_quorum_with_response(input, 2, 2).0.sim_output();

        flow.sim().exhaustive(async || {
            in_send.send_many_unordered([
                (1, Ok::<(), ()>(())),
                (1, Ok(())),
                (2, Ok(())),
                (3, Ok(())),
                (3, Ok(())),
            ]);

            out_recv
                .assert_yields_only_unordered([(1, ()), (1, ()), (3, ()), (3, ())])
                .await;
        });
    }

    #[test]
    fn lifted_collect_quorum_functionality() {
        let mut flow = FlowBuilder::new();
        let node = flow.process::<()>();

        let (in_send, input) = node.sim_input();
        let (success_recv, error_recv) = {
            let (success, error) = collect_quorum(input, 2, 3);
            (success.sim_output(), error.sim_output())
        };

        let compiled_sim = flow.sim().compiled();

        compiled_sim.exhaustive(async || {
            in_send.send((1, Ok::<(), ()>(())));
            in_send.send((1, Ok(())));
            success_recv.assert_yields_only_unordered([1]).await;
            error_recv.assert_no_more().await;
        });

        compiled_sim.exhaustive(async || {
            in_send.send((2, Ok::<(), ()>(())));
            in_send.send((2, Ok(())));
            in_send.send((2, Err(())));
            success_recv.assert_yields_only_unordered([2]).await;
            error_recv.assert_yields_only([(2, ())]).await;
        });

        compiled_sim.exhaustive(async || {
            in_send.send((3, Ok::<(), ()>(())));
            in_send.send((3, Err(())));
            in_send.send((3, Err(())));
            success_recv.assert_no_more().await;
            error_recv.assert_yields_only([(3, ()), (3, ())]).await;
        });

        compiled_sim.exhaustive(async || {
            in_send.send((4, Ok::<(), ()>(())));
            in_send.send((4, Ok(())));
            in_send.send((4, Ok(())));
            success_recv.assert_yields_only_unordered([4]).await;
            error_recv.assert_no_more().await;
        });

        compiled_sim.exhaustive(async || {
            in_send.send((5, Err::<(), ()>(())));
            in_send.send((5, Err(())));
            in_send.send((5, Err(())));
            success_recv.assert_no_more().await;
            error_recv.assert_yields_only([(5, ()), (5, ()), (5, ())]).await;
        });

        compiled_sim.exhaustive(async || {
            in_send.send((6, Err::<(), ()>(())));
            in_send.send((6, Ok(())));
            in_send.send((6, Ok(())));
            success_recv.assert_yields_only_unordered([6]).await;
            error_recv.assert_yields_only([(6, ())]).await;
        });
    }

    #[test]
    fn lifted_collect_quorum_min_equals_max() {
        let mut flow = FlowBuilder::new();
        let node = flow.process::<()>();

        let (in_send, input) = node.sim_input();
        let success_recv = collect_quorum(input, 2, 2).0.sim_output();

        flow.sim().exhaustive(async || {
            in_send.send((1, Ok::<(), ()>(())));
            in_send.send((1, Ok(())));
            in_send.send((2, Ok(())));
            in_send.send((2, Err(())));
            in_send.send((3, Ok(())));
            in_send.send((3, Ok(())));
            success_recv.assert_yields_only_unordered([1, 3]).await;
        });
    }

    #[test]
    fn lifted_collect_quorum_single_response() {
        let mut flow = FlowBuilder::new();
        let node = flow.process::<()>();

        let (in_send, input) = node.sim_input();
        let success_recv = collect_quorum(input, 1, 1).0.sim_output();

        flow.sim().exhaustive(async || {
            in_send.send((1, Ok::<(), ()>(())));
            in_send.send((2, Err(())));
            in_send.send((3, Ok(())));
            success_recv.assert_yields_only_unordered([1, 3]).await;
        });
    }

    #[test]
    fn lifted_collect_quorum_no_responses() {
        let mut flow = FlowBuilder::new();
        let node = flow.process::<()>();

        let (_in_send, input) = node.sim_input::<_, TotalOrder, _>();
        let success_recv = {
            let (success, _error) = collect_quorum::<_, _, i32, ()>(input, 2, 3);
            success.sim_output()
        };

        flow.sim().exhaustive(async || {
            success_recv.assert_no_more().await;
        });
    }

    #[test]
    fn lifted_collect_quorum_no_double_quorum_before_max() {
        let mut flow = FlowBuilder::new();
        let node = flow.process::<()>();

        let (in_send, input) = node.sim_input::<_, TotalOrder, _>();
        let success_recv = collect_quorum(input, 2, 4).0.sim_output();

        flow.sim().exhaustive(async || {
            in_send.send((1, Ok::<(), ()>(())));
            in_send.send((1, Ok(())));
            in_send.send((1, Ok(())));
            in_send.send((1, Ok(())));
            in_send.send((2, Err(())));
            in_send.send((2, Ok(())));
            in_send.send((2, Ok(())));
            in_send.send((2, Err(())));
            success_recv.assert_yields_only_unordered([1, 2]).await;
        });
    }
}
