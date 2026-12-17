//! Explore every interleaving of a bounded set of landers and an owner edit.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Command {
    Fetch,
    Rebase,
    Push,
    Observe,
    UpdateRef,
    Reset,
    FastForward,
}

use Command::*;

const STALE_INDEX: &[Command] = &[Fetch, Rebase, Push, UpdateRef, Observe, Reset];
const BLIND_UPDATE: &[Command] = &[Fetch, Rebase, Push, Observe, UpdateRef, Reset];
pub const FAST_FORWARD: &[Command] = &[Fetch, Rebase, Push, FastForward];

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Edit {
    Disjoint,
    Overlapping,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Move {
    Land(usize, Command),
    Owner(Edit),
}

#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct Lander {
    done: usize,
    head: Vec<usize>,
    saw_clean: bool,
    pub rejected: bool,
}

#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct State {
    pub landers: Vec<Lander>,
    pub origin: Vec<usize>,
    tracking: Vec<usize>,
    pub main: Vec<usize>,
    checkout: Vec<usize>,
    edit: Option<Edit>,
    edit_lost: bool,
}

fn step(protocol: &[Command], state: &State, index: usize) -> State {
    let mut next = state.clone();
    let lander = &mut next.landers[index];
    let command = protocol[lander.done];
    lander.done += 1;
    match command {
        Fetch => next.tracking.clone_from(&next.origin),
        Rebase => {
            lander.head.clone_from(&next.tracking);
            lander.head.push(index);
        }
        Push if lander.head.starts_with(&next.origin) => {
            next.origin.clone_from(&lander.head);
            next.tracking.clone_from(&lander.head);
        }
        Push => {
            lander.done = protocol.len();
            lander.rejected = true;
        }
        Observe => lander.saw_clean = next.checkout == next.main && next.edit.is_none(),
        UpdateRef => next.main.clone_from(&lander.head),
        Reset if lander.saw_clean => {
            next.checkout.clone_from(&next.main);
            next.edit_lost |= next.edit.take().is_some();
        }
        FastForward
            if lander.head.starts_with(&next.main) && next.edit != Some(Edit::Overlapping) =>
        {
            next.main.clone_from(&lander.head);
            next.checkout.clone_from(&lander.head);
        }
        Reset | FastForward => {}
    }
    next
}

fn moves(protocol: &[Command], state: &State, owner_edits: bool) -> Vec<(Move, State)> {
    let mut found = Vec::new();
    for (index, lander) in state.landers.iter().enumerate() {
        if let Some(&command) = protocol.get(lander.done) {
            found.push((Move::Land(index, command), step(protocol, state, index)));
        }
    }
    if owner_edits && state.edit.is_none() && !state.edit_lost {
        found.extend([Edit::Disjoint, Edit::Overlapping].into_iter().map(|edit| {
            (
                Move::Owner(edit),
                State {
                    edit: Some(edit),
                    ..state.clone()
                },
            )
        }));
    }
    found
}

fn finished(protocol: &[Command], state: &State) -> bool {
    state
        .landers
        .iter()
        .all(|lander| lander.done == protocol.len())
}

fn broken(protocol: &[Command], before: &State, after: &State) -> Vec<&'static str> {
    let untouched = finished(protocol, after) && after.edit.is_none() && !after.edit_lost;
    [
        (
            !after.origin.starts_with(&before.origin),
            "origin_only_grows",
        ),
        (
            !after.origin.starts_with(&after.main),
            "main_never_ahead_of_origin",
        ),
        (after.edit_lost, "owner_edits_survive"),
        (
            protocol == FAST_FORWARD && after.checkout != after.main,
            "checkout_never_stale",
        ),
        (
            untouched && after.checkout != after.main,
            "untouched_checkout_ends_at_main",
        ),
        (
            untouched && after.main != after.origin,
            "main_ends_at_origin",
        ),
    ]
    .into_iter()
    .filter_map(|(broken, name)| broken.then_some(name))
    .collect()
}

#[derive(Default)]
struct Result {
    outcomes: BTreeSet<Vec<bool>>,
    counterexamples: BTreeMap<&'static str, Vec<Move>>,
}

fn check(protocol: &[Command], landers: usize, owner_edits: bool) -> Result {
    let start = State {
        landers: vec![Lander::default(); landers],
        ..State::default()
    };
    let mut parent = HashMap::from([(start.clone(), None)]);
    let mut queue = VecDeque::from([start]);
    let mut result = Result::default();
    while let Some(state) = queue.pop_front() {
        if finished(protocol, &state) {
            result
                .outcomes
                .insert(state.landers.iter().map(|lander| lander.rejected).collect());
        }
        for (next_move, next) in moves(protocol, &state, owner_edits) {
            for name in broken(protocol, &state, &next) {
                result.counterexamples.entry(name).or_insert_with(|| {
                    let mut trace = vec![next_move];
                    let mut current = &state;
                    while let Some((before, previous)) = &parent[current] {
                        trace.push(*previous);
                        current = before;
                    }
                    trace.reverse();
                    trace
                });
            }
            if !parent.contains_key(&next) {
                parent.insert(next.clone(), Some((state.clone(), next_move)));
                queue.push_back(next);
            }
        }
    }
    result
}

pub fn schedules(landers: usize) -> Vec<(Vec<(usize, Command)>, State)> {
    type Schedule = Vec<(usize, Command)>;

    fn extend(state: State, taken: &mut Schedule, result: &mut Vec<(Schedule, State)>) {
        if finished(FAST_FORWARD, &state) {
            result.push((taken.clone(), state));
            return;
        }
        for (next_move, next) in moves(FAST_FORWARD, &state, false) {
            let Move::Land(index, command) = next_move else {
                unreachable!()
            };
            taken.push((index, command));
            extend(next, taken, result);
            taken.pop();
        }
    }

    let start = State {
        landers: vec![Lander::default(); landers],
        ..State::default()
    };
    let mut result = Vec::new();
    extend(start, &mut Vec::new(), &mut result);
    result
}

#[test]
fn historical_orderings_reproduce_the_failures() {
    use Move::*;
    let stale = check(STALE_INDEX, 1, false);
    assert_eq!(
        stale.counterexamples,
        BTreeMap::from([(
            "untouched_checkout_ends_at_main",
            STALE_INDEX
                .iter()
                .map(|&command| Land(0, command))
                .collect()
        )]),
    );

    assert!(check(BLIND_UPDATE, 1, false).counterexamples.is_empty());
    let racing = check(BLIND_UPDATE, 2, false);
    assert_eq!(
        racing.counterexamples.keys().copied().collect::<Vec<_>>(),
        ["main_ends_at_origin", "untouched_checkout_ends_at_main"]
    );
    let behind = &racing.counterexamples["main_ends_at_origin"];
    let position = |land| {
        behind
            .iter()
            .position(|&candidate| candidate == land)
            .unwrap()
    };
    assert!(position(Land(0, Push)) < position(Land(1, Push)));
    assert!(position(Land(1, UpdateRef)) < position(Land(0, UpdateRef)));

    let owner = check(BLIND_UPDATE, 1, true);
    assert!(owner.counterexamples["owner_edits_survive"].ends_with(&[
        Land(0, UpdateRef),
        Owner(Edit::Disjoint),
        Land(0, Reset)
    ]));
}

#[test]
fn fast_forward_holds_every_property_in_every_interleaving() {
    for landers in 1..=3 {
        let result = check(FAST_FORWARD, landers, true);
        assert!(result.counterexamples.is_empty());
        assert!(result.outcomes.contains(&vec![false; landers]));
        assert!(!result.outcomes.contains(&vec![true; landers]));
        if landers > 1 {
            let mut one_rejected = vec![false; landers];
            one_rejected[0] = true;
            assert!(result.outcomes.contains(&one_rejected));
        }
    }
}
