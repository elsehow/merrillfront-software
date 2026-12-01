"""Exhaustive model of landings that share one repository and one origin.

Each lander runs its protocol's Git commands in order; the model explores every
interleaving of those commands across landers, together with an owner who may
start editing the main checkout at any moment. A history is the tuple of
landers whose commits it contains, so "fast-forward" is "is a prefix of".

The model is bounded: it proves the properties for the lander counts it is run
with, not for all counts. tools/test_land.py drives the real script through
every trace of FAST_FORWARD and compares the resulting repositories with the
model, so the model cannot drift from tools/land unnoticed.
"""
from collections import deque
from typing import NamedTuple

STALE_INDEX_2026_06_12 = ('fetch', 'rebase', 'push', 'update_ref', 'observe', 'reset')
BLIND_UPDATE = ('fetch', 'rebase', 'push', 'observe', 'update_ref', 'reset')
FAST_FORWARD = ('fetch', 'rebase', 'push', 'fast_forward')

OWNER = 'owner'
DISJOINT, OVERLAPPING = 'edit_disjoint', 'edit_overlapping'


class Lander(NamedTuple):
    done: int = 0
    head: tuple = ()
    saw_clean: bool = False
    rejected: bool = False


class State(NamedTuple):
    landers: tuple
    origin: tuple = ()
    tracking: tuple = ()
    main: tuple = ()
    checkout: tuple = ()
    edit: str | None = None
    edit_lost: bool = False


def fast_forwards(old, new):
    return new[:len(old)] == old


def step(protocol, state, index):
    """The state after lander `index` runs its next Git command."""
    lander = state.landers[index]
    name = protocol[lander.done]
    lander = lander._replace(done=lander.done + 1)
    if name == 'fetch':
        state = state._replace(tracking=state.origin)
    elif name == 'rebase':
        lander = lander._replace(head=state.tracking + (index,))
    elif name == 'push':
        if fast_forwards(state.origin, lander.head):
            state = state._replace(origin=lander.head, tracking=lander.head)
        else:
            lander = lander._replace(done=len(protocol), rejected=True)
    elif name == 'observe':
        lander = lander._replace(saw_clean=state.checkout == state.main and state.edit is None)
    elif name == 'update_ref':
        state = state._replace(main=lander.head)
    elif name == 'reset':
        if lander.saw_clean:
            state = state._replace(checkout=state.main, edit=None,
                                   edit_lost=state.edit_lost or state.edit is not None)
    elif name == 'fast_forward':
        if fast_forwards(state.main, lander.head) and state.edit != OVERLAPPING:
            state = state._replace(main=lander.head, checkout=lander.head)
    else:
        raise ValueError(name)
    return state._replace(landers=state.landers[:index] + (lander,) + state.landers[index + 1:])


def moves(protocol, state, owner_edits):
    for index, lander in enumerate(state.landers):
        if lander.done < len(protocol):
            yield (index, protocol[lander.done]), step(protocol, state, index)
    if owner_edits and state.edit is None and not state.edit_lost:
        for edit in (DISJOINT, OVERLAPPING):
            yield (OWNER, edit), state._replace(edit=edit)


def finished(protocol, state):
    return all(lander.done == len(protocol) for lander in state.landers)


def broken(protocol, before, after):
    """Names of the properties that the transition `before -> after` violates."""
    names = []
    if not fast_forwards(before.origin, after.origin):
        names.append('origin_only_grows')
    if not fast_forwards(after.main, after.origin):
        names.append('main_never_ahead_of_origin')
    if after.edit_lost:
        names.append('owner_edits_survive')
    if protocol is FAST_FORWARD and after.checkout != after.main:
        names.append('checkout_never_stale')
    if finished(protocol, after) and after.edit is None and not after.edit_lost:
        if after.checkout != after.main:
            names.append('untouched_checkout_ends_at_main')
        if after.main != after.origin:
            names.append('main_ends_at_origin')
    return names


class Result(NamedTuple):
    states: int
    outcomes: frozenset
    counterexamples: dict


def check(protocol, landers, owner_edits=True):
    """Explore every reachable state; map each violated property to its shortest trace."""
    start = State(landers=(Lander(),) * landers)
    parent = {start: None}
    queue = deque([start])
    counterexamples, outcomes = {}, set()
    while queue:
        state = queue.popleft()
        if finished(protocol, state):
            outcomes.add(tuple(lander.rejected for lander in state.landers))
        for move, after in moves(protocol, state, owner_edits):
            for name in broken(protocol, state, after):
                counterexamples.setdefault(name, trace(parent, state) + [move])
            if after not in parent:
                parent[after] = (state, move)
                queue.append(after)
    return Result(len(parent), frozenset(outcomes), counterexamples)


def trace(parent, state):
    moves_taken = []
    while parent[state] is not None:
        state, move = parent[state]
        moves_taken.append(move)
    return moves_taken[::-1]


def schedules(protocol, landers):
    """Every complete interleaving of the landers' commands, with its final state."""
    def extend(state, taken):
        if finished(protocol, state):
            yield taken, state
        for move, after in moves(protocol, state, owner_edits=False):
            yield from extend(after, taken + [move])
    yield from extend(State(landers=(Lander(),) * landers), [])
