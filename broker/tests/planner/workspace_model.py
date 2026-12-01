"""Exhaustive model of the rebalance workspace: immutable records, one moving pointer.

Each writer selects one record of its own kind; the proposal writer also
publishes an evidence bundle. The model explores every interleaving of the
writers' steps and a crash of any writer between any two steps.

Bounded to the writers it is run with. test_workspace_store.py checks the same
properties on the real store with real processes and a real filesystem fault.
"""
from collections import deque
from typing import NamedTuple

POINTER_THEN_EVIDENCE = ('select', 'publish')
EVIDENCE_THEN_POINTER = ('publish', 'select')
READ_THEN_WRITE = ('read', 'write')
LOCKED = ('read_and_write',)


class Writer(NamedTuple):
    kind: str
    done: int = 0
    read: frozenset | None = None
    crashed: bool = False


class State(NamedTuple):
    writers: tuple
    pointer: frozenset = frozenset()
    published: bool = False


def program(kind, save, select):
    steps = save if kind == 'proposal' else ('select',)
    return tuple(part for step in steps for part in (select if step == 'select' else (step,)))


def moves(state, save, select):
    for index, writer in enumerate(state.writers):
        steps = program(writer.kind, save, select)
        if writer.crashed or writer.done == len(steps):
            continue
        step, after = steps[writer.done], writer._replace(done=writer.done + 1)
        pointer, published = state.pointer, state.published
        if step == 'publish':
            published = True
        elif step == 'read':
            after = after._replace(read=pointer)
        elif step == 'write':
            pointer = after.read | {writer.kind}
        elif step == 'read_and_write':
            pointer = pointer | {writer.kind}
        for name, outcome in ((step, after), ('crash', writer._replace(crashed=True))):
            writers = state.writers[:index] + (outcome,) + state.writers[index + 1:]
            yield (writer.kind, name), (State(writers, pointer, published) if name == step
                                        else state._replace(writers=writers))


def broken(state, save, select):
    names = []
    if 'proposal' in state.pointer and not state.published:
        names.append('selected_proposal_has_evidence')
    finished = [writer for writer in state.writers
                if writer.done == len(program(writer.kind, save, select))]
    if all(writer.crashed or writer in finished for writer in state.writers):
        if any(writer.kind not in state.pointer for writer in finished):
            names.append('no_selection_lost')
    return names


def check(kinds, save, select):
    """Map each violated property to the shortest sequence of steps that reaches it."""
    start = State(tuple(Writer(kind) for kind in kinds))
    parent, queue, counterexamples = {start: None}, deque([start]), {}
    while queue:
        state = queue.popleft()
        for move, after in moves(state, save, select):
            if after in parent:
                continue
            parent[after] = (state, move)
            queue.append(after)
            for name in broken(after, save, select):
                counterexamples.setdefault(name, trace(parent, after))
    return len(parent), counterexamples


def trace(parent, state):
    taken = []
    while parent[state] is not None:
        state, move = parent[state]
        taken.append(move)
    return taken[::-1]
