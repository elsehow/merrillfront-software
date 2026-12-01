"""The workspace pointer under crashes and concurrent writers: model, then the real store."""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

import pytest

from src.planner.rebalance import workspace

spec = importlib.util.spec_from_file_location('workspace_model', Path(__file__).with_name('workspace_model.py'))
model = importlib.util.module_from_spec(spec)
spec.loader.exec_module(model)

KINDS = ('mandate', 'policy', 'tax', 'quotes')


def test_the_ddf0ef9_order_selects_a_proposal_before_its_evidence_exists():
    _, counterexamples = model.check(('proposal',), model.POINTER_THEN_EVIDENCE, model.LOCKED)
    assert counterexamples == {'selected_proposal_has_evidence': [('proposal', 'read_and_write')]}


def test_an_unlocked_pointer_loses_one_of_two_concurrent_selections():
    _, counterexamples = model.check(('mandate', 'quotes'), model.EVIDENCE_THEN_POINTER, model.READ_THEN_WRITE)
    assert counterexamples == {'no_selection_lost': [
        ('mandate', 'read'), ('quotes', 'read'), ('mandate', 'write'), ('quotes', 'write')]}


@pytest.mark.parametrize('kinds', [('proposal',), ('proposal', 'mandate'), ('proposal', 'mandate', 'quotes')])
def test_evidence_first_under_a_lock_holds_through_every_interleaving_and_crash(kinds):
    states, counterexamples = model.check(kinds, model.EVIDENCE_THEN_POINTER, model.LOCKED)
    assert counterexamples == {} and states > 2 ** len(kinds)


@pytest.fixture
def store(tmp_path):
    operator = tmp_path/'operator.md'
    operator.write_text('Invented operator instructions\n')
    workspace.create(tmp_path/'rebalance', operator)
    return workspace.Workspace(tmp_path/'rebalance')


SELECT_REPEATEDLY = """
import importlib.util, sys
spec = importlib.util.spec_from_file_location('workspace', sys.argv[1])
workspace = importlib.util.module_from_spec(spec)
spec.loader.exec_module(workspace)
store = workspace.Workspace(sys.argv[2])
for number in range(int(sys.argv[4])):
    store.put(sys.argv[3], dict(number=number))
"""


def test_concurrent_processes_selecting_different_kinds_lose_nothing(store):
    for _ in range(5):
        writers = [subprocess.Popen([sys.executable, '-c', SELECT_REPEATEDLY, workspace.__file__,
                                     str(store.root), kind, '40']) for kind in KINDS]
        assert [writer.wait(timeout=60) for writer in writers] == [0] * len(KINDS)
        assert {kind: store.current(kind)['number'] for kind in KINDS} == dict.fromkeys(KINDS, 39)


def test_identical_trades_with_different_evidence_are_separate_runs(store):
    proposal = dict(as_of='2026-10-05', trades_id='same-invented-trades')
    first = store.save_proposal(proposal, dict(configuration={'version': 1}))
    second = store.save_proposal(proposal, dict(configuration={'version': 2}))
    assert first['directory'] != second['directory']
    assert json.loads((Path(first['directory'])/'configuration.json').read_text()) == {'version': 1}
    assert store.save_proposal(proposal, dict(configuration={'version': 2})) == second


def test_a_proposal_that_cannot_be_published_leaves_the_selection_alone(store):
    proposal = dict(as_of='2026-10-05', trades_id='same-invented-trades')
    selected = store.save_proposal(proposal, dict(configuration={'version': 1}))
    unpublished = store.save_proposal(proposal, dict(configuration={'version': 2}), select=False)
    Path(unpublished['directory']).rename(Path(unpublished['directory']).with_name('moved-aside'))
    Path(unpublished['directory']).write_text('a file where the bundle directory must go\n')
    with pytest.raises(OSError):
        store.save_proposal(proposal, dict(configuration={'version': 2}))
    assert store.current('proposal') == selected
    assert all((Path(selected['directory'])/name).is_file() for name in ('proposal.json', 'configuration.json'))


def test_a_published_bundle_whose_selection_never_happened_is_selected_by_a_retry(store):
    proposal = dict(as_of='2026-10-05', trades_id='invented-trades')
    published = store.save_proposal(proposal, dict(configuration={'version': 1}), select=False)
    assert store.current('proposal') is None
    assert store.save_proposal(proposal, dict(configuration={'version': 1})) == published
    assert store.current('proposal') == published
