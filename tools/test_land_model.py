"""The landing model must reject the orderings that failed and accept the one in use."""
import importlib.util
from pathlib import Path

import pytest

spec = importlib.util.spec_from_file_location('land_model', Path(__file__).with_name('land_model.py'))
model = importlib.util.module_from_spec(spec)
spec.loader.exec_module(model)


def test_the_2026_06_12_ordering_leaves_a_clean_checkout_stale_without_any_concurrency():
    result = model.check(model.STALE_INDEX_2026_06_12, landers=1, owner_edits=False)
    assert result.counterexamples == {'untouched_checkout_ends_at_main': [
        (0, 'fetch'), (0, 'rebase'), (0, 'push'), (0, 'update_ref'), (0, 'observe'), (0, 'reset')]}


def test_observe_then_reset_is_sound_for_one_lander_and_unsound_for_two():
    assert model.check(model.BLIND_UPDATE, landers=1, owner_edits=False).counterexamples == {}
    racing = model.check(model.BLIND_UPDATE, landers=2, owner_edits=False).counterexamples
    assert set(racing) == {'main_ends_at_origin', 'untouched_checkout_ends_at_main'}
    behind = racing['main_ends_at_origin']
    assert behind.index((0, 'push')) < behind.index((1, 'push'))
    assert behind.index((1, 'update_ref')) < behind.index((0, 'update_ref'))


def test_observe_then_reset_can_discard_an_edit_made_between_the_two():
    lost = model.check(model.BLIND_UPDATE, landers=1).counterexamples['owner_edits_survive']
    assert lost[-3:] == [(0, 'update_ref'), (model.OWNER, model.DISJOINT), (0, 'reset')]


@pytest.mark.parametrize('landers', [1, 2, 3])
def test_fast_forward_holds_every_property_in_every_interleaving(landers):
    result = model.check(model.FAST_FORWARD, landers)
    assert result.counterexamples == {}
    everyone_landed, one_rejected = (False,) * landers, (True,) + (False,) * (landers - 1)
    assert everyone_landed in result.outcomes
    assert landers == 1 or one_rejected in result.outcomes
    assert (True,) * landers not in result.outcomes
