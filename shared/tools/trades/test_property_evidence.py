from copy import deepcopy

import pytest

from .property_evidence import groups
from .test_native_tax_evidence import sourced_blocker


def row():
    first = sourced_blocker()
    second = deepcopy(first)
    second.update(transaction=20, property='another-property', reason='intervening_pool_reduction_basis_timing')
    second['source']['transaction'] = 20
    return dict(canadian_finalization=dict(closed_unresolved_sales=7, unbound_opening_sales=0),
        canadian_finalization_blocker=first,
        canadian_property_blockers=[dict(pending_sales=3, first=second), dict(pending_sales=4, first=first)])


def test_all_groups_reconcile_independently_of_property_sort_order():
    value = row()
    original = deepcopy(value)
    assert groups(value) == value['canadian_property_blockers']
    assert value == original
    assert {item['first']['reason'] for item in groups(value)} == {
        'missing_declared_property_scope', 'intervening_pool_reduction_basis_timing'}


def test_legacy_absence_is_distinct_from_a_verified_empty_queue():
    assert groups({}) is None
    value = row()
    value.update(canadian_property_blockers=[], canadian_finalization_blocker=None)
    value['canadian_finalization']['closed_unresolved_sales'] = 0
    assert groups(value) == []


def test_unbound_receipts_leave_group_coverage_unavailable():
    value = row()
    value['canadian_finalization']['unbound_opening_sales'] = 1
    with pytest.raises(ValueError, match='invalid property groups'):
        groups(value)
    value['canadian_property_blockers'] = []
    assert groups(value) == []
    assert value['canadian_finalization']['closed_unresolved_sales'] == 7


@pytest.mark.parametrize('alter', [
    lambda r: r['canadian_property_blockers'].pop(),
    lambda r: r['canadian_property_blockers'].append(deepcopy(r['canadian_property_blockers'][0])),
    lambda r: r['canadian_property_blockers'][0].update(pending_sales=True),
    lambda r: r['canadian_property_blockers'][0].update(pending_sales=-1),
    lambda r: r['canadian_property_blockers'][0]['first'].update(property='reported-property'),
    lambda r: r['canadian_property_blockers'][0]['first'].update(transaction=True),
    lambda r: r['canadian_property_blockers'][0]['first']['source'].update(transaction=21),
    lambda r: r['canadian_property_blockers'][0]['first'].update(at='2026-02-30'),
    lambda r: r['canadian_property_blockers'][0]['first'].update(reason=''),
    lambda r: r['canadian_property_blockers'][0]['first'].update(source=None),
    lambda r: r['canadian_property_blockers'][0]['first']['source'].update(gain='NaN'),
    lambda r: r.update(canadian_finalization_blocker=r['canadian_property_blockers'][0]['first']),
    lambda r: r['canadian_finalization'].update(closed_unresolved_sales=True),
    lambda r: r.update(canadian_property_blockers=None),
])
def test_incomplete_or_conflicting_native_groups_are_rejected(alter):
    value = row()
    alter(value)
    with pytest.raises(ValueError, match='invalid property groups'):
        groups(value)
