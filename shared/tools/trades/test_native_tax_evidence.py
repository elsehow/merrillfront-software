from copy import deepcopy
import json

import pytest

from . import native_tax_evidence as evidence
from tools.comparison.native_audit import sha


def fixture(root, arms=('hold', 'trade')):
    """Synthetic native export shape; no claim of validated tax economics."""
    folder = root/'life'
    audit = folder/'batch-0000/audit'
    audit.mkdir(parents=True, exist_ok=True)
    policy = 'c'*64
    validation = [dict(opening_trade=dict(id=arm), provenance=dict(
        household=dict(opening_accounting=dict(canadian_finalization=dict(sha256=policy))),
        binding=dict(investment_accounting=dict(tax_reference_validated=True, limitations=[]))))
        for arm in arms]
    (folder/'validation.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in validation))
    worlds = [101, 102]
    rows = [dict(seed=w, years=[], canadian_finalization=dict(mode='bound_window_policy',
        policy_sha256=policy, open_sale_windows=0, closed_unresolved_sales=0,
        unbound_opening_sales=0), canadian_finalization_records=[],
        unresolved_inherited_losses=[], closed_inherited_losses=[], us_replacement=dict(mode='same_owner_and_plan_spouses_v1',
            spousal_relationships=1, assumptions_used=[], inheritance_policy=evidence.US_DEATH_CONVENTION)) for w in worlds]
    for arm in arms:
        (audit/f'tax.{arm}.json').write_text(json.dumps(rows))
    binding = dict(jobs=[dict(life='a', folder='life')], batches=[worlds], world_ids=worlds)
    inputs = dict(request=dict(candidates=[dict(id=a) for a in arms if a != 'hold']))
    completion = dict(execution_tax_files=dict(a=[dict(directory='life/batch-0000', world_ids=worlds,
        files_sha256={f'audit/tax.{arm}.json':sha(audit/f'tax.{arm}.json') for arm in arms})]))
    return root, binding, inputs, completion


def change(case, change, arm='trade', *, rebind=True):
    root, _, _, completion = case
    path = root/'life/batch-0000/audit'/f'tax.{arm}.json'
    rows = json.loads(path.read_text())
    change(rows)
    path.write_text(json.dumps(rows))
    if rebind:
        completion['execution_tax_files']['a'][0]['files_sha256'][f'audit/tax.{arm}.json'] = sha(path)
    return path


def test_complete_native_queues_are_reviewed_but_do_not_certify_tax_scope(tmp_path):
    case = fixture(tmp_path)
    result = evidence.inspect({'exploration':case})
    assert result['paths_checked'] == 4
    assert result['blockers'] == []
    assert result['certifies_tax_scope'] is False
    assert result['execution_authority'] is False
    assert len(result['files_sha256']) == 2


def inherited_loss():
    return dict(account='00000000-0000-0000-0000-000000000001',
        seller='00000000-0000-0000-0000-000000000002',
        heir='00000000-0000-0000-0000-000000000003',
        sold_at='2026-06-01', inherited_at='2026-06-02',
        source=dict(acb_transaction=7, quantity=10), source_valuation={},
        unmatched_us_shares=10, unmatched_loss_nominal_usd='150')


def test_inherited_loss_in_any_arm_blocks_publication_and_retains_its_amount(tmp_path):
    case = fixture(tmp_path, arms=('hold', 'trade', 'unchosen'))
    change(case, lambda rows: rows[1].update(unresolved_inherited_losses=[inherited_loss()]), arm='unchosen')
    result = evidence.inspect({'confirmation':case})
    assert result['blockers'] == ['Native US replacement losses remain unresolved after inheritance.']
    record = result['first_unresolved_sale_reasons']['inheritance_replacement_scope_unresolved']
    assert record['paths'] == record['occurrences'] == 1
    assert record['uncertainty_class'] == 'tax_rule'
    assert record['first']['seed'] == 102
    assert record['first']['unmatched_loss_nominal_usd'] == '150'


@pytest.mark.parametrize('alter', [
    lambda row: row.pop('unresolved_inherited_losses'),
    lambda row: row.update(unresolved_inherited_losses=None),
    lambda row: row['unresolved_inherited_losses'].append(inherited_loss()),
    lambda row: row['unresolved_inherited_losses'][0].update(unmatched_loss_nominal_usd='NaN'),
    lambda row: row['unresolved_inherited_losses'][0].update(unmatched_us_shares=True),
    lambda row: row['unresolved_inherited_losses'][0].update(unmatched_us_shares=11),
    lambda row: row['unresolved_inherited_losses'][0].update(inherited_at='2026-05-31'),
    lambda row: row['unresolved_inherited_losses'][0].update(heir=inherited_loss()['seller']),
    lambda row: row['unresolved_inherited_losses'][0]['source'].update(acb_transaction=None),
])
def test_missing_or_invalid_inherited_loss_evidence_cannot_clear_publication(tmp_path, alter):
    case = fixture(tmp_path)
    def mutate(rows):
        rows[0]['unresolved_inherited_losses'] = [inherited_loss()]
        alter(rows[0])
    change(case, mutate)
    with pytest.raises(ValueError, match='Native execution tax evidence'):
        evidence.inspect({'confirmation':case})


@pytest.mark.parametrize('field', ['open_sale_windows', 'closed_unresolved_sales', 'unbound_opening_sales'])
def test_any_world_or_arm_can_block_even_with_validated_model_flag(tmp_path, field):
    case = fixture(tmp_path, arms=('hold', 'trade', 'unchosen'))
    change(case, lambda rows: rows[1]['canadian_finalization'].update({field:1}), arm='unchosen')
    assert evidence.inspect({'exploration':case})['blockers']


@pytest.mark.parametrize('change_status', [dict(mode='legacy_matcher'), dict(mode='window_evidence_only'),
                                         dict(policy_sha256='d'*64)])
def test_empty_queues_with_wrong_or_legacy_policy_are_not_complete_evidence(tmp_path, change_status):
    case = fixture(tmp_path)
    change(case, lambda rows: rows[0]['canadian_finalization'].update(change_status))
    assert evidence.inspect({'exploration':case})['blockers']


@pytest.mark.parametrize('mutate', [lambda rows: rows.pop(), lambda rows: rows.append(deepcopy(rows[0])),
    lambda rows: rows[0].update(seed=999), lambda rows: rows[0].pop('canadian_finalization'),
    lambda rows: rows[0]['canadian_finalization'].update(open_sale_windows=True),
    lambda rows: rows[0]['canadian_finalization'].update(closed_unresolved_sales=-1)])
def test_missing_worlds_status_and_invalid_counts_cannot_be_omitted(tmp_path, mutate):
    case = fixture(tmp_path)
    change(case, mutate)
    with pytest.raises(ValueError, match='Native execution tax evidence'):
        evidence.inspect({'exploration':case})


def test_old_completion_and_changed_or_missing_audits_cannot_acquire_authority(tmp_path):
    case = fixture(tmp_path)
    old = (*case[:3], {})
    with pytest.raises(ValueError, match='not bound at completion'):
        evidence.inspect({'old':old})
    path = change(case, lambda rows: rows[0]['canadian_finalization'].update(closed_unresolved_sales=1), rebind=False)
    with pytest.raises(ValueError, match='changed during review'):
        evidence.inspect({'changed':case})
    path.unlink()
    with pytest.raises(ValueError, match='missing or unreadable'):
        evidence.inspect({'missing':case})


def test_native_reason_is_retained_as_diagnostic_without_changing_gate(tmp_path):
    case = fixture(tmp_path)
    def block(rows):
        for row in rows:
            row['canadian_finalization']['closed_unresolved_sales'] = 9
            row['canadian_finalization_blocker'] = dict(transaction=12, at='2026-12-01',
                reason='intervening_pool_reduction_basis_timing')
    path = change(case, block)
    result = evidence.inspect({'exploration':case})
    assert result['blockers'] == ['Native Canadian loss accounting has unresolved closed sales.']
    assert result['first_unresolved_sale_reasons'] == dict(intervening_pool_reduction_basis_timing=dict(
        paths=2, uncertainty_class='tax_rule', first=dict(file=str(path.resolve()), seed=101, transaction=12, at='2026-12-01',
                           reason='intervening_pool_reduction_basis_timing')))
    assert result['certifies_tax_scope'] is False


def sourced_blocker():
    return dict(transaction=12, at='2026-12-01', reason='missing_declared_property_scope',
        property='reported-property', source=dict(transaction=12, at='2026-12-01',
            account='00000000-0000-0000-0000-000000000001',
            member='00000000-0000-0000-0000-000000000002',
            lot='00000000-0000-0000-0000-000000000003',
            native_units='10', proceeds='100', gain='-25'))


def test_exact_native_unresolved_disposition_is_retained_without_interpreting_materiality(tmp_path):
    case = fixture(tmp_path)
    def block(rows):
        rows[0]['canadian_finalization']['closed_unresolved_sales'] = 1
        rows[0]['canadian_finalization_blocker'] = sourced_blocker()
    change(case, block)
    result = evidence.inspect({'exploration': case})
    item = result['first_unresolved_sale_reasons']['missing_declared_property_scope']
    assert item['uncertainty_class'] == 'household_facts'
    assert item['first']['source'] == sourced_blocker()['source']
    assert item['first']['property'] == 'reported-property'
    assert result['blockers'] == ['Native Canadian loss accounting has unresolved closed sales.']


def test_all_property_reasons_survive_the_recommendation_reader(tmp_path):
    from .test_property_evidence import row as property_row
    case = fixture(tmp_path)
    def block(rows):
        for native in rows:
            detailed = property_row()
            native['canadian_finalization'].update(detailed.pop('canadian_finalization'))
            native.update(detailed)
    change(case, block)
    result = evidence.inspect({'exploration': case})
    assert result['property_group_coverage'] == dict(paths_reviewed=2, paths_without_export=2,
        paths_with_unbound_opening_sales=0, closed_sales_reviewed=14)
    reasons = result['property_unresolved_sale_reasons']
    assert set(reasons) == {'missing_declared_property_scope', 'intervening_pool_reduction_basis_timing'}
    assert reasons['missing_declared_property_scope']['pending_sales'] == 8
    assert reasons['intervening_pool_reduction_basis_timing']['pending_sales'] == 6
    assert all(r['paths'] == r['property_groups'] == 2 for r in reasons.values())
    assert result['blockers'] == ['Native Canadian loss accounting has unresolved closed sales.']
    # A valid headline must not hide an incomplete dependency-group export.
    change(case, lambda rows: rows[0]['canadian_property_blockers'].pop())
    with pytest.raises(ValueError, match='invalid property groups'):
        evidence.inspect({'exploration': case})


def test_multiple_properties_with_one_reason_count_the_path_once(tmp_path):
    from .test_property_evidence import row as property_row
    case = fixture(tmp_path)
    def block(rows):
        detailed = property_row()
        detailed['canadian_property_blockers'][0]['first']['reason'] = 'missing_declared_property_scope'
        rows[0]['canadian_finalization'].update(detailed.pop('canadian_finalization'))
        rows[0].update(detailed)
    change(case, block)
    result = evidence.inspect({'exploration': case})
    reason = result['property_unresolved_sale_reasons']['missing_declared_property_scope']
    assert reason['paths'] == 1
    assert reason['property_groups'] == 2
    assert reason['pending_sales'] == 7


@pytest.mark.parametrize('alter', [
    lambda b: b['source'].update(transaction=13),
    lambda b: b['source'].update(transaction=True),
    lambda b: b['source'].update(at='2026-11-30'),
    lambda b: b['source'].update(account='unknown'),
    lambda b: b['source'].update(gain='NaN'),
    lambda b: b['source'].update(gain=-25),
    lambda b: b['source'].update(proceeds='-1'),
    lambda b: b['source'].update(native_units='0'),
    lambda b: b.update(property=''),
    lambda b: b.update(source=None),
    lambda b: b.pop('property'),
])
def test_unresolved_disposition_must_match_bound_diagnostic(tmp_path, alter):
    case = fixture(tmp_path)
    def block(rows):
        rows[0]['canadian_finalization']['closed_unresolved_sales'] = 1
        b = sourced_blocker()
        alter(b)
        rows[0]['canadian_finalization_blocker'] = b
    change(case, block)
    with pytest.raises(ValueError, match='invalid blocker'):
        evidence.inspect({'exploration': case})


@pytest.mark.parametrize('mutation', ['date', 'transaction', 'empty_queue'])
def test_invalid_native_reason_cannot_be_presented_as_reviewed_evidence(tmp_path, mutation):
    case = fixture(tmp_path)
    def block(rows):
        rows[0]['canadian_finalization']['closed_unresolved_sales'] = int(mutation != 'empty_queue')
        rows[0]['canadian_finalization_blocker'] = dict(
            transaction=True if mutation == 'transaction' else 12,
            at='2026-02-30' if mutation == 'date' else '2026-12-01', reason='unresolved')
    change(case, block)
    with pytest.raises(ValueError, match='Native execution tax evidence'):
        evidence.inspect({'exploration':case})


def assumption():
    return dict(transaction=12, source_at='2026-12-01', applied_at='2027-01-02',
                code='ca_superficial_loss_basis_assumed_at_window_close', denied_nominal_cad='25')


@pytest.mark.parametrize('mutation', [None, 'duplicate', 'amount', 'date'])
def test_multiple_assumptions_on_one_sale(tmp_path, mutation):
    case = fixture(tmp_path)
    def apply(rows):
        first = assumption()
        second = dict(first, code='ca_superficial_loss_basis_assumed_owner_capped_acquisitions_at_window_close')
        if mutation == 'duplicate':
            second = first.copy()
        elif mutation == 'amount':
            second['denied_nominal_cad'] = '26'
        elif mutation == 'date':
            second['applied_at'] = '2027-01-03'
        rows[0]['canadian_tax_assumptions'] = [first, second]
    change(case, apply)
    if mutation:
        with pytest.raises(ValueError, match='duplicated or inconsistent'):
            evidence.inspect({'exploration': case})
    else:
        result = evidence.inspect({'exploration': case})
        assert result['blockers'] == []
        groups = result['tax_rule_assumptions_used']
        assert len(groups) == 2
        assert all(g['paths'] == 1 and g['occurrences'] == 1 for g in groups.values())


@pytest.mark.parametrize('code', [
    'ca_superficial_loss_basis_assumed_at_window_close',
    'ca_superficial_loss_basis_assumed_owner_capped_acquisitions_at_window_close',
])
def test_tax_rule_assumptions_remain_visible_without_becoming_missing_household_facts(tmp_path, code):
    case = fixture(tmp_path)
    def apply(rows):
        first = dict(assumption(), code=code)
        second = dict(first, transaction=13)
        rows[0]['canadian_tax_assumptions'] = [first, second]
    change(case, apply)
    result = evidence.inspect({'exploration':case})
    assert result['blockers'] == []
    assert result['first_unresolved_sale_reasons'] == {}
    group = result['tax_rule_assumptions_used'][code]
    assert group['paths'] == 1 and group['occurrences'] == 2
    assert group['uncertainty_class'] == 'tax_rule'
    assert group['first']['denied_nominal_cad'] == '25'
    assert result['certifies_tax_scope'] is False


@pytest.mark.parametrize('patch', [dict(transaction=True), dict(denied_nominal_cad='NaN'),
    dict(denied_nominal_cad='-1'), dict(applied_at='2026-11-30'), dict(code='')])
def test_malformed_assumption_evidence_is_rejected(tmp_path, patch):
    case = fixture(tmp_path)
    change(case, lambda rows: rows[0].update(canadian_tax_assumptions=[dict(assumption(), **patch)]))
    with pytest.raises(ValueError, match='Native execution tax assumption'):
        evidence.inspect({'exploration':case})


@pytest.mark.parametrize('reason, expected', [
    ('intervening_pool_reduction_basis_timing', 'tax_rule'),
    ('incomplete_replacement_evidence', 'household_facts'),
    ('missing_declared_property_scope', 'household_facts'),
    ('window_not_complete', 'observation_boundary'),
    ('unbound_opening_sale', 'accounting_evidence'),
])
def test_unresolved_reasons_distinguish_rules_from_household_facts(reason, expected):
    assert evidence.uncertainty_class(reason) == expected


def history_blocker():
    b = sourced_blocker()
    b['reason'] = 'incomplete_replacement_evidence'
    b['missing_history'] = dict(requested_from='2026-11-01', through='2026-12-31',
        checkpoint='2026-12-01', accounts={b['source']['account']:dict(
            report=dict(from_='2026-01-01', through='2026-11-24',
                statement_sha256='a'*64, positions_sha256='b'*64),
            gaps=[dict(reason='ends_before_checkpoint')])})
    report = b['missing_history']['accounts'][b['source']['account']]['report']
    report['from'] = report.pop('from_')
    return b


def test_native_history_coverage_is_retained_without_authorizing_loss_or_publication(tmp_path):
    case = fixture(tmp_path)
    def block(rows):
        rows[0]['canadian_finalization']['closed_unresolved_sales'] = 1
        rows[0]['canadian_finalization_blocker'] = history_blocker()
    change(case, block)
    result = evidence.inspect({'exploration':case})
    detail = result['first_unresolved_sale_reasons']['incomplete_replacement_evidence']['first']
    assert detail['missing_history'] == history_blocker()['missing_history']
    assert result['blockers'] == ['Native Canadian loss accounting has unresolved closed sales.']
    assert not result['certifies_tax_scope']


@pytest.mark.parametrize('mutation', [None, 'hash', 'future', 'reversed', 'empty', 'extra'])
def test_household_declaration_references_remain_labeled_and_do_not_clear_gaps(tmp_path, mutation):
    case = fixture(tmp_path)
    diagnostic = history_blocker()
    prefix = next(iter(diagnostic['missing_history']['accounts'].values()))
    declared = {'from':'2026-11-25', 'through':'2026-11-28', 'source_sha256':'c'*64}
    prefix['declarations'] = [declared]
    if mutation == 'hash': declared['source_sha256'] = 'invalid'
    elif mutation == 'future': declared['through'] = '2026-12-02'
    elif mutation == 'reversed': declared['from'] = '2026-11-29'
    elif mutation == 'empty': prefix['declarations'] = []
    elif mutation == 'extra': declared['verified'] = True
    def block(rows):
        rows[0]['canadian_finalization']['closed_unresolved_sales'] = 1
        rows[0]['canadian_finalization_blocker'] = diagnostic
    change(case, block)
    if mutation:
        with pytest.raises(ValueError, match='invalid blocker'):
            evidence.inspect({'exploration':case})
    else:
        result = evidence.inspect({'exploration':case})
        detail = result['first_unresolved_sale_reasons']['incomplete_replacement_evidence']['first']
        assert detail['missing_history'] == diagnostic['missing_history']
        assert result['blockers'] == ['Native Canadian loss accounting has unresolved closed sales.']


def test_conditional_purchase_bounds_survive_readers_without_clearing_blockers(tmp_path):
    case = fixture(tmp_path)
    diagnostic = history_blocker()
    diagnostic['missing_purchase_bounds'] = dict(
        scope='current_recorded_loss_and_closing_ownership_only',
        minimum_denied_nominal_cad='0', maximum_denied_nominal_cad='25',
        observed_acquisitions='0')
    def block(rows):
        rows[0]['canadian_finalization']['closed_unresolved_sales'] = 1
        rows[0]['canadian_finalization_blocker'] = deepcopy(diagnostic)
        rows[0]['canadian_property_blockers'] = [dict(pending_sales=1, first=deepcopy(diagnostic))]
    change(case, block)
    result = evidence.inspect({'exploration':case})
    for key in ['first_unresolved_sale_reasons', 'property_unresolved_sale_reasons']:
        detail = result[key]['incomplete_replacement_evidence']['first']
        assert detail['missing_purchase_bounds'] == diagnostic['missing_purchase_bounds']
    assert result['blockers'] == ['Native Canadian loss accounting has unresolved closed sales.']
    assert not result['certifies_tax_scope']


@pytest.mark.parametrize('alter', [
    lambda b: b.update(reason='missing_declared_property_scope'),
    lambda b: b['missing_history'].update(checkpoint='2027-01-01'),
    lambda b: b['missing_history'].update(accounts={}),
    lambda b: next(iter(b['missing_history']['accounts'].values()))['report'].update(through='2026-12-01'),
    lambda b: next(iter(b['missing_history']['accounts'].values())).update(gaps=[{'reason':'invented'}]),
    lambda b: next(iter(b['missing_history']['accounts'].values())).update(report=None),
])
def test_native_history_coverage_rejects_inconsistent_transport(tmp_path, alter):
    case = fixture(tmp_path)
    def block(rows):
        b = history_blocker(); alter(b)
        rows[0]['canadian_finalization']['closed_unresolved_sales'] = 1
        rows[0]['canadian_finalization_blocker'] = b
    change(case, block)
    with pytest.raises(ValueError, match='invalid blocker'):
        evidence.inspect({'exploration':case})


@pytest.mark.parametrize('status', [None, dict(mode='unbound_spousal_scope', spousal_relationships=0, assumptions_used=[])])
def test_us_spousal_scope_must_be_present_and_bound(tmp_path, status):
    case = fixture(tmp_path)
    change(case, lambda rows: rows[0].update(us_replacement=status))
    assert any('spouse scope' in message or 'marriage scope' in message
               for message in evidence.inspect({'confirmation': case})['blockers'])


def test_us_spouse_ira_assumption_is_retained_without_certifying_tax_law(tmp_path):
    case = fixture(tmp_path)
    code = 'us_spouse_ira_permanent_denial_assumed'
    change(case, lambda rows: rows[0]['us_replacement'].update(assumptions_used=[code]))
    result = evidence.inspect({'confirmation': case})
    assert result['blockers'] == []
    assert result['us_tax_rule_assumptions_used'][code]['paths'] == 1
    assert result['us_tax_rule_assumptions_used'][code]['uncertainty_class'] == 'tax_rule'
    assert not result['certifies_tax_scope']


@pytest.mark.parametrize('change_status', [
    lambda s:s.update(mode={}), lambda s:s.update(spousal_relationships=True),
    lambda s:s.update(assumptions_used=['invented_rule']),
    lambda s:s.update(assumptions_used=['us_spouse_ira_permanent_denial_assumed']*2),
    lambda s:s.update(spousal_relationships=0, assumptions_used=['us_spouse_ira_permanent_denial_assumed']),
])
def test_malformed_us_scope_cannot_claim_a_clean_native_audit(tmp_path, change_status):
    case = fixture(tmp_path)
    change(case, lambda rows: change_status(rows[0]['us_replacement']))
    with pytest.raises(ValueError, match='invalid spouse scope evidence'):
        evidence.inspect({'confirmation': case})


def test_closed_inheritance_receipts_retain_assumption_without_claiming_tax_savings(tmp_path):
    case = fixture(tmp_path)
    def close(rows):
        rows[0]['closed_inherited_losses'] = [inherited_loss()]
        rows[0]['us_replacement']['assumptions_used'] = [evidence.US_DEATH_CONVENTION]
    change(case, close)
    report = evidence.inspect({'confirmation':case})
    assert report['blockers'] == []
    assert report['closed_us_inherited_loss_windows'] == 1
    assert report['us_tax_rule_assumptions_used'][evidence.US_DEATH_CONVENTION]['paths'] == 1
    assert not report['certifies_tax_scope']


@pytest.mark.parametrize('alter', [
    lambda r:r['us_replacement'].update(inheritance_policy='unresolved'),
    lambda r:r['us_replacement'].update(assumptions_used=[]),
    lambda r:r.update(closed_inherited_losses=[]),
    lambda r:r.update(unresolved_inherited_losses=[inherited_loss()]),
    lambda r:r['closed_inherited_losses'][0].update(unmatched_loss_nominal_usd='NaN'),
    lambda r:r['closed_inherited_losses'].append(inherited_loss()),
    lambda r:r['us_replacement'].update(inheritance_policy='invented'),
])
def test_inconsistent_inheritance_closure_cannot_clear_publication(tmp_path, alter):
    case = fixture(tmp_path)
    def close(rows):
        rows[0]['closed_inherited_losses'] = [inherited_loss()]
        rows[0]['us_replacement']['assumptions_used'] = [evidence.US_DEATH_CONVENTION]
        alter(rows[0])
    change(case, close)
    with pytest.raises(ValueError):
        evidence.inspect({'confirmation':case})


def test_old_spousal_export_is_readable_but_lacks_new_inheritance_evidence(tmp_path):
    case = fixture(tmp_path)
    def old(rows):
        rows[0].pop('closed_inherited_losses')
        rows[0]['us_replacement'].pop('inheritance_policy')
    change(case, old)
    report = evidence.inspect({'confirmation':case})
    assert any('inheritance' in b for b in report['blockers'])
