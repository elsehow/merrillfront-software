from copy import deepcopy
import pytest
from tools.comparison import batches, native
from . import native_jobs


def test_native_output_supports_standalone_json_and_paired_jsonl(tmp_path):
    path = tmp_path/'score.jsonl'
    for text, expected in [('{\n  "kind": "policy"\n}', [dict(kind='policy')]),
                           ('{"id":"hold"}\n{"id":"trade"}\n', [dict(id='hold'), dict(id='trade')])]:
        path.write_text(text)
        assert native_jobs.rows(path) == expected
    for text in ('', '[]', 'null', '{"id":"hold"}\ninvalid'):
        path.write_text(text)
        with pytest.raises(ValueError):
            native_jobs.rows(path)


def policy_export():
    return dict(schema_version=1, kind='conditional_native_policy_inputs',
        recommendation_eligible=False, bundle_sha256='b'*64, policies=[dict(
            life='a', strategy='conditional-plan', plan='/synthetic/a.yaml', plan_fingerprint='a'*64,
            params=dict(schema_version=2, accounting=dict(schema_version=1),
                        own_source=dict(path='/synthetic/a.yaml', fingerprint='a'*64), spending='tpaw'))])


def holdings_snapshot():
    return dict(schema_version=2, account='broker', as_of='2026-10-05', source_revision='a'*64,
        cash_usd=2000., cad_per_usd=1.5, candidates=[],
        lots=[dict(symbol='ABC', quantity=100., value_usd=10000., basis_usd=8000.,
                   basis_cad=10000., acquired='2020-01-02')])


def test_current_holdings_are_distinct_from_recommendations_and_retain_exact_snapshot():
    request = holdings_snapshot()
    original = deepcopy(request)
    opening = native_jobs.current_holdings(request)
    assert request == original and 'recommendation_id' not in opening
    assert opening['candidate_id'] == 'hold' and opening['request'] == original
    inputs = native_jobs.policy_inputs(policy_export(), opening=opening)
    assert inputs['jobs'][0]['opening'] == opening
    candidate = dict(id='hold', sales=[], buys=[], fees_usd=0., cash_topup_usd=0.)
    receipt = dict(id='hold', candidate=candidate, request_sha256=opening['snapshot_sha256'],
                   as_of=request['as_of'], source_revision=request['source_revision'])
    assert native_jobs.opening_receipt(dict(opening_trade=receipt), inputs['jobs'][0]) == receipt
    for mutate in (lambda o:o.update(recommendation_id='b'*64),
                   lambda o:o.update(candidate_id='trade'),
                   lambda o:o['request'].update(cash_usd=0),
                   lambda o:o['request'].update(candidates=[candidate])):
        bad = deepcopy(opening); mutate(bad)
        with pytest.raises(ValueError, match='exact snapshot'):
            native_jobs.validate_opening(bad)
    for key in request:
        missing = deepcopy(request); del missing[key]
        with pytest.raises(ValueError): native_jobs.current_holdings(missing)


def test_current_holdings_cannot_use_the_legacy_unbound_cash_path(tmp_path):
    from .test_native_accounting import fixture
    _, _, settings = fixture(tmp_path)
    job = native_jobs.policy_inputs(policy_export(), opening=native_jobs.current_holdings(holdings_snapshot()))['jobs'][0]
    with pytest.raises(ValueError, match='explicit native accounting'):
        native_jobs.command('finplan', job, tmp_path, settings, policy_only=True)


def test_policy_inputs_and_command_do_not_invent_a_broker_intervention(tmp_path):
    exported = policy_export()
    inputs = native_jobs.policy_inputs(exported)
    assert inputs['selected'] == ['a'] and 'request' not in inputs
    assert inputs['jobs'][0]['trial']['params']['spending'] == 'tpaw'
    settings = dict(market_deck='global-developed-with-housing', global_safe_asset='nominal-bill',
        sequencer='proportional', lifecycle_template=None, security_risk=None, tail_alpha=.1)
    args = native_jobs.command('finplan', inputs['jobs'][0], tmp_path, settings, policy_only=True)
    assert '--emit_path_outcomes' in args and '--monthly_profile_per_path_csv' in args
    assert '--opening_trades' not in args and '--conditional_policies' not in args
    native_jobs.stage(tmp_path/'batch', inputs['jobs'][0], None, [991,992], .1)
    assert {p.name for p in (tmp_path/'batch').iterdir()} == {'trial.json'}
    exported['policies'].append(deepcopy(exported['policies'][0]))
    with pytest.raises(ValueError, match='Duplicate'):
        native_jobs.policy_inputs(exported)


def test_quote_refresh_binds_an_explicit_reference_and_rejects_source_changes(tmp_path):
    path = tmp_path/'reference.json'
    path.write_text('synthetic transport fixture; native validates its contents')
    source = dict(path=str(path.resolve()), sha256=native_jobs.native_audit.sha(path))
    exported = policy_export()
    exported['policies'][0]['params']['accounted_reference'] = True
    opening = dict(recommendation_id='a'*64, candidate_id='noop', request=dict(candidates=[dict(id='noop')]))
    original = native_jobs.policy_inputs(exported, opening=opening)
    refreshed = native_jobs.policy_inputs(exported, opening=opening, reference_refreshes={'a':source})
    assert original['inputs_id'] != refreshed['inputs_id']
    job = refreshed['jobs'][0]
    settings = dict(market_deck='global-developed-with-housing', global_safe_asset='nominal-bill',
        sequencer='proportional', lifecycle_template=None, security_risk=None, tail_alpha=.1)
    command = native_jobs.command('finplan', job, tmp_path, settings, policy_only=True)
    assert command[command.index('--reference_refresh')+1] == source['path']
    assert command[command.index('--reference_refresh_sha256')+1] == source['sha256']
    with pytest.raises(ValueError, match='opening holdings'):
        native_jobs.policy_inputs(exported, reference_refreshes={'a':source})
    for references in ({}, {'a':source, 'b':source}):
        with pytest.raises(ValueError):
            native_jobs.policy_inputs(exported, opening=opening, reference_refreshes=references)
    path.write_text('changed reference')
    with pytest.raises(ValueError, match='Retained reference source changed'):
        native_jobs.command('finplan', job, tmp_path, settings, policy_only=True)


def test_policy_and_trade_batches_keep_their_declared_compute_limits():
    worlds = list(range(1000))
    assert sum(map(len, native_jobs.partition(worlds, maximum=1000))) == 1000
    with pytest.raises(ValueError): native_jobs.partition(worlds)
    with pytest.raises(ValueError): native_jobs.partition(list(range(1001)), maximum=1000)


def test_published_basket_is_bound_to_policy_cache_and_native_command(tmp_path):
    request = dict(as_of='2026-10-07', account='broker', source_revision='context',
        lots=[dict(symbol='TEST', basis_usd=100)],
        candidates=[dict(id='baseline', sales=[], buys=[], fees_usd=0)])
    opening = dict(recommendation_id='a'*64, candidate_id=request['candidates'][0]['id'], request=request)
    original = native_jobs.policy_inputs(policy_export())
    selected = native_jobs.policy_inputs(policy_export(), opening=opening)
    assert selected['inputs_id'] != original['inputs_id']
    changed = deepcopy(opening)
    changed['request']['candidates'][0]['fees_usd'] += 1
    assert selected['inputs_id'] != native_jobs.policy_inputs(policy_export(), opening=changed)['inputs_id']
    settings = dict(market_deck='global-developed-with-housing', global_safe_asset='nominal-bill',
        sequencer='proportional', lifecycle_template=None, security_risk=None, tail_alpha=.1)
    job = selected['jobs'][0]
    args = native_jobs.command('finplan', job, tmp_path, settings, policy_only=True)
    assert args[args.index('--opening_arm')+1] == opening['candidate_id']
    assert '--monthly_profile_per_path_csv' in args and '--conditional_policies' not in args
    assert native_jobs.staged_inputs(job, None, [991,992], .1)['trades'] == request
    receipt = dict(id=opening['candidate_id'], candidate=dict(request['candidates'][0], cash_topup_usd=0),
        request_sha256=native_jobs.hashlib.sha256(native_jobs.canonical(request).encode()).hexdigest(),
        source_revision=request['source_revision'], as_of=request['as_of'])
    assert native_jobs.opening_receipt(dict(opening_trade=receipt), job) == receipt
    bad = deepcopy(receipt); bad['candidate']['fees_usd'] += 1
    with pytest.raises(ValueError, match='declared holdings or basket'):
        native_jobs.opening_receipt(dict(opening_trade=bad), job)
    for mutate in [lambda o:o.update(recommendation_id='unbound'),
                   lambda o:o.update(candidate_id='other'),
                   lambda o:o['request']['candidates'][0].update(cash_topup_usd=100),
                   lambda o:o['request']['candidates'].append(deepcopy(o['request']['candidates'][0]))]:
        bad = deepcopy(opening); mutate(bad)
        with pytest.raises(ValueError): native_jobs.policy_inputs(policy_export(), opening=bad)


def test_policy_preflight_rejects_reserved_worlds_and_mixed_broker_inputs(tmp_path, monkeypatch):
    inputs = native_jobs.policy_inputs(policy_export())
    def forbidden(*args): raise AssertionError('No native process should start')
    monkeypatch.setattr(native_jobs, 'invoke', forbidden)
    with pytest.raises(ValueError, match='overlap'):
        native_jobs.preflight(inputs, 'unused', {}, [991,992], tmp_path/'run',
                              phase='synthetic', excluded_worlds=[992])
    inputs['request'] = {'candidates': []}
    inputs['inputs_id'] = native_jobs.digest({k:v for k,v in inputs.items() if k != 'inputs_id'})
    with pytest.raises(ValueError, match='brokerage'):
        native_jobs.preflight(inputs, 'unused', {}, [991,992], tmp_path/'run',
                              phase='synthetic', excluded_worlds=[])
    assert not (tmp_path/'run').exists()


def test_policy_batch_compatibility_preserves_all_nonworld_semantics():
    original = dict(futures=dict(seed_count=4, seed_digest='full'), binding=dict(currency='nominal'),
                    decision=dict(strategy='conditional-plan', params=dict(spending='tpaw')))
    batch = deepcopy(original)
    batch['futures'].update(seed_count=2, seed_digest='batch')
    batches.compatible_receipt(batch, original)
    for mutate in [lambda r: r['decision']['params'].update(spending='planned_spending'),
                   lambda r: r['binding'].update(currency='real'),
                   lambda r: r['decision'].update(opening_trade=dict(id='hold', score_csv='scores.hold.csv'))]:
        changed = deepcopy(batch); mutate(changed)
        with pytest.raises(ValueError): batches.compatible_receipt(changed, original)


def test_world_partition_is_bounded_complete_and_never_leaves_a_singleton():
    for count in range(2, 257):
        worlds = list(range(1000, 1000+count))
        result = native_jobs.partition(worlds)
        assert all(2 <= len(batch) <= 8 for batch in result)
        assert [w for batch in result for w in batch] == worlds
    for worlds in ([], [1], [1,1], [2,1], [True,2], [-1,2], [1,2**64]):
        with pytest.raises(ValueError): native_jobs.partition(worlds)


def test_reserved_worlds_and_changed_inputs_fail_before_output_or_native_calls(tmp_path, monkeypatch):
    inputs = native_jobs.policy_inputs(policy_export())
    def forbidden(*args): raise AssertionError('No native process should start')
    monkeypatch.setattr(native_jobs, 'invoke', forbidden)
    output = tmp_path/'run'
    with pytest.raises(ValueError, match='overlap'):
        native_jobs.preflight(inputs, 'unused', {}, [991,992], output,
                              phase='synthetic', excluded_worlds=[992])
    inputs['jobs'][0]['plan_fingerprint'] = 'c'*64
    with pytest.raises(ValueError, match='Changed'):
        native_jobs.preflight(inputs, 'unused', {}, [991,992], output,
                              phase='synthetic', excluded_worlds=[])
    assert not output.exists()


def test_batch_receipts_can_change_only_roster_and_output_file_metadata():
    expected = dict(futures=dict(seed_count=4, seed_digest=native.seed_digest([991,992,993,994]), other='same'),
        binding=dict(account_continuation=[dict(owner='alice', access=None)]),
        decision=dict(params=dict(shared=[dict(held_stock=.6)]),
                      opening_trade=dict(id='baseline', score_csv='/original/scores.baseline.csv', candidate=dict(fees_usd=1))),
        household=dict(inputs_sha256='a'), engine=dict(executable_sha256='b'))
    actual = deepcopy(expected)
    actual['futures'].update(seed_count=2, seed_digest=native.seed_digest([991,992]))
    actual['decision']['opening_trade']['score_csv'] = '/batch/scores.baseline.csv'
    actual['retained_scores'] = dict(sha256='csv', ess_es=0)
    actual['retained_trace'] = dict(sha256='trace')
    batches.compatible_receipt(actual, expected)
    for mutate in [lambda r: r['decision']['params']['shared'][0].update(held_stock=.7),
                   lambda r: r['binding']['account_continuation'][0].update(access='now'),
                   lambda r: r['engine'].update(executable_sha256='other'),
                   lambda r: r['decision']['opening_trade']['candidate'].update(fees_usd=2),
                   lambda r: r['futures'].update(other='changed'),
                   lambda r: r['decision']['opening_trade'].update(score_csv='/batch/other.csv')]:
        bad = deepcopy(actual); mutate(bad)
        with pytest.raises(ValueError): batches.compatible_receipt(bad, expected)


def test_batch_assembly_rejects_partial_duplicate_or_reordered_worlds_before_reading(monkeypatch):
    design = dict(world_ids=[991,992,993,994])
    monkeypatch.setattr(batches.joint_native, 'template', lambda *args: {'arms': []})
    for roster in [[('missing', [991,992])], [('missing', [991,992]), ('missing', [991,992])],
                   [('missing', [993,994]), ('missing', [991,992])]]:
        with pytest.raises(ValueError, match='partition'):
            batches.assemble(design, [], roster, joint=True)


@pytest.mark.parametrize('exit_code', [0, 1])
def test_native_warnings_survive_success_and_failure(tmp_path, exit_code):
    import sys
    output = tmp_path/'score.jsonl'
    command = [sys.executable, '-c',
        f'import sys; print("result"); print("WARN: unresolved scope", file=sys.stderr); sys.exit({exit_code})']
    if exit_code:
        with pytest.raises(ValueError, match='WARN: unresolved scope'):
            native_jobs.invoke(command, output)
    else:
        native_jobs.invoke(command, output)
    assert output.read_text() == 'result\n'
    assert output.with_suffix('.stderr.log').read_text() == 'WARN: unresolved scope\n'
