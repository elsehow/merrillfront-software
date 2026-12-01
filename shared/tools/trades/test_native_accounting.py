from copy import deepcopy
import json
from types import SimpleNamespace

import pytest

from . import native_accounting as accounting, native_jobs
from .test_native_jobs import policy_export


def fixture(tmp_path):
    opening = dict(recommendation_id='a'*64, candidate_id='noop',
                   request=dict(candidates=[dict(id='noop')]))
    inputs = native_jobs.policy_inputs(policy_export(), opening=opening)
    path = tmp_path/'source.json'
    # Transport treats these bytes as opaque. Rust alone admits their contents.
    path.write_bytes(b'{ "synthetic_transport_only": true }\n')
    source = dict(path=str(path.resolve()), sha256=native_jobs.native_audit.sha(path))
    settings = dict(market_deck='global-developed-with-housing', global_safe_asset='nominal-bill',
                    sequencer='proportional', lifecycle_template=None, security_risk=None, tail_alpha=.1)
    return inputs, source, settings


def receipt(source):
    return dict(schema_version=1, sha256=source['sha256'],
                scope='supplied_tax_cost_and_property_evidence',
                currency_treatment='individual_capital_usd', independently_verified=False)


def test_binding_staging_and_command_preserve_exact_evidence(tmp_path):
    original, source, settings = fixture(tmp_path)
    inputs = accounting.bind(original, {'a': source})
    assert inputs['inputs_id'] != original['inputs_id']
    assert 'opening_accounting' not in original['jobs'][0]
    assert inputs['jobs'][0]['trial'] == original['jobs'][0]['trial']
    job = inputs['jobs'][0]
    directory = tmp_path/'batch'
    native_jobs.stage(directory, job, None, [991, 992], .1)
    assert (directory/'accounting.json').read_bytes() == (tmp_path/'source.json').read_bytes()
    command = native_jobs.command('finplan', job, directory, settings, policy_only=True)
    assert command[command.index('--opening_accounting')+1] == str(directory/'accounting.json')
    accounting.check_staged(directory, job)
    (directory/'accounting.json').write_text('{}')
    with pytest.raises(ValueError, match='Staged accounting'):
        accounting.check_staged(directory, job)
    (tmp_path/'source.json').write_text('{}')
    with pytest.raises(ValueError, match='changed after binding'):
        native_jobs.command('finplan', job, directory, settings, policy_only=True)


def test_accounting_requires_complete_explicit_life_bindings(tmp_path):
    inputs, source, _ = fixture(tmp_path)
    for sources in ({}, {'a': source, 'extra': source}, {'a': None},
                    {'a': dict(source, sha256='0'*64)}):
        with pytest.raises(ValueError):
            accounting.bind(inputs, sources)
    no_opening = native_jobs.policy_inputs(policy_export())
    with pytest.raises(ValueError, match='opening holdings'):
        accounting.bind(no_opening, {'a': source})
    bound = accounting.bind(inputs, {'a': source})
    with pytest.raises(ValueError, match='fresh binding'):
        accounting.bind(bound, {'a': source})
    with pytest.raises(ValueError, match='mixed'):
        accounting.files([*inputs['jobs'], *bound['jobs']])


def test_native_receipts_must_match_file_and_supplied_evidence_scope(tmp_path):
    inputs, source, _ = fixture(tmp_path)
    job = accounting.bind(inputs, {'a': source})['jobs'][0]
    row = dict(provenance=dict(household=dict(opening_accounting=receipt(source))))
    accounting.validation([row, deepcopy(row)], job)
    for changed in [None, dict(receipt(source), sha256='0'*64),
                    dict(receipt(source), independently_verified=True),
                    dict(receipt(source), currency_treatment='unspecified')]:
        with pytest.raises(ValueError, match='differs'):
            accounting.validation([dict(provenance=dict(household=dict(opening_accounting=changed)))], job)
    with pytest.raises(ValueError, match='undeclared'):
        accounting.validation([row], inputs['jobs'][0])


def test_preflight_retains_source_and_revokes_changed_or_omitted_files(tmp_path, monkeypatch):
    inputs, source, settings = fixture(tmp_path)
    inputs = accounting.bind(inputs, {'a': source})
    binary = tmp_path/'finplan'
    binary.write_text('synthetic transport fixture, never executed')
    calls = []

    def invoke(args, output):
        assert '--validate_only' in args  # No worlds are scored by this test.
        calls.append(args)
        staged = args[args.index('--opening_accounting')+1]
        assert native_jobs.native_audit.sha(staged) == source['sha256']
        row = dict(provenance=dict(
            engine=dict(executable_sha256=native_jobs.native_audit.sha(binary)),
            decision=deepcopy(inputs['jobs'][0]['trial']),
            household=dict(opening_accounting=receipt(source))))
        output.write_text(json.dumps(row)+'\n')

    monkeypatch.setattr(native_jobs, 'invoke', invoke)
    monkeypatch.setattr(native_jobs, 'opening_receipt', lambda *args: None)
    monkeypatch.setattr(native_jobs.native_audit, 'policy_validation', lambda *args, **kwargs: None)
    root = tmp_path/'preflight'
    binding = native_jobs.preflight(inputs, binary, settings, [991, 992], root,
                                   phase='synthetic', excluded_worlds=[])
    assert len(calls) == 1
    assert binding['sources'][source['path']] == source['sha256']
    native_jobs.bound(root)
    missing = deepcopy(binding)
    del missing['sources'][source['path']]
    (root/'binding.json').write_text(json.dumps(native_jobs.seal(
        {k: v for k, v in missing.items() if k != 'content_sha256'})))
    with pytest.raises(ValueError, match='omitted an accounting source'):
        native_jobs.bound(root)
    (root/'binding.json').write_text(json.dumps(binding))
    (root/'life-000'/'accounting.json').write_text('{}')
    with pytest.raises(ValueError, match='Staged accounting evidence changed'):
        native_jobs.bound(root)
    assert len(calls) == 1


def test_child_exit_is_reported_even_when_stderr_is_empty(tmp_path, monkeypatch):
    monkeypatch.setattr(native_jobs.subprocess, 'run',
                        lambda *args, **kwargs: SimpleNamespace(returncode=-9, stderr=''))
    with pytest.raises(ValueError, match=r'failed \(exit -9\)'):
        native_jobs.invoke(['synthetic-not-executed'], tmp_path/'stdout.jsonl')


def test_configured_sources_select_lives_without_inference(tmp_path):
    inputs, item, _ = fixture(tmp_path)
    configured = {'a': item, 'b': item}
    assert accounting.sources(configured, ['b']) == {'b': item}
    for invalid in ({}, [], {'a': None}, {'': item}):
        with pytest.raises(ValueError):
            accounting.sources(invalid)
    with pytest.raises(ValueError, match='missing a selected life'):
        accounting.sources(configured, ['c'])
    bound = accounting.bind(inputs, accounting.sources(configured, inputs['selected']))
    assert accounting.from_jobs(bound['jobs']) == {'a': item}
    assert accounting.from_jobs(inputs['jobs']) is None


def test_refinement_and_confirmation_keep_the_same_accounting_sources(tmp_path):
    from .test_native_refinement import example
    from . import native_choice, native_refinement
    _, item, _ = fixture(tmp_path)
    inputs, broker = example()
    sources = {life: item for life in inputs['selected']}
    inputs = accounting.bind(inputs, sources)
    expanded = native_refinement.extend(inputs, broker, 'alternate')
    confirmed = native_choice.confirmation_inputs(expanded,
        dict(provisional_id='refined', content_sha256='synthetic-choice'), tmp_path/'choice.json')
    assert accounting.from_jobs(expanded['jobs']) == sources
    assert accounting.from_jobs(confirmed['jobs']) == sources
    assert {c['id'] for c in confirmed['request']['candidates']} == {'baseline', 'refined'}
