"""Invented identity lifecycle and failure cases; no provider network access."""
from copy import deepcopy
from datetime import date
import hashlib
import json

import pytest

from tools.comparison.contract import digest, seal
from tools.demo.security_identity import DAY, catalog, reference, sources
from tools.facts.compositions import Store
from tools.facts.exposures import parse
from tools.facts.security_master import (Resolver, create, import_reference, observation,
    resolve_bundle, revise, review_alias, validate, write)
from tools.trades.composition import prepare


@pytest.fixture
def registry():
    authorities, records, _ = reference()
    return revise(create(authorities), **records)


def resolver(master, as_of=DAY, evaluated_on=DAY):
    return Resolver(master, as_of=as_of, evaluated_on=evaluated_on)


def ev(authority='invented_reference', **overrides):
    return dict(dict(authority=authority, source_uri='https://example.invalid/test',
        source_sha256='a'*64, observed_on='2026-10-01', valid_until='2026-12-01',
        rationale='Invented test evidence'), **overrides)


def claim(evidence, kind='identifier', subject='security:cedar', **fields):
    return dict(kind=kind, subject=subject, evidence=digest(evidence),
                **{'from': '2026-10-01', 'to': '2026-12-01'}, **fields)


def test_explicit_security_company_and_no_name_fallback(registry):
    hit = resolver(registry).resolve('vanguard', dict(cusip='123456101'))
    assert (hit['status'], hit['security_id'], hit['company_id']) == ('resolved', 'security:cedar', 'company:cedar')
    uncertain = resolver(registry).resolve('ishares', dict(name='Invented Cedar Ordinary', ticker='CEDAR', country='US'))
    assert uncertain['status'] == 'unresolved'
    assert uncertain['candidates'] == ['security:cedar']
    assert uncertain['company_id'] is None


@pytest.mark.parametrize('row,reason', [
    ({'cusip': '123456101', 'sedol': '0000001'}, 'unknown_identifier'),
    ({'cusip': '123456101', 'figi': 'wrong'}, 'malformed_identifier:figi'),
])
def test_known_id_does_not_hide_unknown_or_malformed_id(registry, row, reason):
    result = resolver(registry).resolve('source', row)
    assert result['status'] == 'unresolved' and reason in result['reasons']


@pytest.mark.parametrize('value', [123456101, 0, [], {}, False])
def test_numeric_or_container_metadata_never_coerced(value):
    with pytest.raises(ValueError, match='textual'):
        observation('source', dict(cusip=value))


def test_conflicting_identifier_and_company_evidence_are_exceptions(registry):
    evidence = ev()
    conflicting = revise(registry, evidence=[evidence], assertions=[
        claim(evidence, subject='security:elm', namespace='cusip', value='123456101')])
    result = resolver(conflicting).resolve('source', dict(cusip='123456101'))
    assert 'conflicting_security_evidence' in result['reasons']
    assert result['company_id'] is None
    company_conflict = revise(registry, evidence=[evidence], assertions=[
        claim(evidence, kind='security_company', object='company:elm', relationship='issuer')])
    result = resolver(company_conflict).resolve('source', dict(cusip='123456101'))
    assert result['reasons'] == ['missing_or_conflicting_company_relationship']


def test_dates_ticker_reuse_and_retirement_preserve_old_run(registry):
    evidence = ev()
    original = next(key for key, item in registry['assertions'].items()
                    if item['kind'] == 'identifier' and item['subject'] == 'security:cedar')
    reassigned = claim(evidence, subject='security:elm', namespace='cusip', value='123456101')
    reassigned['from'] = '2026-11-01'
    corrected = revise(registry, evidence=[evidence], assertions=[reassigned], retirements=[
        dict(assertion=original, evidence=digest(evidence), effective_on='2026-11-01')])
    assert resolver(corrected).resolve('source', dict(cusip='123456101'))['company_id'] == 'company:cedar'
    assert resolver(corrected, '2026-11-02', '2026-11-02').resolve('source', dict(cusip='123456101'))['company_id'] == 'company:elm'
    assert resolver(registry).resolve('source', dict(cusip='123456101'))['company_id'] == 'company:cedar'
    expired = resolver(corrected, '2026-12-01', '2026-12-01').resolve('source', dict(cusip='123456101'))
    assert expired['status'] == 'unresolved'
    assert 'inactive_identifier' in expired['reasons']


def test_future_observation_not_available_in_earlier_evaluation(registry):
    evidence = ev(observed_on='2026-11-01')
    updated = revise(registry, evidence=[evidence], assertions=[
        claim(evidence, namespace='sedol', value='0000001')])
    assert resolver(updated).resolve('source', dict(sedol='0000001'))['status'] == 'unresolved'
    assert resolver(updated, DAY, '2026-11-02').resolve('source', dict(sedol='0000001'))['company_id'] == 'company:cedar'
    with pytest.raises(ValueError, match='future holdings'):
        resolver(updated, '2026-11-02', DAY)


def test_adr_needs_explicit_underlying_and_authority_cannot_infer_issuer(registry):
    evidence = ev()
    adr = dict(kind='security', name='Invented Cedar ADR', instrument='adr')
    base = revise(registry, entities={'security:adr': adr}, evidence=[evidence], assertions=[
        claim(evidence, subject='security:adr', namespace='cusip', value='111111101')])
    assert resolver(base).resolve('source', dict(cusip='111111101'))['status'] == 'unresolved'
    with pytest.raises(ValueError, match='underlying-company'):
        revise(base, assertions=[claim(evidence, kind='security_company', subject='security:adr',
            object='company:cedar', relationship='issuer')])
    linked = revise(base, assertions=[claim(evidence, kind='security_company', subject='security:adr',
        object='company:cedar', relationship='underlying_company')])
    assert resolver(linked).resolve('source', dict(cusip='111111101'))['company_id'] == 'company:cedar'
    unauthorized = ev(authority='invented_openfigi')
    with pytest.raises(ValueError, match='not allowed'):
        revise(registry, evidence=[unauthorized], assertions=[claim(unauthorized,
            kind='security_company', object='company:cedar', relationship='issuer')])


def test_registry_immutable_idempotent_and_reference_bytes_checked(registry, tmp_path):
    path = write(registry, tmp_path)
    assert write(registry, tmp_path) == path
    assert revise(registry)['content_sha256'] == registry['content_sha256']
    authorities, records, raw = reference()
    (tmp_path / (hashlib.sha256(raw).hexdigest() + '.raw')).write_bytes(raw)
    assert import_reference(create(authorities), records, tmp_path) == registry
    (tmp_path / (hashlib.sha256(raw).hexdigest() + '.raw')).write_bytes(b'changed')
    with pytest.raises(ValueError, match='bytes changed'):
        import_reference(create(authorities), records, tmp_path)
    with pytest.raises(ValueError, match='overwritten'):
        revise(registry, entities={'company:cedar': dict(kind='company', name='Another company')})
    changed = deepcopy(registry); changed['entities']['company:cedar']['name'] = 'Changed'
    with pytest.raises(ValueError, match='Changed'):
        validate(changed)
    path.write_text('tampered')
    with pytest.raises(ValueError, match='differs'):
        write(registry, tmp_path)


def frozen(tmp_path, *, changed_alias=False, cedar=60):
    store = Store(tmp_path, catalog())
    for symbol, raw in sources(cedar, changed_alias=changed_alias).items():
        store.ingest(symbol, raw, date.fromisoformat(DAY))
    return store.freeze(['VT', 'SCHF', 'DGRO'], date.fromisoformat(DAY))


def test_alias_review_reused_after_reweighting_but_not_identity_change(registry, tmp_path):
    bundle = frozen(tmp_path / 'first')
    resolution = resolve_bundle(registry, bundle, evaluated_on=DAY)
    key = next(key for key, item in resolution['exceptions'].items() if item['observation']['provider'] == 'ishares')
    evidence = ev(authority='invented_reviewer')
    accepted = review_alias(registry, resolution, key, 'security:cedar', evidence,
        valid_from='2026-10-01', valid_to='2026-12-01', reason='Invented explicit decision')
    reused = resolve_bundle(accepted, frozen(tmp_path / 'second', cedar=55), evaluated_on=DAY)
    assert key not in reused['exceptions']
    altered = resolve_bundle(accepted, frozen(tmp_path / 'third', changed_alias=True), evaluated_on=DAY)
    assert any(item['observation']['provider'] == 'ishares' for item in altered['exceptions'].values())
    row = bundle['snapshots']['DGRO']['fund']['rows'][0]
    assert resolver(accepted).resolve('schwab', row)['status'] == 'unresolved'
    assert resolver(accepted).resolve('ishares', dict(row, exchange='Other Exchange'))['status'] == 'unresolved'
    with pytest.raises(ValueError, match='current resolution'):
        review_alias(accepted, resolution, key, 'security:cedar', evidence,
            valid_from=DAY, valid_to='2026-12-01', reason='stale review')
    figi_key = next(key for key, item in resolution['exceptions'].items() if item['observation']['provider'] == 'schwab')
    with pytest.raises(ValueError, match='not an alias'):
        review_alias(registry, resolution, figi_key, 'security:cedar', evidence,
            valid_from=DAY, valid_to='2026-12-01', reason='cannot bypass IDs')


def test_native_transport_uses_registry_consistently_and_keeps_gaps(registry, tmp_path):
    bundle = frozen(tmp_path)
    holdings = [dict(symbol='SCHF', asset_class='Equity', value_usd='1000')]
    allocation = dict(equity='1', bond='0', reit='0', cash='0')
    inputs = prepare(bundle, holdings, [], allocation, today=date.fromisoformat(DAY),
        identity_basis='security_master_v1', security_master=registry, target_basis='published_fund')
    book = inputs['request']['book']
    assert book['funds']['VT'] == {'company:cedar': '0.6', 'company:elm': '0.4'}
    assert book['funds']['SCHF'] == {} and book['funds']['DGRO'] == {}
    assert book['fund_coverage']['SCHF']['published_equity_weight'] == '1.0'
    assert book['estimated_identity_symbols'] == []
    assert inputs['security_master'] == registry
    assert len(inputs['identity_resolution']['exceptions']) == 3
    with pytest.raises(ValueError, match='Explicit security master'):
        prepare(bundle, holdings, [], allocation, today=date.fromisoformat(DAY), identity_basis='security_master_v1', target_basis='published_fund')
    with pytest.raises(ValueError, match='explicitly'):
        prepare(bundle, holdings, [], allocation, today=date.fromisoformat(DAY), security_master=registry, target_basis='published_fund', identity_basis='provider_and_estimated_v1')


def test_source_identifiers_and_qualifiers_survive_normalization():
    rows = sources()
    assert parse('schwab', rows['SCHF'])['rows'][0]['figi'] == 'BBG000000001'
    ishares = parse('ishares', rows['DGRO'])['rows'][0]
    assert ishares['exchange'] == 'Invented Exchange' and ishares['currency'] == 'USD'
    vanguard = json.loads(rows['VT'])
    vanguard[DAY]['equity'][0].update(isin='ZZ0000000000', exchange='XZZZ', currency='USD')
    assert parse('vanguard', json.dumps(vanguard).encode())['rows'][0]['isin'] == 'ZZ0000000000'
    vanguard[DAY]['equity'][0]['isin'] = 0
    with pytest.raises(ValueError, match='must be text'):
        parse('vanguard', json.dumps(vanguard).encode())
