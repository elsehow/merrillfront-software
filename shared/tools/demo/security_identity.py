"""Bounded, independently invented identity lifecycle; no live source access."""
import argparse
from datetime import date
from decimal import Decimal
import hashlib
import json
from pathlib import Path

from tools.comparison.contract import digest
from tools.facts.compositions import Store
from tools.facts.security_master import (create, import_reference, resolve_bundle, review_alias, write)
from tools.facts.security_master_openfigi import plan, import_response
from tools.trades.composition import paper, project

DAY = '2026-10-28'


def reference():
    authorities = {
        'invented_reference': dict(claims=['identifier', 'security_company', 'retirement'], usage_basis='Invented development facts'),
        'invented_openfigi': dict(claims=['identifier', 'listing_security'], usage_basis='Invented API response; no live query'),
        'invented_reviewer': dict(claims=['alias', 'retirement'], usage_basis='Invented explicit review decision'),
    }
    entities = {
        'company:cedar': dict(kind='company', name='Invented Cedar Company'),
        'company:elm': dict(kind='company', name='Invented Elm Company'),
        'security:cedar': dict(kind='security', name='Invented Cedar Ordinary', instrument='ordinary'),
        'security:elm': dict(kind='security', name='Invented Elm Ordinary', instrument='ordinary'),
    }
    raw = json.dumps(dict(entities=entities, cusips={'security:cedar': '123456101', 'security:elm': '654321101'}), sort_keys=True).encode()
    evidence = dict(authority='invented_reference', source_uri='https://example.invalid/reference',
        source_sha256=hashlib.sha256(raw).hexdigest(), observed_on='2026-10-01', valid_until='2026-12-01',
        rationale='Independently invented security and issuer facts')
    claims = []
    for key, cusip in [('cedar', '123456101'), ('elm', '654321101')]:
        base = dict(subject='security:' + key, evidence=digest(evidence), **{'from': '2026-10-01', 'to': '2026-12-01'})
        claims += [dict(base, kind='identifier', namespace='cusip', value=cusip),
                   dict(base, kind='security_company', object='company:' + key, relationship='issuer')]
    return authorities, dict(entities=entities, evidence=[evidence], assertions=claims), raw


def mapping_response(batch):
    rows = []
    for job in batch['jobs']:
        key = '1' if job['security_id'] == 'security:cedar' else '2'
        rows.append(dict(data=[dict(figi='BBG00000000' + key, shareClassFIGI='BBG00000001' + key,
            compositeFIGI='BBG00000002' + key, name='Invented mapping ' + key,
            ticker='DEMO' + key, exchCode='ZZ', marketSector='Equity', securityType2='Common Stock')]))
    return json.dumps(rows).encode()


def catalog():
    sources = {}
    for symbol, provider in [('VT', 'vanguard'), ('SCHF', 'schwab'), ('DGRO', 'ishares')]:
        sources[symbol] = dict(provider=provider, page='https://example.invalid/' + symbol,
            url='https://example.invalid/' + symbol + '/holdings', min_published_weight=1, max_turnover=.25)
    return dict(schema_version=1, sources=sources, policy=dict(max_checked_age_days=7,
        retry_after_days=1, max_holdings_age_days=dict(vanguard=40, schwab=7, ishares=7)))


def sources(cedar=60, *, changed_alias=False):
    vanguard = {'latestEffectiveDate': DAY, DAY: {'equity': [
        dict(holdingName='Invented Cedar Ordinary', ticker='CEDAR', cusip='123456101', percentOfFunds=60),
        dict(holdingName='Invented Elm Ordinary', ticker='ELM', cusip='654321101', percentOfFunds=40)]}}
    schwab = ('As-Of-Date,Symbol,Name,Percent of Assets,Country,Sector,FIGI\n'
        f'{DAY},CEDAR,Invented Cedar Ordinary,{cedar},US,Industrials,BBG000000001\n'
        f'{DAY},ELM,Invented Elm Ordinary,{100-cedar},US,Industrials,BBG000000002\n')
    ticker = 'CHANGED' if changed_alias else 'CEDAR'
    ishares = ('Fund Holdings as of,"Oct 28, 2026"\nTicker,Name,Asset Class,Weight (%),Location,Exchange,Market Currency\n'
        f'{ticker},Invented Cedar Ordinary,Equity,100,United States,Invented Exchange,USD\n')
    return {'VT': json.dumps(vanguard).encode(), 'SCHF': schwab.encode(), 'DGRO': ishares.encode()}


def run(destination, binary):
    destination = Path(destination)
    destination.mkdir(parents=True, exist_ok=False)
    def save(name, value):
        (destination / name).write_text(json.dumps(value, sort_keys=True, indent=2) + '\n')
    authorities, records, raw = reference()
    evidence_root = destination / 'reference-evidence'
    evidence_root.mkdir()
    (evidence_root / (hashlib.sha256(raw).hexdigest() + '.raw')).write_bytes(raw)
    save('authorities.json', authorities); save('reference.json', records)
    initial = import_reference(create(authorities), records, evidence_root)
    write(initial, destination / 'registry')
    store = Store(destination / 'compositions', catalog())
    for symbol, raw in sources().items():
        store.ingest(symbol, raw, date.fromisoformat(DAY))
    frozen = store.freeze(['VT', 'SCHF', 'DGRO'], date.fromisoformat(DAY))
    save('bundle-initial.json', frozen)
    before = resolve_bundle(initial, frozen, evaluated_on=DAY)
    save('resolution-initial.json', before)
    assert len(before['exceptions']) == 3
    batch = plan(initial, evaluated_on=DAY)[0]
    response = mapping_response(batch)
    save('mapping-batch.json', batch)
    (destination / 'mapping-response.json').write_bytes(response)
    bridged, receipt = import_response(initial, batch, response, observed_on=DAY,
        valid_until='2026-11-28', authority='invented_openfigi')
    save('mapping-receipt.json', receipt)
    write(bridged, destination / 'registry')
    assert plan(bridged, evaluated_on=DAY) == []
    resolution = resolve_bundle(bridged, frozen, evaluated_on=DAY)
    save('resolution-before-review.json', resolution)
    assert len(resolution['exceptions']) == 1
    review_bytes = json.dumps(dict(fixture='invented alias review', security='security:cedar'),
                              sort_keys=True, separators=(',', ':')).encode()
    review_hash = hashlib.sha256(review_bytes).hexdigest()
    (evidence_root / (review_hash + '.raw')).write_bytes(review_bytes)
    evidence = dict(authority='invented_reviewer', source_uri='https://example.invalid/review',
        source_sha256=review_hash,
        observed_on=DAY, valid_until='2026-11-28', rationale='Explicit invented alias review for lifecycle demonstration')
    save('review-evidence.json', evidence)
    accepted = review_alias(bridged, resolution, next(iter(resolution['exceptions'])), 'security:cedar', evidence,
        valid_from=DAY, valid_to='2026-11-28', reason='Invented reviewer links this exact provider observation to Cedar ordinary')
    write(accepted, destination / 'registry')
    resolved = resolve_bundle(accepted, frozen, evaluated_on=DAY)
    assert resolved['exceptions'] == {}
    save('resolution-accepted.json', resolved)
    holdings = [dict(symbol='SCHF', asset_class='Equity', value_usd='600'),
                dict(symbol='DGRO', asset_class='Equity', value_usd='300'),
                dict(symbol='CASH', asset_class='Cash', value_usd='100')]
    allocation = dict(equity='0.9', bond='0', reit='0', cash='0.1')
    portfolio = dict(holdings=holdings, direct_rows=[], allocation=allocation, target_fund='VT',
                     target_basis='published_stock_only_v1', identity_basis='security_master_v1',
                     fixture_provenance='Independently invented $1000 software exercise')
    save('portfolio.json', portfolio)
    def native(bundle, master):
        return project(bundle, holdings, [], allocation, binary=binary, today=date.fromisoformat(DAY),
            target_basis='published_stock_only_v1', identity_basis='security_master_v1', security_master=master)
    packet = native(frozen, accepted)
    save('native-initial.json', packet)
    assert Decimal(packet['projection']['companies']['company:cedar']['drift_usd']) == 120
    assert packet['projection']['complete_coverage'] is True
    for symbol, raw in sources(55).items():
        store.ingest(symbol, raw, date.fromisoformat(DAY))
    changed = store.freeze(['VT', 'SCHF', 'DGRO'], date.fromisoformat(DAY))
    reused = resolve_bundle(accepted, changed, evaluated_on=DAY)
    assert reused['exceptions'] == {} and reused['master_id'] == resolved['master_id']
    save('bundle-new-weights.json', changed); save('resolution-new-weights.json', reused)
    changed_packet = native(changed, accepted)
    save('native-new-weights.json', changed_packet)
    assert Decimal(changed_packet['projection']['companies']['company:cedar']['drift_usd']) == 90
    for symbol, raw in sources(55, changed_alias=True).items():
        attempt = store.ingest(symbol, raw, date.fromisoformat(DAY))
        if attempt['status'] == 'needs_review':
            # This manufactured change is deliberately accepted in the demo
            # so the independent identity gate can be exercised as well.
            store.accept(symbol, attempt['snapshot'], date.fromisoformat(DAY),
                         'Accept invented source mutation to test identity exception handling')
    exception_bundle = store.freeze(['VT', 'SCHF', 'DGRO'], date.fromisoformat(DAY))
    exceptions = resolve_bundle(accepted, exception_bundle, evaluated_on=DAY)
    assert len(exceptions['exceptions']) == 1
    save('resolution-changed-identity.json', exceptions)
    blocked = native(exception_bundle, accepted)
    save('native-changed-identity.json', blocked)
    assert blocked['projection']['complete_coverage'] is False
    assert Decimal(blocked['projection']['actual_coverage']['unidentified_published_stock_usd']) == 300
    policy = dict(candidate_symbols=['VT'], step_usd='10', max_transfer_usd='50',
        max_one_way_turnover='0.1', min_squared_drift_improvement='0', evaluation_limit=100,
        invented_zero_tax_zero_costs=True)
    blocked_paper = paper(exception_bundle, holdings, [], allocation, policy, binary=binary,
        today=date.fromisoformat(DAY), identity_basis='security_master_v1', security_master=accepted)
    assert blocked_paper['result']['status'] == 'blocked'
    assert blocked_paper['result']['candidates_evaluated'] == 0
    save('native-blocked-paper.json', blocked_paper)
    replay = native(frozen, accepted)
    assert replay == packet
    save('checks.json', dict(invented_inputs=True, initial_exceptions=3, after_identifier_bridge=1,
        after_explicit_review=0, unchanged_mapping_after_weight_change=True,
        cached_mapping_jobs=0, changed_identity_exceptions=1, native_exact_replay=True,
        native_paper_blocked=True,
        initial_cedar_drift='120', new_weight_cedar_drift='90', native_unknown_after_identity_change='300'))
    save('manifest.json', dict(kind='invented_security_master_lifecycle', schema_version=1,
        executable_sha256=hashlib.sha256(Path(binary).read_bytes()).hexdigest(),
        files={str(p.relative_to(destination)): hashlib.sha256(p.read_bytes()).hexdigest()
               for p in sorted(destination.rglob('*')) if p.is_file()}))
    print(destination)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--destination', type=Path, required=True)
    parser.add_argument('--binary', type=Path, required=True)
    args = parser.parse_args()
    run(args.destination, args.binary)
