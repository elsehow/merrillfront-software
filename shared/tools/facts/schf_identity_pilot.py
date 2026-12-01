"""Offline security-link audit of the explicitly authorized SCHF public pilot.

Current reference links are not historical issuer assertions. Native Rust
measures audit category dollars; no registry or rebalance eligibility is changed.
"""
import argparse
from collections import Counter, defaultdict
from copy import deepcopy
import csv
from decimal import Decimal
import hashlib
from html import escape
import json
from pathlib import Path
import re

from tools.comparison.contract import digest, seal
from tools.facts.exposures import Identities, exact_weight_sum
from tools.trades.composition import _invoke

ENDPOINT = 'https://api.openfigi.com/v3/mapping'
FIGI = re.compile(r'BBG[A-Z0-9]{9}')
SOURCE_FILES = ('bundle.json', 'fund-identity-evidence.json', 'SCHF-source-identifiers.csv',
                'invented-portfolio.json', 'fixture-identifiers-only.json')


def reference_query(metadata):
    if metadata.get('sedol'):
        return dict(idType='ID_SEDOL', idValue=metadata['sedol'])
    if metadata.get('cusip'):
        return dict(idType='ID_CUSIP', idValue=metadata['cusip'])
    return None


def load_sources(source):
    manifest = json.loads((source / 'manifest.json').read_text())
    for name in SOURCE_FILES:
        if hashlib.sha256((source / name).read_bytes()).hexdigest() != manifest['files'][name]:
            raise ValueError('Changed retained source: ' + name)
    bundle = json.loads((source / 'bundle.json').read_text())
    evidence = json.loads((source / 'fund-identity-evidence.json').read_text())
    if evidence['bundle_id'] != bundle['content_sha256']:
        raise ValueError('Evidence belongs to another source bundle')
    identifiers = {}
    with (source / 'SCHF-source-identifiers.csv').open() as stream:
        for row in csv.DictReader(stream):
            if row['row_id'] in identifiers or not FIGI.fullmatch(row['figi']):
                raise ValueError('Duplicate or invalid SCHF source identifier')
            identifiers[row['row_id']] = row
    rows = sorted((r for r in evidence['rows'] if r['fund'] == 'SCHF'),
                  key=lambda row: (-Decimal(row['weight_decimal']), row['row_id']))
    actual = {digest(row) for row in bundle['snapshots']['SCHF']['fund']['rows']}
    if actual != set(identifiers) or actual != {row['row_id'] for row in rows}:
        raise ValueError('SCHF identifiers do not cover exactly the retained source rows')
    # Search the complete accepted reference universe for candidates discovered
    # through source FIGIs, not merely the earlier ticker-matched subset.
    reference_rows = [r for snapshot in bundle['snapshots'].values() for r in snapshot['fund']['rows']]
    identities = Identities(reference_rows)
    references = deepcopy(evidence['references'])
    for symbol, snapshot in bundle['snapshots'].items():
        for row in snapshot['fund']['rows']:
            company, estimated = identities.resolve(row)
            if company is None or estimated:
                continue
            metadata = {key: row.get(key) or '' for key in ('ticker', 'name', 'cusip', 'sedol', 'country')}
            key = digest(dict(company=company, metadata=metadata))
            if key not in references:
                references[key] = dict(company=company, metadata=metadata, evidence=[
                    dict(fund=symbol, snapshot_id=snapshot['content_sha256'], row_id=digest(row))])
    return bundle, references, rows, identifiers


def read_captures(folder):
    """Only exact, hash-verified successful request/response pairs enter the cache."""
    cache, observations, receipts = {}, defaultdict(list), []
    for path in sorted(folder.glob('*.receipt.json')):
        receipt = json.loads(path.read_text())
        prefix = path.name.split('.')[0]
        request_bytes = (folder / (prefix + '.request.json')).read_bytes()
        response_bytes = (folder / (prefix + '.response.json')).read_bytes()
        if (receipt['endpoint'] != ENDPOINT
                or hashlib.sha256(request_bytes).hexdigest() != receipt['request_sha256']
                or hashlib.sha256(response_bytes).hexdigest() != receipt['response_sha256']):
            raise ValueError('Changed public capture: ' + prefix)
        receipts.append(receipt)
        if receipt['status'] != 200 or receipt['failure'] is not None:
            continue
        queries, answers = json.loads(request_bytes), json.loads(response_bytes)
        if not isinstance(answers, list) or len(queries) != len(answers) or not 1 <= len(queries) <= 10:
            raise ValueError('Misaligned mapping response')
        for query, answer in zip(queries, answers):
            if set(query) != {'idType', 'idValue'} or query['idType'] not in ('ID_SEDOL', 'ID_CUSIP', 'ID_BB_GLOBAL', 'ID_ISIN'):
                raise ValueError('Unexpected public query fields')
            key = digest(query)
            record = dict(answer=answer, request=query, capture=prefix,
                          observed_at=receipt['observed_at'], response_sha256=receipt['response_sha256'])
            observations[key].append(record)
            # Repeated, disagreeing answers remain conflicting evidence, even
            # if the last answer happens to look more useful.
            if key in cache and cache[key]['answer'] != answer:
                cache[key] = dict(record, answer={'error': 'conflicting_retained_responses'})
            else:
                cache[key] = record
    return cache, dict(observations), receipts


def public_securities(record):
    if record is None:
        return [], 'not_queried'
    answer = record['answer']
    if not isinstance(answer, dict) or set(answer) != {'data'} or not isinstance(answer['data'], list) or not answer['data']:
        return [], 'provider_no_usable_result'
    records = answer['data']
    if any(not isinstance(r, dict) or not isinstance(r.get('figi'), str) or not FIGI.fullmatch(r['figi'])
           or r.get('marketSector') != 'Equity' for r in records):
        return [], 'unsupported_public_result'
    classes = [r.get('shareClassFIGI') for r in records if r.get('shareClassFIGI')]
    if any(not isinstance(value, str) or not FIGI.fullmatch(value) for value in classes) or len(set(classes)) > 1:
        return [], 'ambiguous_public_reference'
    if any(not isinstance(r.get(key, ''), str) for r in records for key in ('ticker', 'name')):
        return [], 'unsupported_public_result'
    return records, None


def analyze(rows, identifiers, references, cache):
    by_ticker, by_name, by_compact_ticker = defaultdict(set), defaultdict(set), defaultdict(set)
    def compact(value):
        return re.sub(r'[^A-Z0-9]', '', value.upper())
    for key, ref in references.items():
        m = ref['metadata']
        if m.get('ticker'):
            by_ticker[m['ticker']].add(key)
            by_compact_ticker[compact(m['ticker'])].add(key)
        if m.get('name'):
            by_name[' '.join(m['name'].casefold().split())].add(key)
    output = []
    for row in rows:
        source = identifiers[row['row_id']]
        source_query = dict(idType='ID_BB_GLOBAL', idValue=source['figi'])
        source_record = cache.get(digest(source_query))
        source_results, source_issue = public_securities(source_record)
        # An exact FIGI lookup must return that FIGI before its descriptive
        # fields or share-class relationship can be used for this source row.
        source_results = [r for r in source_results if r['figi'] == source['figi']]
        source_classes = {r['shareClassFIGI'] for r in source_results if r.get('shareClassFIGI')}
        candidates = {c['reference_id'] for c in row['candidates']}
        # Separator-insensitive ticker spelling retrieves candidates only. It
        # never assigns an ID or removes a share-class distinction in a match.
        candidates |= by_compact_ticker.get(compact(row['metadata'].get('ticker', '')), set())
        for result in source_results:
            candidates |= by_ticker.get(result.get('ticker'), set())
            candidates |= by_compact_ticker.get(compact(result.get('ticker', '')), set())
            candidates |= by_name.get(' '.join(result.get('name', '').casefold().split()), set())
        matches, issues, pending = [], set(), []
        for candidate in sorted(candidates):
            reference = references[candidate]
            query = reference_query(reference['metadata'])
            if query is None:
                continue
            record = cache.get(digest(query))
            results, issue = public_securities(record)
            if issue:
                issues.add(issue)
                if issue == 'not_queried':
                    pending.append(query)
                continue
            direct = any(r['figi'] == source['figi'] for r in results)
            shared = source_classes & {r.get('shareClassFIGI') for r in results if r.get('shareClassFIGI')}
            if direct or shared:
                matches.append(dict(reference_id=candidate, legacy_company_group=reference['company'],
                    basis='exact_figi' if direct else 'share_class_figi', query=query,
                    capture=record['capture'], share_class_figis=sorted(shared),
                    source_capture=source_record['capture'] if source_record else None))
        groups = {m['legacy_company_group'] for m in matches}
        if len(groups) > 1:
            status = 'conflicting_reference_groups'
        elif matches and pending:
            status = 'candidate_queries_incomplete'
        elif matches:
            status = 'exact_figi_link' if any(m['basis'] == 'exact_figi' for m in matches) else 'share_class_link'
        elif pending:
            status = 'candidate_queries_incomplete'
        elif not candidates:
            status = 'no_reference_candidate'
        elif issues:
            status = 'reference_lookup_exception'
        else:
            status = 'no_identifier_link'
        output.append(dict(row_id=row['row_id'], name=row['metadata']['name'], ticker=row['metadata']['ticker'],
            source_figi=source['figi'], source_exchange=source['exchange'], weight_decimal=row['weight_decimal'],
            prior_resolver_status=row['resolver_status'], status=status, matches=matches,
            candidate_reference_ids=sorted(candidates), pending_queries=pending,
            lookup_issues=sorted(issues), source_lookup_issue=source_issue,
            issuer_relationship_verified=False, historical_applicability_verified=False))
    return output


def followup_queries(audit):
    queries = {}
    for row in audit:
        for query in row['pending_queries']:
            queries.setdefault(digest(query), dict(request=query, schf_row_ids=[]))['schf_row_ids'].append(row['row_id'])
        if row['status'] not in ('exact_figi_link', 'share_class_link') and row['source_lookup_issue'] == 'not_queried':
            query = dict(idType='ID_BB_GLOBAL', idValue=row['source_figi'])
            queries.setdefault(digest(query), dict(request=query, schf_row_ids=[]))['schf_row_ids'].append(row['row_id'])
    return dict(kind='schf_public_identifier_followup_plan', queries=list(queries.values()))


def measure(audit, bundle, fixture, binary):
    """Use native arithmetic to value disjoint audit buckets, not company claims."""
    if not fixture.get('fixture_provenance'):
        raise ValueError('Explicitly invented portfolio provenance required')
    balance = next(r['value_usd'] for r in fixture['holdings'] if r['symbol'] == 'SCHF')
    weights = defaultdict(list)
    for row in audit:
        weights[row['status']].append(Decimal(row['weight_decimal']))
    buckets = {key: str(exact_weight_sum(values)) for key, values in weights.items()}
    coverage = deepcopy(bundle['snapshots']['SCHF']['fund']['coverage'])
    request = dict(schema_version=2, composition_id=digest(dict(bundle=bundle['content_sha256'], audit=audit)),
        holdings=[dict(symbol='SCHF', asset_class='Equity', value_usd=balance)],
        allocation=dict(equity='1', bond='0', reit='0', cash='0'), target_fund='SCHF', target_basis='published_stock_only_v1',
        book=dict(funds={'SCHF': buckets}, direct={}, fund_coverage={'SCHF': coverage}, estimated_identity_symbols=[]))
    result, engine = _invoke(request, binary, 'composition-project')
    return seal(dict(kind='native_security_pilot_category_measurement', schema_version=1,
        request=request, request_id=digest(request), engine_id=engine, projection=result,
        recommendation_eligible=False,
        scope='Category dollar measurement only; keys are audit statuses, NOT company or issuer assertions'))


def report(source, captures, destination, binary):
    bundle, references, rows, identifiers = load_sources(source)
    cache, observations, receipts = read_captures(captures)
    audit = analyze(rows, identifiers, references, cache)
    fixture = json.loads((source / 'invented-portfolio.json').read_text())
    native = measure(audit, bundle, fixture, binary)
    destination.mkdir(parents=True, exist_ok=False)
    counts = Counter(r['status'] for r in audit)
    amounts = {key: value['actual_usd'] for key, value in native['projection']['companies'].items()}
    summary = dict(kind='schf_public_security_pilot', schema_version=1, source_bundle_id=bundle['content_sha256'],
        source_manifest_sha256=hashlib.sha256((source / 'manifest.json').read_bytes()).hexdigest(),
        source_date=bundle['snapshots']['SCHF']['fund']['as_of'],
        reference_vt_date=bundle['snapshots']['VT']['fund']['as_of'],
        observation_dates=sorted({r['observed_at'][:10] for r in receipts}),
        source_rows=len(audit), query_count=len(cache), http_captures=len(receipts), counts=dict(counts),
        category_usd=amounts, fund_balance_usd=native['projection']['portfolio_usd'],
        outside_stock_basis_usd=native['projection']['actual_coverage']['outside_published_stock_basis_usd'],
        issuer_relationships_verified=0, historical_links_verified=0,
        additional_real_composition_snapshots_tested=0, recommendation_eligible=False)
    for filename, value in [('summary.json', seal(summary)), ('audit.json', audit),
                            ('native-category-measurement.json', native), ('query-observations.json', observations),
                            ('reference-records.json', references),
                            ('followup-queries.json', followup_queries(audit))]:
        (destination / filename).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
    with (destination / 'rows.csv').open('w') as stream:
        writer = csv.DictWriter(stream, fieldnames=['name', 'ticker', 'source_figi', 'weight_decimal', 'status', 'prior_resolver_status'])
        writer.writeheader()
        writer.writerows({key: row[key] for key in writer.fieldnames} for row in audit)
    lines = ['# SCHF public identifier pilot', '',
        'Current security links only. This report does not establish historical issuer relationships or authorize a rebalance.', '',
        f"Retained SCHF snapshot: {summary['source_date']}; VT reference snapshot: {summary['reference_vt_date']}.",
        f"Public observation dates: {', '.join(summary['observation_dates'])}.", '',
        '| Audit category | Source rows | Fictional exposure (native USD) |', '| --- | ---: | ---: |']
    for key, count in sorted(counts.items()):
        lines.append(f'| {key} | {count} | ${Decimal(amounts[key]):,.2f} |')
    lines += ['', f"Outside published stock basis: ${Decimal(summary['outside_stock_basis_usd']):,.2f}; not assumed to be cash.",
        '', f"{len(cache)} distinct public identifier queries retained in {len(receipts)} HTTP captures.",
        '', 'Security matches require an exact FIGI or shared share-class FIGI from exact-identifier lookup results. Names/tickers retrieve candidates only.',
        'Candidate groups are the retained legacy comparison groups, not newly verified issuer/ultimate-parent relationships.',
        'Current API responses do not establish applicability to the older source dates. No history is backdated.',
        'One reviewed SCHF snapshot is available. Cache replay is tested separately and is not a second market snapshot.',
        'The original portfolio, preview, registry selection and rebalance gate remain unchanged.', '']
    (destination / 'README.md').write_text('\n'.join(lines))
    labels = dict(exact_figi_link='Exact FIGI link', share_class_link='Share-class link',
        conflicting_reference_groups='Conflicting reference groups', candidate_queries_incomplete='Queries still pending',
        no_reference_candidate='No reference candidate', reference_lookup_exception='Reference lookup exception',
        no_identifier_link='No identifier link')
    table = ''.join(f'<tr><td>{escape(labels.get(key, key))}</td><td>{count:,}</td>'
                    f'<td>${Decimal(amounts[key]):,.2f}</td></tr>' for key, count in sorted(counts.items()))
    exceptions = [row for row in audit if row['status'] not in ('exact_figi_link', 'share_class_link')]
    exception_table = ''.join(f'<tr><td>{escape(row["name"])}</td><td>{escape(row["ticker"])}</td>'
        f'<td>{Decimal(row["weight_decimal"])*100:.4f}%</td><td>{escape(labels.get(row["status"], row["status"]))}</td></tr>'
        for row in exceptions[:20])
    linked = exact_weight_sum(Decimal(row['weight_decimal']) for row in audit
                             if row['status'] in ('exact_figi_link', 'share_class_link'))
    published = Decimal(bundle['snapshots']['SCHF']['fund']['coverage']['published_equity_weight'])
    summary_text = f'{linked/published*100:.2f}% of the published stock weight has a current security link.'
    page = f'''<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>SCHF identifier pilot · Merrillfront</title>
<style>body{{margin:0;background:#f5f4ef;color:#233e38;font:16px/1.6 system-ui,sans-serif}}main{{max-width:1040px;margin:auto;padding:40px 24px}}a{{color:#35634f}}header{{display:flex;justify-content:space-between;border-bottom:1px solid #d6ded3;padding-bottom:20px;font-size:13px}}h1,h2{{font-family:Georgia,serif;font-weight:400;line-height:1.15}}h1{{font-size:clamp(38px,6vw,65px);margin:50px 0 24px;max-width:800px}}h2{{font-size:30px}}.lead{{font-size:22px;max-width:800px}}.note{{background:#e9eee4;border:1px solid #d4ddce;padding:20px 24px;border-radius:10px;margin:30px 0}}.small{{font-size:13px;color:#607060}}.panel{{background:#fffef9;border:1px solid #dcded4;border-radius:10px;padding:24px;margin:24px 0}}.scroll{{overflow:auto}}table{{border-collapse:collapse;width:100%;font-size:14px}}th,td{{padding:12px;text-align:left;border-bottom:1px solid #e2e6db}}th{{font-weight:500;color:#607060}}td:nth-child(n+2){{white-space:nowrap}}footer{{font-size:13px;padding:25px 0}}.links{{display:flex;gap:22px;flex-wrap:wrap}}@media(max-width:600px){{main{{padding:24px 16px}}.panel{{padding:16px}}h1{{margin-top:32px}}td,th{{padding:10px 7px}}}}</style></head>
<body><main><header><span>merrillfront / portfolio lab</span><a href="/vt/">← Original VT drift</a></header>
<h1>Inside SCHF: the identifier results.</h1><p class="lead">{summary_text}</p>
<p class="small">{len(audit):,} SCHF stock rows · {len(cache):,} public identifier queries · Original fictional position: ${Decimal(summary['fund_balance_usd']):,.0f}</p>
<div class="note"><strong>Current matches; issuer and historical checks pending.</strong><p>These are current identifier links to the retained reference securities. They do not yet establish issuer relationships or historical applicability. The original portfolio’s rebalance remains blocked.</p>
<p class="small">SCHF source: {escape(summary['source_date'])} · VT reference: {escape(summary['reference_vt_date'])} · Public lookups: {escape(', '.join(summary['observation_dates']))}</p></div>
<section class="panel"><h2>Measured coverage</h2><div class="scroll"><table><thead><tr><th>Evidence category</th><th>Rows</th><th>Fictional exposure</th></tr></thead><tbody>{table}</tbody></table></div>
<p class="small">Exposure uses the original fictional balances. These categories describe identifier evidence, not verified company exposure. Outside the published stock basis: ${Decimal(summary['outside_stock_basis_usd']):,.2f}; this is not assumed to be cash.</p></section>
<section class="panel"><h2>Largest remaining exceptions</h2><p class="small">Ordered by original fund weight. Full details are in the downloadable row report.</p><div class="scroll"><table><thead><tr><th>Source holding</th><th>Ticker</th><th>Fund weight</th><th>Status</th></tr></thead><tbody>{exception_table or '<tr><td colspan="4">No unresolved security links in this snapshot.</td></tr>'}</tbody></table></div></section>
<section class="panel"><h2>What this proves</h2><p>Exact FIGIs or shared share-class FIGIs support the security links. Names and tickers only retrieve candidates. Conflicting identifiers remain unresolved.</p><p>There is one reviewed SCHF snapshot. Cached replay does not count as a second market snapshot. Historical validity and company relationships require separate evidence; none is inferred here.</p></section>
<footer><div class="links"><a href="./README.md">Read the report</a><a href="./rows.csv" download>All rows (CSV)</a><a href="./summary.json" download>Summary data</a><a href="./manifest.json" download>Export receipt</a></div><p>Independently invented portfolio balances. Public reference-data pilot; no live prices, trades, or financial recommendations.</p></footer></main></body></html>'''
    (destination / 'index.html').write_text(page)
    (destination / 'manifest.json').write_text(json.dumps(dict(kind='schf_public_pilot_report',
        implementation_id=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        files={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(destination.iterdir())}), indent=2) + '\n')
    return summary


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('source', 'captures', 'destination', 'binary'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(report(args.source, args.captures, args.destination, args.binary), indent=2))
