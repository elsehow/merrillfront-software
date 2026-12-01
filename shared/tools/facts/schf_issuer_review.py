"""Offline, repeatable issuer evidence queue for the authorized SCHF pilot.

No repairs, network calls or financial recommendations. Native Rust values the
invented portfolio; current identity evidence never becomes historical by fiat.
"""
import argparse
from collections import Counter
from decimal import Decimal
import csv
import hashlib
from html import escape
import json
from pathlib import Path

from tools.comparison.contract import digest, seal
from tools.facts import provider_tables
from tools.facts.issuer_review import ReviewedDispositions
from tools.facts.schf_identity_pilot import analyze, load_sources, measure, read_captures
from tools.facts.security_master import Resolver
from tools.facts.security_master_gleif import candidates, current_registry, select_archive


def source_observation(row, identifier):
    return dict(row, figi=identifier['figi'], exchange=identifier['exchange'])


def nonstock_rows(raw, identifiers, source_date):
    expected = {row['raw_sha256'] for row in identifiers.values()}
    if expected != {hashlib.sha256(raw).hexdigest()}:
        raise ValueError('Non-stock diagnostics must use the original retained source bytes')
    stamp, rows = provider_tables.schwab_records(raw)
    if stamp != source_date:
        raise ValueError('Non-stock source date differs')
    return [row for row in rows if not row['Sector'] or row['Sector'] in ('Cash and/or Derivatives', 'Cash', 'N/A')]


def review_rows(bundle, audit, identifiers, master, decisions, *, evaluated_on, evidence_root):
    source_date = bundle['snapshots']['SCHF']['fund']['as_of']
    current = Resolver(master, as_of=evaluated_on, evaluated_on=evaluated_on)
    historic = Resolver(master, as_of=source_date, evaluated_on=evaluated_on)
    original = {digest(row): row for row in bundle['snapshots']['SCHF']['fund']['rows']}
    reviewed = ReviewedDispositions(decisions, evidence_root=evidence_root)
    output = []
    for row in audit:
        observation = source_observation(original[row['row_id']], identifiers[row['row_id']])
        now, then = current.resolve('schwab', observation), historic.resolve('schwab', observation)
        note = reviewed.apply('schwab', observation, as_of=source_date, evaluated_on=evaluated_on)
        output.append(dict(row, security_status=row['status'],
            status='current_issuer_resolved' if now['status'] == 'resolved' else 'current_issuer_unresolved',
            current_resolution=now, source_date_resolution=then, disposition=note,
            historical_applicability_verified=then['status'] == 'resolved'))
    return output


def report(source, security_captures, issuer_root, decisions_path, evidence_root,
           nonstock_csv, destination, binary, evaluated_on):
    bundle, references, source_rows, identifiers = load_sources(source)
    cache, _, _ = read_captures(security_captures)
    # Reconstruct the pilot rather than trusting a mutable status spreadsheet.
    audit = analyze(source_rows, identifiers, references, cache)
    candidate_rows = candidates(audit, references)
    subset = json.loads((issuer_root / 'prepared/subset.json').read_text())
    replayed_subset = select_archive(evidence_root / (subset['source_sha256'] + '.raw'), candidate_rows,
        source_uri=subset['source_uri'], as_of=evaluated_on)
    if replayed_subset != subset:
        raise ValueError('Retained GLEIF subset differs from archive replay')
    if candidate_rows != json.loads((issuer_root / 'prepared/candidates.json').read_text()):
        raise ValueError('Issuer candidates differ from retained security evidence')
    master, issuer_audit = current_registry(subset, candidate_rows, issuer_root / 'captures', evaluated_on=evaluated_on)
    retained = json.loads((issuer_root / 'registry' / (master['content_sha256'] + '.json')).read_text())
    if retained != master:
        raise ValueError('Retained issuer registry differs from evidence replay')
    if current_registry(subset, candidate_rows, issuer_root / 'captures', evaluated_on=evaluated_on, master=master)[0] != master:
        raise ValueError('Issuer registry replay was not idempotent')
    decisions = json.loads(decisions_path.read_text())
    rows = review_rows(bundle, audit, identifiers, master, decisions,
                       evaluated_on=evaluated_on, evidence_root=evidence_root)
    fixture = json.loads((source / 'invented-portfolio.json').read_text())
    native = measure(rows, bundle, fixture, binary)
    per_row = measure([dict(row, status=row['row_id']) for row in audit], bundle, fixture, binary)
    for row in rows:
        row['invented_exposure_usd'] = per_row['projection']['companies'][row['row_id']]['actual_usd']
    residual = nonstock_rows(nonstock_csv.read_bytes(), identifiers, bundle['snapshots']['SCHF']['fund']['as_of'])
    summary = seal(dict(kind='schf_issuer_review', schema_version=1, evaluated_on=evaluated_on,
        source_date=bundle['snapshots']['SCHF']['fund']['as_of'], source_bundle_id=bundle['content_sha256'],
        master_id=master['content_sha256'], issuer_audit_id=issuer_audit['content_sha256'],
        counts=dict(Counter(row['status'] for row in rows)),
        source_date_issuer_resolved=sum(row['historical_applicability_verified'] for row in rows),
        reviewed_dispositions=sum(row['disposition'] is not None for row in rows),
        issuer_query_candidates=len(candidate_rows), mapped_isins=len(subset['rows']),
        nonstock_rows=len(residual), category_usd={k:v['actual_usd'] for k,v in native['projection']['companies'].items()},
        outside_stock_basis_usd=native['projection']['actual_coverage']['outside_published_stock_basis_usd'],
        recommendation_eligible=False, registry_replay_idempotent=True))
    destination.mkdir(parents=True, exist_ok=False)
    for name, value in [('summary', summary), ('rows', rows), ('native-category-measurement', native),
                        ('native-row-measurement', per_row), ('nonstock-source-rows', residual), ('issuer-audit', issuer_audit)]:
        (destination / (name + '.json')).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
    with (destination / 'queue.csv').open('w') as stream:
        writer = csv.DictWriter(stream, fieldnames=['name', 'ticker', 'source_figi', 'invented_exposure_usd',
            'security_status', 'status', 'historical_applicability_verified', 'disposition', 'next_action'])
        writer.writeheader()
        for row in rows:
            note = row['disposition'] or {}
            writer.writerow({**{k:row[k] for k in writer.fieldnames if k not in ('disposition','next_action')},
                'disposition':note.get('disposition',''), 'next_action':note.get('next_action',
                    'Obtain dated security-to-issuer and source-date identifier evidence')})
    def table(items, columns):
        return '<table><thead><tr>'+''.join('<th>'+escape(label)+'</th>' for _,label in columns)+'</tr></thead><tbody>'+''.join(
            '<tr>'+''.join('<td>'+escape(str(row.get(key,'')))+'</td>' for key,_ in columns)+'</tr>' for row in items)+'</tbody></table>'
    exceptions = [dict(row, finding=(row['disposition'] or {}).get('rationale','Evidence still required'),
        next_action=(row['disposition'] or {}).get('next_action','Obtain authoritative dated security evidence'))
        for row in rows if row['security_status'] not in ('exact_figi_link','share_class_link')]
    current_queue = [row for row in rows if row['status'] != 'current_issuer_resolved']
    body = '<h1>SCHF issuer evidence review</h1><p>Invented portfolio. Public reference research. No trade authorization.</p>'
    body += '<p>Holdings date: '+summary['source_date']+'. Public identity observation: '+evaluated_on+'.</p>'
    body += '<h2>Current evidence</h2>'+table([dict(category=k,rows=v, dollars=summary['category_usd'].get(k,'0')) for k,v in summary['counts'].items()], [('category','Category'),('rows','Rows'),('dollars','Fictional USD')])
    body += '<p>'+str(summary['source_date_issuer_resolved'])+' source-date issuer resolutions. Current API observations are not backdated. ISIN constructions are query candidates only; admitted records require exact FIGI agreement and dated GLEIF issuer evidence.</p>'
    body += '<h2>Security exceptions</h2>'+table(exceptions,[('name','Holding'),('invented_exposure_usd','Fictional USD'),('finding','Finding'),('next_action','Next step')])
    body += '<h2>Largest remaining current issuer gaps</h2>'+table(current_queue[:20],[('name','Holding'),('invented_exposure_usd','Fictional USD'),('source_figi','Source FIGI')])
    body += '<h2>Outside published stocks</h2><p>Native stock-basis residual: $'+escape(summary['outside_stock_basis_usd'])+'. These '+str(len(residual))+' rows are reported outside the physical-stock table. Reported percentages do not establish cash classification or derivative exposure. Zero reported weight does not prove zero economic exposure. All remain unsupported by the optimizer.</p>'
    body += table(residual,[('Name','Source name'),('Symbol','Source symbol'),('Quantity','Source quantity'),('Percent of Assets','Reported %'),('BBG FIGI','Source FIGI')])
    body += '<h2>Repeatable review</h2><p>Exact source observations reuse unexpired dispositions. Changed identifiers, expired notes and conflicting reviews require further review. Notes explain exceptions; they never repair an identity. The complete queue and native measurements are retained with this report.</p><p><a href="queue.csv">Full queue CSV</a> · <a href="summary.json">Summary JSON</a> · <a href="rows.json">All evidence rows</a></p>'
    (destination / 'index.html').write_text('<!doctype html><meta charset="utf-8"><title>SCHF issuer evidence</title><style>body{font:16px system-ui;max-width:1200px;margin:40px auto;padding:0 24px;color:#19312c;background:#fafbf9}table{border-collapse:collapse;width:100%;font-size:14px}td,th{text-align:left;padding:10px;border-bottom:1px solid #ccd6d0;vertical-align:top}h2{margin-top:36px}p{line-height:1.6}</style>'+body)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('source','security-captures','issuer-root','decisions-path','evidence-root','nonstock-csv','destination','binary'):
        parser.add_argument('--'+key, type=Path, required=True)
    parser.add_argument('--evaluated-on', required=True)
    print(json.dumps(report(**vars(parser.parse_args())), indent=2))


if __name__ == '__main__':
    main()
