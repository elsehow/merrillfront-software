"""Export an offline view of a retained invented VT diagnostic; no engine math."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil

from tools.facts.exposures import Identities


FILES = (
    'invented-portfolio.json', 'bundle.json', 'direct-identity-review.json',
    'fixture-identifiers-only.json', 'fixture-estimates.json', 'blocked-paper.json',
)


def view_data(source):
    manifest_bytes = (source / 'manifest.json').read_bytes()
    manifest = json.loads(manifest_bytes)
    packets = {}
    for name in FILES:
        raw = (source / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != manifest['files'][name]:
            raise ValueError(f'Retained artifact checksum mismatch: {name}')
        packets[name] = json.loads(raw)
    fixture = packets['invented-portfolio.json']
    if not fixture.get('fixture_provenance'):
        raise ValueError('An explicitly invented fixture is required')
    bundle = packets['bundle.json']
    review = packets['direct-identity-review.json']
    rows = [row for snap in bundle['snapshots'].values() for row in snap['fund']['rows']]
    ids = Identities(rows + review['direct_rows'])
    views = {}
    for key, filename, basis in (
        ('identifiers', 'fixture-identifiers-only.json', 'identifiers_only_v1'),
        ('estimates', 'fixture-estimates.json', 'provider_and_estimated_v1'),
    ):
        packet = packets[filename]
        request = packet['inputs']['request']
        projection = packet['projection']
        if (packet['kind'] != 'native_composition_projection'
                or packet['inputs']['identity_basis'] != basis
                or request['holdings'] != fixture['holdings']
                or request['allocation'] != fixture['allocation']
                or projection['target_fund'] != 'VT'
                or projection['target_basis'] != 'published_stock_only_v1'
                or packet['recommendation_eligible']):
            raise ValueError('Inconsistent retained diagnostic inputs')
        views[key] = dict(packet_id=packet['content_sha256'], projection=projection)
    paper = packets['blocked-paper.json']
    result = paper['result']
    if (paper['kind'] != 'native_composition_paper' or result['status'] != 'blocked'
            or paper['recommendation_eligible'] or result['recommendation_eligible']
            or any(result[k] is not None for k in ('after', 'after_holdings', 'transfer'))
            or result['candidates_evaluated'] != 0
            or result['before'] != views['identifiers']['projection']):
        raise ValueError('This viewer requires the retained blocked proposal')
    return dict(
        schema_version=1, evaluated_on=manifest['evaluated_on'],
        source_revision=manifest['revision'],
        source_manifest_sha256=hashlib.sha256(manifest_bytes).hexdigest(),
        fixture_provenance=fixture['fixture_provenance'], holdings=fixture['holdings'],
        holding_names={r['ticker']: r['name'] for r in review['securities']},
        company_names=ids.names, views=views,
        proposal={k: result[k] for k in (
            'status', 'reasons', 'after', 'after_holdings', 'transfer',
            'candidates_evaluated', 'recommendation_eligible')},
        proposal_packet_id=paper['content_sha256'],
        sources=[dict(symbol=symbol, as_of=snap['fund']['as_of'])
                 for symbol, snap in bundle['snapshots'].items()],
    )


def export(source, destination, node_modules):
    data = view_data(source)
    destination.mkdir(parents=True, exist_ok=False)
    assets = Path(__file__).resolve().parents[2] / 'web' / 'vt-preview'
    for name in ('index.html', 'style.css', 'app.mjs'):
        shutil.copyfile(assets / name, destination / name)
    for family, weight in (('dm-sans', 400), ('dm-sans', 500), ('instrument-serif', 400)):
        name = f'{family}-latin-{weight}-normal.woff2'
        shutil.copyfile(node_modules / '@fontsource' / family / 'files' / name, destination / name)
    for family in ('dm-sans', 'instrument-serif'):
        shutil.copyfile(node_modules / '@fontsource' / family / 'LICENSE',
                        destination / f'{family}-LICENSE.txt')
    (destination / 'data.json').write_text(json.dumps(data, separators=(',', ':')) + '\n')
    receipt = dict(kind='invented_vt_preview', source_manifest_sha256=data['source_manifest_sha256'],
                   files={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in sorted(destination.iterdir())})
    (destination / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, required=True)
    parser.add_argument('--destination', type=Path, required=True)
    parser.add_argument('--node-modules', type=Path, required=True)
    args = parser.parse_args()
    export(args.source, args.destination, args.node_modules)
