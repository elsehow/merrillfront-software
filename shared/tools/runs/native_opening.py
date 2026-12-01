"""Transport the configured opening valuation into native policy preparation.

No balance, FX or tax calculation lives here. Rust validates the snapshot and
the report; complete source identities invalidate the preparation cache.
"""
import hashlib
import json
from pathlib import Path

from tools.trades import native_accounting, native_accounting_prepare


def validate_prepared(bundle, payload, identity):
    if not payload:
        return
    receipt = bundle.get('opening_valuation', {})
    if (receipt.get('kind') != 'native_opening_valuation'
            or receipt.get('request_sha256') != identity['files'][payload['opening_request']]
            or type(receipt.get('worlds_generated')) is not int or receipt['worlds_generated'] != 0
            or receipt.get('accounting_admitted') is not False):
        raise ValueError('Prepared policy differs from its opening valuation source')


def preparation(evaluation):
    descriptor = evaluation.get('current_holdings')
    if descriptor is None:
        return {}, {}
    files = {}

    def read(descriptor):
        checked = native_accounting.source(dict(opening_accounting=descriptor))
        raw = Path(checked['path']).read_bytes()
        if hashlib.sha256(raw).hexdigest() != checked['sha256']:
            raise ValueError('Opening valuation source changed while reading')
        files[checked['path']] = checked['sha256']
        files.update(native_accounting.preparation_files(checked))
        return json.loads(raw)

    opening = read(descriptor)
    payload = dict(opening_request=descriptor['path'])
    source = evaluation.get('opening_accounting_source')
    sources = evaluation.get('opening_accounting')
    if source is not None and sources is not None:
        raise ValueError('Declare original accounting or prepared life files, not both')
    evidence = []
    if source is not None:
        source = native_accounting_prepare.configuration(source)
        files[source['plan']['path']] = source['plan']['sha256']
        evidence.append(read(source['evidence']))
    elif sources is not None:
        evidence.extend(read(value) for value in native_accounting.sources(sources).values())
    reports = []
    for value in evidence:
        report = value.get('broker_cash', {}).get(opening['account'])
        reports.append(None if report is None else {
            key: report[key] for key in ('reported_at', 'positions_sha256', 'cad_to_usd')})
    if reports:
        if any(report != reports[0] for report in reports):
            raise ValueError('Native policies require one opening cash report')
        if reports[0] is not None:
            payload['opening_cash_report'] = reports[0]
    return payload, dict(files=files, bridge_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
