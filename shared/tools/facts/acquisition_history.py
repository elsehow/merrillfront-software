#!/usr/bin/env python3
"""Extract purchase-history evidence from the existing verified Flex bundle.

This is a read model, not a tax calculation or a completeness attestation. It
keeps executions, remaining positions, and adjustments distinct. The native
engine must reconcile their identities and quantities before using capacity.
Original reports and existing normalized derivatives are never rewritten.
"""
from __future__ import annotations

import argparse
from datetime import datetime
from decimal import Decimal
import hashlib
import json
from pathlib import Path
import subprocess
import xml.etree.ElementTree as ET

from flex import verify_bundle


def optional(row, field):
    value = row.get(field)
    return value if value and value.strip() else None


def need(row, field):
    value = optional(row, field)
    if value is None:
        raise ValueError(f'{row.tag}: missing {field}')
    return value


def amount(row, field):
    value = Decimal(need(row, field))
    if not value.is_finite():
        raise ValueError(f'{row.tag}: non-finite {field}')
    return value


def day(value):
    return datetime.strptime(value.split(';')[0], '%Y%m%d').date()


def security(row):
    # A symbol is a label, not proof of tax-property identity. Do not infer
    # identifiers from a name, an order, or another security with that symbol.
    return {field: optional(row, field)
            for field in ('symbol', 'conid', 'isin', 'cusip', 'assetCategory', 'currency')}


def extract(manifest: Path, *, directory=None):
    audit = verify_bundle(manifest, directory=directory)
    raw = (manifest.parent / audit['files']['statement']['path']).read_bytes()
    if hashlib.sha256(raw).hexdigest() != audit['files']['statement']['sha256']:
        raise ValueError('Flex source changed after verification')
    statement = ET.fromstring(raw).find('./FlexStatements/FlexStatement')
    executions, adjustments, positions = [], [], []
    parent_trade = None
    for row_index, row in enumerate(statement.find('Trades')):
        if row.tag == 'Order':
            parent_trade = None
            continue  # Another view of executions; never another purchase.
        if row.tag == 'Trade':
            parent_trade = need(row, 'tradeID')
            executions.append(dict(
                source_row=row_index, trade_id=parent_trade,
                transaction_id=optional(row, 'transactionID'),
                order_id=optional(row, 'ibOrderID'),
                security=security(row), trade_date=day(need(row, 'tradeDate')).isoformat(),
                date_time=optional(row, 'dateTime'),
                signed_quantity=str(amount(row, 'quantity')),
                open_close=optional(row, 'openCloseIndicator'),
                buy_sell=optional(row, 'buySell'),
                # Preserve broker detail (including FX) without treating it as
                # eligible replacement property or inferring absent fields.
                reported_fields=dict(row.attrib),
            ))
        else:
            adjustments.append(dict(source_row=row_index, record_type=row.tag,
                                    parent_trade_id=parent_trade, reported_fields=dict(row.attrib)))
    for row_index, row in enumerate(statement.find('OpenPositions')):
        positions.append(dict(
            position_row=row_index, security=security(row),
            remaining_quantity=str(amount(row, 'position')),
            purchased_at=day(need(row, 'openDateTime')).isoformat(),
            holding_period_start=day(need(row, 'holdingPeriodDateTime')).isoformat(),
            originating_transaction_id=optional(row, 'originatingTransactionID'),
            originating_order_id=optional(row, 'originatingOrderID'),
            reported_fields=dict(row.attrib),
        ))

    def records(section):
        return [dict(source_row=i, record_type=row.tag, reported_fields=dict(row.attrib))
                for i, row in enumerate(statement.find(section))]

    return dict(
        schema_version=1,
        source=dict(format='ibkr-flex-xml', statement_sha256=audit['files']['statement']['sha256'],
                    positions_sha256=audit['files']['positions']['sha256']),
        coverage=dict(account_id=audit['account_id'], base_currency=audit['base_currency'],
                      from_date=audit['period_start'], through_date=audit['report_date'],
                      scope='reported_account_only'),
        executions=executions, open_positions=positions, trade_adjustments=adjustments,
        corporate_actions=records('CorporateActions'), transfers=records('Transfers'),
        cash_transactions=records('CashTransactions'),
        reconciliation=dict(status='not_reconciled', replacement_capacity=None),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('manifest', type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--engine', type=Path,
                        help='Also reconcile identities through this native finplan executable')
    parser.add_argument('--plan', type=Path,
                        help='With --engine, bind positions to this adopted native plan')
    args = parser.parse_args()
    if args.plan and not args.engine:
        parser.error('--plan requires --engine')
    result = reconcile_bundle(args.manifest, args.engine, plan=args.plan) if args.engine else extract(args.manifest)
    payload = json.dumps(result, indent=2, sort_keys=True) + '\n'
    # A new private artifact, never an in-place edit of a frozen input.
    with args.output.open('x') as handle:
        handle.write(payload)


def reconcile_bundle(manifest: Path, engine: Path, *, plan: Path | None = None):
    """One XML importer, one native identity/quantity reconciler; no tax math here."""
    report = extract(manifest)
    payload = json.dumps(report, sort_keys=True).encode()
    engine = engine.resolve(strict=True)
    engine_hash = hashlib.sha256(engine.read_bytes()).hexdigest()
    command = [str(engine), 'reconcile-acquisitions', '--history', '-']
    if plan is not None:
        command.extend(['--plan', str(plan.resolve(strict=True))])
    run = subprocess.run(command,
                         input=payload, capture_output=True, check=True, timeout=120)
    result = json.loads(run.stdout)
    if (result.get('schema_version') != 1 or result.get('kind') != 'reported_acquisition_inventory'
            or result.get('input_sha256') != hashlib.sha256(payload).hexdigest()
            or result.get('source_statement_sha256') != report['source']['statement_sha256']
            or result.get('source_positions_sha256') != report['source']['positions_sha256']
            or result.get('coverage') != report['coverage']
            or (plan is not None and not isinstance(result.get('bound_opening'), dict))
            or result.get('execution_authority') is not False
            or result.get('tax_eligibility_evaluated') is not False):
        raise ValueError('Native acquisition inventory differs from its supplied evidence')
    # Recheck original sources, not only the extracted hash labels, before
    # attaching this importer-owned attestation. Never activate a plan here.
    audit = verify_bundle(manifest)
    if (audit['files']['statement']['sha256'] != report['source']['statement_sha256']
            or audit['files']['positions']['sha256'] != report['source']['positions_sha256']
            or hashlib.sha256(engine.read_bytes()).hexdigest() != engine_hash):
        raise ValueError('Acquisition evidence or native engine changed during reconciliation')
    return dict(result, source_bundle_reverified=True,
                source_verifier='tools/facts/flex.py:verify_bundle', engine_sha256=engine_hash)


if __name__ == '__main__':
    main()
