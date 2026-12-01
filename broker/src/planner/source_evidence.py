"""Verify missing Flex position currencies against a hash-bound daily statement."""
import csv
import hashlib
from collections import defaultdict
from dataclasses import replace
from datetime import datetime
from decimal import Decimal
from pathlib import Path

import yaml


def apply_position_evidence(portfolio, positions, evidence_path):
    evidence_path = Path(evidence_path)
    if not evidence_path.exists():
        return portfolio
    evidence = yaml.safe_load(evidence_path.read_text()) or {}
    if hashlib.sha256(positions.read_bytes()).hexdigest() != evidence.get('positions_sha256'):
        return portfolio  # A new export needs its own matching evidence.
    statement = (evidence_path.parent / evidence['statement']).resolve()
    if hashlib.sha256(statement.read_bytes()).hexdigest() != evidence['statement_sha256']:
        raise ValueError('Position currency evidence changed; reconcile the statement again')
    with statement.open(newline='') as handle:
        rows = list(csv.reader(handle))
    if [r[3] for r in rows if r[:3] == ['Account Information', 'Data', 'Base Currency']] != ['USD']:
        raise ValueError('Position evidence must explicitly identify USD account base')
    periods = [r[3] for r in rows if r[:3] == ['Statement', 'Data', 'Period']]
    if len(periods) != 1 or datetime.strptime(periods[0], '%B %d, %Y').date() != portfolio.export_date:
        raise ValueError('Position evidence report date differs from Flex exports')
    stated = defaultdict(lambda: [Decimal(0), Decimal(0)])
    for r in rows:
        if r[:3] != ['Open Positions', 'Data', 'Lot']:
            continue
        if len(r) != 15 or r[3:5] != ['Stocks', 'USD']:
            raise ValueError('Unsupported security currency in position evidence')
        stated[r[5]][0] += Decimal(r[7])
        stated[r[5]][1] += Decimal(r[10])
    actual = defaultdict(lambda: [Decimal(0), Decimal(0)])
    for lot in portfolio.lots:
        actual[lot.symbol][0] += lot.quantity
        actual[lot.symbol][1] += lot.cost_basis
    if not stated or set(stated) != set(actual) or any(
            stated[s][0] != actual[s][0] or abs(stated[s][1] - actual[s][1]) > Decimal('.02') for s in actual):
        raise ValueError('Position evidence does not reconcile quantities and basis for every security')
    resolved = {f'{positions.name}: USD account base currency is unverified; include BaseCurrency.',
                f'{positions.name}: security/payment currency is unverified; include CurrencyPrimary.'}
    return replace(portfolio, data_warnings=tuple(w for w in portfolio.data_warnings if w not in resolved))
