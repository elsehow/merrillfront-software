import hashlib
from dataclasses import replace
from datetime import date
from decimal import Decimal as D

import pytest
import yaml

from src.planner.source_evidence import apply_position_evidence
from src.planner.types import Portfolio, Cash, TaxLot


def evidence(tmp_path):
    positions = tmp_path / 'positions.csv'
    positions.write_text('original broker export')
    statement = tmp_path / 'statement.csv'
    statement.write_text('Account Information,Data,Base Currency,USD\nStatement,Data,Period,"October 2, 2026"\nOpen Positions,Data,Lot,Stocks,USD,VTI,,10,1,90,900,100,1000,100,\n')
    path = tmp_path / 'evidence.yaml'
    path.write_text(yaml.safe_dump({'positions_sha256':hashlib.sha256(positions.read_bytes()).hexdigest(),
        'statement':'statement.csv','statement_sha256':hashlib.sha256(statement.read_bytes()).hexdigest()}))
    lot = TaxLot(symbol='VTI', quantity=D(10), cost_basis=D(900), market_price=D(100), open_date=date(2025,1,1),holding_period_date=date(2025,1,1))
    book = Portfolio(lots=(lot,), cash=Cash(currency="USD",amount=D(2000)), realized_trades=(), dividends=(), export_date=date(2026,10,2),
        data_warnings=('positions.csv: USD account base currency is unverified; include BaseCurrency.',
                       'positions.csv: security/payment currency is unverified; include CurrencyPrimary.', 'Unresolved YTD evidence'))
    return book, positions, statement, path


def test_only_matching_position_warnings_are_resolved(tmp_path):
    book, positions, _, path = evidence(tmp_path)
    assert apply_position_evidence(book, positions, path).data_warnings == ('Unresolved YTD evidence',)


def test_changed_export_does_not_inherit_attestation(tmp_path):
    book, positions, _, path = evidence(tmp_path)
    positions.write_text('different report')
    assert apply_position_evidence(book, positions, path) == book


def test_changed_evidence_or_quantities_fail_closed(tmp_path):
    book, positions, statement, path = evidence(tmp_path)
    with pytest.raises(ValueError, match='reconcile'):
        apply_position_evidence(replace(book,lots=(replace(book.lots[0],quantity=D(9)),)),positions,path)
    statement.write_text('changed')
    with pytest.raises(ValueError, match='changed'):
        apply_position_evidence(book,positions,path)
