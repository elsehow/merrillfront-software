import csv
from dataclasses import replace
from datetime import date
from decimal import Decimal as D
import hashlib
import json

import pytest

from src.planner.activity_source import activity_inputs, load_activity
from src.planner.consolidation import compute_ytd_tax_position, portfolio_ytd
from src.planner.loader import ParseError, load_portfolio
from src.planner.plan_review import available_usd
from src.planner.realized_reconciliation import reconcile_realized


def bundle(root):
    root.mkdir(parents=True, exist_ok=True)
    pos = root / '2026-09-04.positions.csv'
    pos.write_text('CurrencyPrimary,EndingCash,BaseCurrency,ReportDate,SettledCash\n'
                   'BASE_SUMMARY,107,USD,20260904,57\nUSD,100,USD,20260904,50\nCAD,10,USD,20260904,10\n'
                   'Symbol,Quantity,MarkPrice,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass,CurrencyPrimary,BaseCurrency,ReportDate\n'
                   'ETF,10,120,1200,900,20260201,20260101,STK,USD,USD,20260904\n')
    rea = root / '2026-09-04.realized_ytd.csv'
    with rea.open('w', newline='') as f:
        writer = csv.writer(f)
        writer.writerow(['Symbol', 'TradeID', 'TradeDate', 'Quantity', 'CostBasis', 'FifoPnlRealized', 'OpenDateTime', 'Open/CloseIndicator', 'RecordType', 'TaxCharacter', 'CurrencyPrimary', 'BaseCurrency', 'ReportDate', 'ActivitySchemaVersion'])
        for r in [
            ['ETF', 'statement-row-1', '20260301', '-2', '-250', '-30', '', 'C', 'Trade', ''],
            ['ETF', '', '20260301', '1', '200', '-100', '20260101', 'C', 'ClosedLot', 'ST'],
            # Broker LT overrides the raw acquisition date; no invented date.
            ['ETF', '', '20260301', '1', '50', '50', '20251201', 'C', 'ClosedLot*', 'LT'],
            ['ETF', '', '20260301', '1', '', '20', '', '', 'WashSale', 'ST'],
        ]:
            writer.writerow(r + ['USD', 'USD', '20260904', '1'])
        writer.writerow(['Symbol', 'Date/Time', 'Amount', 'Description', 'Type', 'CurrencyPrimary', 'BaseCurrency', 'ReportDate', 'TaxCharacter'])
        writer.writerow(['ETF', '20260302', '5', 'ETF Cash Dividend USD 0.5 per Share (Ordinary Dividend)', 'Dividends', 'USD', 'USD', '20260904', 'unknown'])
    raw = root / 'statement.csv'; raw.write_text('immutable raw fixture')
    prior = root / 'prior.csv'; prior.write_text('prior holding dates')
    report = dict(schema_version=1, base_currency='USD', report_date='2026-09-04', sale_count=1,
                  closed_lot_count=2, first_trade='2026-03-01', last_trade='2026-03-01',
                  lot_pnl='-50', wash_adjustments='20', trade_pnl='-30',
                  detail_short_term='-80', detail_long_term='50',
                  reported_short_term='-80', reported_long_term='60',
                  summary_only=[dict(symbol='EVENT', short_term='0', long_term='10')],
                  forex_pnl='7', dividend_cash='5',
                  cash_report={'BASE_SUMMARY': {'Broker Interest Paid and Received': '2'}},
                  files={k: dict(path=p.name, sha256=hashlib.sha256(p.read_bytes()).hexdigest())
                         for k,p in [('positions',pos),('realized',rea),('statement',raw),('holding_dates',prior)]})
    manifest = root / '2026-09-04.activity.json'
    manifest.write_text(json.dumps(report))
    return pos, rea, manifest, raw


def test_import_resolves_character_without_double_counting(tmp_path):
    pos, rea, _, _ = bundle(tmp_path)
    book = load_portfolio(pos, rea)
    assert not book.data_warnings
    assert book.lots[0].holding_period_date == date(2026, 1, 1)
    assert book.realized_trades[1].is_long_term()
    assert len(book.wash_adjustments) == 1
    assert book.dividends[0].tax_character == 'unknown'
    assert book.dividends[0].per_share == D('.5')
    detail = compute_ytd_tax_position(book.realized_trades, book.wash_adjustments)
    assert (detail.net_st, detail.net_lt) == (-80, 50)
    # All portfolio views must include broker summary-only event gains too.
    assert (portfolio_ytd(book).net_st, portfolio_ytd(book).net_lt) == (-80, 60)
    audit = reconcile_realized(rea)
    assert audit['tax_character_verified']
    assert audit['reported_short_term'] == -80  # Forex 7 excluded
    assert audit['summary_only'][0]['long_term'] == 10
    assert audit['dividend_cash'] == 5
    assert available_usd(book) == 50  # unsettled USD and CAD are not spendable USD
    from src.planner.dashboard_data import compute_dividend_view
    view = compute_dividend_view(book)
    assert view.ytd_total == 5  # interest must not inflate dividend yield
    assert view.projected_investment_income == view.projected_eoy + 2
    assert view.projected_qualified == 0


def test_missing_manifest_or_changed_evidence_blocks_loading(tmp_path):
    pos, rea, manifest, raw = bundle(tmp_path)
    paths = activity_inputs(rea)
    assert manifest in paths and raw in paths
    raw.write_text('changed statement')
    with pytest.raises(ParseError, match='evidence has changed'):
        load_portfolio(pos, rea)
    with pytest.raises(ValueError, match='evidence has changed'):
        load_activity(rea)
    manifest.unlink()
    with pytest.raises(ParseError, match='require.*manifest'):
        load_portfolio(pos, rea)


def test_invalid_explicit_character_cannot_fall_back_to_raw_dates(tmp_path):
    pos, rea, manifest, _ = bundle(tmp_path)
    rea.write_text(rea.read_text().replace('ClosedLot*,LT', 'ClosedLot*,UNKNOWN'))
    doc = json.loads(manifest.read_text())
    doc['files']['realized']['sha256'] = hashlib.sha256(rea.read_bytes()).hexdigest()
    manifest.write_text(json.dumps(doc))
    with pytest.raises(ParseError, match='explicit broker'):
        load_portfolio(pos, rea)


def test_generic_legacy_filename_does_not_read_csv_as_json(tmp_path):
    rea = tmp_path / 'realized.csv'; rea.write_text('Symbol,TradeID\n')
    assert load_activity(rea) is None


def test_changed_reported_totals_cannot_disagree_with_activity_bridge(tmp_path):
    pos, rea, manifest, _ = bundle(tmp_path)
    doc = json.loads(manifest.read_text()); doc['reported_short_term'] = '-800'
    manifest.write_text(json.dumps(doc))
    with pytest.raises(ParseError, match='reconciliation disagree'):
        load_portfolio(pos, rea)
    with pytest.raises(ValueError, match='reconciliation disagree'):
        load_activity(rea)


def test_legacy_manifest_symlink_cannot_move_evidence_to_another_config(tmp_path):
    config = tmp_path / 'config'
    pos, rea, manifest, raw = bundle(config / 'reports' / 'invented')
    external = tmp_path / 'external'
    external.mkdir()
    external_statement = external / raw.name
    raw.rename(external_statement)
    raw.symlink_to(external_statement)
    for path in (pos, rea, manifest.parent / 'prior.csv'):
        (external / path.name).symlink_to(path)
    external_manifest = external / manifest.name
    manifest.rename(external_manifest)
    manifest.symlink_to(external_manifest)
    with pytest.raises(ValueError, match='inside the shared config directory'):
        load_activity(rea)
    with pytest.raises(ParseError, match='inside the shared config directory'):
        load_portfolio(pos, rea)
