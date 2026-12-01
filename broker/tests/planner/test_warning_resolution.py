from dataclasses import replace
from datetime import date
from decimal import Decimal as D
from types import SimpleNamespace

import cvxpy as cp
import pytest

from src.planner.loader import ParseError
from src.planner.realized_reconciliation import reconcile_realized
from src.planner.optimizer.constraints import _c17_executable_quantities
from src.planner.optimizer.helpers import _extract_fractional_actions
from src.planner.optimizer.types import OptLot


def optlot(idx=0, qty='10.5', symbol='ETF'):
    return OptLot(idx, symbol, D(qty), D(qty)*100, D(qty)*10, True,
                  'US', True, None, False, None)


def problem(lot, other_qty='3'):
    v = SimpleNamespace(rebal=cp.Variable(1, nonneg=True), sell=None, harvest=None)
    d = SimpleNamespace(source_quantities={0: (lot.symbol, lot.quantity), 1: (lot.symbol, D(other_qty))},
                        etf_loss_lots=[], stk_loss_lots=[], etf_rebal_lots=[lot], symbols_list=[])
    return v, d


def test_partial_rebalance_is_solved_in_whole_shares():
    v, d = problem(optlot())
    q = float(d.etf_rebal_lots[0].quantity)*v.rebal[0]
    p = cp.Problem(cp.Maximize(q), _c17_executable_quantities(v, d) + [q <= 2.75])
    p.solve(solver='SCIP')
    assert p.status == 'optimal'
    assert q.value == pytest.approx(2)


def test_fractional_full_exit_requires_every_source_lot():
    lot = optlot()
    v, d = problem(lot)
    d.source_quantities.pop(1)
    q = float(lot.quantity)*v.rebal[0]
    p = cp.Problem(cp.Maximize(q), _c17_executable_quantities(v, d) + [v.rebal <= 1])
    p.solve(solver='SCIP')
    assert q.value == pytest.approx(10.5)
    # A retained source lot rules out the fractional exit.
    v, d = problem(lot)
    q = float(lot.quantity)*v.rebal[0]
    p = cp.Problem(cp.Maximize(q), _c17_executable_quantities(v, d) + [v.rebal <= 1])
    p.solve(solver='SCIP')
    assert q.value == pytest.approx(10)


def test_solver_tolerance_does_not_create_fractional_order():
    lot = optlot(qty='100')
    var = cp.Variable(1)
    var.value = [0.0399999999]
    actions = _extract_fractional_actions(var, [lot], 'sell')
    assert actions[0].quantity == 4
    assert actions[0].market_value == 400


def test_nontradable_right_needs_no_quote_and_cannot_be_sold(monkeypatch):
    from src.planner import prices
    from src.planner.optimizer.classify import classify_lots
    from src.planner.config import Equivalents, SymbolMapping
    from src.planner.types import Cash, Portfolio, TaxLot
    today = date.today()
    right = TaxLot('HOLX.CVR', D(10), D('.10'), today, D('.01'), today)
    stock = replace(right, symbol='VTI', market_price=D(100))
    book = Portfolio((right, stock), Cash('USD', D(0)), (), (), today)
    seen = []
    monkeypatch.setattr(prices, 'fetch_prices', lambda symbols, **kw: (seen.extend(symbols) or {'VTI': D(101)}))
    monkeypatch.setattr(prices._price_cache, 'load', lambda: ({'VTI': ['101', today.isoformat()]}, 0))
    refreshed = prices.refresh_portfolio_prices(book)
    assert seen == ['VTI']
    assert refreshed.lots[0].market_price == D('.01')
    assert refreshed.price_as_of == today.isoformat()
    assert not refreshed.data_warnings
    mapping = SymbolMapping({'VTI': {'US': D(1)}, 'HOLX.CVR': {'US': D(1)}}, {}, True)
    classified = classify_lots(refreshed, mapping, Equivalents({}))
    assert 'HOLX.CVR' not in classified[2]


def write_trades(tmp_path, duplicate=False):
    p = tmp_path / '2026-09-03.realized_ytd.csv'
    parent = 'ETF,1,20260301,-10,C,-80,,\n'
    p.write_text('Symbol,TradeID,TradeDate,Quantity,Open/CloseIndicator,FifoPnlRealized,OpenDateTime,HoldingPeriodDateTime\n'
                 + parent + 'ETF,,20260301,10,C,-100,20250101,20240101\n'
                 + 'ETF,2,20260302,10,O,30,20260302,\n'
                 + (parent if duplicate else '')
                 + 'Symbol,Description,Date/Time,Amount,Type\nETF,dividend,20260304,5,Dividends\n')
    return p


def test_parent_lot_bridge_counts_each_sale_once(tmp_path):
    report = reconcile_realized(write_trades(tmp_path))
    assert report['sale_count'] == report['closed_lot_count'] == 1
    assert report['lot_pnl'] == -100
    assert report['closing_adjustments'] == 20
    assert report['opening_adjustments'] == 30
    assert report['parent_pnl'] == -50
    assert report['dividend_cash'] == 5
    assert report['date_based_lt'] == -100
    # Matching arithmetic is not evidence of tax character on adjustments.
    assert not report['tax_character_verified']


def test_duplicate_parents_fail_instead_of_double_counting(tmp_path):
    with pytest.raises(ParseError, match='Duplicate TradeID'):
        reconcile_realized(write_trades(tmp_path, duplicate=True))


def test_account_metadata_is_separate_from_trade_and_dividend_rows(tmp_path):
    p = write_trades(tmp_path)
    text = p.read_text()
    account = 'AccountId,BaseCurrency\nfixture,USD\n'
    p.write_text(account + text.replace('Symbol,Description', account + 'Symbol,Description'))
    report = reconcile_realized(p)
    assert report['parent_pnl'] == -50
    assert report['dividend_cash'] == 5


def test_currency_metadata_and_originating_ids_are_ingested(tmp_path):
    from src.planner.loader import load_portfolio
    p = tmp_path / '2026-09-03.positions.csv'
    p.write_text('AccountId,BaseCurrency\nfixture,USD\n'
                 'CurrencyPrimary,EndingCash\nUSD,100\n'
                 'Symbol,Quantity,MarkPrice,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,CurrencyPrimary,OriginatingTransactionID\n'
                 'ETF,10,100,1000,800,20250101,,USD,source-123\n')
    r = write_trades(tmp_path)
    # Same metadata plus currency on every trade/payment row.
    import csv, io
    out = io.StringIO()
    writer = csv.writer(out)
    writer.writerows([['AccountId', 'BaseCurrency'], ['fixture', 'USD']])
    is_trade = True
    for row in csv.reader(r.open()):
        if row[0] == 'Symbol':
            is_trade = 'TradeID' in row
        extra = ['CostBasis' if row[0] == 'Symbol' else '1000'] if is_trade else []
        writer.writerow(row + extra + ['CurrencyPrimary' if row[0] == 'Symbol' else 'USD'])
    r.write_text(out.getvalue())
    book = load_portfolio(p, r)
    assert book.lots[0].lot_id == 'source-123'
    assert book.lots[0].holding_period_date == date(2025, 1, 1)
    assert not book.data_warnings


def test_headline_never_reports_backcast_as_account_performance():
    from tests.planner.test_plan_review import fixture
    from src.planner.views import format_portfolio
    _, book = fixture()
    result = format_portfolio(book, {'ytd': 1234, '1w': 1000}, 'today')
    assert result['changes'] == {}
