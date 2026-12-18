from dataclasses import replace
from datetime import date
from decimal import Decimal as D


def test_nontradable_right_needs_no_quote(monkeypatch):
    from src.planner import prices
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


def write_trades(tmp_path, duplicate=False):
    p = tmp_path / '2026-09-03.realized_ytd.csv'
    parent = 'ETF,1,20260301,-10,C,-80,,\n'
    p.write_text('Symbol,TradeID,TradeDate,Quantity,Open/CloseIndicator,FifoPnlRealized,OpenDateTime,HoldingPeriodDateTime\n'
                 + parent + 'ETF,,20260301,10,C,-100,20250101,20240101\n'
                 + 'ETF,2,20260302,10,O,30,20260302,\n'
                 + (parent if duplicate else '')
                 + 'Symbol,Description,Date/Time,Amount,Type\nETF,dividend,20260304,5,Dividends\n')
    return p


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
