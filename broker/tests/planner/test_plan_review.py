from dataclasses import replace
from datetime import date
from decimal import Decimal as D

import pytest

from src.planner.types import Cash, Portfolio, TaxLot
from src.planner.optimizer.trade_plan import TradePlan, SellAction
from src.planner.plan_review import review_plan, available_usd
from src.planner.prices import _Cache
from src.planner.ca_ledger import bank_before_year


def fixture():
    day = date.today()
    lot = TaxLot('VTI', D(100), D(8000), date(2020, 1, 1), D(100), date(2020, 1, 1), 'broker-123')
    book = Portfolio((lot,), Cash('USD', D(5000), (('USD', D(1000)), ('CAD', D(6000))), (('USD', D(1000)),)), (), (), day,
                      price_as_of=day.isoformat())
    plan = TradePlan((SellAction('VTI', 'US', 1000, 200, 0, 'sell', 10),), (), {'US': 9000, 'Cash': 6000},
                      0, 0, 0, 0, 200, 1, 'optimal', source_revision='source-hash', tax_scenarios={'provenance': 'fixture'})
    return plan, book


def test_review_contains_exact_lots_and_changes_id_with_inputs():
    plan, book = fixture()
    first = review_plan(plan, book, [])
    row = first['specific_lots'][0]
    assert row['broker_lot_id'] == 'broker-123'
    assert D(row['sold_us_basis']) == 800
    assert row['quantity'] == '10'
    assert not first['export_blockers']
    assert first['plan_id'] != review_plan(replace(plan, source_revision='new-income'), book, [])['plan_id']
    assert first['plan_id'] != review_plan(plan, replace(book, lots=(replace(book.lots[0], cost_basis=D(9000)),)), [])['plan_id']
    assert first['plan_id'] != review_plan(replace(plan, household_recommendation_id='b'*64), book, [])['plan_id']


def test_solver_plan_can_pass_execution_review_without_a_household_study():
    plan, book = fixture()
    review = review_plan(replace(plan, household_recommendation_id=''), book, [])
    assert review['export_blockers'] == []
    study = replace(plan, household_recommendation_id='optional-publication')
    assert any('household study' in message for message in review_plan(study, book, [])['export_blockers'])


def test_fractional_specific_lots_block_orders_even_with_unique_identity():
    plan, book = fixture()
    plan = replace(plan, sells=(replace(plan.sells[0], quantity=10.5),))
    book = replace(book, lots=(replace(book.lots[0], lot_id=None),))
    blockers = review_plan(plan, book, [])['export_blockers']
    assert any('fractional' in w for w in blockers)
    assert not any('ambiguous' in w for w in blockers)


def test_transferred_lot_can_be_matched_by_unique_date_quantity_and_basis():
    plan, book = fixture()
    book = replace(book, lots=(replace(book.lots[0], lot_id=None),))
    review = review_plan(plan, book, [])
    assert not review['export_blockers']
    assert review['specific_lots'][0]['matching_reference'] == 'acquisition_date_quantity_basis'
    ambiguous = replace(book, lots=(book.lots[0], book.lots[0]))
    assert any('ambiguous' in w for w in review_plan(plan, ambiguous, [])['export_blockers'])


def test_failed_assessment_and_unknown_dates_are_not_a_zero_trade_verdict():
    plan, book = fixture()
    result = review_plan(replace(plan, tax_scenarios={}, solver_status='infeasible'),
                         replace(book, price_as_of=None, export_date=None), [])
    assert len(result['export_blockers']) >= 4


def test_foreign_cash_cannot_settle_a_usd_stock_order():
    _, book = fixture()
    assert available_usd(replace(book, cash=replace(book.cash, settled_balances=()))) == 0
    assert available_usd(book) == D(1000)
    assert book.cash.amount == D(5000)


def test_partial_cache_refresh_does_not_refresh_other_quotes(tmp_path, monkeypatch):
    cache = _Cache('unused', 30)
    cache._path = tmp_path / 'cache.json'
    monkeypatch.setattr('src.planner.prices.time.time', lambda: 100)
    cache.save({'OLD': '100'})
    monkeypatch.setattr('src.planner.prices.time.time', lambda: 200)
    old, _ = cache.load()
    cache.update(old, {'NEW': '200'})
    hits, misses, _ = cache.check(['OLD', 'NEW'])
    assert hits == {'NEW': '200'}
    assert misses == ['OLD']


def test_assessed_year_is_not_debited_twice():
    class History:
        yearly = {2024: (D(6000), D(0)), 2025: (D(10000), D(0))}
        def net_for_year(self, year):
            return sum(self.yearly[year])
    assert bank_before_year(D(100000), History(), 2026, 2024) == D(95000)
    with pytest.raises(ValueError, match='assessment year'):
        bank_before_year(D(100000), History(), 2026, None)


def test_whole_share_buys_are_revalidated_and_post_allocation_matches_orders():
    from src.planner.config import SymbolMapping
    from src.planner.optimizer.trade_plan import BuyAction
    from src.planner.orders import compute_buy_orders, finalize_buy_orders
    from tests.planner.test_optimizer import _config
    plan, book = fixture()
    cfg = replace(_config(), buy_limit_buffer=D('.03'), min_cash_reserve=D(0))
    plan = replace(plan, sells=(), buys=(BuyAction('VTI', 'US', 1000),),
                   total_gains_realized=0, post_trade_allocation={'US': 11000, 'Cash': 4000})
    mapping = SymbolMapping({'VTI': {'US': D(1)}}, {}, True)
    orders = compute_buy_orders(plan, book, cfg)
    result = finalize_buy_orders(plan, book, orders, cfg, mapping, {'US': D(1)})
    from src.planner.optimizer.verify import check_receipt_binding
    receipt = result.verification_receipt
    assert result.transaction_cost == float(receipt['booking']['transaction_cost'])
    assert result.post_trade_allocation == {k: float(v) for k, v in receipt['allocation'].items()}
    check_receipt_binding(result, book, orders)
    changed = dict(result.post_trade_allocation, Cash=result.post_trade_allocation['Cash'] + .01)
    with pytest.raises(ValueError, match='stale'):
        check_receipt_binding(replace(result, post_trade_allocation=changed), book, orders)
    assert [b.quantity for b in result.buys] == [o.shares for o in orders]
    invested = sum(float(o.price * o.shares) for o in orders)
    assert result.post_trade_allocation['US'] == 10000 + invested
    assert sum(result.post_trade_allocation.values()) == pytest.approx(float(book.total_value) - result.transaction_cost)
    assert sum(o.limit_price * o.shares + max(cfg.min_commission, cfg.commission_per_share * o.shares) for o in orders) <= book.cash.usd_balance


def test_originating_order_is_not_a_persistent_broker_lot_id():
    plan, book = fixture()
    book = replace(book, lots=(replace(book.lots[0], originating_reference=True),))
    row = review_plan(plan, book, [])['specific_lots'][0]
    assert row['broker_lot_id'] is None
    assert row['originating_reference'] == 'broker-123'
    assert row['matching_reference'] == 'origin_date_quantity_basis'
