"""End-to-end pretrade on the development gate's invented installation."""
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace

import pytest
from src.planner import pretrade


def test_demo_export_runs_both_stages_and_the_combined_basket_on_native_books():
    """The development gate supplies an invented plan and the pinned Rust executable."""
    from datetime import date
    from decimal import Decimal as D
    import os
    from src.planner.optimizer.trade_plan import BuyAction, SellAction, TradePlan
    from src.planner.optimizer.types import BuyOrder
    from src.planner.orders import _aggregate_sells_from_plan

    if os.environ.get('MERRILLFRONT_MODE') != 'demo' or not os.environ.get('MERRILLFRONT_NATIVE_EVALUATION'):
        pytest.skip('Requires the synthetic demo installation')
    demo = json.loads(Path(os.environ['MERRILLFRONT_NATIVE_EVALUATION']).read_text())
    source = demo['opening_accounting_source']
    opening = json.loads(Path(demo['current_holdings']['path']).read_text())
    holding, = opening['lots']
    lot = SimpleNamespace(symbol=holding['symbol'], holding_period_date=date.fromisoformat(holding['acquired']),
                          quantity=D(str(holding['quantity'])), market_value=D(str(holding['value_usd'])),
                          cost_basis=D(str(holding['basis_usd'])))
    portfolio = SimpleNamespace(lots=[lot], price_as_of=opening['as_of'],
                                cash=SimpleNamespace(usd_balance=opening['cash_usd']))
    fx = opening['cad_per_usd']
    model = SimpleNamespace(fx=fx, ca_gain_per_lot=[holding['value_usd'] * fx - holding['basis_cad']])
    cfg = SimpleNamespace(facts=SimpleNamespace(account=opening['account'], plan_path=source['plan']['path']),
                          min_commission=D(0), commission_per_share=D(0), estimated_spread_pct=D(0))
    plan = TradePlan((SellAction(lot.symbol, 'US', 900., -100., 0, 'sell', 10.),),
                     (BuyAction('VGSH', 'Bonds', 50., quantity=1),), {}, 0, 0, 0, 100, 0, 0, 'optimal')
    orders = [BuyOrder('VGSH', 'Bonds', 1, D(50), D(50), D(50), opening['as_of'])]
    sells = _aggregate_sells_from_plan(plan, portfolio)
    args = (portfolio, cfg, model, plan, orders, sells, True, {'plan_id': 'demo'}, source['evidence']['path'])
    request, receipt = pretrade.assess_export(*args)
    assert hashlib.sha256(request).hexdigest() == receipt['request_sha256']
    stages = {row['id']: row['audit']['opening'] for row in receipt['candidates']}
    assert {key: D(audit['cash_balance_usd']) for key, audit in stages.items()} == {
        'hold': 100, 'sales': 1000, 'purchases': 50, 'combined': 950}
    assert D(stages['sales']['opening_sales'][0]['line']['exact_quantity']) == 10
    assert stages['purchases']['opening_purchases'][0]['quantity'] == 1
    assert receipt['execution_authority'] is False
    # Another cent violates the source's minimum cash on purchases alone.
    # Proceeds in the combined arm must not conceal the refusal.
    cfg.min_commission = D('0.01')
    with pytest.raises(ValueError, match='purchases refused'):
        pretrade.assess_export(*args)
