"""An invented VT-style case for the rebalancing rule: funds, holdings, prices and basis are all made up.

Companies are matched by their shared identifiers. No live sources or network calls.
"""
from datetime import date
from decimal import Decimal as D
import json
from pathlib import Path

from src.planner.config import Config, Equivalents, RebalanceRule, SymbolMapping
from src.planner.merrillfront_trades import module
from src.planner.optimizer import CompositionPolicy, OptimizerInputs
from src.planner.types import Cash, Portfolio, TaxLot

DAY = date(2026, 10, 28)
BOND = 'INVENTED_BOND'


def fixture(destination, binary, *, changed_identifier=False):
    """With `changed_identifier`, the first company loses its CUSIP in INVENTED_A, so that stock cannot be matched."""
    module('composition')
    from tools.facts.compositions import Store
    source = dict(provider='vanguard', page='https://example.invalid/invented', url='https://example.invalid/invented.json',
                  min_published_weight=1, max_turnover=.9)
    symbols = ('VT', 'INVENTED_A', 'INVENTED_B')
    store = Store(destination, dict(schema_version=1, sources={s: source for s in symbols},
        policy=dict(max_checked_age_days=7, retry_after_days=1, max_holdings_age_days={'vanguard': 40})))
    for symbol, weights in [('VT', (50, 50)), ('INVENTED_A', (100, 0)), ('INVENTED_B', (0, 100))]:
        rows = [dict(holdingName='Invented Cedar', ticker='CEDAR', cusip='123456101'),
                dict(holdingName='Invented Elm', ticker='ELM', cusip='654321101')]
        if changed_identifier and symbol == 'INVENTED_A':
            rows[0]['cusip'] = ''
        raw = json.dumps({'latestEffectiveDate': DAY.isoformat(), DAY.isoformat(): {'equity': [
            dict(row, percentOfFunds=w, marketValue=10 * w)
            for row, w in zip(rows, weights) if w]}}).encode()
        store.ingest(symbol, raw, DAY)
    lots = tuple(TaxLot(s, D(q), D(b), date(2023, 1, 1), D(10), date(2023, 1, 1))
        for s, q, b in [('INVENTED_A', 80, 400), ('INVENTED_B', 20, 100), ('VT', 1, 8), ('CEDAR', 10, 50)])
    portfolio = Portfolio(lots, Cash('USD', D(100)), (), (), DAY)
    mapping = SymbolMapping(_mappings={**{s: {'US': D(1)} for s in (*symbols, 'CEDAR')}, BOND: {'Bonds': D(1)}},
                            _default={'US': D(1)}, _strict=True)
    config = Config(eligible_funds=list(symbols),
        tolerance=D('.01'),
        max_data_staleness_days=2, buy_limit_buffer=D('0'), commission_per_share=D('.0035'),
        min_commission=D('.35'), estimated_spread_pct=D('0'), min_cash_reserve=D(100), loss_carryforward_st=D(0),
        loss_carryforward_lt=D(0),
        rule=RebalanceRule(D('.85'), D('.88'), D('.9'), D('.95'), D('.05'), D('.5'), D('.002'), D(5), BOND))
    policy = CompositionPolicy(bundle=store.freeze(list(symbols), DAY),
        direct_rows=[dict(ticker='CEDAR', name='Invented Cedar', cusip='123456101')],
        allocation=dict(equity='.9', bond='0', reit='0', cash='.1'),
        security_classes={**{s: 'Equity' for s in (*symbols, 'CEDAR')}, BOND: 'Bond'},
        binary=Path(binary), today=DAY, max_company_drift_weight='.05',
        target_basis='published_stock_only_v1', identity_basis='identifiers_only_v1')
    return OptimizerInputs(portfolio, mapping, Equivalents(_pairs={'INVENTED_A': 'INVENTED_B', 'INVENTED_B': 'INVENTED_A'}),
        config, composition_policy=policy)
