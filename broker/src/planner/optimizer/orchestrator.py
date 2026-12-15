"""Top-level orchestrator for the portfolio optimizer.

Composes the pipeline stages defined in `stages.py`:

    classify → require_swap_targets → compute_tax_position
            → compute_allocation_state → route_buys
            → build_problem → solve → assemble_plan → enforce_postconditions

Ref: Moehle et al. (2020) "Tax-Aware Portfolio Construction via Convex
Optimization" — two-stage pattern: fix direction, then solve.
"""

from dataclasses import replace

from .. import clock
from ..wash import symbols_with_recent_loss_sales
from .solver import build_and_solve
from .stages import (
    OptimizerInputs,
    assemble_plan,
    build_problem,
    classify,
    compute_allocation_state,
    compute_tax_position,
    enforce_postconditions,
    require_swap_targets,
    route_buys,
)
from .trade_plan import TradePlan
from .verify import freeze_evidence


def compute_optimal_actions(inputs: OptimizerInputs) -> TradePlan:
    """Compute optimal harvest/consolidation actions via MIP.

    Returns:
        TradePlan with proposed actions and impact estimates.
    """
    if inputs.composition_policy is None and inputs.config.composition_policy_path is not None:
        from .composition import configured_policy
        inputs = replace(inputs, composition_policy=configured_policy(inputs.config))
    # The retired uncalibrated bonus (simplification_value_per_symbol) is always 0;
    # the owner-stated position_hassle_usd is the per-position value. Every entry
    # point (transition plan, rebalance propose) reaches the solver through here.
    simplification_value = (
        inputs.simplification_value
        if inputs.simplification_value is not None
        else float(inputs.config.simplification_value_per_symbol
                   or inputs.config.position_hassle_usd)
    )

    classification = classify(inputs.portfolio, inputs.mapping, inputs.equivalents)
    minimal_lots = None
    if inputs.minimum_turnover:
        # A feasibility proposal: every classified tradable lot can supply
        # required rebalancing. No loss credit or consolidation reward.
        minimal_lots = tuple(sorted(
            (*classification.etf_all_lots, *classification.stk_loss_lots,
             *(lot for info in classification.symbol_infos.values() for lot in info.gaining_lots)),
            key=lambda lot: lot.idx))
        classification = replace(classification, etf_loss_lots=(),
                                 stk_loss_lots=(), symbol_infos={})
        simplification_value = 0.0
    elif inputs.allocation_only:
        # Retain ETF rebalance candidates, but remove voluntary harvesting
        # and individual-stock consolidation opportunities.
        classification = replace(classification, etf_loss_lots=(),
                                 stk_loss_lots=(), symbol_infos={})
        simplification_value = 0.0
    require_swap_targets(classification, inputs.equivalents)
    tax_position = compute_tax_position(inputs.portfolio, inputs.config, inputs.ytd)
    allocation = compute_allocation_state(
        inputs.portfolio, inputs.mapping, classification,
        inputs.target_allocation, inputs.config,
    )
    if minimal_lots is not None:
        allocation = replace(allocation, rebal_lots=minimal_lots)
    elif inputs.composition_policy is not None:
        # Balanced asset classes can still contain concentrated companies.
        # Keep every ETF eligible for a trim; C13 prevents double-selling loss lots.
        allocation = replace(allocation, rebal_lots=classification.etf_all_lots)
    # §1091's after-window: a loss realized in the last 30 days makes its
    # symbol unbuyable this run, whatever the solver would otherwise do.
    blocked = symbols_with_recent_loss_sales(
        inputs.portfolio.realized_trades, as_of=clock.today(),
    )
    routing = route_buys(classification, inputs.config, blocked=blocked)
    if inputs.benchmark_equity_buys_only:
        policy = inputs.composition_policy
        if policy is None:
            raise ValueError('A benchmark purchase comparison requires a composition policy')
        # Filter after wash screening and swap routing. Never introduce a buy
        # that was unavailable to the reference basket.
        routing = replace(routing, buy_symbols_list=tuple(
            (symbol, cls) for symbol, cls in routing.buy_symbols_list
            if symbol == policy.target_fund or policy.security_classes[symbol] == 'Bond'))
    if inputs.experiment_stock_trims:
        if inputs.minimum_turnover or inputs.composition_policy is None:
            raise ValueError('Stock trim comparison requires a tax-aware composition policy')
        direct = {row['ticker'] for row in inputs.composition_policy.direct_rows}
        trims = []
        for symbol, info in routing.eligible_symbols.items():
            if symbol in direct:
                candidates = [lot for lot in info.gaining_lots if lot.is_long_term and lot.market_value > 0]
                if candidates:
                    trims.append(min(candidates, key=lambda lot: (lot.pnl / lot.market_value, lot.idx)))
        # C17 bounds the sum of the trim and consolidation on each source
        # lot to its actual executable quantity. Consolidation still closes
        # the entire name and is the only path that earns the closing credit.
        allocation = replace(allocation, rebal_lots=(*allocation.rebal_lots, *trims))
    problem = build_problem(
        classification=classification,
        allocation=allocation,
        routing=routing,
        config=inputs.config,
        target_allocation=inputs.target_allocation,
        target_forward=inputs.target_forward,
        cash_available=inputs.portfolio.cash.usd_balance,
        simplification_value=simplification_value,
        drift_band=inputs.drift_band,
    )

    problem = replace(problem, joint_tax=inputs.joint_tax,
                      minimum_turnover=inputs.minimum_turnover,
                      minimum_options=inputs.minimum_options,
                      allocation_anchor=inputs.allocation_anchor,
                      required_exits=inputs.required_exits,
                      source_quantities={i: (lot.symbol, lot.quantity)
                                         for i, lot in enumerate(inputs.portfolio.lots)})
    if inputs.composition_policy is not None:
        from .composition import prepare
        problem = replace(problem, composition_model=prepare(inputs.composition_policy, inputs, problem))

    expected_income = (
        inputs.tax_engine.profile.expected_salary if inputs.tax_engine else 0.0
    )
    investment_income = (
        max(0.0, float(tax_position.starting_overall))
        + float(inputs.projected_dividends or 0.0)
    )
    result = build_and_solve(
        problem,
        inputs.portfolio.total_value,
        tax_position.starting_overall,
        tax_position.expected_future_gains,
        tax_engine=inputs.tax_engine,
        expected_income=expected_income,
        investment_income=investment_income,
    )

    plan = assemble_plan(
        result, classification, allocation,
        config=inputs.config,
        target_allocation=inputs.target_allocation,
        total_value=inputs.portfolio.total_value,
    )
    from .composition import _source

    context = {
        'evidence': freeze_evidence(problem), 'joint_tax': inputs.joint_tax,
        'blocked_buys': blocked, 'equivalents': inputs.equivalents,
        'expected_source_id': _source(inputs.portfolio), 'as_of': clock.today(),
    }
    plan = replace(plan, allocation_anchor=inputs.allocation_anchor or {},
                   allocation_before={c:float(v) for c,v in allocation.current.items()} if inputs.allocation_anchor else {},
                   sells=tuple(replace(s, lot_id=inputs.portfolio.lots[s.lot_idx].lot_id or None)
                               if 0 <= s.lot_idx < len(inputs.portfolio.lots) else s for s in plan.sells),
                   verification_context=context)
    enforce_postconditions(plan, blocked_buys=blocked, portfolio=inputs.portfolio, config=inputs.config)
    if problem.composition_model is not None:
        from .types import search_passed
        if not search_passed(plan.solver_status, getattr(plan, "diagnostics", None)):
            raise ValueError('Company-constrained optimizer did not establish a checked proposal within budget. ' + plan.solver_status + " " + plan.verification)
        from .composition import review
        plan = review(plan, inputs.portfolio, problem.composition_model)
    return plan
