"""Pipeline stages for the optimizer orchestrator.

Each stage is a pure function that takes the upstream context and returns a
frozen dataclass. The orchestrator composes these into the end-to-end pipeline:

    classify → require_swap_targets → compute_tax_position
            → compute_allocation_state → route_buys
            → build_problem → solve → assemble_plan → enforce_postconditions

Stage outputs are frozen so downstream stages cannot mutate upstream state.
"""

from __future__ import annotations

import logging
from collections.abc import Mapping
from dataclasses import dataclass
from .. import clock
from decimal import Decimal

from ..allocation import compute_allocation_view
from ..config import Config, Equivalents, SymbolMapping
from ..consolidation import YtdTaxPosition, portfolio_ytd
from ..tax_engine import TaxEngine
from ..types import Portfolio
from .joint_tax import JointTaxModel
from .cashflow_reserve import compute_cashflow_bond_reserve
from .classify import classify_lots, partition_symbols_by_lt
from .direction import BuyDirection, compute_buy_directions
from .errors import MissingSwapTargetError, PostconditionViolation
from .solver import filter_rebal_lots
from .trade_plan import (
    BuyAction,
    SellAction,
    TradePlan,
    compute_post_trade_allocation,
)
from .types import OptLot, OptimizerResult, ProblemData, SymbolInfo
from .validate import validate_plan
from .composition import CompositionPolicy

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Pipeline inputs
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class OptimizerInputs:
    """Everything `compute_optimal_actions` needs, bundled into one value.

    Optional fields fall back to portfolio/config-derived defaults inside
    the orchestrator. Routes/CLI build one of these once; tests pin
    individual fields with fixture builders.
    """

    portfolio: Portfolio
    mapping: SymbolMapping
    equivalents: Equivalents
    config: Config
    target_allocation: dict[str, Decimal]
    target_forward: dict[str, Decimal] | None = None
    tax_engine: TaxEngine | None = None
    drift_band: float = 0.05
    # Falls back to config.simplification_value_per_symbol when None.
    simplification_value: float | None = None
    # Falls back to compute_ytd_tax_position(portfolio.realized_trades) when None.
    ytd: YtdTaxPosition | None = None
    # Expected dividend income this year (USD). With YTD realized gains it
    # forms the investment-income side of MAGI for the NIIT test in
    # TaxEngine.optimizer_rates. None = unknown = 0 (salary-only MAGI).
    projected_dividends: float | None = None
    joint_tax: JointTaxModel | None = None
    allocation_only: bool = False
    # Frozen USD limits on managed equity and excluded source lots.
    equity_range: tuple[Decimal, Decimal] | None = None
    realization_range_usd: tuple[Decimal, Decimal] | None = None
    blocked_sales: frozenset[int] = frozenset()
    required_exits: frozenset[str] = frozenset()
    # Dollar exposures chosen by the allocation reference. Household risk
    # proposals may change holdings, never silently change this allocation.
    allocation_anchor: dict[str, float] | None = None
    composition_policy: CompositionPolicy | None = None
    benchmark_equity_buys_only: bool = False
    experiment_stock_trims: bool = False


# ---------------------------------------------------------------------------
# Stage outputs
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Classification:
    """Lots split by ETF/stock and gain/loss, plus per-symbol summaries."""

    etf_loss_lots: tuple[OptLot, ...]
    stk_loss_lots: tuple[OptLot, ...]
    symbol_infos: Mapping[str, SymbolInfo]
    etf_all_lots: tuple[OptLot, ...]
    mapping: SymbolMapping | None = None


@dataclass(frozen=True)
class TaxPosition:
    """Pre-trade tax state used by the solver objective."""

    starting_overall: Decimal
    expected_future_gains: Decimal


@dataclass(frozen=True)
class AllocationState:
    """Current allocation, rebalance candidates, and bond reserve floor."""

    current: Mapping[str, Decimal]
    cashflow_bond_floor: float
    rebal_lots: tuple[OptLot, ...]


@dataclass(frozen=True)
class BuyRouting:
    """Per-symbol buy directions (Moehle Stage 1) and eligible-now symbols."""

    directions: Mapping[str, BuyDirection]
    buy_symbols_list: tuple[tuple[str, str], ...]
    eligible_symbols: Mapping[str, SymbolInfo]


# ---------------------------------------------------------------------------
# Stages
# ---------------------------------------------------------------------------


def composition_funds(inputs: OptimizerInputs) -> frozenset[str]:
    """A documented fund can be trimmed even without a harvest partner."""
    policy = inputs.composition_policy
    if policy is None:
        return frozenset()
    direct = {row['ticker'] for row in policy.direct_rows}
    return frozenset(policy.bundle.get('snapshots', {})).union(inputs.config.eligible_funds) - direct


def classify(
    portfolio: Portfolio,
    mapping: SymbolMapping,
    equivalents: Equivalents,
    funds: frozenset[str] = frozenset(),
) -> Classification:
    """Classify lots into ETF losses, stock losses, and symbol summaries."""
    etf_loss, stk_loss, symbol_infos, etf_all = classify_lots(
        portfolio, mapping, equivalents, funds=funds,
    )
    return Classification(
        etf_loss_lots=tuple(etf_loss),
        stk_loss_lots=tuple(stk_loss),
        symbol_infos=symbol_infos,
        etf_all_lots=tuple(etf_all),
        mapping=mapping,
    )


def require_swap_targets(
    classification: Classification,
    equivalents: Equivalents,
) -> None:
    """Fail fast when an eligible fund has losses but no wash-safe swap target.

    Without a swap target, harvesting that loss would create a wash sale
    (sell at a loss, buy back the same fund). Surface this as an actionable
    config error rather than letting the solver produce an unsafe plan.
    """
    for lot in classification.etf_loss_lots:
        if (
            lot.symbol in equivalents.all_symbols
            and equivalents.get_swap_target(lot.symbol) is None
        ):
            raise MissingSwapTargetError(lot.symbol)


def compute_tax_position(
    portfolio: Portfolio,
    config: Config,
    ytd: YtdTaxPosition | None = None,
) -> TaxPosition:
    """Compute pre-trade tax state from YTD realized trades and cash needs."""
    if ytd is None:
        ytd = portfolio_ytd(portfolio, config.facts)
    starting_overall = (
        ytd.net_st + ytd.net_lt
        - config.loss_carryforward_st
        - config.loss_carryforward_lt
    )
    # Use existing cash and dated inflows first. Past expenses have already
    # affected the book and must not reserve the loss bank again.
    cash = max(Decimal(0), portfolio.cash.usd_balance - config.min_cash_reserve)
    sales_needed = Decimal(0)
    flows = [(n.target_date, 0, n.amount) for n in config.expected_cash_inflows]
    flows += [(n.target_date, 1, -n.amount) for n in config.future_cash_needs]
    for when, _, amount in sorted(flows):
        if when < clock.today():
            continue
        cash += amount
        if cash < 0:
            sales_needed -= cash
            cash = Decimal(0)
    expected_future_gains = sales_needed * portfolio.gain_ratio
    return TaxPosition(
        starting_overall=starting_overall,
        expected_future_gains=expected_future_gains,
    )


def compute_allocation_state(
    portfolio: Portfolio,
    mapping: SymbolMapping,
    classification: Classification,
    target_allocation: dict[str, Decimal],
    config: Config,
) -> AllocationState:
    """Build current allocation, rebalance candidates, and cash-flow bond floor."""
    alloc_view = compute_allocation_view(portfolio, mapping, target_allocation)
    allocation = {cls: row.actual_dollars for cls, row in alloc_view.items() if cls != "Cash"}

    total_value = portfolio.total_value
    rebal_lots = filter_rebal_lots(
        list(classification.etf_all_lots),
        allocation,
        target_allocation,
        total_value,
    )

    cashflow_bond_floor = 0.0
    if config.bond_target_is_floor:
        cashflow_bond_floor = (
            float(target_allocation.get("Bonds", Decimal("0")))
            * float(total_value)
        )
    if config.future_cash_needs:
        bond_reserve = compute_cashflow_bond_reserve(
            outflows=config.future_cash_needs,
            inflows=config.expected_cash_inflows,
            as_of=clock.today(),
            horizon_months=config.cashflow_reserve_horizon_months,
        )
        if bond_reserve > 0:
            bond_target = (
                float(target_allocation.get("Bonds", Decimal("0")))
                * float(total_value)
            )
            cashflow_bond_floor = max(
                cashflow_bond_floor, bond_target + float(bond_reserve))
            logger.info(
                "Cash flow reserve $%,.0f — bond floor set to $%,.0f "
                "(target $%,.0f + reserve).",
                float(bond_reserve), cashflow_bond_floor, bond_target,
            )

    return AllocationState(
        current=allocation,
        cashflow_bond_floor=cashflow_bond_floor,
        rebal_lots=tuple(rebal_lots),
    )


def route_buys(
    classification: Classification,
    config: Config,
    blocked: frozenset[str] = frozenset(),
) -> BuyRouting:
    """Resolve per-symbol buy directions (Moehle Stage 1) and eligible symbols.

    ``blocked`` holds symbols sold at a loss inside the trailing wash
    window (wash.symbols_with_recent_loss_sales); they cannot be bought.
    """
    eligible_symbols, _deferred = partition_symbols_by_lt(
        dict(classification.symbol_infos),
    )
    directions = compute_buy_directions(
        list(classification.etf_loss_lots),
        list(classification.etf_all_lots),
        config.eligible_funds,
        blocked=blocked,
        mapping=classification.mapping,
        allowed_swap_funds=config.allowed_swap_funds,
    )
    buy_symbols_list = tuple(
        (d.symbol, d.asset_class) for d in directions.values() if d.can_buy
    )
    return BuyRouting(
        directions=directions,
        buy_symbols_list=buy_symbols_list,
        eligible_symbols=eligible_symbols,
    )


def build_problem(
    classification: Classification,
    allocation: AllocationState,
    routing: BuyRouting,
    config: Config,
    target_allocation: dict[str, Decimal],
    target_forward: dict[str, Decimal] | None,
    cash_available: Decimal,
    simplification_value: float,
    drift_band: float,
) -> ProblemData:
    """Bundle stage outputs into the solver's ProblemData."""
    return ProblemData.build(
        buy_exposures={symbol: classification.mapping.get_exposure(symbol)
                       for symbol, _ in routing.buy_symbols_list} if classification.mapping else {},
        etf_loss_lots=list(classification.etf_loss_lots),
        stk_loss_lots=list(classification.stk_loss_lots),
        symbol_infos=dict(routing.eligible_symbols),
        allocation=dict(allocation.current),
        target_pct=target_allocation,
        config=config,
        cash_available=cash_available,
        simplification_value=simplification_value,
        drift_band=drift_band,
        etf_rebal_lots=list(allocation.rebal_lots),
        cashflow_bond_floor=allocation.cashflow_bond_floor,
        buy_symbols_list=list(routing.buy_symbols_list),
        target_forward_pct=target_forward,
        held_symbols=frozenset(
            {lot.symbol for lot in classification.etf_all_lots}
            | set(classification.symbol_infos)
        ),
    )


def assemble_plan(
    result: OptimizerResult,
    classification: Classification,
    allocation: AllocationState,
    config: Config | None = None,
    target_allocation: Mapping[str, Decimal] | None = None,
    total_value: Decimal | None = None,
) -> TradePlan:
    """Convert the solver's OptimizerResult into a TradePlan ready for validation.

    Tags sells as "consolidate" when the symbol is being fully eliminated.
    Buy direction routing (handled upstream in route_buys) ensures the
    correct wash-safe symbol is chosen per asset class.

    When config (with CMA), target_allocation, and total_value are given,
    the plan also reports annualized tracking error vs target before and
    after the trades.
    """
    lot_class: dict[int, str] = {lot.idx: lot.asset_class for lot in classification.etf_all_lots}
    for lot in (*classification.stk_loss_lots, *allocation.rebal_lots):
        lot_class[lot.idx] = lot.asset_class
    consolidated = set(result.consolidations)

    sells: list[SellAction] = []
    for action in (
        list(result.etf_sells)
        + list(result.etf_rebal_sells)
        + list(result.stock_harvests)
    ):
        act = "consolidate" if action.symbol in consolidated else action.action
        sells.append(SellAction(
            symbol=action.symbol,
            asset_class=lot_class.get(action.lot_idx, "US"),
            market_value=float(action.market_value),
            pnl=float(action.pnl),
            lot_idx=action.lot_idx,
            action=act,
            quantity=float(action.quantity),
            exposure=tuple(classification.mapping.get_exposure(action.symbol).items()) if classification.mapping else (),
        ))

    # Consolidation gain lots. consol[s]=1 means "sell EVERY lot of s and
    # fold it into ETFs". The symbol's loss lots already arrived above via
    # stock_harvests (C4 forces harvest[i]=1 for all of them when consol=1)
    # and were retagged "consolidate" — do NOT re-emit those. Its gain lots
    # have no lot-level decision variable, so they must be emitted here from
    # SymbolInfo.gaining_lots. Omitting them was the phantom-consolidation
    # bug: C6 charged the symbol's full unrealized gain against Schedule-D
    # free room while the plan carried no order that realized it.
    for symbol in result.consolidations:
        for lot in classification.symbol_infos[symbol].gaining_lots:
            sells.append(SellAction(
                symbol=lot.symbol,
                asset_class=lot.asset_class,
                market_value=float(lot.market_value),
                pnl=float(lot.pnl),
                lot_idx=lot.idx,  # OptLot.idx indexes portfolio.lots
                action="consolidate",
                quantity=float(lot.quantity),
                exposure=lot.exposure,
            ))

    buys = [
        BuyAction(
            symbol=result.buy_symbols[cls],
            asset_class=cls,
            dollars=float(dollars),
        )
        for cls, dollars in result.buys.items()
        if float(dollars) > 0 and cls in result.buy_symbols
    ]

    if result.symbol_buys:
        buys = [BuyAction(symbol, max(weights, key=weights.get), float(dollars), tuple(weights.items()))
                for symbol, dollars in result.symbol_buys.items()
                for weights in [(classification.mapping.get_exposure(symbol) if classification.mapping
                                 else {next(c for c, sym in result.buy_symbols.items() if sym == symbol): Decimal(1)})]]

    post_alloc = compute_post_trade_allocation(
        {cls: float(v) for cls, v in allocation.current.items()},
        sells,
        buys,
    )

    if total_value is not None:
        post_alloc["Cash"] = float(total_value) - sum(post_alloc.values()) - float(result.transaction_cost)
    te_pre = te_post = None
    if (config is not None and config.cma is not None
            and target_allocation is not None and total_value):
        V = float(total_value)

        def _te(alloc: Mapping[str, float]) -> float:
            devs = {
                cls: (float(alloc.get(cls, 0.0))
                      - float(target_allocation.get(cls, 0)) * V) / V
                for cls in set(alloc) | set(target_allocation)
            }
            return config.cma.active_risk(devs)

        te_pre = _te({c: float(x) for c, x in allocation.current.items()})
        te_post = _te(post_alloc)

    return TradePlan(
        sells=tuple(sells),
        buys=tuple(buys),
        post_trade_allocation=post_alloc,
        cashflow_bond_floor=allocation.cashflow_bond_floor,
        net_benefit=float(result.net_benefit),
        tax_alpha=float(result.tax_alpha),
        total_losses_harvested=float(result.total_losses_harvested),
        total_gains_realized=float(result.total_gains_realized),
        transaction_cost=float(result.transaction_cost),
        solver_status=result.solver_status,
        verification=result.verification,
        diagnostics=result.diagnostics,
        simplification_value=float(result.simplification_value),
        tracking_error_pre=te_pre,
        tracking_error_post=te_post,
    )


def enforce_postconditions(
    plan: TradePlan, blocked_buys: frozenset[str] = frozenset(),
    portfolio: Portfolio | None = None, config: Config | None = None,
) -> None:
    """Run the validator and raise if any safety invariant is violated."""
    violations = validate_plan(plan, blocked_buys=blocked_buys, portfolio=portfolio, config=config)
    if violations:
        raise PostconditionViolation(tuple(violations))
