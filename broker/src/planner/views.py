"""Portfolio summaries and order calculations for planning and export."""

from .plan_review import review_plan
from .realized_reconciliation import RealizedReconciliation
import logging
from datetime import date, datetime, timedelta
from decimal import Decimal
from . import clock
from .allocation import compute_allocation_view
from .canadian_tax import _get_fx_rate, compute_canadian_gains
from .config import Equivalents
from .constants import DEFAULT_USD_CAD_RATE, IRS_LOSS_DEDUCTION_LIMIT_FLOAT
from .consolidation import portfolio_ytd
from .optimizer.trade_plan import TradePlan, SellAction, BuyAction
from .optimizer.types import BuyOrder
from .prices import fetch_fx_rates, fetch_split_factors
from .tax import estimate_annual_tax

logger = logging.getLogger(__name__)

from typing import NamedTuple, TypedDict


WASH_SALE_WINDOW_DAYS = 30


class SellAgg(NamedTuple):
    """Aggregated sell data for one symbol."""
    quantity: float
    market_value: float
    pnl: float
    is_full_liquidation: bool
    warnings: tuple[str, ...] = ()


class PortfolioView(TypedDict):
    """Return type for format_portfolio."""
    total_value: float
    changes: dict[str, float]
    cash: float
    foreign_cash: dict[str, float]
    last_refresh: str

    price_as_of: str | None
    export_date: str | None
    data_warnings: list[str]
    changes_label: str
    ytd_activity: RealizedReconciliation | None
    non_tradable_holdings: list[str]


class AllocationRowView(TypedDict):
    """Return type for each row in format_allocation."""
    asset_class: str
    actual_pct: float
    target_pct: float
    diff_pct: float
    actual_dollars: float
    target_dollars: float
    diff_dollars: float


class LiquidationView(TypedDict):
    """What selling the entire book today would mean, on both ledgers.

    The same positions carry two unrealized-gain measures — USD lot
    basis (US) vs CAD ACB pools with deemed 2022 FMV bases (Canada) —
    and the estimated bill runs the full cross-border combine (US tax +
    CA top-up net of FTC) with the CRA loss bank applied. Approximate by
    design: same-year single-shot sale, current prices and FX.
    """
    unrealized_us_st: float       # USD, net, held <= 365d
    unrealized_us_lt: float       # USD, net
    unrealized_us_total: float    # USD
    unrealized_ca_net_cad: float  # CAD, net, ACB-based
    est_total_tax: float | None          # USD: US + CA top-up, FTC applied
    est_us_tax: float             # USD
    est_ca_tax: float             # CAD — the Canadian return's own number
    est_ca_topup: float | None           # USD, net of FTC
    # Gross CAD gain the net-capital-loss balance cannot shelter.
    ca_unsheltered_cad: float
    fx_usd_cad: float


class ExitScenariosView(TypedDict):
    """What each exit door costs, at today's prices.

    Both are INCREMENTAL over the tax the year would carry anyway, and
    both cover this brokerage book only — retirement accounts, deferred
    compensation, private company shares and the renunciation fee sit
    outside. See exit_tax.py for why the two are not symmetric.
    """
    # Leave Canada: ITA 128.1(4) deemed disposition. No US credit.
    ca_departure_tax_cad: float
    ca_departure_tax_usd: float
    ca_deemed_gain_cad: float
    ca_taxable_gain_cad: float
    ca_bank_remaining_cad: float
    ca_bank_after_cad: float
    # Renounce the US: IRC 877A mark-to-market, covered expatriate.
    us_expatriation_tax_usd: float
    us_net_builtin_gain_usd: float
    us_exclusion_applied_usd: float
    us_taxable_st_usd: float
    us_taxable_lt_usd: float
    us_niit_usd: float
    fx_usd_cad: float


class TaxView(TypedDict):
    """Return type for format_tax."""
    total_tax: float | None
    us_tax: float
    ca_tax: float | None
    ca_topup: float | None
    ftc: float | None
    marginal_ordinary_rate: float
    marginal_lt_rate: float
    ca_marginal_rate: float | None
    ca_investment_tax: float | None
    div_ytd: float
    div_projected_eoy: float
    dividend_yield: float
    portfolio_value: float
    warnings: list[str]
    niit: float
    fiscal_year: int
    us_carryforward: float
    us_carryforward_as_of_year: int | None
    ca_loss_bank_cad: float
    # Full-liquidation scenario; None when the exact CA replay is
    # unavailable (no reset snapshot / trade history / market data).
    liquidation: LiquidationView | None
    # Departure / renunciation costs; None when the CA replay is
    # unavailable (no reset snapshot / trade history / market data).
    exit_scenarios: ExitScenariosView | None


class HarvestStats(TypedDict):
    """Nested stats in MovesView."""
    net_benefit: float
    tax_alpha: float
    total_losses_harvested: float
    total_gains_realized: float
    transaction_cost: float
    free_room: float
    stock_count: int
    remaining_stock_count: int
    # Annualized active risk vs target (fraction, e.g. 0.005 = 0.5%),
    # before/after the plan's trades; None without CMA config.
    tracking_error_pre: float | None
    tracking_error_post: float | None


class CashBuy(TypedDict):
    """One row in MovesView.cash_buys — a buy order from the optimizer."""
    symbol: str
    asset_class: str
    shares: int
    limit_price: float
    dollars: float


class HarvestSell(TypedDict):
    """One row in MovesView.harvest_sells — a sell aggregated per symbol."""
    symbol: str
    quantity: float
    value: float
    pnl: float
    lot_method: str
    warnings: list[str]


class CanadianLedgerView(TypedDict):
    """The plan's second-ledger (Canadian) accounting — CAD throughout.

    The optimizer prices US tax in its objective; Canada measures the
    same trades on CAD ACB pools against the CRA loss bank. While
    worst_case_gain_cad < bank_remaining_cad every feasible plan is
    CA-tax-free (see ca_ledger.py); warnings flag the regime boundary.
    """
    plan_gain_cad: float
    bank_total_cad: float
    bank_remaining_cad: float
    bank_after_plan_cad: float
    taxable_cad: float
    worst_case_gain_cad: float
    unsheltered_liquidation_cad: float
    per_symbol: list[list]  # [symbol, cad_gain] pairs, descending
    warnings: list[str]


class MovesView(TypedDict):
    """Return type for format_moves."""
    solver_status: str
    cash_buys: list[CashBuy]
    harvest_sells: list[HarvestSell]
    harvest_stats: HarvestStats
    post_trade_allocation: dict[str, float]
    # None for legacy diagnostics without Canadian inputs. Production
    # failures are visible and prevent order exports.
    ca_ledger: CanadianLedgerView | None
    review: dict


# ---------------------------------------------------------------------------
# Order helpers
# ---------------------------------------------------------------------------



def _aggregate_sells_from_plan(
    plan: TradePlan,
    portfolio,
    equivalents: Equivalents | None = None,
    as_of: date | None = None,
) -> dict[str, SellAgg]:
    """Aggregate TradePlan sells into per-symbol SellAgg data.

    Groups plan.sells by symbol, summing market_value and pnl. A symbol
    is a full liquidation purely when the total quantity sold equals the
    total position quantity for that symbol (action-label-independent —
    the 'consolidate' action tag is NOT trusted as a full-exit signal;
    consolidations emit sells for every lot, so they satisfy the
    quantity test on their own).

    Optional wash-sale awareness:
      - equivalents: when provided, surfaces 'ibkr_equivalent_swap' if any
        buy in the plan is the equivalents.yaml swap target for a sold
        symbol (IBKR's automated detection often flags this even when IRS
        rules disagree).
      - as_of: when provided alongside lot open_date, surfaces
        'recent_lot_30d' for loss sells whose source lot was purchased
        within the wash-sale window.
    """
    agg: dict[str, SellAgg] = {}

    lot_qty = {i: lot.quantity for i, lot in enumerate(portfolio.lots)}

    position_qty: dict[str, Decimal] = {}
    for lot in portfolio.lots:
        position_qty[lot.symbol] = position_qty.get(lot.symbol, Decimal(0)) + lot.quantity
    sold_qty: dict[str, Decimal] = {}

    # Track per-symbol warning sets accumulated across sell actions.
    sym_warnings: dict[str, set[str]] = {}

    buy_symbols = {b.symbol for b in plan.buys}
    cutoff = (as_of - timedelta(days=WASH_SALE_WINDOW_DAYS)) if as_of else None

    for sell in plan.sells:
        # SellAction.quantity is authoritative (fractional rebal sells
        # take part of a lot); 0.0 means whole lot from older callers.
        qty = Decimal(str(sell.quantity)) if sell.quantity > 0 else lot_qty.get(sell.lot_idx, Decimal(0))
        sold_qty[sell.symbol] = sold_qty.get(sell.symbol, Decimal(0)) + qty
        prev = agg.get(sell.symbol, SellAgg(0, 0.0, 0.0, False, ()))
        agg[sell.symbol] = SellAgg(
            float(sold_qty[sell.symbol]),
            prev.market_value + sell.market_value,
            prev.pnl + sell.pnl,
            False,
            prev.warnings,
        )

        if cutoff is not None and sell.pnl < 0 and 0 <= sell.lot_idx < len(portfolio.lots):
            lot = portfolio.lots[sell.lot_idx]
            open_date = getattr(lot, "open_date", None)
            if open_date is not None and open_date >= cutoff:
                sym_warnings.setdefault(sell.symbol, set()).add("recent_lot_30d")

    # Match the complete source position and attach equivalent-swap warnings.
    for symbol, sell_agg in list(agg.items()):
        total = position_qty.get(symbol, Decimal(0))
        is_full = total > 0 and sold_qty[symbol] == total

        if equivalents is not None and sell_agg.pnl < 0:
            for eq in equivalents.get_equivalents(symbol):
                if eq in buy_symbols:
                    sym_warnings.setdefault(symbol, set()).add("ibkr_equivalent_swap")
                    break

        warnings = tuple(sorted(sym_warnings.get(symbol, set())))
        agg[symbol] = SellAgg(
            sell_agg.quantity,
            sell_agg.market_value,
            sell_agg.pnl,
            is_full,
            warnings,
        )

    return agg


def _lot_method(pnl: float, is_full: bool) -> str:
    """IBKR lot selection heuristic for a sell order.

    For full liquidations, lot method has no effect (every share sold
    regardless), so we report FIFO as the simplest stable label. For
    partial sells: harvest losses with Max ST Loss; minimize realized
    gains with HIFO.
    """
    if is_full:
        return "FIFO"
    return "Max ST Loss" if pnl < 0 else "HIFO"


# ---------------------------------------------------------------------------
# Portfolio reporting
# ---------------------------------------------------------------------------


def format_portfolio(portfolio, hist_values, last_refresh, ytd_activity=None) -> PortfolioView:
    """Format portfolio summary as dict."""
    total_value = float(portfolio.total_value)
    from .instruments import NON_TRADABLE
    return {
        "total_value": total_value,
        "changes": {},  # compatibility: backcast is not account performance
        # Cash is the cross-currency total in base currency; foreign_cash
        # itemises the non-base balances in their own units so callers can
        # warn that they need converting before the buy basket will fill.
        "cash": float(portfolio.cash.amount),
        "foreign_cash": {c: float(a) for c, a in portfolio.cash.foreign},
        "last_refresh": last_refresh,
        "price_as_of": portfolio.price_as_of,
        "export_date": portfolio.export_date.isoformat() if portfolio.export_date else None,
        "data_warnings": list(portfolio.data_warnings),
        "changes_label": "Account performance requires IBKR daily NAV/cash flows or a PortfolioAnalyst performance report.",
        "ytd_activity": ytd_activity,
        "non_tradable_holdings": sorted({lot.symbol for lot in portfolio.lots} & NON_TRADABLE),
    }


def format_allocation(portfolio, mapping, target) -> list:
    """Format allocation view as list of dicts."""
    view = compute_allocation_view(portfolio, mapping, target)
    return [
        {
            "asset_class": r.asset_class,
            "actual_pct": float(r.actual_pct),
            "target_pct": float(r.target_pct),
            "diff_pct": float(r.diff_pct),
            "actual_dollars": float(r.actual_dollars),
            "target_dollars": float(r.target_dollars),
            "diff_dollars": float(r.diff_dollars),
        }
        for r in view.values()
    ]


def _exact_replay(portfolio, acb_reset, corporate_actions=(), facts=None):
    """Run the exact CA ACB replay for the live portfolio.

    Returns (ExactReplayResult, fx_rates) — or None when no reset
    snapshot is configured. The legacy replay requires explicitly selected
    IBKR_TRANSITION_HISTORY; missing evidence is an error. Network fetches (FX,
    split events) are disk-cached.
    """
    if facts is not None:
        from .facts import active_export_pair, export_fx_cad_usd
        from .shared_basis import load_shared_basis
        positions, _ = active_export_pair(facts)
        basis = load_shared_basis(facts, positions, portfolio.lots)
        return basis, {clock.today(): Decimal(1) / export_fx_cad_usd(positions)}
    if acb_reset is None:
        return None
    from .canadian_tax import build_acb_pools_exact
    from .prices import fetch_split_events
    from .trade_history import (
        load_normalized_sales,
        sales_from_realized_trades,
    )

    history = load_normalized_sales()
    if not history:
        return None
    sales = history + sales_from_realized_trades(portfolio.realized_trades)
    dates = {acb_reset.as_of, clock.today()}
    for s in sales:
        dates.add(s.sale_date)
        if s.open_date is not None:
            dates.add(s.open_date)
    for lot in portfolio.lots:
        dates.add(lot.open_date)
    fx_rates = fetch_fx_rates(sorted(dates))
    symbols = sorted({s.symbol for s in sales}
                     | set(acb_reset.positions)
                     | {lot.symbol for lot in portfolio.lots})
    split_events = fetch_split_events(symbols, acb_reset.as_of)
    result = build_acb_pools_exact(
        acb_reset, sales, portfolio.lots, fx_rates, split_events,
        corporate_actions=corporate_actions)
    return result, fx_rates


def _ca_net_gains_cad(portfolio, acb_reset,
                      corporate_actions=(), facts=None) -> tuple[Decimal, Decimal] | None:
    """Canada's YTD net capital gain and today's FX rate.

    Returns ``(net_cad_gain, fx_usd_cad)``, or None (caller falls back to
    the US-measured figure) when no reset snapshot is configured or market
    data (FX/splits) is unavailable. An AcbResetGapError — a pre-reset
    holding missing from the snapshot — propagates: that is a data hole to
    fix, not degrade.

    The FX rate rides along because the caller needs it to combine the CAD
    Canadian leg with the USD US leg, and it is already loaded here.
    """
    if acb_reset is None and facts is None:
        return None
    try:
        # Preferred: the EXACT replay over the committed multi-year trade
        # history extended with the live YTD trades — true pooled ACB,
        # split events, corporate actions, seed reservation. Falls
        # through to the lot-based approximation only when the history
        # file is absent.
        replay = _exact_replay(portfolio, acb_reset, corporate_actions, facts=facts)
        if replay is not None:
            result, fx_rates = replay
            today = clock.today()
            return (result.net_for_year(today.year),
                    _get_fx_rate(fx_rates, today))

        dates = {acb_reset.as_of}
        for t in portfolio.realized_trades:
            dates.add(t.trade_date)
            dates.add(t.open_date)
        for lot in portfolio.lots:
            dates.add(lot.open_date)
        fx_rates = fetch_fx_rates(sorted(d for d in dates if d is not None))
        pre_reset_syms = sorted(
            {l.symbol for l in portfolio.lots if l.open_date <= acb_reset.as_of}
            | {t.symbol for t in portfolio.realized_trades
               if t.open_date <= acb_reset.as_of}
        )
        splits = fetch_split_factors(pre_reset_syms, acb_reset.as_of)
        view = compute_canadian_gains(
            portfolio.realized_trades,
            fx_rates,
            # Bank netting happens downstream in estimate_canadian_tax —
            # pass zero here so it is applied exactly once.
            net_capital_loss_cad=Decimal("0"),
            portfolio=portfolio,
            reset=acb_reset,
            split_factors=splits,
        )
        return view.net_cad_gain, _get_fx_rate(fx_rates, clock.today())
    except Exception as e:
        from .canadian_tax import AcbResetGapError
        if isinstance(e, AcbResetGapError):
            raise
        if facts is not None:
            raise
        logger.warning("Canadian tax unavailable: %s", e)
        return None


def _liquidation_view(portfolio, config, tax_profile, div_view, ytd,
                      acb_reset, corporate_actions) -> LiquidationView | None:
    """The sell-everything-today scenario, on both ledgers.

    Reuses estimate_annual_tax for the cross-border combine: this year's
    realized totals plus the whole book's unrealized gains, with the CRA
    bank as it stands before the current year (the conservative anchor —
    the scenario's own gains then debit it inside the estimate).
    """
    try:
        replay = _exact_replay(portfolio, acb_reset, corporate_actions, facts=config.facts)
        if replay is None:
            return None
        result, fx_rates = replay
        from .ca_ledger import unrealized_position
        from .canadian_tax import (
            _get_fx_rate, taxable_capital_gain, unsheltered_gross_gain,
        )

        today = clock.today()
        fx_today = _get_fx_rate(fx_rates, today)
        unrl = unrealized_position(portfolio.lots, result, fx_today, today)

        ca_net = result.net_for_year(today.year) + unrl.ca_net_cad
        # The bank is allowable-basis, so each prior year debits it by its
        # TAXABLE gain, not its gross one.
        from .ca_ledger import bank_before_year
        bank = bank_before_year(config.canada_net_capital_loss_cad, result,
                                today.year, config.canada_loss_bank_as_of_year)
        carryforward = -(config.loss_carryforward_st
                         + config.loss_carryforward_lt)
        est = estimate_annual_tax(
            tax_profile,
            realized_st=ytd.st_gains + ytd.st_losses + unrl.us_st_usd,
            realized_lt=ytd.lt_gains + ytd.lt_losses + unrl.us_lt_usd + div_view.projected_capital_gains,
            projected_dividends=div_view.projected_investment_income - div_view.projected_capital_gains,
            realized_losses=Decimal(0),
            carryforward_st=config.loss_carryforward_st,
            carryforward_lt=config.loss_carryforward_lt,
            qualified_dividends_amount=div_view.projected_qualified,
            canada_net_capital_loss_cad=bank,
            ca_net_gains_cad=ca_net,
            fx_usd_cad=fx_today,
            canadian_distributions_cad=div_view.projected_investment_income * fx_today,
        )
        return {
            "unrealized_us_st": float(unrl.us_st_usd),
            "unrealized_us_lt": float(unrl.us_lt_usd),
            "unrealized_us_total": float(unrl.us_st_usd + unrl.us_lt_usd),
            "unrealized_ca_net_cad": float(unrl.ca_net_cad),
            "est_total_tax": (float(est["total_tax"]) if est["total_tax"] is not None else None),
            "est_us_tax": float(est["us_tax"]),
            "est_ca_tax": (float(est["ca_tax"]) if est["ca_tax"] is not None else None),
            "est_ca_topup": (float(est["ca_topup"]) if est["ca_topup"] is not None else None),
            "ca_unsheltered_cad": float(unsheltered_gross_gain(ca_net, bank)),
            "fx_usd_cad": float(fx_today),
        }
    except Exception as e:
        from .canadian_tax import AcbResetGapError
        if isinstance(e, AcbResetGapError):
            raise
        logger.warning("liquidation scenario degraded: %s", e)
        return None


def _exit_scenarios_view(portfolio, config, tax_profile, div_view, ytd,
                         acb_reset, corporate_actions) -> "ExitScenariosView | None":
    """Price both exit doors; None on degrade (never blocks the page)."""
    try:
        replay = _exact_replay(portfolio, acb_reset, corporate_actions, facts=config.facts)
        if replay is None:
            return None
        result, fx_rates = replay
        from .ca_ledger import unrealized_position
        from .canadian_tax import _get_fx_rate, taxable_capital_gain
        from .exit_tax import compute_exit_scenarios

        today = clock.today()
        fx_today = _get_fx_rate(fx_rates, today)
        unrl = unrealized_position(portfolio.lots, result, fx_today, today)
        # Same conservative anchor the liquidation view uses: every prior
        # replayed year debits the bank, on the bank's own (taxable) scale.
        from .ca_ledger import bank_before_year
        bank = bank_before_year(config.canada_net_capital_loss_cad, result,
                                today.year, config.canada_loss_bank_as_of_year)
        e = compute_exit_scenarios(
            tax_profile, portfolio.lots, ytd, unrl,
            result.net_for_year(today.year), bank,
            div_view.projected_investment_income, fx_today, today,
            capital_gain_distributions=div_view.projected_capital_gains,
            carryforward_st=config.loss_carryforward_st,
            carryforward_lt=config.loss_carryforward_lt,
            qualified_dividends_amount=div_view.projected_qualified,
        )
        return {
            "ca_departure_tax_cad": float(e.ca_departure_tax_cad),
            "ca_departure_tax_usd": float(e.ca_departure_tax_usd),
            "ca_deemed_gain_cad": float(e.ca_deemed_gain_cad),
            "ca_taxable_gain_cad": float(e.ca_taxable_gain_cad),
            "ca_bank_remaining_cad": float(e.ca_bank_remaining_cad),
            "ca_bank_after_cad": float(e.ca_bank_after_cad),
            "us_expatriation_tax_usd": float(e.us_expatriation_tax_usd),
            "us_net_builtin_gain_usd": float(e.us_net_builtin_gain_usd),
            "us_exclusion_applied_usd": float(e.us_exclusion_applied_usd),
            "us_taxable_st_usd": float(e.us_taxable_st_usd),
            "us_taxable_lt_usd": float(e.us_taxable_lt_usd),
            "us_niit_usd": float(e.us_niit_usd),
            "fx_usd_cad": float(e.fx_usd_cad),
        }
    except Exception as e:
        from .canadian_tax import AcbResetGapError
        if isinstance(e, AcbResetGapError):
            raise
        logger.warning("exit scenarios degraded: %s", e)
        return None


def format_tax(tax_profile, portfolio, config, div_view, ytd=None,
               acb_reset=None, corporate_actions=()) -> TaxView:
    """Format tax estimates as dict.

    With ``acb_reset`` (the 128.1(1) deemed-acquisition snapshot), the CA
    leg is computed on Canada's own terms — CAD ACB with the reset applied —
    instead of reusing the US-measured USD net gain.
    """
    if ytd is None:
        ytd = portfolio_ytd(portfolio, config.facts)
    carryforward = -(config.loss_carryforward_st + config.loss_carryforward_lt)
    ca = _ca_net_gains_cad(portfolio, acb_reset, corporate_actions, facts=config.facts)
    ca_net, fx = (None, DEFAULT_USD_CAD_RATE) if ca is None else ca
    result = estimate_annual_tax(
        tax_profile,
        realized_st=ytd.st_gains + ytd.st_losses,
        realized_lt=ytd.lt_gains + ytd.lt_losses + div_view.projected_capital_gains,
        projected_dividends=div_view.projected_investment_income - div_view.projected_capital_gains,
        realized_losses=Decimal(0),
            carryforward_st=config.loss_carryforward_st,
            carryforward_lt=config.loss_carryforward_lt,
            qualified_dividends_amount=div_view.projected_qualified,
        canada_net_capital_loss_cad=config.canada_net_capital_loss_cad,
        ca_net_gains_cad=ca_net,
        fx_usd_cad=fx,
        canadian_distributions_cad=div_view.projected_investment_income * fx,
    )
    liquidation = _liquidation_view(portfolio, config, tax_profile, div_view, ytd, acb_reset, corporate_actions)
    exits = _exit_scenarios_view(portfolio, config, tax_profile, div_view, ytd, acb_reset, corporate_actions)
    if liquidation is None:
        result['warnings'].append('Liquidation scenario unavailable: verify Canadian basis and scenario inputs.')
    if exits is None:
        result['warnings'].append('Departure/expatriation scenarios unavailable: verify Canadian basis and indexed exclusion year.')
    total_value = float(portfolio.total_value)
    div_eoy = float(div_view.projected_eoy)
    return {
        "total_tax": (float(result["total_tax"]) if result["total_tax"] is not None else None),
        "us_tax": float(result["us_tax"]),
        "ca_tax": (float(result["ca_tax"]) if result["ca_tax"] is not None else None),
        "ca_topup": (float(result["ca_topup"]) if result["ca_topup"] is not None else None),
        "ftc": (float(result["ftc"]) if result["ftc"] is not None else None),
        "marginal_ordinary_rate": float(result["marginal_ordinary_rate"]),
        "marginal_lt_rate": float(result["marginal_lt_rate"]),
        "ca_marginal_rate": (float(result["ca_marginal_rate"]) if result["ca_marginal_rate"] is not None else None),
        "ca_investment_tax": (float(result["ca_investment_tax"]) if result["ca_investment_tax"] is not None else None),
        "div_ytd": float(div_view.ytd_total),
        "div_projected_eoy": div_eoy,
        "dividend_yield": div_eoy / total_value if total_value > 0 else 0,
        "portfolio_value": total_value,
        "warnings": result["warnings"] + (["Canadian basis and YTD gains are provisional merrillfront inputs. Liquidation and departure use the reference scenario. Departure assumes all modeled securities are taxable; review residency-duration and arrival-owned-property exemptions."] if config.facts else []) + [w for w in portfolio.data_warnings if w.startswith("US ")] + (["Distribution tax character is unverified; unknown payments are estimated at ordinary US rates until issuer/1099 data is supplied."] if div_view.unclassified > 0 else []),
        "niit": float(result["niit"]),
        "fiscal_year": clock.now().year,
        # The two loss pools, surfaced so staleness is visible: the US/IRS
        # carryover feeds the optimizer's Schedule-D free room; the CRA
        # bank (CAD, per-person, the owner's notice) shelters the CA side only.
        "us_carryforward": float(
            config.loss_carryforward_st + config.loss_carryforward_lt),
        "us_carryforward_as_of_year": config.loss_carryforward_as_of_year,
        "ca_loss_bank_cad": float(config.canada_net_capital_loss_cad),
        "liquidation": liquidation,
        "exit_scenarios": exits,
    }


def _ca_ledger_view(sell_agg, portfolio, config, acb_reset,
                    corporate_actions) -> CanadianLedgerView | None:
    """Assess native Canadian basis; production failures propagate to the caller."""
    try:
        replay = _exact_replay(portfolio, acb_reset, corporate_actions, facts=config.facts)
        if replay is None:
            return None
        result, fx_rates = replay
        from .ca_ledger import assess_canadian_ledger
        from .canadian_tax import _get_fx_rate

        ledger = assess_canadian_ledger(
            [(sym, Decimal(str(s.quantity)), Decimal(str(s.market_value)))
             for sym, s in sell_agg.items()],
            result,
            portfolio.lots,
            _get_fx_rate(fx_rates, clock.today()),
            Decimal(str(config.canada_net_capital_loss_cad)),
            assessed_through=config.canada_loss_bank_as_of_year,
            as_of=clock.today(),
        )
        return {
            "plan_gain_cad": ledger.plan_gain_cad,
            "bank_total_cad": ledger.bank_total_cad,
            "bank_remaining_cad": ledger.bank_remaining_cad,
            "bank_after_plan_cad": ledger.bank_after_plan_cad,
            "taxable_cad": ledger.taxable_cad,
            "worst_case_gain_cad": ledger.worst_case_gain_cad,
            "unsheltered_liquidation_cad": ledger.unsheltered_liquidation_cad,
            "per_symbol": [[sym, g] for sym, g in ledger.per_symbol],
            "warnings": list(ledger.warnings) + ([result.provenance] if hasattr(result, "provenance") else ["Legacy reconstruction is diagnostic, not verified Canadian ACB."]),
        }
    except Exception as e:
        if config.facts is not None:
            raise
        logger.warning("Canadian assessment unavailable: %s", e)
        return None


def format_moves(plan: TradePlan, portfolio, buy_orders: list[BuyOrder],
                  mapping, config, ytd=None,
                  equivalents: Equivalents | None = None,
                  as_of: date | None = None,
                  acb_reset=None, corporate_actions=()) -> MovesView:
    """Format a TradePlan as a dict ready for JSON serialization."""
    if ytd is None:
        ytd = portfolio_ytd(portfolio, config.facts)

    sell_agg = _aggregate_sells_from_plan(plan, portfolio,
                                          equivalents=equivalents, as_of=as_of)

    stock_count = len({lot.symbol for lot in portfolio.lots if lot.symbol not in mapping})

    # Unmapped symbols actually exiting the portfolio: fully liquidated by
    # quantity (per sell_agg) and not an ETF in the mapping — stock_count
    # counts only unmapped symbols, so a fully liquidated ETF (e.g. VWO)
    # must not decrement it.
    liquidated_stocks = {
        sym for sym, s in sell_agg.items()
        if s.is_full_liquidation and sym not in mapping
    }

    basket_sells = [
        {"symbol": sym, "quantity": s.quantity, "value": s.market_value,
         "pnl": s.pnl, "lot_method": "All lots" if s.is_full_liquidation else "Specific lots — see review file",
         "warnings": list(s.warnings)}
        for sym, s in sorted(sell_agg.items())
    ]

    basket_buys = [
        {"symbol": o.symbol, "asset_class": o.asset_class,
         "shares": o.shares, "limit_price": float(o.limit_price),
         "dollars": float(o.dollars)}
        for o in buy_orders
    ]
    starting_overall = float(
        ytd.net_st + ytd.net_lt - config.loss_carryforward_st - config.loss_carryforward_lt
    )
    free_room = max(0.0, abs(starting_overall) - IRS_LOSS_DEDUCTION_LIMIT_FLOAT) if starting_overall < -IRS_LOSS_DEDUCTION_LIMIT_FLOAT else 0.0

    return {
        "review": review_plan(plan, portfolio, buy_orders),
        "solver_status": plan.solver_status,
        "cash_buys": basket_buys,
        "harvest_sells": basket_sells,
        "harvest_stats": {
            "net_benefit": plan.net_benefit,
            "tax_alpha": plan.tax_alpha,
            "total_losses_harvested": plan.total_losses_harvested,
            "total_gains_realized": plan.total_gains_realized,
            "transaction_cost": plan.transaction_cost,
            "free_room": round(free_room, 0),
            "stock_count": stock_count,
            "remaining_stock_count": stock_count - len(liquidated_stocks),
            "tracking_error_pre": plan.tracking_error_pre,
            "tracking_error_post": plan.tracking_error_post,
        },
        "post_trade_allocation": plan.post_trade_allocation,
        "ca_ledger": _ca_ledger_view(sell_agg, portfolio, config,
                                     acb_reset, corporate_actions),
    }


def compute_buy_orders(plan: TradePlan, portfolio, config) -> list[BuyOrder]:
    """Convert a TradePlan's buy actions into executable BuyOrder objects.

    The MIP is the single source of truth for buy allocation (symbol →
    dollars). This function only converts dollars to shares at current
    prices.
    """
    price_by_symbol = {lot.symbol: lot.market_price for lot in portfolio.lots}
    quote_dates = {lot.symbol: portfolio.price_as_of for lot in portfolio.lots}

    # Fetch live prices for buy symbols not in the portfolio (e.g., BSV
    # when swapping from BND). Uses yfinance with 15-min cache.
    missing = [b.symbol for b in plan.buys if b.symbol not in price_by_symbol]
    if missing:
        from .prices import fetch_prices
        fetched = fetch_prices(missing)
        price_by_symbol.update(fetched)
        from .prices import _price_cache
        cached, _ = _price_cache.load()
        quote_dates.update({sym: row[1] if isinstance(row, list) and len(row) > 1 else None
                            for sym in fetched for row in [cached.get(sym)]})

    orders: list[BuyOrder] = []

    if plan.diagnostics or plan.allocation_anchor or plan.composition_review:
        from .transition import matched_buy_orders
        for buy in plan.buys:
            price = price_by_symbol.get(buy.symbol)
            if price is None or not price.is_finite() or price <= 0:
                raise ValueError(f'Buy quote unavailable for {buy.symbol}; plan cannot be exported')
        return matched_buy_orders(plan, portfolio, config, price_by_symbol, quote_dates)

    for buy in plan.buys:
        if buy.dollars <= 0:
            continue

        price = price_by_symbol.get(buy.symbol)
        if not price or not price.is_finite() or price <= 0:
            raise ValueError(f"Buy quote unavailable for {buy.symbol}; plan cannot be exported")

        limit = (price * (1 + config.buy_limit_buffer)).quantize(Decimal("0.01"))
        available = Decimal(str(buy.dollars))
        shares = int(max(Decimal(0), available - config.min_commission) / (limit + config.commission_per_share))
        if shares < 1:
            continue

        orders.append(BuyOrder(
            symbol=buy.symbol,
            asset_class=buy.asset_class,
            shares=shares,
            price=price,
            limit_price=limit,
            dollars=Decimal(str(shares)) * limit,
            quote_as_of=quote_dates.get(buy.symbol),
        ))

    return _preserve_bond_floor(plan, orders, config)


def _preserve_bond_floor(plan, orders, config):
    """Keep the hard bond floor through limit-buffer and whole-share sizing.

    Use only already-selected symbols and the solver's funded buy budget.
    If needed, trim non-bond purchases to fund additional bond shares.
    """
    from dataclasses import replace
    from decimal import ROUND_CEILING

    if plan.cashflow_bond_floor <= 0:
        return orders
    weights = {b.symbol: Decimal(str(dict(b.exposure).get('Bonds', 0)))
               if b.exposure else Decimal(int(b.asset_class == 'Bonds'))
               for b in plan.buys}
    base = Decimal(str(plan.post_trade_allocation.get('Bonds', 0))) - sum(
        (Decimal(str(b.dollars)) * weights[b.symbol] for b in plan.buys), Decimal(0))
    actual = base + sum((o.price * o.shares * weights[o.symbol] for o in orders), Decimal(0))
    shortfall = Decimal(str(plan.cashflow_bond_floor)) - actual
    if shortfall <= 0:
        return orders
    result = list(orders)
    candidates = [i for i, o in enumerate(result) if weights[o.symbol] == 1]
    if not candidates:
        raise ValueError('Cannot size bond floor with the selected buy orders')
    i = candidates[0]
    bond = result[i]
    shares = bond.shares + int((shortfall / bond.price).to_integral_value(rounding=ROUND_CEILING))
    result[i] = replace(bond, shares=shares, dollars=bond.limit_price * shares)
    budget = sum((Decimal(str(b.dollars)) for b in plan.buys), Decimal(0))

    def cost():
        return sum((o.limit_price * o.shares + max(config.min_commission,
                    config.commission_per_share * o.shares) for o in result if o.shares), Decimal(0))

    for j in sorted(range(len(result)), key=lambda j: -result[j].dollars):
        if cost() <= budget:
            break
        order = result[j]
        if weights[order.symbol] != 0:
            continue
        trim = min(order.shares, int(((cost() - budget) / order.limit_price).to_integral_value(rounding=ROUND_CEILING)))
        shares = order.shares - trim
        result[j] = replace(order, shares=shares, dollars=order.limit_price * shares)
    if cost() > budget:
        raise ValueError('Bond floor cannot be funded within the buy budget and cash reserve')
    return [o for o in result if o.shares > 0]


def compute_holdings(portfolio) -> dict[str, float]:
    """Aggregate lot quantities by symbol."""
    holdings: dict[str, float] = {}
    for lot in portfolio.lots:
        holdings[lot.symbol] = holdings.get(lot.symbol, 0) + float(lot.quantity)
    return holdings


def finalize_buy_orders(plan, portfolio, orders, config, mapping, target, *, frozen_marks=None):
    """Recompute allocation and benefit for the actual whole-share orders.

    Marks estimate fill value; limit prices separately reserve worst-case
    cash. Commission minima apply to emitted symbol orders, not fractions
    of an optimizer variable.
    """
    from dataclasses import replace
    import numpy as np
    from .optimizer.trade_plan import BuyAction, compute_post_trade_allocation
    from .optimizer.costs import _txn_cost
    from .optimizer.objective import _drift_penalty_value
    from .optimizer.types import ProblemData, _Rates
    from .optimizer.validate import Violation
    from .optimizer.errors import PostconditionViolation
    from .optimizer.native import reprice_closing_objective
    from .optimizer.verify import verify_plan

    if plan.composition_review:
        from .optimizer.composition import review, validate_review
        validate_review(plan, portfolio)

    bought = tuple(BuyAction(o.symbol, o.asset_class, float(o.price * o.shares),
                             tuple(mapping.get_exposure(o.symbol).items()), o.shares) for o in orders)
    sales = _aggregate_sells_from_plan(plan, portfolio)
    fees = sum(_txn_cost(Decimal(str(s.market_value)), Decimal(str(s.quantity)), config) for s in sales.values())
    fees += sum(_txn_cost(o.price * o.shares, Decimal(o.shares), config) for o in orders)
    allocation = {c: row.actual_dollars for c, row in compute_allocation_view(portfolio, mapping, target).items() if c != 'Cash'}
    post = compute_post_trade_allocation({c: float(v) for c, v in allocation.items()}, list(plan.sells), list(bought))
    post['Cash'] = float(portfolio.cash.amount) + sum(s.market_value for s in plan.sells) - sum(b.dollars for b in bought) - fees
    data = ProblemData.build([], [], {}, allocation, target, config, portfolio.cash.usd_balance, 0, [])
    rates = _Rates(0, 0, 0, 0, 0, 0, float(portfolio.total_value))
    def penalty(alloc):
        dev = np.array([float(alloc.get(c, 0)) - float(target[c]) * rates.V for c in data.classes])
        return _drift_penalty_value(dev, rates, data)
    cost_change = plan.transaction_cost - fees
    result = replace(plan, buys=bought, post_trade_allocation=post, transaction_cost=fees,
                     allocation_before={c: float(v) for c, v in allocation.items()} if plan.allocation_anchor else {},
                     allocation_tolerance={c: max((float(o.price) * float(dict(b.exposure or ((b.asset_class, Decimal(1)),)).get(c, 0))
                                                   for o, b in zip(orders, bought)), default=0)
                                           for c in plan.allocation_anchor},
                     tax_alpha=plan.tax_alpha + cost_change,
                     net_benefit=plan.net_benefit + cost_change + penalty(plan.post_trade_allocation) - penalty(post),
                     tracking_error_post=config.cma.active_risk({c: (post.get(c, 0) / rates.V - float(w)) for c, w in target.items()}) if config.cma and rates.V > 0 else None)
    context = dict(plan.verification_context)
    closing_model = context.pop('closing_search', None)
    receipt = verify_plan(result, portfolio, config, mapping, orders=orders, target=target,
                          frozen_marks=frozen_marks, **context)
    if receipt['violations']:
        raise PostconditionViolation(tuple(Violation(**v) for v in receipt['violations']))
    # A lot substitution must be checked against the baseline mandate.
    # Retain only serializable policy data, never callable runtime objects.
    retained = {}
    if plan.verification_context.get('evidence') is not None:
        retained = dict(evidence=plan.verification_context['evidence'],
                        blocked_buys=sorted(plan.verification_context.get('blocked_buys', ())))
    result = replace(result, verification_receipt=receipt, verification_context=retained)
    if receipt['tax'] is not None and (joint_tax := plan.verification_context.get('joint_tax')) is not None:
        from .optimizer.joint_tax import assess_joint_plan
        tax_scenarios = assess_joint_plan(joint_tax, result, portfolio, config)
        exact_alpha = (-result.transaction_cost
                       - tax_scenarios['ca']['reference']['before_credit_economic_cost_usd'])
        result = replace(result, tax_alpha=exact_alpha,
                         net_benefit=result.net_benefit + exact_alpha - result.tax_alpha)
    if plan.composition_review:
        result = review(result, portfolio, plan.composition_review['packet'],
                        native_result=receipt['composition'])
    if plan.diagnostics is not None:
        closing = reprice_closing_objective(result, orders, closing_model)
        result = replace(result, diagnostics=dict(plan.diagnostics, closing_objective=closing))
    return result
