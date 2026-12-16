"""Canadian capital gains computation using Average Cost Basis (ACB).

Canada requires ACB for computing capital gains — the weighted average cost
of all shares of a security, maintained in CAD using contemporaneous exchange
rates. This differs from the US FIFO/specific lot identification.

Key rules:
- ACB is maintained in CAD: each purchase is converted at the FX rate on the purchase date
- When selling, gain = CAD proceeds - (shares_sold × CAD ACB per share)
- Inclusion and loss-bank rules are supplied by Merrillfront
- No ST/LT distinction
"""

from dataclasses import dataclass
from datetime import date, timedelta
from decimal import Decimal
import json
import subprocess

from .acb_reset import AcbReset
from .constants import DEFAULT_USD_CAD_RATE
from .merrillfront_tax import TaxEngineUnavailable, binary_path, canadian_bank
from .types import Portfolio, RealizedTrade, TaxLot


class AcbResetGapError(ValueError):
    """A pre-reset holding has no FMV entry in the ACB reset snapshot.

    Raised instead of silently using the US cost basis, which the deemed
    acquisition made irrelevant to Canada. Fix: add the symbol to
    config/acb_reset.yaml (see its provenance header).
    """


@dataclass(frozen=True)
class CanadianTradeDetail:
    """A realized trade with Canadian ACB-based tax details."""

    symbol: str
    trade_date: date
    quantity: Decimal
    usd_proceeds: Decimal
    usd_cost_fifo: Decimal  # US lot-level cost (for reference)
    cad_proceeds: Decimal
    cad_acb_cost: Decimal  # cost using Canadian ACB at time of sale
    cad_gain: Decimal


@dataclass(frozen=True)
class CanadianGainsView:
    """Summary of Canadian capital gains/losses for the year."""

    trades: tuple[CanadianTradeDetail, ...]
    total_cad_gains: Decimal
    total_cad_losses: Decimal
    net_cad_gain: Decimal
    # Taxable capital gain: inclusion rate applied, then the net-capital-
    # loss balance deducted. This is the amount that enters income.
    taxable_gain: Decimal
    # Net capital losses consumed — ALLOWABLE basis, the same scale the
    # CRA notice states, so it can be subtracted from the notice figure.
    loss_carryforward_applied: Decimal
    # The still-exposed gain restated on the GROSS scale, for comparison
    # against net_cad_gain.
    net_after_carryforward: Decimal


def _apply_inclusion_rate(net_gain: Decimal) -> Decimal:
    """Apply Merrillfront's capital gains inclusion rule."""
    return canadian_bank(net_gain, Decimal(0))['included']


def _apply_carryforward_and_inclusion(
    net_cad_gain: Decimal,
    total_cad_gains: Decimal,
    total_cad_losses: Decimal,
    net_capital_loss_cad: Decimal,
    details: tuple[CanadianTradeDetail, ...],
) -> CanadianGainsView:
    """Apply the inclusion rate, then the net-capital-loss balance.

    ORDER MATTERS, and it runs inclusion FIRST. A CRA notice states
    "unused net capital losses from other years" on the ALLOWABLE basis —
    already inclusion-adjusted — and ITA 111(1)(b) deducts it against
    TAXABLE capital gains, not gross ones. The notice says so in as many
    words: "You can use this amount to reduce any taxable capital gains
    that you report in other years."

    Subtracting an inclusion-adjusted balance from gross gains would
    understate the available shelter. The shared native engine owns this order.
    """
    assessed = canadian_bank(net_cad_gain, net_capital_loss_cad)
    taxable_gain = assessed['taxable']
    carryforward_applied = assessed['included'] - taxable_gain
    net_after_carryforward = assessed['gross_exposed']

    return CanadianGainsView(
        trades=details,
        total_cad_gains=total_cad_gains,
        total_cad_losses=total_cad_losses,
        net_cad_gain=net_cad_gain,
        taxable_gain=taxable_gain,
        loss_carryforward_applied=carryforward_applied,
        net_after_carryforward=net_after_carryforward,
    )


def taxable_capital_gain(net_cad_gain: Decimal) -> Decimal:
    """Gross net capital gain -> taxable capital gain (inclusion applied).

    The scale the CRA loss bank lives on. Anything that debits, compares
    with, or reports against the bank must convert first — the bank is an
    allowable-basis figure and a gross gain is not.
    """
    return _apply_inclusion_rate(max(Decimal("0"), net_cad_gain))


def unsheltered_gross_gain(
    net_cad_gain: Decimal, net_capital_loss_cad: Decimal
) -> Decimal:
    """How much GROSS gain the net-capital-loss balance leaves exposed.

    Converts to the taxable scale, deducts the balance there, then
    restates the remainder as gross — so the answer is comparable with
    net_cad_gain and with portfolio-level figures.
    """
    return canadian_bank(net_cad_gain, net_capital_loss_cad)['gross_exposed']


def _get_fx_rate(fx_rates: dict[date, Decimal], target_date: date) -> Decimal:
    """Get FX rate for a date, falling back to nearest prior date."""
    if target_date in fx_rates:
        return fx_rates[target_date]
    prior_dates = sorted(d for d in fx_rates if d <= target_date)
    if prior_dates:
        return fx_rates[prior_dates[-1]]
    if fx_rates:
        return fx_rates[min(fx_rates)]
    return DEFAULT_USD_CAD_RATE


@dataclass
class _AcbPool:
    """Total units and cost for a display pool or historical diagnostic."""

    total_shares: Decimal = Decimal("0")
    total_cad_cost: Decimal = Decimal("0")

    @property
    def per_share(self) -> Decimal:
        if self.total_shares <= 0:
            return Decimal("0")
        return self.total_cad_cost / self.total_shares

    def add_shares(self, shares: Decimal, cad_cost: Decimal) -> None:
        """Record a purchase: adds shares and CAD cost to the pool."""
        self.total_shares += shares
        self.total_cad_cost += cad_cost

    def remove_shares(self, shares: Decimal) -> Decimal:
        """Record a sale: removes shares at current ACB. Returns CAD cost of shares removed."""
        if self.total_shares <= 0:
            return Decimal("0")
        per_share = self.per_share
        actual_shares = min(shares, self.total_shares)
        cad_cost = actual_shares * per_share
        self.total_shares -= actual_shares
        self.total_cad_cost -= cad_cost
        return cad_cost


def _native_acb(events):
    """Use shared nominal Decimal unit costs for an ordered broker book."""
    if not events:
        return {}, []

    def wire(value):
        text = format(Decimal(value), "f")
        return text.rstrip("0").rstrip(".") if "." in text else text

    wire_events = [dict(kind=kind, symbol=symbol, shares=wire(shares),
                        **{"cost" if kind == "acquire" else "proceeds": wire(amount)})
                   for kind, symbol, shares, amount in events]
    symbols = dict.fromkeys(event[1] for event in events)
    sales = sum(event[0] == "dispose" for event in events)
    request = json.dumps({"operation": "canadian_acb", "events": wire_events}, allow_nan=False)

    def decimal(value):
        if not isinstance(value, str):
            raise ValueError("Invalid ACB amount")
        d = Decimal(value)
        if not d.is_finite():
            raise ValueError("Invalid ACB amount")
        return d

    try:
        output = subprocess.run([binary_path()], input=request, text=True,
                                capture_output=True, timeout=15, check=True)
        response = json.loads(output.stdout)
        if (response["schema_version"] != 1 or response["engine"] != "merrillfront-tax"
                or response["scope"] != "canadian_acb"):
            raise ValueError("Unsupported Canadian ACB protocol")
        result = response["result"]
        pools = result["pools"]
        details = result["dispositions"]
        if (not isinstance(pools, dict) or set(pools) != set(symbols)
                or not isinstance(details, list) or len(details) != sales):
            raise ValueError("Incomplete Canadian ACB result")
        pools = {symbol: _AcbPool(decimal(pools[symbol]["shares"]), decimal(pools[symbol]["cost"]))
                 for symbol in symbols}
        details = [(decimal(row["basis"]), decimal(row["gain"])) for row in details]
    except (OSError, ValueError, KeyError, TypeError, ArithmeticError,
            subprocess.SubprocessError) as error:
        raise TaxEngineUnavailable("Merrillfront Canadian ACB evaluation failed; rebuild finplan-tax.") from error
    return pools, details


def _replay_acb(events):
    # The legacy readers can carry invalid acquisitions or signed broker
    # quantities/proceeds. Keep those symbols' diagnostics separate from the
    # native pool; unrelated symbols, including repeating unit costs, still
    # use the shared convention. Native failures propagate to the caller.
    legacy_symbols = {
        symbol for kind, symbol, shares, amount in events
        if not isinstance(symbol, str) or not symbol.strip() or shares < 0
        or (kind == "acquire" and shares == 0) or amount < 0
    }
    if not legacy_symbols:
        return _native_acb(events)
    pools, native = _native_acb([event for event in events if event[1] not in legacy_symbols])
    native = iter(native)
    dispositions = []
    for kind, symbol, shares, cad in events:
        if symbol not in legacy_symbols:
            if kind == "dispose":
                dispositions.append(next(native))
            continue
        pool = pools.setdefault(symbol, _AcbPool())
        if kind == "acquire":
            pool.add_shares(shares, cad)
        else:
            basis = pool.remove_shares(shares)
            dispositions.append((basis, cad - basis))
    return {symbol: pools[symbol] for _, symbol, _, _ in events}, dispositions


def _reconstruct_purchases(
    portfolio: Portfolio,
    realized_trades: tuple[RealizedTrade, ...],
    reset: "AcbReset | None" = None,
    split_factors: dict[str, Decimal] | None = None,
) -> list[tuple[str, date, Decimal, Decimal]]:
    """Reconstruct all purchase events from current lots and realized trade lots.

    Returns list of (symbol, purchase_date, shares, usd_cost) sorted by date.

    When an ACB reset snapshot is given (ITA 128.1(1) deemed acquisition at
    FMV on becoming CA-resident), every purchase dated on or before
    ``reset.as_of`` is restated: its USD cost becomes shares x deemed FMV
    and its date becomes ``as_of`` — so the downstream FX conversion uses
    the reset-date rate, which is what the deemed acquisition means in CAD.
    The original US basis of pre-reset shares is irrelevant to Canada.

    ``split_factors`` restates the snapshot's reset-date per-share FMV into
    the units the lot/trade data is quoted in (IBKR restates quantities
    after a split, e.g. SCHF's post-2022 2:1). Factors default to 1.

    A pre-reset purchase whose symbol is absent from the snapshot raises
    ``AcbResetGapError``: it was demonstrably held before the reset, so the
    snapshot is incomplete — pricing it at US basis would silently produce
    a wrong CA gain, and the fix belongs in config/acb_reset.yaml.
    """
    purchases: list[tuple[str, date, Decimal, Decimal]] = []

    def restate(symbol: str, open_date: date, shares: Decimal,
                usd_cost: Decimal) -> tuple[str, date, Decimal, Decimal]:
        if reset is None or open_date > reset.as_of:
            return (symbol, open_date, shares, usd_cost)
        if symbol not in reset:
            raise AcbResetGapError(
                f"{symbol}: {shares} shares opened {open_date} predate the "
                f"ACB reset ({reset.as_of}) but the symbol is missing from "
                f"config/acb_reset.yaml — add its reset-date FMV, do not "
                f"fall back to US basis."
            )
        factor = (split_factors or {}).get(symbol, Decimal("1"))
        deemed = reset.deemed_cost_usd(symbol, shares, factor)
        return (symbol, reset.as_of, shares, deemed)

    # Current lots = shares still held
    for lot in portfolio.lots:
        purchases.append(restate(
            lot.symbol,
            lot.open_date,
            lot.quantity,
            lot.cost_basis,
        ))

    # Realized trades = shares sold (each had a purchase behind it)
    for trade in realized_trades:
        purchases.append(restate(
            trade.symbol,
            trade.open_date,
            trade.quantity,
            abs(trade.cost_basis),
        ))

    purchases.sort(key=lambda p: p[1])  # sort by purchase date
    return purchases


def _reconstruct_sales(
    realized_trades: tuple[RealizedTrade, ...],
) -> list[tuple[str, date, Decimal, Decimal, Decimal]]:
    """Build sale events from realized trades.

    Returns list of (symbol, sell_date, shares, usd_proceeds, usd_cost_fifo)
    sorted by sell date.
    """
    sales: list[tuple[str, date, Decimal, Decimal, Decimal]] = []
    for trade in realized_trades:
        usd_cost = abs(trade.cost_basis)
        usd_proceeds = usd_cost + trade.realized_pnl
        sales.append((
            trade.symbol,
            trade.trade_date,
            trade.quantity,
            usd_proceeds,
            usd_cost,
        ))
    sales.sort(key=lambda s: s[1])
    return sales


def _replay_events(
    purchases: list[tuple[str, date, Decimal, Decimal]],
    sales: list[tuple[str, date, Decimal, Decimal, Decimal]],
    fx_rates: dict[date, Decimal],
    record_details: bool = False,
) -> tuple[dict[str, _AcbPool], list[CanadianTradeDetail]]:
    """Replay purchase and sale events through ACB pools.

    Args:
        purchases: [(symbol, date, shares, usd_cost), ...] from _reconstruct_purchases.
        sales: [(symbol, date, shares, usd_proceeds, usd_cost_fifo), ...] from _reconstruct_sales.
        fx_rates: {date: CAD_per_USD} exchange rates.
        record_details: If True, build CanadianTradeDetail for each sale.

    Returns:
        (pools, details) — details is empty list if record_details is False.
    """
    events: list[tuple[date, str, str, Decimal, Decimal, Decimal]] = []
    for sym, pdate, shares, usd_cost in purchases:
        events.append((pdate, "buy", sym, shares, usd_cost, Decimal("0")))
    for sym, sdate, shares, usd_proceeds, usd_cost_fifo in sales:
        events.append((sdate, "sell", sym, shares, usd_proceeds, usd_cost_fifo))

    events.sort(key=lambda e: (e[0], 0 if e[1] == "buy" else 1))
    valued = [
        (when, kind, symbol, shares,
         amount * _get_fx_rate(fx_rates, when) if kind == "buy" or record_details else Decimal(0),
         amount, fifo)
        for when, kind, symbol, shares, amount, fifo in events
    ]

    pools, dispositions = _replay_acb([
        ("acquire" if kind == "buy" else "dispose", symbol, shares, cad)
        for _, kind, symbol, shares, cad, _, _ in valued
    ])

    if not record_details:
        return pools, []
    sale_events = (event for event in valued if event[1] == "sell")
    return pools, [
        CanadianTradeDetail(symbol, when, shares, usd, fifo, cad, basis, gain)
        for (when, _, symbol, shares, cad, usd, fifo), (basis, gain)
        in zip(sale_events, dispositions, strict=True)
    ]


def build_acb_pools(
    portfolio: Portfolio,
    realized_trades: tuple[RealizedTrade, ...],
    fx_rates: dict[date, Decimal],
    reset: AcbReset | None = None,
    split_factors: dict[str, Decimal] | None = None,
) -> dict[str, _AcbPool]:
    """Build current ACB pools by replaying all purchases and realized sales.

    Returns the ACB state AFTER all realized trades — i.e., the current state
    that would be used for computing gains on future sales.

    With ``reset``, pre-reset purchases enter at deemed FMV x reset-date FX
    (see _reconstruct_purchases). KNOWN APPROXIMATION until the full
    2022->present trade history is ingested: the replay only sees trades in
    the loaded realized-trades window plus surviving lots, so intermediate
    sells outside that window did not shift the pool averages here the way
    they did in reality. Deterministic, and exact for symbols with no
    post-reset buys; the seed file is designed so full-history replay can
    slot in without changing its format.
    """
    purchases = _reconstruct_purchases(portfolio, realized_trades, reset, split_factors)
    sales = _reconstruct_sales(realized_trades)
    pools, _ = _replay_events(purchases, sales, fx_rates)
    return pools


@dataclass(frozen=True)
class ProjectedCanadianGain:
    """Projected Canadian gain for a proposed sell."""
    symbol: str
    quantity: Decimal
    usd_proceeds: Decimal
    cad_proceeds: Decimal
    cad_acb_cost: Decimal
    cad_gain: Decimal


def project_canadian_gains(
    proposed_sells: list[tuple[str, Decimal, Decimal]],
    acb_pools: dict[str, _AcbPool],
    current_fx_rate: Decimal,
) -> tuple[tuple[ProjectedCanadianGain, ...], Decimal]:
    """Project Canadian gains with the shared Decimal cost per held unit.

    Sell proposals with more shares than a pool has use only its covered
    basis. The legacy report still includes the full proposed proceeds.

    Args:
        proposed_sells: List of (symbol, quantity, usd_market_value) to sell.
        acb_pools: Current ACB state from build_acb_pools().
        current_fx_rate: Today's USD/CAD rate.

    Returns:
        (details, net_cad_gain) tuple.
    """
    valued = [(symbol, shares, usd, usd * current_fx_rate)
              for symbol, shares, usd in proposed_sells]
    relevant = {symbol: acb_pools[symbol] for symbol, _, _, _ in valued if symbol in acb_pools}
    events = [("acquire", symbol, pool.total_shares, pool.total_cad_cost)
              for symbol, pool in relevant.items() if pool.total_shares != 0]
    events.extend(("dispose", symbol, shares, cad) for symbol, shares, _, cad in valued)
    _, dispositions = _replay_acb(events)
    details = tuple(
        ProjectedCanadianGain(symbol, shares, usd, cad, basis, gain)
        for (symbol, shares, usd, cad), (basis, gain) in zip(valued, dispositions, strict=True)
    )
    return details, sum((row.cad_gain for row in details), Decimal(0))


def compute_canadian_gains(
    realized_trades: tuple[RealizedTrade, ...],
    fx_rates: dict[date, Decimal],
    net_capital_loss_cad: Decimal = Decimal("0"),
    portfolio: Portfolio | None = None,
    reset: AcbReset | None = None,
    split_factors: dict[str, Decimal] | None = None,
) -> CanadianGainsView:
    """Compute Canadian capital gains using ACB in CAD.

    Reconstructs the full purchase history from current portfolio lots
    and realized trades, builds per-symbol ACB in CAD using contemporaneous
    FX rates, then computes gains on each sale using the ACB at that point.

    Args:
        realized_trades: Trades with USD cost_basis, realized_pnl, dates.
        fx_rates: {date: CAD_per_USD} exchange rates.
        net_capital_loss_cad: Prior year capital loss carryforward in CAD.
        portfolio: Full portfolio (for reconstructing purchase history).
            If None, falls back to per-lot computation (less accurate).
        reset: ACB reset snapshot — pre-reset purchases enter the pools at
            deemed FMV x reset-date FX (ITA 128.1(1)); see build_acb_pools
            for the approximation caveat until full history is ingested.
        split_factors: {symbol: cumulative split multiplier since reset}.

    Returns:
        CanadianGainsView with ACB-based gain computation.
    """
    if portfolio is None:
        # Fallback: use lot-level costs (not true ACB, and the reset cannot
        # apply — deemed FMV needs the purchase history the lots carry).
        return _compute_gains_lot_level(realized_trades, fx_rates, net_capital_loss_cad)

    purchases = _reconstruct_purchases(portfolio, realized_trades, reset, split_factors)
    sales = _reconstruct_sales(realized_trades)
    _, details = _replay_events(purchases, sales, fx_rates, record_details=True)

    total_gains = sum(d.cad_gain for d in details if d.cad_gain > 0)
    total_losses = sum(d.cad_gain for d in details if d.cad_gain <= 0)
    net_cad_gain = total_gains + total_losses

    return _apply_carryforward_and_inclusion(
        net_cad_gain, total_gains, total_losses, net_capital_loss_cad, tuple(details),
    )


def _compute_gains_lot_level(
    realized_trades: tuple[RealizedTrade, ...],
    fx_rates: dict[date, Decimal],
    net_capital_loss_cad: Decimal,
) -> CanadianGainsView:
    """Fallback: per-lot computation (not true ACB, for when portfolio is unavailable)."""
    details: list[CanadianTradeDetail] = []
    total_gains = Decimal("0")
    total_losses = Decimal("0")

    for trade in realized_trades:
        usd_cost = abs(trade.cost_basis)
        usd_proceeds = usd_cost + trade.realized_pnl

        fx_sell = _get_fx_rate(fx_rates, trade.trade_date)
        fx_buy = _get_fx_rate(fx_rates, trade.open_date)

        cad_proceeds = usd_proceeds * fx_sell
        cad_cost = usd_cost * fx_buy
        cad_gain = cad_proceeds - cad_cost

        if cad_gain > 0:
            total_gains += cad_gain
        else:
            total_losses += cad_gain

        details.append(CanadianTradeDetail(
            symbol=trade.symbol,
            trade_date=trade.trade_date,
            quantity=trade.quantity,
            usd_proceeds=usd_proceeds,
            usd_cost_fifo=usd_cost,
            cad_proceeds=cad_proceeds,
            cad_acb_cost=cad_cost,
            cad_gain=cad_gain,
        ))

    net_cad_gain = total_gains + total_losses
    return _apply_carryforward_and_inclusion(
        net_cad_gain, total_gains, total_losses, net_capital_loss_cad, tuple(details),
    )


# ---------------------------------------------------------------------------
# Exact replay (full trade history)
# ---------------------------------------------------------------------------


# Legacy replay assumes a settled-holdings snapshot and a T+2 window.
# This assumption is not inferred or validated for new reports.
_SETTLEMENT_WINDOW = timedelta(days=3)


@dataclass(frozen=True)
class UnseededAcquisition:
    """A dated pre-reset acquisition leg with no snapshot entry.

    A spinoff can inherit its parent's acquisition date. This legacy replay
    enters the reported US basis and exposes the unresolved acquisition;
    it does not establish the correct Canadian basis or data completeness.
    """

    symbol: str
    open_date: date
    shares: Decimal
    cost_usd: Decimal


@dataclass(frozen=True)
class PoolIncident:
    """A sale that consumed more shares than its pool held.

    Cost is still removed at the pool's per-share average for the FULL
    quantity (shares go negative), so the gain is computed consistently
    and the shortfall stays visible in the terminal reconciliation
    instead of silently inflating the gain. Missing reinvestment acquisitions
    are one possible cause; the incident does not establish a tax basis.
    """

    symbol: str
    sale_date: date
    shortfall_shares: Decimal


@dataclass(frozen=True)
class ExactReplayResult:
    """Output of build_acb_pools_exact."""

    pools: dict[str, _AcbPool]  # canonical symbol -> pool (post-replay)
    yearly: dict[int, tuple[Decimal, Decimal]]  # year -> (gains, losses<=0)
    incidents: tuple[PoolIncident, ...]
    unseeded: tuple[UnseededAcquisition, ...]
    display: dict[str, str]  # canonical symbol -> first-seen spelling
    # Audit trail: corporate actions applied, and pre-residency
    # settlement-window sales removed from the seed ((symbol, shares)).
    actions: tuple = ()
    removals: tuple[tuple[str, Decimal], ...] = ()

    def net_for_year(self, year: int) -> Decimal:
        g, l = self.yearly.get(year, (Decimal("0"), Decimal("0")))
        return g + l


def build_acb_pools_exact(
    reset: AcbReset,
    sales,  # iterable of trade_history.HistoricalSale
    current_lots,  # portfolio.lots (surviving positions, current units)
    fx_rates: dict[date, Decimal],
    split_events: dict[str, list[tuple[date, Decimal]]] | None = None,
    corporate_actions=(),  # corporate_actions.CorporateAction
) -> ExactReplayResult:
    """Replay the full post-reset trade history through CAD ACB pools.

    Timeline per symbol (pools keyed on canonical notation so "BRK B",
    "BRK.B" and "BRK-B" share one pool):

    1. Seed at ``reset.as_of``: every snapshot position enters at deemed
       FMV x reset-date FX, in reset-date units (ITA 128.1(1)).
    2. Pre-residency settlement-window sales: the snapshot lists SETTLED
       holdings, so shares sold in the last T+2 days before the reset
       are still in the seed. They are removed at average cost with no
       CA gain (the disposition predates residency).
    3. Corporate actions (config/corporate_actions.yaml): a conversion
       rolls the source pool's entire cost into the target; a spinoff
       moves ``basis_fraction`` of it. Shares enter the target with no
       CA gain booked (rollover / eligible-distribution assumptions —
       see corporate_actions.py).
    4. Buys: dated post-reset acquisition legs of later sales, plus
       surviving lots opened after the reset, at cost x open-date FX.
       The seed and sourced corporate actions supply known pre-reset legs.
       Uncovered dated legs retain a reported-cost estimate and an unseeded
       acquisition entry for review. VARIOUS (aggregated) legs use available
       seed and corporate action shares before the uncovered portion is
       synthesized at its sale-date FX, a historical approximation.
    5. Splits: pool share counts restate on the split date, cost
       unchanged, so trades recorded in contemporaneous units keep
       matching the pool's units.
    6. Sells: remove at the pool's per-share average; CAD gain =
       proceeds x sale-date FX - removed average cost. Sales dated
       before the settlement window are pre-residency and excluded
       entirely (their shares settled out before the snapshot).

    LEGACY DIAGNOSTIC ONLY: US wash-adjusted 1099 costs can count a
    Canadian superficial loss twice. These are not independent Canadian
    acquisition costs; share reconciliation cannot verify tax accounting.
    Runtime planning reads merrillfront's native CAD sidecar instead. Do
    not use this replay for filing, canonical bank utilization or exports.
    """
    from .acb_reset import _canon

    split_events = split_events or {}
    pools: dict[str, _AcbPool] = {}
    display: dict[str, str] = {}
    yearly: dict[int, list[Decimal]] = {}
    incidents: list[PoolIncident] = []
    unseeded: list[UnseededAcquisition] = []

    def canon_of(symbol: str) -> str:
        c = _canon(symbol)
        display.setdefault(c, symbol)
        return c

    # (date, order, symbol, qty, amount, fallback_cost_usd, src) —
    # order: seed 0, split 1, removal/corp-action 2, buy 3, sell 4 so
    # same-day buys land before the sell that consumes them. At order 2,
    # ``src`` distinguishes the kinds: None is a pre-residency
    # settlement-window removal; a symbol is a corporate action's source
    # pool (``amount`` then carries the spinoff basis_fraction, or None
    # for a conversion, which moves the source's entire cost).
    # fallback_cost_usd is set only on sells from aggregated ("Various")
    # rows: those rows hide post-reset buy legs (Wealthfront TLH
    # repurchases sold in a later aggregate), so when such a sale finds
    # the pool short, the shortfall is synthesized just-in-time as a buy
    # at the row's own proportional US cost — for post-reset lots US
    # cost IS actual cost. Shortfalls on dated rows stay hard incidents.
    events: list[
        tuple[date, int, str, Decimal, Decimal | None, Decimal | None,
              str | None]
    ] = []

    for sym, pos in reset.positions.items():
        cost_cad = pos.shares * pos.fmv_usd * _get_fx_rate(fx_rates, reset.as_of)
        events.append((reset.as_of, 0, canon_of(sym), pos.shares, cost_cad,
                       None, None))

    involved = {canon_of(s.symbol) for s in sales if s.sale_date > reset.as_of}
    split_by_canon: dict[str, list[tuple[date, Decimal]]] = {}
    for sym, evs in split_events.items():
        c = canon_of(sym)
        split_by_canon.setdefault(c, []).extend(evs)
        for d, ratio in evs:
            events.append((d, 1, c, ratio, Decimal("0"), None, None))

    def units_factor(c: str, when: date) -> Decimal:
        """Cumulative split multiplier from reset units to `when` units."""
        f = Decimal("1")
        for d, ratio in split_by_canon.get(c, ()):
            if d <= when:
                f *= ratio
        return f

    # ── Corporate actions & pre-residency removals ──────────────────
    window_start = reset.as_of - _SETTLEMENT_WINDOW
    corp_targets: set[str] = set()
    for a in corporate_actions:
        corp_targets.add(canon_of(a.target))
        events.append((a.date, 2, canon_of(a.target), a.target_shares,
                       a.basis_fraction, None, canon_of(a.source)))
    # Sales executed inside the T+2 window before the reset settled
    # AFTER the snapshot, so their shares sit in the seed: remove them
    # at average cost, booking no CA gain (pre-residency disposition).
    # Quantities are already reset-date units (no splits inside T+2).
    # Wealthfront accounts only: WF statements list SETTLED holdings
    # (verified against their activity sections), but Betterment's
    # snapshot is treated as trade-dated; a sale already absent from
    # the seed must not be removed a second time.
    removed: dict[str, Decimal] = {}
    for s in sales:
        if (window_start <= s.sale_date <= reset.as_of
                and s.account.startswith("wf-")):
            c = canon_of(s.symbol)
            removed[c] = removed.get(c, Decimal("0")) + s.quantity
            events.append((reset.as_of, 2, c, s.quantity, None, None, None))

    # ── Seed reservation ────────────────────────────────────────────
    # Aggregated ("Various") rows hide both pre-reset seeded lots AND
    # post-reset TLH repurchases. Letting them draw freely on the seed
    # starves DATED pre-reset legs that sell later. Reserve the seed shares that
    # dated pre-reset sale legs and surviving pre-reset lots provably
    # own; Various rows may consume only the unreserved remainder, and
    # anything beyond that is treated as post-reset shares bought at the
    # row's proportional US cost (exact for post-reset lots).
    seed_shares: dict[str, Decimal] = {}
    for sym, pos in reset.positions.items():
        c = canon_of(sym)
        seed_shares[c] = seed_shares.get(c, Decimal("0")) + pos.shares
    reserved: dict[str, Decimal] = {}
    for s in sales:
        if (s.sale_date > reset.as_of and s.open_date is not None
                and s.open_date < window_start and s.symbol in reset):
            c = canon_of(s.symbol)
            reserved[c] = reserved.get(c, Decimal("0")) + (
                s.quantity / units_factor(c, s.sale_date))
    for lot in current_lots:
        if lot.open_date < window_start and lot.symbol in reset:
            # Surviving lots are quoted in TODAY's units: divide by the
            # full cumulative split factor to express the claim in
            # reset-date units.
            c = canon_of(lot.symbol)
            full_factor = units_factor(c, date(9999, 12, 31))
            reserved[c] = reserved.get(c, Decimal("0")) + (
                lot.quantity / full_factor)
    # Conversion shares that survive as pre-reset-dated lots/legs
    # (inherited open dates) are pinned to the seed by the passes above,
    # but the corporate-action event supplies those shares: release the
    # reservation (corporate_actions.reclaim_shares, event-date units).
    for a in corporate_actions:
        if a.reclaim_shares:
            c = canon_of(a.target)
            reserved[c] = reserved.get(c, Decimal("0")) - (
                a.reclaim_shares / units_factor(c, a.date))
    seed_free: dict[str, Decimal] = {
        c: max(Decimal("0"), seed_shares.get(c, Decimal("0"))
               - removed.get(c, Decimal("0"))
               - max(reserved.get(c, Decimal("0")), Decimal("0")))
        for c in set(seed_shares) | set(reserved) | set(removed)
    }
    # Spinoff/conversion shares later sold under "Various" rows draw on
    # this pot (filled as each action's date passes in the sale scan)
    # instead of being synthesized as phantom US-cost buys.
    corp_pot: dict[str, Decimal] = {}

    def add_buy_leg(symbol: str, open_date, qty: Decimal,
                    cost_usd: Decimal, sale_date: date) -> None:
        c = canon_of(symbol)
        if open_date is not None and open_date > sale_date:
            # Broker data error (Betterment records an acquired-after-
            # sold date — a day/month transposition). Land the buy at
            # the sale date so it still precedes its sell.
            open_date = sale_date
        if open_date is None:  # VARIOUS (aggregated / unknown dates)
            # Draw the UNRESERVED seed first (dated pre-reset legs and
            # surviving pre-reset lots have prior claim), then shares
            # delivered by corporate actions; anything beyond that is a
            # post-reset buy hidden in the aggregate — synthesize it at
            # the row's proportional US cost. Quantities compare in
            # reset units.
            factor = units_factor(c, sale_date)
            qty_reset = qty / factor
            if symbol in reset:
                free = seed_free.get(c, Decimal("0"))
                use = min(qty_reset, free)
                seed_free[c] = free - use
                qty_reset -= use
            pot = corp_pot.get(c, Decimal("0"))
            use = min(qty_reset, pot)
            corp_pot[c] = pot - use
            qty_reset -= use
            post_qty = qty_reset * factor
            if post_qty > Decimal("0.0001"):
                events.append((sale_date, 3, c, post_qty,
                               (cost_usd / qty) * post_qty
                               * _get_fx_rate(fx_rates, sale_date),
                               None, None))
            return
        if open_date < reset.as_of - _SETTLEMENT_WINDOW:
            if symbol in reset:
                return  # settled by the snapshot date — in the seed
            if c in corp_targets:
                # Conversion/spinoff shares carrying the source lot's
                # inherited pre-reset date — the corporate-action event
                # supplies them.
                return
            # Pre-reset date, no snapshot entry: a spinoff's inherited
            # parent date (see UnseededAcquisition). Enter at US basis,
            # record for review.
            unseeded.append(UnseededAcquisition(
                symbol=symbol, open_date=open_date,
                shares=qty, cost_usd=cost_usd))
        # Settlement window (T+2) or later: the snapshot statements list
        # SETTLED holdings, so trades from the last business days before
        # the reset are assumed absent from the seed. This legacy replay
        # inserts reported cost at open-date FX; that approximation is not
        # a verified deemed-acquisition fair market value.
        #
        # UNITS: the row quotes the lot in SALE-date units (brokers
        # restate quantities after splits), but this buy is inserted at
        # the open date — convert, or the split event between open and
        # sale would multiply the shares a second time (NVDA 10:1 etc.).
        qty_at_open = qty * units_factor(c, open_date) / units_factor(c, sale_date)
        events.append((open_date, 3, c,
                       qty_at_open, cost_usd * _get_fx_rate(fx_rates, open_date),
                       None, None))

    # seed_free and corp_pot drain in the order the aggregated sales
    # happened, each corporate action's pot opening as its date passes.
    pending = sorted(corporate_actions, key=lambda a: a.date)
    for s in sorted(sales, key=lambda x: x.sale_date):
        while pending and pending[0].date <= s.sale_date:
            a = pending.pop(0)
            c = canon_of(a.target)
            corp_pot[c] = corp_pot.get(c, Decimal("0")) + (
                a.pot_shares / units_factor(c, a.date))
        if s.sale_date <= reset.as_of:
            # Pre-residency: not a CA event. Window sales became removal
            # events above; earlier ones settled out before the snapshot.
            continue
        add_buy_leg(s.symbol, s.open_date, s.quantity, s.cost_usd, s.sale_date)
        fallback = s.cost_usd if s.open_date is None else None
        events.append((s.sale_date, 4, canon_of(s.symbol),
                       s.quantity, s.proceeds_usd, fallback, None))

    for lot in current_lots:
        # Same settlement-window rule as add_buy_leg: lots opened inside
        # the T+2 window settled after the snapshot and are not seeded.
        if lot.open_date >= reset.as_of - _SETTLEMENT_WINDOW:
            c = canon_of(lot.symbol)
            # IBKR quotes lots in TODAY's units; restate to open-date
            # units so intervening split events apply exactly once.
            full = units_factor(c, date(9999, 12, 31))
            qty_at_open = lot.quantity * units_factor(c, lot.open_date) / full
            events.append((lot.open_date, 3, c,
                           qty_at_open,
                           lot.cost_basis * _get_fx_rate(fx_rates, lot.open_date),
                           None, None))
        elif lot.symbol not in reset:
            c = canon_of(lot.symbol)
            if c in corp_targets:
                # Conversion shares surviving in today's book with the
                # source lot's inherited pre-reset date — supplied by
                # the corporate-action event (reclaim_shares covers the
                # in-reset variant of this case).
                continue
            # Surviving lot with an inherited pre-reset date (spinoff) —
            # same treatment as the sales-leg case above, same unit
            # restatement as the branch above.
            unseeded.append(UnseededAcquisition(
                symbol=lot.symbol, open_date=lot.open_date,
                shares=lot.quantity, cost_usd=lot.cost_basis))
            full = units_factor(c, date(9999, 12, 31))
            qty_at_open = lot.quantity * units_factor(c, lot.open_date) / full
            events.append((lot.open_date, 3, c,
                           qty_at_open,
                           lot.cost_basis * _get_fx_rate(fx_rates, lot.open_date),
                           None, None))

    events.sort(key=lambda e: (e[0], e[1]))

    for when, order, sym, qty, amount, fallback_cost, src in events:
        pool = pools.setdefault(sym, _AcbPool())
        if order in (0, 3):  # seed / buy
            pool.add_shares(qty, amount)
        elif order == 1:  # split: shares restate, cost invariant
            pool.total_shares *= qty
        elif order == 2 and src is None:
            # Pre-residency settlement-window sale: the shares are in
            # the seed but the disposition predates residency — remove
            # at average cost, book no CA gain.
            pool.total_cad_cost -= pool.per_share * qty
            pool.total_shares -= qty
        elif order == 2:
            # Corporate action: roll cost from the source pool into
            # this one — the whole pool for a conversion (amount is
            # None), basis_fraction of it for a spinoff. No CA gain.
            src_pool = pools.setdefault(src, _AcbPool())
            if amount is None:
                moved_cost = src_pool.total_cad_cost
                src_pool.total_shares = Decimal("0")
                src_pool.total_cad_cost = Decimal("0")
            else:
                moved_cost = src_pool.total_cad_cost * amount
                src_pool.total_cad_cost -= moved_cost
            pool.add_shares(qty, moved_cost)
        else:  # sell
            proceeds_cad = amount * _get_fx_rate(fx_rates, when)
            if pool.total_shares < qty - Decimal("0.001"):
                shortfall = qty - pool.total_shares
                if fallback_cost is not None:
                    # Aggregated row hiding post-reset buys: synthesize
                    # the shortfall at the row's proportional US cost.
                    per_share_usd = fallback_cost / qty
                    pool.add_shares(
                        shortfall,
                        shortfall * per_share_usd * _get_fx_rate(fx_rates, when))
                else:
                    incidents.append(PoolIncident(
                        symbol=display[sym], sale_date=when,
                        shortfall_shares=shortfall))
            # Remove at average for the FULL quantity, allowing negative
            # shares (see PoolIncident) — per-share cost from before.
            per_share = pool.per_share
            removed_cost = per_share * qty
            pool.total_shares -= qty
            pool.total_cad_cost -= removed_cost
            gain = proceeds_cad - removed_cost
            bucket = yearly.setdefault(when.year, [Decimal("0"), Decimal("0")])
            bucket[0 if gain > 0 else 1] += gain

    _ = involved  # canonical registration side effect only
    return ExactReplayResult(
        pools=pools,
        yearly={y: (g, l) for y, (g, l) in yearly.items()},
        incidents=tuple(incidents),
        unseeded=tuple(unseeded),
        display=display,
        actions=tuple(corporate_actions),
        removals=tuple(sorted((display[c], q) for c, q in removed.items())),
    )
