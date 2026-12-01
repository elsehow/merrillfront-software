"""Pure-function validator for TradePlan safety.

Proves a TradePlan satisfies hard constraints before execution.
Never fixes anything — returns violations so the caller can decide.

Ref: Moehle et al. (2020), "A Disciplined Approach to Portfolio Construction"
— two-stage architecture where the solver proposes and a separate validator
certifies, preventing silent constraint drift.
"""

from dataclasses import dataclass
import math
from collections import defaultdict
from ..types import Portfolio
from ..config import Config

from .trade_plan import TradePlan, compute_post_trade_allocation


@dataclass(frozen=True)
class Violation:
    """A single constraint violation found in a TradePlan."""

    kind: str  # "wash_sale", "bond_floor", "gain_accounting"
    message: str


def validate_plan(
    plan: TradePlan, blocked_buys: frozenset[str] = frozenset(),
    portfolio: Portfolio | None = None, config: Config | None = None,
) -> list[Violation]:
    """Validate a TradePlan against hard safety constraints.

    Returns an empty list when the plan is safe.

    Checks:
        1. Wash sale — no symbol may be both loss-sold (pnl < 0)
           and bought in the same plan; and no buy of a symbol in
           ``blocked_buys`` (sold at a loss inside the trailing wash
           window — IRC §1091's after-side).
        2. Bond floor — when cashflow_bond_floor > 0, the post-trade
           bond allocation must meet the floor (within share-rounding
           tolerance).
        3. Gain accounting — the reported tax totals must be backed by
           emitted sell orders (within $1 tolerance).
    """
    violations: list[Violation] = []
    from ..instruments import NON_TRADABLE
    for action in (*plan.sells, *plan.buys):
        if action.symbol in NON_TRADABLE:
            violations.append(Violation('non_tradable', f'{action.symbol} is a non-tradable right.'))
    _check_wash_sales(plan, violations)
    _check_recent_loss_repurchase(plan, blocked_buys, violations)
    _check_bond_floor(plan, violations)
    _check_gain_accounting(plan, violations)
    executed = compute_post_trade_allocation(plan.allocation_before, list(plan.sells), list(plan.buys))
    if plan.allocation_anchor and not plan.allocation_before:
        violations.append(Violation('allocation_match', 'Missing opening allocation for the allocation constraint'))
    for cls, anchor in plan.allocation_anchor.items():
        actual = executed.get(cls, 0.0)
        tolerance = plan.allocation_tolerance.get(cls, 0.01)
        if (not math.isfinite(actual) or not math.isfinite(anchor) or not math.isfinite(tolerance)
                or tolerance < 0 or abs(actual - anchor) > tolerance + .02
                or abs(actual - plan.post_trade_allocation.get(cls, 0.0)) > .02):
            violations.append(Violation('allocation_match',
                f'{cls} differs from the financial-only allocation by ${actual - anchor:,.2f}; '
                f'whole-share tolerance is ${tolerance:,.2f}'))
    if portfolio is not None:
        quantities = defaultdict(float)
        for sell in plan.sells:
            if not (0 <= sell.lot_idx < len(portfolio.lots)):
                violations.append(Violation("lot_quantity", f"Unknown source lot {sell.lot_idx}"))
                continue
            source = portfolio.lots[sell.lot_idx]
            if not math.isfinite(sell.quantity) or sell.quantity <= 0 or source.quantity <= 0:
                violations.append(Violation("lot_quantity", f"Invalid sell quantity for {sell.symbol}"))
                continue
            quantities[sell.lot_idx] += sell.quantity
            scale = sell.quantity / float(source.quantity)
            if source.symbol != sell.symbol or quantities[sell.lot_idx] > float(source.quantity) + 1e-7:
                violations.append(Violation("lot_quantity", f"Sell exceeds or mismatches source lot {sell.lot_idx} ({sell.symbol})"))
            if (not math.isfinite(sell.pnl) or not math.isfinite(sell.market_value)
                    or abs(sell.pnl - float(source.unrealized_pnl) * scale) > .01
                    or abs(sell.market_value - float(source.market_value) * scale) > .01):
                violations.append(Violation("lot_basis", f"Reported value/gain does not match source lot {sell.lot_idx}"))
        if any(not math.isfinite(b.dollars) or b.dollars <= 0 for b in plan.buys):
            violations.append(Violation("budget", "Buy amounts must be finite and positive"))
        cash = float(portfolio.cash.usd_balance) + sum(s.market_value for s in plan.sells) - sum(b.dollars for b in plan.buys) - plan.transaction_cost
        minimum = float(config.min_cash_reserve) if config else 0.0
        if cash < min(minimum, float(portfolio.cash.usd_balance)) - .02:
            violations.append(Violation("budget", "Rounded trades and estimated costs breach available USD cash/reserve"))
    return violations


def _check_wash_sales(plan: TradePlan, violations: list[Violation]) -> None:
    """Flag any symbol that is both loss-sold and bought."""
    loss_sold_symbols: set[str] = set()
    for sell in plan.sells:
        if sell.pnl < 0:
            loss_sold_symbols.add(sell.symbol)

    buy_symbols: set[str] = {buy.symbol for buy in plan.buys}

    for symbol in sorted(loss_sold_symbols & buy_symbols):
        violations.append(
            Violation(
                kind="wash_sale",
                message=f"Symbol {symbol} is both loss-sold and bought in the same plan",
            )
        )


def _check_recent_loss_repurchase(
    plan: TradePlan, blocked_buys: frozenset[str], violations: list[Violation],
) -> None:
    """Flag a buy of a symbol whose loss was realized inside the wash window."""
    for symbol in sorted({b.symbol for b in plan.buys} & blocked_buys):
        violations.append(
            Violation(
                kind="wash_sale",
                message=(
                    f"Symbol {symbol} was sold at a loss within the last 30 "
                    "days; buying it now would disallow that loss"
                ),
            )
        )


# Must absorb execution granularity, not just float noise: fractional
# rebal sells round to whole shares (~$60/share for VGSH), and the
# allocation view and per-lot market values can disagree by a few
# dollars. A real floor violation is thousands, not tens.
_BOND_FLOOR_TOLERANCE = 100.0  # dollars


def _check_bond_floor(plan: TradePlan, violations: list[Violation]) -> None:
    """Flag when post-trade bonds fall below the cashflow reserve floor."""
    if plan.cashflow_bond_floor <= 0:
        return

    bonds = plan.post_trade_allocation.get("Bonds", 0.0)
    if bonds < plan.cashflow_bond_floor - _BOND_FLOOR_TOLERANCE:
        violations.append(
            Violation(
                kind="bond_floor",
                message=(
                    f"Post-trade bonds ${bonds:,.0f} below "
                    f"cashflow floor ${plan.cashflow_bond_floor:,.0f}"
                ),
            )
        )


_GAIN_ACCOUNTING_TOLERANCE = 1.0  # dollars


def _check_gain_accounting(plan: TradePlan, violations: list[Violation]) -> None:
    """Flag when reported tax totals aren't backed by emitted sell orders.

    The solver's total_gains/total_losses (C5/C6) price what the plan
    claims to realize; the sells are what the plan actually executes.
    These must agree — every dollar of reported gain or loss must
    correspond to an emitted order. This is the invariant whose absence
    let a phantom-consolidation bug live: consol[s]=1 could charge a
    symbol's unrealized gain against Schedule-D free room without emitting
    the corresponding sell orders. The reported totals are
    computed from the emitted orders themselves (_emitted_tax_totals in
    solver.py) — share-rounded rebal fractions included — so the $1
    tolerance absorbs float rounding, nothing more.
    """
    emitted_gains = sum(s.pnl for s in plan.sells if s.pnl > 0)
    emitted_losses = sum(-s.pnl for s in plan.sells if s.pnl < 0)

    if abs(emitted_gains - plan.total_gains_realized) > _GAIN_ACCOUNTING_TOLERANCE:
        violations.append(
            Violation(
                kind="gain_accounting",
                message=(
                    f"Reported gains ${plan.total_gains_realized:,.2f} but emitted "
                    f"sell orders realize ${emitted_gains:,.2f} — plan claims gains "
                    f"it does not execute"
                ),
            )
        )
    if abs(emitted_losses - plan.total_losses_harvested) > _GAIN_ACCOUNTING_TOLERANCE:
        violations.append(
            Violation(
                kind="gain_accounting",
                message=(
                    f"Reported losses ${plan.total_losses_harvested:,.2f} but emitted "
                    f"sell orders harvest ${emitted_losses:,.2f} — plan claims losses "
                    f"it does not execute"
                ),
            )
        )
