"""MIP constraint functions (C1-C16)."""

from decimal import Decimal

import cvxpy as cp
import numpy as np

from .helpers import _mv_in_class
from .types import OptLot, ProblemData, SymbolInfo, _Rates, _Vars


def _wash_restrict(var, lots: list[OptLot]) -> list:
    """Zero out wash-restricted lots for a given decision variable."""
    return [var[i] == 0 for i, lot in enumerate(lots) if lot.wash_restricted]


def _c2_wash_restrictions(v: _Vars, etf_loss_lots: list[OptLot]) -> list:
    """C2: wash-restricted ETF lots can't be sold."""
    return _wash_restrict(v.sell, etf_loss_lots)


def _c3_stock_wash_restrictions(v: _Vars, stk_loss_lots: list[OptLot]) -> list:
    """C3: wash-restricted stocks can't be harvested."""
    return _wash_restrict(v.harvest, stk_loss_lots)


def _c4_consol_requires_harvest(v: _Vars, symbol_infos, sym_idx) -> list:
    """C4: consol <= harvest for losing lots."""
    constraints = []
    for s, info in symbol_infos.items():
        for stk_loss_idx in info.losing_lot_indices:
            constraints.append(v.consol[sym_idx[s]] <= v.harvest[stk_loss_idx])
    return constraints


def _c5_loss_accounting(v: _Vars, d: ProblemData) -> list:
    """C5: total_losses equation."""
    loss_expr_parts = []
    if d.etf_loss_lots:
        etf_losses = np.array([float(abs(lot.pnl)) for lot in d.etf_loss_lots])
        loss_expr_parts.append(etf_losses @ v.sell)
    if d.stk_loss_lots:
        stk_losses = np.array([float(abs(lot.pnl)) for lot in d.stk_loss_lots])
        loss_expr_parts.append(stk_losses @ v.harvest)
    if d.etf_rebal_lots:
        rebal_losses = np.array([
            float(abs(lot.pnl)) if float(lot.pnl) < 0 else 0.0
            for lot in d.etf_rebal_lots
        ])
        if np.any(rebal_losses > 0):
            loss_expr_parts.append(rebal_losses @ v.rebal)
    if loss_expr_parts:
        return [v.total_losses == sum(loss_expr_parts)]
    else:
        return [v.total_losses == 0]


def _c6_gain_accounting(v: _Vars, d: ProblemData) -> list:
    """C6: total_gains equation.

    Counts every gain the plan realizes — consolidation gains AND rebal
    gain lots — so C7-C9 can net them against harvested losses and
    carryforward free room (IRS Schedule D nets all realized gains and
    losses; modeling absorption for consolidation only made rebal gains
    pay full freight even when the same plan harvested losses).

    Execution now matches this accounting: assemble_plan emits a sell
    order for every gain lot of a consolidated symbol (and C4 forces its
    loss lots through harvest), so the consol gains charged here are
    actually realized by the plan — no phantom gains.
    """
    gain_expr_parts = []
    if d.symbols_list:
        gains_vec = np.array([float(d.symbol_infos[s].total_gain) for s in d.symbols_list])
        gain_expr_parts.append(gains_vec @ v.consol)
    if d.etf_rebal_lots:
        rebal_gains = np.array([
            max(0.0, float(lot.pnl)) for lot in d.etf_rebal_lots
        ])
        if np.any(rebal_gains > 0):
            gain_expr_parts.append(rebal_gains @ v.rebal)
    if gain_expr_parts:
        return [v.total_gains == sum(gain_expr_parts)]
    else:
        return [v.total_gains == 0]


def cv_absorbed_rate(r: _Rates, d: ProblemData) -> float:
    """Per-dollar cost of a harvested loss consumed by a plan gain.

    The GROSS carryforward rate, weighted by the ST/LT mix of the loss
    lots on offer: a loss absorbed forgoes only its carryforward value —
    the basis-reset penalty netted into cv_st/cv_lt was paid by the
    harvest and stays paid. (Charging the net rate refunded the penalty;
    a matched harvest-and-absorb pair, whose true value is zero, scored
    +gain_deferral_credit per dollar.)
    """
    all_loss_lots = list(d.etf_loss_lots) + list(d.stk_loss_lots)
    st_pnl = sum(float(abs(l.pnl)) for l in all_loss_lots if not l.is_long_term)
    lt_pnl = sum(float(abs(l.pnl)) for l in all_loss_lots if l.is_long_term)
    cv_st = r.cv_st_gross if r.cv_st_gross is not None else r.cv_st
    cv_lt = r.cv_lt_gross if r.cv_lt_gross is not None else r.cv_lt
    total = st_pnl + lt_pnl
    return (cv_st * st_pnl + cv_lt * lt_pnl) / total if total > 0 else cv_st


def absorption_needs_forcing(r: _Rates, d: ProblemData) -> bool:
    """Whether the objective alone would under-absorb.

    Absorbing a gain dollar credits blended_gain_rate and costs the loss's
    gross carryforward value. When the credit is the larger, the solver
    absorbs everything it can and voluntary == mandatory. When the cost
    is larger (the $3K-deduction zone, or ST losses against LT gains) it
    would keep the loss "unused" and claim its standalone value — but
    Schedule D nets regardless, so C7b must pin absorbed to the minimum.
    """
    return cv_absorbed_rate(r, d) > r.blended_gain_rate


def _absorption_big_m(r: _Rates, d: ProblemData) -> float:
    lots = list(d.etf_loss_lots) + list(d.stk_loss_lots) + list(d.etf_rebal_lots)
    total = sum(float(abs(l.pnl)) for l in lots)
    total += sum(float(info.total_gain) for info in d.symbol_infos.values())
    return total + r.free_room + 1.0


def _c7_c8_c9_absorption(v: _Vars, r: _Rates, d: ProblemData | None = None) -> list:
    """C7+C8+C9: absorption bounds; C7b pins absorbed to the minimum when
    the objective would not (see absorption_needs_forcing)."""
    constraints = []

    # C7: absorbed <= total_gains
    constraints.append(v.absorbed <= v.total_gains)

    # C8: absorbed <= total_losses + free_room
    absorption_capacity = v.absorbed <= v.total_losses + r.free_room
    absorption_capacity._name = "absorption_capacity"
    constraints.append(absorption_capacity)

    # C9: excess_absorbed >= absorbed - free_room
    constraints.append(v.excess_absorbed >= v.absorbed - r.free_room)

    # C7b: absorbed == min(total_gains, total_losses + free_room). With
    # the upper bounds above, forcing absorbed >= one side (the binary
    # picks which) makes it equal the smaller.
    if v.absorb_side is not None and d is not None:
        M = _absorption_big_m(r, d)
        b = v.absorb_side
        constraints.append(v.absorbed >= v.total_gains - M * b)
        constraints.append(v.absorbed >= v.total_losses + r.free_room - M * (1 - b))

    return constraints


def sell_proceeds_expr(v: _Vars, d: ProblemData):
    """Total sale proceeds the plan raises, as a cvxpy expression.

    Every lot the plan actually sells contributes its market value. That is
    all four sell legs: ETF loss harvests (`sell`), ETF rebalancing trims
    (`rebal`), individual-stock loss harvests (`harvest`), and the GAIN lots
    of consolidated symbols (`consol` — assemble_plan emits a sell per gain
    lot of every symbol with consol[s]=1, so those proceeds are real).

    The consol term uses the symbol's GAIN-lot market value ONLY, never
    total_mv. When consol[s]=1, C4 forces harvest[i]=1 on every one of the
    symbol's loss lots, so the loss-lot proceeds already flow through the
    `harvest` term above — crediting full-symbol MV here would count them
    twice and budget for money the plan raises only once.

    Shared by C10 (buys are funded by cash plus these proceeds) and the
    cash-drag objective term (idle cash = cash + these proceeds − buys).
    """
    proceeds = cp.Constant(0.0)
    if d.etf_loss_lots:
        sell_proceeds = np.array([float(lot.market_value) for lot in d.etf_loss_lots])
        proceeds = proceeds + sell_proceeds @ v.sell
    if d.etf_rebal_lots:
        rebal_proceeds = np.array([float(lot.market_value) for lot in d.etf_rebal_lots])
        proceeds = proceeds + rebal_proceeds @ v.rebal
    if d.stk_loss_lots:
        harvest_proceeds = np.array([float(lot.market_value) for lot in d.stk_loss_lots])
        proceeds = proceeds + harvest_proceeds @ v.harvest
    if d.symbols_list:
        # Gain-lot MV only — see docstring for why total_mv double-counts.
        consol_gain_proceeds = np.array([
            sum(float(lot.market_value)
                for lot in d.symbol_infos[s].gaining_lots)
            for s in d.symbols_list
        ])
        if np.any(consol_gain_proceeds > 0):
            proceeds = proceeds + consol_gain_proceeds @ v.consol
    return proceeds


def _c10_budget(v: _Vars, d: ProblemData) -> list:
    """C10: budget constraint — buys are funded by cash plus sale proceeds.

    See sell_proceeds_expr for what counts as proceeds.
    """
    budget_ub = max(0.0, float(d.cash_available) - float(d.config.min_cash_reserve))
    if not d.classes:
        return []
    spending = cp.sum(v.buy) if v.buy is not None else cp.Constant(0.0)
    if d.allocation_anchor is not None or d.composition_model is not None:
        # Locked allocations and company bands must be fundable at buy limits. Otherwise
        # execution sizing would silently pay for consolidation by cutting
        # stock exposure. Conservative per-lot fees; final orders are checked
        # independently with their actual prices, quantities and commissions.
        from .costs import _txn_cost, _buy_cost_rate
        spending = spending * (1 + float(d.config.buy_limit_buffer) + _buy_cost_rate(d.config))
        spending += float(d.config.min_commission) * len(d.buy_symbols_list)
        for lots, var in ((d.etf_loss_lots, v.sell), (d.stk_loss_lots, v.harvest),
                          (d.etf_rebal_lots, v.rebal)):
            if lots:
                spending += np.array([_txn_cost(l.market_value, l.quantity, d.config) for l in lots]) @ var
        if d.symbols_list:
            spending += np.array([sum(_txn_cost(l.market_value, l.quantity, d.config)
                                      for l in d.symbol_infos[s].gaining_lots)
                                  for s in d.symbols_list]) @ v.consol
    budget_constraint = spending - sell_proceeds_expr(v, d) <= budget_ub
    budget_constraint._name = "budget"
    return [budget_constraint]


def _c11_allocation_drift(v: _Vars, r: _Rates, d: ProblemData) -> list:
    """C11: drift band + harvest reinvestment floor + cashflow bond floor.

    The post-trade delta per class counts every leg the plan executes:
    buys in, and ETF sells, rebal trims, stock harvests, and consolidation
    gain-lot sells out (single-name stocks map to classes via
    OptLot.asset_class, usually "US"). See the inline comments for how the
    harvest and consol terms split the consolidated symbol's MV without
    double-counting its loss lots.

    For the Bonds class, the lower bound is raised to the cashflow bond
    floor when future cash outflows require preserving bond holdings.
    This integrates asset-liability management into the optimization
    rather than pre-filtering lots.

    Harvest reinvestment floor: for any class with ETF loss lots, the
    post-trade allocation must stay at or above min(current, target).
    This ensures TLH is a swap — proceeds replace the sold class first,
    and only the overweight excess flows to other classes.

    Ref: Jones et al. (2009) "Integrating Asset-Liability Risk
    Management with Portfolio Optimization for Individual Investors"
    — cash-flow matching a portion of the portfolio within the
    optimization framework.
    """
    harvest_classes = {cls for lot in d.etf_loss_lots for cls, weight in (lot.exposure or ((lot.asset_class, Decimal(1)),)) if weight > 0}
    constraints = []
    for cls in d.classes:
        A_c = float(d.allocation.get(cls, Decimal("0")))
        tgt = float(d.target_pct.get(cls, Decimal("0")))
        band_lo_pct = tgt - d.drift_band
        band_hi_pct = tgt + d.drift_band

        # Asymmetric widening: relax constraint in the direction the
        # target is moving (self-correcting drift).
        if d.target_forward_pct is not None:
            tgt_fwd = float(d.target_forward_pct.get(cls, Decimal("0")))
            direction = tgt_fwd - tgt  # positive = target rising
            if direction > 0:
                # Target rising → underweight self-corrects → widen low side
                band_lo_pct -= abs(direction)
            elif direction < 0:
                # Target falling → overweight self-corrects → widen high side
                band_hi_pct += abs(direction)

        band_lo = band_lo_pct * r.V
        band_hi = band_hi_pct * r.V
        lo = min(A_c, band_lo)
        hi = max(A_c, band_hi)

        # Harvest reinvestment floor: when a class has harvestable ETF
        # lots, ensure post-trade allocation stays at or above target
        # (or current, if already below target).  This prevents the
        # solver from redirecting harvest proceeds to other classes.
        if cls in harvest_classes:
            target_dollars = tgt * r.V
            lo = max(lo, min(A_c, target_dollars))

        # Raise the floor for bonds when a cashflow reserve is active.
        if cls == "Bonds" and d.cashflow_bond_floor > 0:
            lo = max(lo, d.cashflow_bond_floor)

        # Buy delta: sum over symbol-level buy vars for this class
        buy_mask = np.array([
            float(d.buy_exposures.get(sym, {sym_cls: Decimal(1)}).get(cls, 0))
            for sym, sym_cls in d.buy_symbols_list
        ])
        if v.buy is not None and len(d.buy_symbols_list) > 0 and np.any(buy_mask):
            delta = buy_mask @ v.buy
        else:
            delta = 0
        if d.etf_loss_lots:
            etf_mv = _mv_in_class(d.etf_loss_lots, cls)
            if np.any(etf_mv > 0):
                delta = delta - etf_mv @ v.sell
        if d.etf_rebal_lots:
            rebal_mv = _mv_in_class(d.etf_rebal_lots, cls)
            if np.any(rebal_mv > 0):
                delta = delta - rebal_mv @ v.rebal
        # Stock-harvest sells leave this class too. Every harvested loss
        # lot is a real sell order (and consolidation's loss-lot leg rides
        # on harvest via C4), so its MV must exit the class here — leaving
        # it out made harvest sells invisible to drift, the same bug class
        # as the phantom consolidations.
        if d.stk_loss_lots:
            stk_mv = _mv_in_class(d.stk_loss_lots, cls)
            if np.any(stk_mv > 0):
                delta = delta - stk_mv @ v.harvest
        # Consolidation: when consol[s]=1 the symbol's ENTIRE position
        # leaves its class. The loss-lot half is already subtracted by the
        # harvest term just above (C4 ties consol=1 => all loss lots
        # harvested), so use GAIN-lot MV only here — full-symbol MV would
        # subtract the consolidated loss lots twice.
        if d.symbols_list:
            consol_gain_mv = np.array([
                sum(_mv_in_class(list(d.symbol_infos[s].gaining_lots), cls))
                for s in d.symbols_list
            ])
            if np.any(consol_gain_mv > 0):
                delta = delta - consol_gain_mv @ v.consol
        constraints.append(delta >= lo - A_c)
        constraints.append(delta <= hi - A_c)
        if d.allocation_anchor is not None:
            constraints.append(A_c + delta == d.allocation_anchor.get(cls, 0.0))

        # Track signed deviation from target for quadratic tracking error.
        if v.drift_dev is not None:
            post_trade = A_c + delta
            target_dollars = tgt * r.V
            constraints.append(v.drift_dev[d.cls_idx[cls]] == post_trade - target_dollars)
    return constraints


def _c12_rebal_wash(v: _Vars, etf_rebal_lots: list[OptLot]) -> list:
    """C12: rebal wash restriction — loss lots only.

    Wash-sale (IRS §1091) and CRA superficial-loss rules restrict only
    sales at a loss, so a recently-bought lot standing at a gain may
    still be trimmed. If a near-basis gain lot fills slightly underwater,
    the disallowed sliver defers into replacement basis — not a cost
    worth locking the whole lot for the 31-day window.
    """
    return [v.rebal[i] == 0
            for i, lot in enumerate(etf_rebal_lots)
            if lot.wash_restricted and float(lot.pnl) < 0]


def _c13_no_double_sell(v: _Vars, etf_rebal_lots: list[OptLot],
                        etf_loss_lots: list[OptLot]) -> list:
    """C13: no double-selling."""
    constraints = []
    for ri, rlot in enumerate(etf_rebal_lots):
        for ei, elot in enumerate(etf_loss_lots):
            if rlot.idx == elot.idx:
                constraints.append(v.rebal[ri] + v.sell[ei] <= 1)
    return constraints


def _c14_rebal_fraction_bounds(v: _Vars, etf_rebal_lots: list[OptLot]) -> list:
    """C14: rebal is a sell fraction of the lot — at most the whole lot.

    (Lower bound comes from nonneg=True at variable creation.)
    """
    if not etf_rebal_lots or v.rebal is None:
        return []
    return [v.rebal <= 1]


def _buy_big_m(d: ProblemData) -> float:
    """Upper bound on any single buy: cash plus everything the plan could sell."""
    cash = max(0.0, float(d.cash_available) - float(d.config.min_cash_reserve))
    sellable = sum(float(lot.market_value) for lot in (
        list(d.etf_loss_lots) + list(d.etf_rebal_lots) + list(d.stk_loss_lots)))
    sellable += sum(
        float(lot.market_value)
        for info in d.symbol_infos.values() for lot in info.gaining_lots)
    return cash + sellable + 1.0


def _c15_no_buy_of_loss_sold_symbol(v: _Vars, d: ProblemData) -> list:
    """C15: buying a symbol and selling one of its lots at a loss is a wash.

    Ties the buy to the harvest decision instead of pre-blocking every
    fund that happens to hold a loss lot (which sent US buys into a new
    ticker because of a wash-restricted -$3K VTI lot the plan could not
    even sell). For binary sells the constraint is exact; for continuous
    rebal fractions a binary sell gate enforces the same exact exclusion.
    Post-extraction validation checks the emitted symbol orders again.
    """
    if v.buy is None or not d.buy_symbols_list:
        return []
    # Written as buy/M <= 1 - x rather than buy <= M(1 - x): same
    # feasible set, unit-scale coefficients (M is dollar-scale, ~1e6).
    inv_m = 1.0 / _buy_big_m(d)
    constraints = []
    for j, (sym, _cls) in enumerate(d.buy_symbols_list):
        for i, lot in enumerate(d.etf_loss_lots):
            if lot.symbol == sym:
                constraints.append(inv_m * v.buy[j] <= 1 - v.sell[i])
        # Stocks are buyable too: harvesting a stock's loss lot excludes
        # buying that stock in the same plan.
        if v.harvest is not None:
            for i, lot in enumerate(d.stk_loss_lots):
                if lot.symbol == sym:
                    constraints.append(inv_m * v.buy[j] <= 1 - v.harvest[i])
        loss_rebal = [i for i, lot in enumerate(d.etf_rebal_lots)
                      if lot.symbol == sym and float(lot.pnl) < 0]
        if loss_rebal:
            sold = cp.Variable(boolean=True, name=f"loss_sell_{sym}")
            constraints.append(inv_m * v.buy[j] <= 1 - sold)
            constraints.extend(v.rebal[i] <= sold for i in loss_rebal)
    return constraints


def _c16_new_ticker_gate(v: _Vars, d: ProblemData) -> list:
    """C16: a buy of a symbol not currently held flips its `opens` binary.

    The objective charges simplification_value per opened ticker — the
    mirror of the credit for closing one — so the solver prefers a held
    fund over its swap target unless the harvest actually needs the swap.
    """
    if v.opens is None or v.buy is None:
        return []
    inv_m = 1.0 / _buy_big_m(d)
    return [inv_m * v.buy[j] <= v.opens[k] for k, j in enumerate(d.new_buy_idx)]


def _c17_executable_quantities(v: _Vars, d: ProblemData) -> list:
    """Whole-share specific-lot sales, or every share of a complete exit.

    IBKR Tax Optimizer cannot match fractional shares. Encode the restriction
    before solving so the proposed tax benefit describes executable quantities.
    Every source lot participates in a full exit, even if it isn't sellable.
    """
    if not d.source_quantities:
        return []
    from .joint_tax import lot_decisions
    fractions = {}
    for lot, decision in lot_decisions(v, d):
        fractions[lot.idx] = fractions.get(lot.idx, 0) + decision
    active_symbols = {d.source_quantities[i][0] for i in fractions}
    fractional_symbols = {symbol for symbol, qty in d.source_quantities.values()
                          if qty % 1 and symbol in active_symbols}
    exits = {symbol: cp.Variable(boolean=True, name=f"full_exit_{symbol}")
             for symbol in fractional_symbols}
    constraints = []
    trim_indices = {lot.idx for lot in d.etf_rebal_lots}
    for idx, (symbol, qty) in d.source_quantities.items():
        fraction = fractions.get(idx, cp.Constant(0))
        if symbol in exits:
            constraints.append(fraction >= exits[symbol])
        # A binary whole-lot sale of an integral quantity already satisfies
        # this equation. Keep the full-exit constraint above for every lot.
        if idx not in fractions or (idx not in trim_indices and not qty % 1):
            continue
        whole = cp.Variable(integer=True, name=f"sale_shares_{idx}")
        remainder = float(qty % 1) * exits.get(symbol, 0)
        constraints += [whole >= 0, whole <= int(qty),
                        float(qty) * fraction == whole + remainder]
    return constraints


def _build_constraints(
    v: _Vars,
    r: _Rates,
    d: ProblemData,
) -> list:
    """Build all MIP constraints (C1-C13)."""
    if not d.required_exits.issubset(d.sym_idx):
        raise ValueError("Required exit is not an eligible consolidation candidate")
    from .composition import constraints as company_constraints
    return (
        [v.consol[d.sym_idx[s]] == 1 for s in sorted(d.required_exits)]
        + _c2_wash_restrictions(v, d.etf_loss_lots)
        + _c3_stock_wash_restrictions(v, d.stk_loss_lots)
        + _c4_consol_requires_harvest(v, d.symbol_infos, d.sym_idx)
        + _c5_loss_accounting(v, d)
        + _c6_gain_accounting(v, d)
        + _c7_c8_c9_absorption(v, r, d)
        + _c10_budget(v, d)
        + _c11_allocation_drift(v, r, d)
        + _c12_rebal_wash(v, d.etf_rebal_lots)
        + _c13_no_double_sell(v, d.etf_rebal_lots, d.etf_loss_lots)
        + _c14_rebal_fraction_bounds(v, d.etf_rebal_lots)
        + _c15_no_buy_of_loss_sold_symbol(v, d)
        + _c16_new_ticker_gate(v, d)
        + _c17_executable_quantities(v, d)
        + company_constraints(v, d)
    )
