"""Shared helpers for the optimizer module."""

from decimal import Decimal, ROUND_DOWN

import cvxpy as cp
import numpy as np

from .types import LotAction, OptLot


def _extract_actions(
    var: cp.Variable,
    lots: list[OptLot],
    action: str,
    tol: float = 0.5,
) -> list[LotAction]:
    """Read binary decisions from a solved variable into LotActions."""
    return [
        LotAction(
            lot_idx=lot.idx,
            symbol=lot.symbol,
            action=action,
            market_value=lot.market_value,
            pnl=lot.pnl,
            quantity=lot.quantity,
        )
        for i, lot in enumerate(lots)
        if var.value[i] > tol
    ]


def _extract_fractional_actions(
    var: cp.Variable,
    lots: list[OptLot],
    action: str,
    eps: float = 0.005,
) -> list[LotAction]:
    """Read continuous [0,1] decisions into share-rounded LotActions.

    Shares are the market's atomic unit, not lots: a specific-lot sell
    order can take part of a lot. The solved fraction is rounded to whole
    shares and market_value/pnl are scaled to the shares actually sold,
    so downstream tax accounting matches the emitted order exactly.
    """
    actions: list[LotAction] = []
    if var is None or var.value is None:
        return actions
    for i, lot in enumerate(lots):
        frac = max(Decimal(0), min(Decimal(1), Decimal(str(var.value[i]))))
        raw = frac * lot.quantity
        # Integer constraints have solver tolerances; don't turn 10-1e-8 into
        # an unsupported 9.999999-share order. Never exceed source quantity.
        nearest = raw.to_integral_value()
        if abs(raw - nearest) <= Decimal("0.00001") and nearest <= lot.quantity:
            shares = nearest
        elif abs(raw - lot.quantity) <= Decimal("0.00001"):
            shares = lot.quantity
        else:
            shares = min(lot.quantity, raw.quantize(Decimal("0.000001"), rounding=ROUND_DOWN))
        if shares <= 0:
            continue
        scale = shares / lot.quantity
        actions.append(LotAction(
            lot_idx=lot.idx, symbol=lot.symbol, action=action,
            market_value=lot.market_value * scale, pnl=lot.pnl * scale,
            quantity=shares,
        ))
    return actions


def _mv_in_class(lots: list[OptLot], cls: str) -> np.ndarray:
    """Build a vector of market values for lots in `cls`, zero elsewhere."""
    return np.array([
        float(lot.market_value) * float(dict(lot.exposure or ((lot.asset_class, Decimal(1)),)).get(cls, 0))
        for lot in lots
    ])
