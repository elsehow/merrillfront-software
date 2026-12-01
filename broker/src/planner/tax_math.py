"""Compatibility adapters to Merrillfront tax and valuation expressions.

There are no jurisdiction rules here; the local Rust compiler supplies them.
"""

from dataclasses import dataclass
from decimal import Decimal

from .constants import IRS_LOSS_DEDUCTION_LIMIT


@dataclass(frozen=True)
class TaxPosition:
    """Result of IRS capital gains netting."""

    net_st: Decimal
    net_lt: Decimal
    overall_net: Decimal
    tax_owed: Decimal  # positive = owe, negative = saved
    ordinary_offset: Decimal  # losses applied to ordinary income
    new_carryforward_st: Decimal
    new_carryforward_lt: Decimal


def compute_irs_netting(
    gains_st: Decimal,
    losses_st: Decimal,
    gains_lt: Decimal,
    losses_lt: Decimal,
    carryforward_st: Decimal = Decimal("0"),
    carryforward_lt: Decimal = Decimal("0"),
    rate_st: Decimal = Decimal("0.32"),
    rate_lt: Decimal = Decimal("0.24"),
    ordinary_cap: Decimal = IRS_LOSS_DEDUCTION_LIMIT,
) -> TaxPosition:
    """Compute tax using IRS Schedule D netting rules.

    Steps:
    1. Net within ST bucket: gains - losses - carryforward
    2. Net within LT bucket: gains - losses - carryforward
    3. Cross-net if one positive and one negative
    4. Gain year: tax at appropriate rate
    5. Loss year: min($3K, |loss|) offsets ordinary income, rest carries forward

    Args:
        gains_st: Short-term gains realized (positive).
        losses_st: Short-term losses realized (positive number).
        gains_lt: Long-term gains realized (positive).
        losses_lt: Long-term losses realized (positive number).
        carryforward_st: ST loss carryforward from prior years (positive).
        carryforward_lt: LT loss carryforward from prior years (positive).
        rate_st: Short-term / ordinary income tax rate.
        rate_lt: Long-term preferential rate.
        ordinary_cap: Annual cap on loss offset against ordinary income.

    Returns:
        TaxPosition with all fields computed.
    """
    from .merrillfront_tax import compile_tax, evaluate
    values = evaluate(compile_tax('netting'), {'st': gains_st-losses_st-carryforward_st,
                     'lt': gains_lt-losses_lt-carryforward_lt, 'cap': ordinary_cap})
    tax = values.pop('taxable_st') * rate_st + values.pop('taxable_lt') * rate_lt - values['ordinary_offset'] * rate_st
    return TaxPosition(**values, tax_owed=tax)


def compute_marginal_loss_rate(
    current_overall: Decimal,
    expected_future_gains: Decimal,
    rate_st: Decimal = Decimal("0.32"),
    rate_lt: Decimal = Decimal("0.24"),
    discount_rate: Decimal = Decimal("0.05"),
    ordinary_cap: Decimal = IRS_LOSS_DEDUCTION_LIMIT,
) -> Decimal:
    """Marginal value of one more dollar of harvested loss.

    Given the current net tax position and expected future gains,
    compute the present value of harvesting one more dollar of loss.

    Three regimes:
    - current_overall > 0: loss directly offsets a gain (rate_st)
    - -ordinary_cap ≤ current_overall ≤ 0: loss creates ordinary offset (rate_st)
    - current_overall < -ordinary_cap: loss enters carryforward
        - if carryforward < expected_future_gains: offset future gain (rate_lt × δ)
        - otherwise: $3K/yr drip (rate_st × δ^n, declining)

    Args:
        current_overall: Current net ST+LT position (negative = net loss).
        expected_future_gains: Expected future gains the carryforward will offset.
        rate_st: Short-term / ordinary income tax rate.
        rate_lt: Long-term capital gains rate.
        discount_rate: Annual discount rate for PV computation.
        ordinary_cap: Annual ordinary income offset cap ($3,000).
    """
    from .merrillfront_tax import compile_tax, evaluate
    return evaluate(compile_tax('loss_rates', position=current_overall, future_gains=expected_future_gains,
        rate_st=rate_st, rate_lt=rate_lt, discount=discount_rate, cap=ordinary_cap), {})['single']


def compute_carryforward_rate(
    starting_overall: Decimal,
    expected_future_gains: Decimal,
    rate_st: Decimal = Decimal("0.32"),
    rate_lt: Decimal = Decimal("0.24"),
    discount_rate: Decimal = Decimal("0.05"),
) -> Decimal:
    """Compute the per-dollar value of carryforward at the current level.

    This is the rate used by the MIP for the deep-loss regime where
    additional losses add to the carryforward. It's the marginal value
    of the next dollar pushed into the carryforward queue.

    This is called once before building the MIP. The MIP uses this
    as a constant coefficient.
    """
    return compute_marginal_loss_rate(
        current_overall=starting_overall,
        expected_future_gains=expected_future_gains,
        rate_st=rate_st,
        rate_lt=rate_lt,
        discount_rate=discount_rate,
    )


def compute_carryforward_rates(
    starting_overall: Decimal,
    expected_future_gains: Decimal,
    rate_st: Decimal = Decimal("0.32"),
    rate_lt: Decimal = Decimal("0.24"),
    discount_rate: Decimal = Decimal("0.05"),
    ordinary_cap: Decimal = IRS_LOSS_DEDUCTION_LIMIT,
) -> tuple[Decimal, Decimal]:
    """Compute per-dollar carryforward value for ST and LT losses separately.

    Returns (cv_st, cv_lt). Per IRS netting rules, ST losses offset ST
    gains first (saving rate_st) while LT losses offset LT gains first
    (saving rate_lt). This distinction matters in the gain-offset and
    carryforward-with-future-gains regimes.

    In the $3K deduction regime, both save at the ordinary rate (rate_st).
    In the deep carryforward drip regime, both converge to the same
    deeply-discounted value.
    """
    from .merrillfront_tax import compile_tax, evaluate
    v = evaluate(compile_tax('loss_rates', position=starting_overall, future_gains=expected_future_gains,
        rate_st=rate_st, rate_lt=rate_lt, discount=discount_rate, cap=ordinary_cap), {})
    return v['st'], v['lt']
