"""Property-based tests for IRS Schedule D netting rules.

These tests generate thousands of random tax scenarios via hypothesis and
verify that mathematical invariants always hold. This complements the
scenario tests in test_tax_math.py — scenarios verify specific cases are
correct, properties verify that no combination of inputs can break the
conservation laws or sign rules.

The key invariant is CONSERVATION: every dollar of gains and losses must
end up somewhere — as tax paid, ordinary offset, or carryforward. If the
conservation law holds for all inputs, the netting logic is consistent.
"""

from decimal import Decimal

from hypothesis import given, settings, assume
from hypothesis import strategies as st

from src.planner.tax_math import compute_irs_netting, compute_marginal_loss_rate

D = Decimal

# Strategy: non-negative Decimals suitable for dollar amounts.
# Cap at $10M to avoid slow Decimal arithmetic on huge numbers.
_dollars = st.decimals(min_value=0, max_value=10_000_000, places=2,
                       allow_nan=False, allow_infinity=False)

# Tax rates: reasonable range (0% to 50%)
_rate = st.decimals(min_value=Decimal("0.01"), max_value=Decimal("0.50"),
                    places=2, allow_nan=False, allow_infinity=False)


class TestIRSNettingProperties:
    """Invariants that must hold for ALL combinations of gains/losses."""

    @given(
        gains_st=_dollars, losses_st=_dollars,
        gains_lt=_dollars, losses_lt=_dollars,
        cf_st=_dollars, cf_lt=_dollars,
        rate_st=_rate, rate_lt=_rate,
    )
    @settings(max_examples=2000)
    def test_tax_sign_matches_overall(self, gains_st, losses_st, gains_lt,
                                      losses_lt, cf_st, cf_lt, rate_st, rate_lt):
        """Gain year → positive tax. Loss year → negative tax (savings).
        Zero → zero tax."""
        pos = compute_irs_netting(
            gains_st=gains_st, losses_st=losses_st,
            gains_lt=gains_lt, losses_lt=losses_lt,
            carryforward_st=cf_st, carryforward_lt=cf_lt,
            rate_st=rate_st, rate_lt=rate_lt,
        )
        if pos.overall_net > 0:
            assert pos.tax_owed > 0, f"Gain year but tax_owed={pos.tax_owed}"
        elif pos.overall_net < 0:
            assert pos.tax_owed <= 0, f"Loss year but tax_owed={pos.tax_owed}"
        else:
            assert pos.tax_owed == 0, f"Zero year but tax_owed={pos.tax_owed}"

    @given(
        gains_st=_dollars, losses_st=_dollars,
        gains_lt=_dollars, losses_lt=_dollars,
        cf_st=_dollars, cf_lt=_dollars,
        rate_st=_rate, rate_lt=_rate,
    )
    @settings(max_examples=2000)
    def test_ordinary_offset_bounded(self, gains_st, losses_st, gains_lt,
                                     losses_lt, cf_st, cf_lt, rate_st, rate_lt):
        """Ordinary offset is between 0 and min($3000, total_loss)."""
        pos = compute_irs_netting(
            gains_st=gains_st, losses_st=losses_st,
            gains_lt=gains_lt, losses_lt=losses_lt,
            carryforward_st=cf_st, carryforward_lt=cf_lt,
            rate_st=rate_st, rate_lt=rate_lt,
        )
        assert pos.ordinary_offset >= 0
        assert pos.ordinary_offset <= D("3000")
        if pos.overall_net < 0:
            assert pos.ordinary_offset <= abs(pos.overall_net)

    @given(
        gains_st=_dollars, losses_st=_dollars,
        gains_lt=_dollars, losses_lt=_dollars,
        cf_st=_dollars, cf_lt=_dollars,
        rate_st=_rate, rate_lt=_rate,
    )
    @settings(max_examples=2000)
    def test_carryforward_non_negative(self, gains_st, losses_st, gains_lt,
                                       losses_lt, cf_st, cf_lt, rate_st, rate_lt):
        """Carryforward is always non-negative."""
        pos = compute_irs_netting(
            gains_st=gains_st, losses_st=losses_st,
            gains_lt=gains_lt, losses_lt=losses_lt,
            carryforward_st=cf_st, carryforward_lt=cf_lt,
            rate_st=rate_st, rate_lt=rate_lt,
        )
        assert pos.new_carryforward_st >= 0, f"ST CF={pos.new_carryforward_st}"
        assert pos.new_carryforward_lt >= 0, f"LT CF={pos.new_carryforward_lt}"

    @given(
        gains_st=_dollars, losses_st=_dollars,
        gains_lt=_dollars, losses_lt=_dollars,
        cf_st=_dollars, cf_lt=_dollars,
        rate_st=_rate, rate_lt=_rate,
    )
    @settings(max_examples=2000)
    def test_carryforward_only_in_loss_years(self, gains_st, losses_st, gains_lt,
                                              losses_lt, cf_st, cf_lt, rate_st, rate_lt):
        """Carryforward is zero in gain years and zero years."""
        pos = compute_irs_netting(
            gains_st=gains_st, losses_st=losses_st,
            gains_lt=gains_lt, losses_lt=losses_lt,
            carryforward_st=cf_st, carryforward_lt=cf_lt,
            rate_st=rate_st, rate_lt=rate_lt,
        )
        if pos.overall_net >= 0:
            assert pos.new_carryforward_st == 0
            assert pos.new_carryforward_lt == 0

    @given(
        gains_st=_dollars, losses_st=_dollars,
        gains_lt=_dollars, losses_lt=_dollars,
        cf_st=_dollars, cf_lt=_dollars,
        rate_st=_rate, rate_lt=_rate,
    )
    @settings(max_examples=2000)
    def test_loss_year_conservation(self, gains_st, losses_st, gains_lt,
                                    losses_lt, cf_st, cf_lt, rate_st, rate_lt):
        """CONSERVATION LAW (loss years): every dollar of net loss goes to
        either ordinary offset or carryforward. No dollars appear or vanish.

        |overall_net| == ordinary_offset + carryforward_st + carryforward_lt
        """
        pos = compute_irs_netting(
            gains_st=gains_st, losses_st=losses_st,
            gains_lt=gains_lt, losses_lt=losses_lt,
            carryforward_st=cf_st, carryforward_lt=cf_lt,
            rate_st=rate_st, rate_lt=rate_lt,
        )
        if pos.overall_net < 0:
            total_loss = abs(pos.overall_net)
            accounted = pos.ordinary_offset + pos.new_carryforward_st + pos.new_carryforward_lt
            assert total_loss == accounted, (
                f"Conservation violated: |{pos.overall_net}| = {total_loss}, "
                f"but offset({pos.ordinary_offset}) + cf_st({pos.new_carryforward_st}) "
                f"+ cf_lt({pos.new_carryforward_lt}) = {accounted}"
            )

    @given(
        gains_st=_dollars, losses_st=_dollars,
        gains_lt=_dollars, losses_lt=_dollars,
        cf_st=_dollars, cf_lt=_dollars,
        rate_st=_rate, rate_lt=_rate,
    )
    @settings(max_examples=2000)
    def test_gain_year_tax_bounded(self, gains_st, losses_st, gains_lt,
                                   losses_lt, cf_st, cf_lt, rate_st, rate_lt):
        """In gain years, tax can't exceed overall_net × max(rate_st, rate_lt).
        You never pay more tax than the worst-case rate on the entire gain."""
        pos = compute_irs_netting(
            gains_st=gains_st, losses_st=losses_st,
            gains_lt=gains_lt, losses_lt=losses_lt,
            carryforward_st=cf_st, carryforward_lt=cf_lt,
            rate_st=rate_st, rate_lt=rate_lt,
        )
        if pos.overall_net > 0:
            max_rate = max(rate_st, rate_lt)
            assert pos.tax_owed <= pos.overall_net * max_rate + D("0.01"), (
                f"Tax {pos.tax_owed} exceeds max possible "
                f"{pos.overall_net} × {max_rate} = {pos.overall_net * max_rate}"
            )

    @given(
        gains_st=_dollars, losses_st=_dollars,
        gains_lt=_dollars, losses_lt=_dollars,
        cf_st=_dollars, cf_lt=_dollars,
        rate_st=_rate, rate_lt=_rate,
    )
    @settings(max_examples=2000)
    def test_gain_year_tax_at_least_min_rate(self, gains_st, losses_st, gains_lt,
                                              losses_lt, cf_st, cf_lt, rate_st, rate_lt):
        """In gain years, tax is at least overall_net × min(rate_st, rate_lt).
        You always pay at least the preferential rate on the gain."""
        pos = compute_irs_netting(
            gains_st=gains_st, losses_st=losses_st,
            gains_lt=gains_lt, losses_lt=losses_lt,
            carryforward_st=cf_st, carryforward_lt=cf_lt,
            rate_st=rate_st, rate_lt=rate_lt,
        )
        if pos.overall_net > 0:
            min_rate = min(rate_st, rate_lt)
            assert pos.tax_owed >= pos.overall_net * min_rate - D("0.01"), (
                f"Tax {pos.tax_owed} below minimum "
                f"{pos.overall_net} × {min_rate} = {pos.overall_net * min_rate}"
            )

    @given(
        gains_st=_dollars, losses_st=_dollars,
        gains_lt=_dollars, losses_lt=_dollars,
        cf_st=_dollars, cf_lt=_dollars,
        rate_st=_rate, rate_lt=_rate,
    )
    @settings(max_examples=2000)
    def test_net_st_lt_sum_to_overall(self, gains_st, losses_st, gains_lt,
                                      losses_lt, cf_st, cf_lt, rate_st, rate_lt):
        """net_st + net_lt always equals overall_net."""
        pos = compute_irs_netting(
            gains_st=gains_st, losses_st=losses_st,
            gains_lt=gains_lt, losses_lt=losses_lt,
            carryforward_st=cf_st, carryforward_lt=cf_lt,
            rate_st=rate_st, rate_lt=rate_lt,
        )
        assert pos.net_st + pos.net_lt == pos.overall_net

    @given(
        gains_st=_dollars, losses_st=_dollars,
        gains_lt=_dollars, losses_lt=_dollars,
        cf_st=_dollars, cf_lt=_dollars,
        rate_st=_rate, rate_lt=_rate,
    )
    @settings(max_examples=2000)
    def test_loss_year_tax_saved_equals_offset_times_rate(
        self, gains_st, losses_st, gains_lt, losses_lt, cf_st, cf_lt, rate_st, rate_lt
    ):
        """In loss years, tax saved = ordinary_offset × rate_st.
        The $3K deduction always saves at the ordinary income rate."""
        pos = compute_irs_netting(
            gains_st=gains_st, losses_st=losses_st,
            gains_lt=gains_lt, losses_lt=losses_lt,
            carryforward_st=cf_st, carryforward_lt=cf_lt,
            rate_st=rate_st, rate_lt=rate_lt,
        )
        if pos.overall_net < 0:
            expected_saved = -(pos.ordinary_offset * rate_st)
            assert pos.tax_owed == expected_saved, (
                f"Tax saved {pos.tax_owed} != -({pos.ordinary_offset} × {rate_st}) = {expected_saved}"
            )
