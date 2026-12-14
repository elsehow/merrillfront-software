"""Both exit doors, priced on an invented book through the real tax engine.

The departure and expatriation estimates had no test, and the page that shows
them swallows every error, so a break would only have removed the figures.
"""
from dataclasses import replace
from datetime import date
from decimal import Decimal

import pytest

from src.planner.ca_ledger import UnrealizedPosition
from src.planner.consolidation import YtdTaxPosition
from src.planner.exit_tax import compute_exit_scenarios
from src.planner.types import TaxLot
from tests.planner import test_tax

AS_OF = date(2026, 6, 30)
FX = Decimal("1.25")
EXCLUSION = Decimal("800000")
NOTHING_REALIZED = YtdTaxPosition(Decimal(0), Decimal(0), Decimal(0), Decimal(0))


def profile(**changes):
    base = test_tax.TestEstimateAnnualTax()._profile()
    return replace(base, **{'us_877a_exclusion': EXCLUSION, 'us_877a_exclusion_year': AS_OF.year, **changes})


def lot(gain, *, long_term=True):
    opened = date(2020, 1, 2) if long_term else date(2026, 3, 2)
    return TaxLot(symbol='INVENTED', quantity=Decimal(1), cost_basis=Decimal("1000000"), open_date=opened,
                  market_price=Decimal("1000000") + Decimal(gain), holding_period_date=opened)


def scenarios(lots, ca_gain_cad, *, bank=Decimal(0), **options):
    us_lt = sum((item.unrealized_pnl for item in lots if item.is_long_term(as_of=AS_OF)), Decimal(0))
    us_st = sum((item.unrealized_pnl for item in lots if not item.is_long_term(as_of=AS_OF)), Decimal(0))
    return compute_exit_scenarios(
        options.pop('profile', profile()), lots, NOTHING_REALIZED,
        UnrealizedPosition(us_st_usd=us_st, us_lt_usd=us_lt, ca_net_cad=Decimal(ca_gain_cad)),
        Decimal(0), bank, Decimal(0), FX, AS_OF, **options)


def test_a_book_with_no_built_in_gain_owes_nothing_at_either_door():
    result = scenarios([lot(0)], 0)
    assert result.ca_departure_tax_cad == 0 and result.us_expatriation_tax_usd == 0
    assert result.us_niit_usd == 0 and result.us_exclusion_applied_usd == 0


def test_departure_deems_the_whole_book_sold_and_includes_half_the_gain():
    result = scenarios([lot(400000)], 500000)
    assert result.ca_deemed_gain_cad == Decimal("500000")
    assert result.ca_taxable_gain_cad == Decimal("250000")
    assert result.ca_departure_tax_cad > 0
    assert result.ca_departure_tax_usd * FX == result.ca_departure_tax_cad


def test_gain_exempt_from_the_deemed_disposition_is_left_out_of_it():
    result = scenarios([lot(400000)], 500000, ca_exempt_gain_cad=Decimal("100000"))
    assert result.ca_deemed_gain_cad == Decimal("400000")
    assert result.ca_taxable_gain_cad == Decimal("200000")


def test_a_loss_bank_shelters_the_regular_tax_on_departure_but_not_the_minimum_tax():
    """ITA 127.52: a carried net capital loss shelters only half the gain in the minimum-tax base."""
    sheltered = scenarios([lot(1600000)], 2000000, bank=Decimal("1000000"))
    assert sheltered.ca_taxable_gain_cad == 0
    assert sheltered.ca_bank_after_cad == 0
    assert sheltered.ca_departure_tax_cad > Decimal("100000")


def test_built_in_gain_within_the_exclusion_is_not_taxed_on_expatriation():
    result = scenarios([lot(500000)], 0)
    assert result.us_net_builtin_gain_usd == Decimal("500000")
    assert result.us_exclusion_applied_usd == Decimal("500000")
    assert (result.us_taxable_st_usd, result.us_taxable_lt_usd) == (0, 0)
    assert result.us_expatriation_tax_usd == 0 and result.us_niit_usd == 0


def test_only_built_in_gain_above_the_exclusion_is_taxed_on_expatriation():
    result = scenarios([lot(1000000)], 0)
    assert result.us_exclusion_applied_usd == EXCLUSION
    assert result.us_taxable_lt_usd == Decimal("200000") and result.us_taxable_st_usd == 0
    # The proved engine applies statutory NIIT even when the legacy search
    # fixture's optional threshold is zero: 15% regular + 3.8% NIIT.
    assert result.us_niit_usd == Decimal("7600")
    assert result.us_expatriation_tax_usd == Decimal("37600")


def test_the_exclusion_comes_off_short_and_long_term_gain_in_proportion():
    result = scenarios([lot(400000, long_term=False), lot(1200000)], 0)
    assert result.us_exclusion_applied_usd == EXCLUSION
    assert result.us_taxable_st_usd == Decimal("200000")
    assert result.us_taxable_lt_usd == Decimal("600000")


def test_the_exclusion_comes_off_gains_and_built_in_losses_absorb_what_is_left():
    result = scenarios([lot(1000000), lot(-300000)], 0)
    assert result.us_net_builtin_gain_usd == Decimal("700000")
    assert result.us_exclusion_applied_usd == EXCLUSION
    assert (result.us_taxable_st_usd, result.us_taxable_lt_usd) == (0, 0)
    assert result.us_expatriation_tax_usd <= 0


def test_an_exclusion_indexed_for_another_year_is_refused():
    stale = profile(us_877a_exclusion_year=AS_OF.year - 1)
    with pytest.raises(ValueError, match='indexed US expatriation exclusion'):
        scenarios([lot(1000000)], 0, profile=stale)


def test_exit_tax_is_the_increment_of_the_proved_engine_without_tax_search_graphs(monkeypatch):
    from src.planner import exit_tax, merrillfront_tax
    from src.planner.merrillfront_tax import assess_year, compile_tax
    assessed = []
    def record(request):
        result, audit = assess_year(request)
        assessed.append((request, result))
        return result, audit
    def no_tax_graph(operation, **parameters):
        # The existing exact calendar boundary is transported as a constant
        # program. No annual or scenario-tax graph may supply a figure.
        assert operation == 'holding_period'
        return compile_tax(operation, **parameters)
    monkeypatch.setattr(exit_tax, 'assess_year', record)
    monkeypatch.setattr(merrillfront_tax, 'compile_tax', no_tax_graph)
    r = scenarios([lot(400000, long_term=False), lot(1200000)], 2000000,
                  bank=Decimal(1000000))
    assert len(assessed) == 3  # stay, departure, expatriation
    base, departure, expatriation = [result for _, result in assessed]
    assert r.ca_departure_tax_cad == departure['canada'][0]['before_credits'] - base['canada'][0]['before_credits']
    assert r.ca_bank_after_cad == departure['canada'][0]['losses']
    assert r.us_expatriation_tax_usd == expatriation['us_before_credits'] - base['us_before_credits']
    assert r.us_niit_usd == expatriation['us_niit'] - base['us_niit']
    assert all((request['trial'] if request['operation'] == 'expatriation_year' else request)['year'] == AS_OF.year
               for request, _ in assessed)


def test_exit_character_includes_ytd_carryovers_and_capital_gain_distributions():
    ytd = YtdTaxPosition(Decimal(0), Decimal(-100000), Decimal(200000), Decimal(0))
    result = compute_exit_scenarios(
        profile(), [lot(400000, long_term=False), lot(1200000)], ytd,
        UnrealizedPosition(us_st_usd=Decimal(0), us_lt_usd=Decimal(0), ca_net_cad=Decimal(0)), Decimal(0), Decimal(0),
        Decimal(10000), FX, AS_OF, capital_gain_distributions=Decimal(10000),
        carryforward_st=Decimal(50000), carryforward_lt=Decimal(100000),
        qualified_dividends_amount=Decimal(0))
    # Exclusion leaves 200k ST + 600k LT. The engine includes YTD, carry-ins
    # and the 10k capital gain distribution in the same character netting.
    assert result.us_taxable_st_usd == Decimal(50000)
    assert result.us_taxable_lt_usd == Decimal(710000)
