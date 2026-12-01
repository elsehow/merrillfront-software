"""Validation of the few values this workflow lets the owner author directly.

Nothing here supplies a default for a choice that belongs to the owner. A
missing tolerance, benchmark or objective is an error, not a zero.
"""
from __future__ import annotations

from datetime import date

from .context import IDENTITY_BASES, OBJECTIVES, SLEEVES, TARGET_BASES, decimal

FILING_STATUSES = ('single', 'married_filing_jointly', 'married_filing_separately', 'head_of_household')


def _fraction(value, label, *, positive=False):
    number = decimal(value, label)
    if number < 0 or number > 1 or (positive and number == 0):
        raise ValueError(f'{label} must be a fraction between 0 and 1' + (' and greater than 0' if positive else ''))
    return number


def mandate(*, target_fund, target_basis, identity_basis, allocation, max_company_drift_weight,
            max_unidentified_weight, max_ignored_fund_weight, confirmed_by, confirmed_on,
            unsourced_as_unidentified=(), note=None):
    """The benchmark, matching basis, sleeve allocation and tolerances the owner selected."""
    if identity_basis not in IDENTITY_BASES:
        raise ValueError('identity basis must be one of: ' + ', '.join(IDENTITY_BASES))
    if not target_fund or target_fund != target_fund.strip().upper():
        raise ValueError('Name the benchmark fund by its upper-case ticker')
    if target_basis not in TARGET_BASES:
        raise ValueError('target basis must be one of: ' + ', '.join(TARGET_BASES))
    if set(allocation) != set(SLEEVES):
        raise ValueError('State all four sleeves explicitly: ' + ', '.join(SLEEVES))
    weights = {k: _fraction(allocation[k], k + ' sleeve') for k in SLEEVES}
    if sum(weights.values()) != 1:
        raise ValueError(f'Sleeve weights must sum to exactly 1 (they sum to {sum(weights.values())})')
    if weights['equity'] == 0:
        raise ValueError('A company-weight mandate needs a non-zero equity sleeve')
    drift = _fraction(max_company_drift_weight, 'maximum company drift', positive=True)
    unknown = None if max_unidentified_weight is None else _fraction(max_unidentified_weight, 'unidentified-stock budget')
    ignored = None if max_ignored_fund_weight is None else _fraction(max_ignored_fund_weight, 'ignored fund share limit')
    if ignored is not None and ignored >= 1:
        raise ValueError('ignored fund share limit must be below 1')
    unsourced = sorted(set(unsourced_as_unidentified or ()))
    if unsourced and unknown is None:
        raise ValueError('Accepting a holding without a source needs an explicit unidentified-stock budget')
    if target_fund in unsourced:
        raise ValueError('The benchmark itself cannot be accepted without a source')
    if not confirmed_by or not confirmed_by.strip():
        raise ValueError('Record who confirmed these values')
    return dict(target_fund=target_fund, target_basis=target_basis, identity_basis=identity_basis,
                allocation={k: str(weights[k]) for k in SLEEVES},
                max_company_drift_weight=str(drift),
                max_unidentified_weight=None if unknown is None else str(unknown),
                max_ignored_fund_weight=None if ignored is None else str(ignored),
                unsourced_as_unidentified=unsourced,
                confirmed_by=confirmed_by.strip(), confirmed_on=confirmed_on.isoformat(), note=note)


def confirmation(*, subject, fingerprint, confirmed_by, confirmed_on, note=None, **choices):
    """The owner reviewed this exact configuration; any later change needs a new record."""
    if not confirmed_by or not confirmed_by.strip():
        raise ValueError('Record who confirmed this configuration')
    return dict(subject=subject, fingerprint=fingerprint, confirmed_by=confirmed_by.strip(),
                confirmed_on=confirmed_on.isoformat(), note=note, **choices)


def objective(value, drift_band=None):
    if value not in OBJECTIVES:
        raise ValueError('objective must be one of: ' + ', '.join(OBJECTIVES))
    band = None if drift_band is None else str(_fraction(drift_band, 'asset-class drift band', positive=True))
    return dict(objective=value, drift_band=band)


def quotes(rows, *, symbols, as_of: date, max_age_days, source):
    """Explicit dated buy quotes for every purchasable symbol. `rows` maps a symbol
    to {price, as_of} or to the price-cache form [price, date]."""
    result, problems = {}, []
    for symbol in sorted(symbols):
        row = rows.get(symbol)
        if isinstance(row, (list, tuple)) and len(row) == 2:
            row = dict(price=row[0], as_of=row[1])
        if not isinstance(row, dict) or row.get('price') is None or not row.get('as_of'):
            problems.append(f'{symbol}: no dated quote supplied')
            continue
        try:
            price = decimal(row['price'], symbol + ' price')
            day = date.fromisoformat(str(row['as_of'])[:10])
        except ValueError as error:
            problems.append(f'{symbol}: {error}')
            continue
        age = (as_of - day).days
        if price <= 0:
            problems.append(f'{symbol}: price must be positive')
        elif not 0 <= age <= max_age_days:
            problems.append(f'{symbol}: quote dated {day} is stale or future-dated for {as_of} (limit {max_age_days} days)')
        else:
            result[symbol] = dict(price=str(price), as_of=day.isoformat())
    if problems:
        raise ValueError('Quotes cannot be frozen: ' + '; '.join(problems))
    return dict(frozen_on=as_of.isoformat(), max_age_days=max_age_days, source=source, quotes=result)


def tax_profile(current, *, filing_status=None, niit_threshold=None, niit_rate=None,
                qualified_dividends=None, us_877a_exclusion=None, us_877a_exclusion_year=None):
    """Merge explicit changes into this application's tax_profile.yaml content.

    Statutory tables, incomes, carryovers and the Canadian loss bank are not set
    here: they are read from the household plan and the installed tax tables.
    """
    result = dict(current or {})
    if filing_status is not None:
        if filing_status not in FILING_STATUSES:
            raise ValueError('filing status must be one of: ' + ', '.join(FILING_STATUSES))
        result['filing_status'] = filing_status
    for key, value in (('niit_threshold', niit_threshold), ('niit_rate', niit_rate),
                       ('us_877a_exclusion', us_877a_exclusion)):
        if value is not None:
            number = decimal(value, key)
            if number < 0 or (key == 'niit_rate' and number > 1):
                raise ValueError(key + ' is out of range')
            result[key] = float(number) if number != number.to_integral_value() else int(number)
    if qualified_dividends is not None:
        result['qualified_dividends'] = bool(qualified_dividends)
    if us_877a_exclusion_year is not None:
        result['us_877a_exclusion_year'] = int(us_877a_exclusion_year)
    if not result.get('filing_status'):
        raise ValueError('A filing status is required; pass --filing-status')
    if bool(result.get('us_877a_exclusion')) != (result.get('us_877a_exclusion_year') is not None):
        raise ValueError('State the section 877A exclusion and its year together')
    return result


def trades_identity(plan, orders):
    """A stable identity for the emitted trades, used to prove an exact replay."""
    from dataclasses import asdict
    from .workspace import digest, plain
    return digest(plain(dict(sells=[asdict(s) for s in plan.sells], buys=[asdict(b) for b in plan.buys],
                             orders=[asdict(o) for o in orders], solver_status=plan.solver_status)))

