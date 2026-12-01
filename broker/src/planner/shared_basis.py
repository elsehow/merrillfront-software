"""Read merrillfront's native-CAD opening basis without copying its facts.

The sidecar holds CAD cost per USD of OPENING value, not per share and
not per dollar of today's marked value. Hash/order/identity checks match
merrillfront's plan-loader contract. Estimates remain estimates.
"""

from dataclasses import dataclass
from datetime import date
from decimal import Decimal
import csv
import hashlib
from pathlib import Path

import yaml

from .acb_reset import _canon
from .canadian_tax import _AcbPool
from .facts import Facts, FactsUnavailable


@dataclass(frozen=True)
class SharedBasis:
    pools: dict[str, _AcbPool]
    low_pools: dict[str, _AcbPool]
    high_pools: dict[str, _AcbPool]
    yearly: dict[int, tuple[Decimal, Decimal]]
    ytd_low: Decimal
    ytd_high: Decimal
    as_of: date
    source: str
    provenance: str
    provisional: bool = True
    incidents: tuple = ()
    unseeded: tuple = ()

    def net_for_year(self, year: int) -> Decimal:
        gains, losses = self.yearly.get(year, (Decimal(0), Decimal(0)))
        return gains + losses


def _amount(raw: dict) -> tuple[Decimal, Decimal, Decimal]:
    try:
        values = tuple(Decimal(str(raw[k])) for k in ("low", "value", "high"))
        lo, value, hi = values
        if not all(x.is_finite() for x in values) or not lo <= value <= hi or not raw["provenance"].strip():
            raise ValueError("invalid range or missing provenance")
        return lo, value, hi
    except (KeyError, ValueError, ArithmeticError, AttributeError) as error:
        raise FactsUnavailable(f"Invalid shared planning amount: {error}") from error


def load_shared_basis(facts: Facts, positions_path: Path, current_lots) -> SharedBasis:
    plan = yaml.safe_load(facts.plan_path.read_text())
    account = next(a for a in plan["accounts"] if a["name"] == facts.account)
    name = account.get("opening_basis_file")
    if not name:
        raise FactsUnavailable("merrillfront account needs opening_basis_file for native CAD costs")
    path = (facts.plan_path.parent / name).resolve()
    document = yaml.safe_load(path.read_text())
    if hashlib.sha256(positions_path.read_bytes()).hexdigest() != document.get("lots_sha256"):
        raise FactsUnavailable("Canadian basis sidecar does not match the current positions CSV; refresh it in merrillfront")
    as_of = date.fromisoformat(str(document["as_of"]))
    if str(plan["evaluation_date"]) != as_of.isoformat() or not document.get("provenance", "").strip():
        raise FactsUnavailable("Shared basis needs matching evaluation date and provenance")
    # Preserve the original mark that gives cad_per_usd its units. A live
    # quote update must never change the historical Canadian dollar cost.
    rows = []
    with positions_path.open(newline="") as handle:
        headers = None
        for cells in csv.reader(handle):
            if cells and cells[0] == "Symbol":
                headers = cells
                continue
            if headers:
                row = dict(zip(headers, cells))
                if row.get("AssetClass") == "STK" and Decimal(row.get("PositionValue") or 0) > 0:
                    rows.append(row)
    estimates = document.get("lots", [])
    if len(rows) != len(estimates) or len(rows) != len(current_lots):
        raise FactsUnavailable("Canadian basis row count differs from imported positive stock lots")
    pools, low_pools, high_pools = {}, {}, {}
    for index, (row, estimate, lot) in enumerate(zip(rows, estimates, current_lots)):
        if estimate["row"] != index or estimate["symbol"] != row["Symbol"] or lot.symbol != row["Symbol"] or lot.quantity != Decimal(row["Quantity"]):
            raise FactsUnavailable(f"Canadian basis identity/quantity mismatch at row {index}")
        low, value, high = _amount(estimate["cad_per_usd"])
        if low < 0:
            raise FactsUnavailable("Canadian basis must be nonnegative")
        symbol = _canon(lot.symbol)
        for collection, ratio in ((pools, value), (low_pools, low), (high_pools, high)):
            pool = collection.setdefault(symbol, _AcbPool())
            pool.add_shares(lot.quantity, Decimal(row["PositionValue"]) * ratio)
    opening = plan.get("opening_tax_year") or {}
    if str(opening.get("as_of")) != as_of.isoformat():
        raise FactsUnavailable("Canadian YTD estimates and opening basis must share an as-of date")
    low = reference = high = Decimal(0)
    for income in opening.get("income", []):
        if income.get("member") == facts.owner and income.get("tax_character") in ("stcg", "ltcg"):
            lo, value, hi = _amount(income["cad"])
            low += lo
            reference += value
            high += hi
    return SharedBasis(pools, low_pools, high_pools,
                       {as_of.year: (max(Decimal(0), reference), min(Decimal(0), reference))},
                       low, high, as_of, str(path), document["provenance"])


def shared_us_ytd(facts: Facts):
    """Canonical opening-year reference, with its declared uncertainty.

    Current broker totals come from the verified report, including closed lots,
    wash adjustments and corporate actions. Other household members retain
    their authored opening estimates. Legacy plans retain their original ledger.
    """
    from .consolidation import YtdTaxPosition
    from . import clock
    opening = yaml.safe_load(facts.plan_path.read_text()).get('opening_tax_year') or {}
    when = date.fromisoformat(str(opening['as_of']))
    if when.year != clock.today().year:
        raise FactsUnavailable('merrillfront opening_tax_year must be rolled to the planning year')
    from .activity_source import load_activity
    from .facts import active_export_pair
    report = load_activity(active_export_pair(facts)[1])
    current_report = report and report.get('schema_version') == 2
    if current_report:
        if date.fromisoformat(report['report_date']).year != when.year:
            raise FactsUnavailable('Selected report and household tax year differ')
        for character in ('stcg', 'ltcg'):
            entries = [i for i in opening.get('income', [])
                       if i.get('member') == facts.owner and i.get('tax_character') == character]
            if len(entries) != 1:
                raise FactsUnavailable('Current broker YTD replacement requires one household opening entry per ST/LT character for its owner; reconcile account attribution')
    if report and not current_report:
        if when.isoformat() != report['report_date']:
            raise FactsUnavailable('Shared opening tax year and activity statement dates differ')
        for character, field in (('stcg', 'reported_short_term'), ('ltcg', 'reported_long_term')):
            entries = [i for i in opening.get('income', [])
                       if i.get('member') == facts.owner and i.get('tax_character') == character]
            amounts = [_amount(i['usd']) for i in entries]
            if (not amounts or any(lo != hi for lo, _, hi in amounts)
                    or abs(sum((value for _, value, _ in amounts), Decimal(0)) - Decimal(report[field])) > Decimal('.005')):
                raise FactsUnavailable('Shared US YTD ledger differs from broker activity summary; reconcile in merrillfront')
    st = Decimal(report['reported_short_term']) if current_report else Decimal(0)
    lt = Decimal(report['reported_long_term']) if current_report else Decimal(0)
    provisional = False
    for income in opening.get('income', []):
        if current_report and income.get('member') == facts.owner:
            continue  # This account's broker totals come from the selected XML.
        # US MFJ includes both members. These are household opening totals.
        character = income.get('tax_character')
        if character in ('stcg', 'ltcg'):
            low, value, high = _amount(income['usd'])
            if character == 'stcg':
                st += value
            else:
                lt += value
            provisional |= low != high
    warnings = ([f'US YTD tax character is provisional: the shared plan uses ${st:,.2f} short-term and ${lt:,.2f} long-term. '
                 'Resolve with the IBKR YTD realized short/long-term summary and wash-sale details. '
                 'The source low/high values are authored stress assumptions, not broker-reported uncertainty.'] if provisional else [])
    return YtdTaxPosition(max(Decimal(0), st), min(Decimal(0), st),
                          max(Decimal(0), lt), min(Decimal(0), lt)), tuple(warnings)
