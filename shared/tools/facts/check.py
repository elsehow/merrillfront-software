#!/usr/bin/env python3
"""Explicit private validation of a selected plan's observed evidence.

Run with --plan, --exports and --notices in the private environment after
ingesting evidence. Both consumers must select the same plan and report bundle.
This command is not part of development CI. Diagnostics can contain private
facts and must stay in the private environment.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
import subprocess
import sys
from datetime import date
from decimal import Decimal, InvalidOperation
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
PLAN = EXPORTS = NOTICES_DIR = NOTICES = None


def configure(plan_path, *, exports=None, notices=None):
    global PLAN, EXPORTS, NOTICES_DIR, NOTICES
    PLAN = Path(plan_path).resolve(strict=True)
    EXPORTS = Path(exports).resolve() if exports else PLAN.parent/'lots/ibkr_taxable'
    NOTICES = Path(notices).resolve() if notices else PLAN.parent/'cra_notices/notices.yaml'
    NOTICES_DIR = NOTICES.parent


POSITIONS_HEADER = [
    "Symbol", "Quantity", "MarkPrice", "PositionValue", "CostBasisMoney",
    "FifoPnlUnrealized", "OpenDateTime", "AssetClass", "HoldingPeriodDateTime",
]
CASH_HEADER = ["CurrencyPrimary", "EndingCash", "EndingCashSecurities",
               "EndingCashCommodities"]
FX_HEADER = ["Date/Time", "FromCurrency", "ToCurrency", "Rate"]
REALIZED_HEADER = [
    "Symbol", "TradeID", "TradeDate", "Quantity", "TradePrice", "Proceeds",
    "IBCommission", "IBCommissionCurrency", "Open/CloseIndicator", "CostBasis",
    "FifoPnlRealized", "OpenDateTime",
]
DATED = re.compile(r"^(\d{4}-\d{2}-\d{2})\.(positions|realized_ytd)\.csv$")

_failures: list[str] = []


def ok(msg: str) -> None:
    print(f"PASS {msg}")


def fail(msg: str) -> None:
    _failures.append(msg)
    print(f"FAIL {msg}")


def note(msg: str) -> None:
    print(f"NOTE {msg}")


# ── IBKR exports ──────────────────────────────────────────────────────────


def _export_rows(path: Path) -> list[list[str]]:
    """Retain data sections while allowing separate Flex Account Information.

    Currency evidence is validated by ibkr-transition's source preflight;
    this archive checker only checks the export's shape and dates.
    """
    rows = []
    in_account = False
    with path.open(newline="") as handle:
        for row in csv.reader(handle):
            if not row:
                continue
            if row[0] in ("AccountId", "AccountID"):
                in_account = True
                continue
            if row[0] in ("Symbol", "CurrencyPrimary", "Date/Time"):
                in_account = False
            if not in_account:
                rows.append(row)
    return rows


def parse_positions(path: Path) -> dict:
    """Split an IBKR 'Portfolio_Positions_With_Cash' export into its three
    sections: the cash preamble, the lot rows, and the FX block."""
    rows = _export_rows(path)
    out: dict = {"cash": {}, "lots": [], "fx_dates": set(), "fx": {}, "errors": []}
    if not rows or rows[0][:len(CASH_HEADER)] != CASH_HEADER:
        out["errors"].append(f"first line is not the cash header {CASH_HEADER}")
        return out
    i = 1
    while i < len(rows) and rows[i] and rows[i][0] != "Symbol":
        out["cash"][rows[i][0]] = rows[i][1]
        i += 1
    if "BASE_SUMMARY" not in out["cash"]:
        out["errors"].append("cash preamble has no BASE_SUMMARY row")
    if i >= len(rows) or rows[i][:len(POSITIONS_HEADER)] != POSITIONS_HEADER:
        out["errors"].append(
            f"positions header is {rows[i] if i < len(rows) else 'missing'}, "
            f"expected {POSITIONS_HEADER}")
        return out
    i += 1
    while i < len(rows) and rows[i] and rows[i][:len(FX_HEADER)] != FX_HEADER:
        out["lots"].append(rows[i])
        i += 1
    if i < len(rows) and rows[i][:len(FX_HEADER)] == FX_HEADER:
        for r in rows[i + 1:]:
            if r and re.fullmatch(r"\d{8}", r[0]):
                out["fx_dates"].add(r[0])
                if len(r) >= 4:
                    try:
                        out["fx"][(r[1], r[2])] = Decimal(r[3])
                    except InvalidOperation:
                        out["errors"].append(f"FX row {r} has a non-numeric rate")
    else:
        out["errors"].append(
            "no FX block — add the 'FX Rates' section to the Flex query; "
            "it is how the export dates itself")
    return out


def parse_realized(path: Path) -> dict:
    rows = _export_rows(path)
    out: dict = {"trades": 0, "max_trade_date": None, "errors": []}
    if not rows or rows[0][:len(REALIZED_HEADER)] != REALIZED_HEADER:
        out["errors"].append(
            f"header is {rows[0] if rows else 'missing'}, expected {REALIZED_HEADER}")
        return out
    for r in rows[1:]:
        if len(r) >= 3 and re.fullmatch(r"\d{8}", r[2]):
            out["trades"] += 1
            if out["max_trade_date"] is None or r[2] > out["max_trade_date"]:
                out["max_trade_date"] = r[2]
    return out


def ymd(d: str) -> str:
    return d.replace("-", "")


def lot_stats(p: dict) -> tuple[int, Decimal, Decimal]:
    total = Decimal("0")
    for r in p["lots"]:
        try:
            total += Decimal(r[3])
        except (InvalidOperation, IndexError):
            pass
    cash = Decimal(p["cash"].get("BASE_SUMMARY", "0") or "0")
    return len(p["lots"]), total, cash


def check_exports() -> dict[str, dict]:
    """Returns {date: {"positions": parsed, "realized": parsed}} for every
    complete pair, after checking shape and dates."""
    if not EXPORTS.is_dir():
        fail(f"{EXPORTS} missing")
        return {}
    by_date: dict[str, dict[str, Path]] = {}
    for f in sorted(EXPORTS.iterdir()):
        if f.name == "README.md":
            continue
        if re.fullmatch(r'\d{4}-\d{2}-\d{2}\.activity\.json', f.name):
            from activity import verify_bundle
            try:
                audit = verify_bundle(f)
                if f.name != audit['report_date'] + '.activity.json':
                    raise ValueError('Manifest filename/report date disagree')
                ok(f'{f.name}: statement, holding dates, derived CSVs and reconciliation verified')
            except (ValueError, KeyError, OSError, ArithmeticError) as error:
                fail(f'{f.name}: {error}')
            continue
        m = DATED.match(f.name)
        if not m:
            fail(f"{f}: not a dated export "
                 "(want YYYY-MM-DD.positions.csv / YYYY-MM-DD.realized_ytd.csv)")
            continue
        by_date.setdefault(m.group(1), {})[m.group(2)] = f
    if not by_date:
        fail(f"{EXPORTS}: no exports")
        return {}
    pairs: dict[str, dict] = {}
    for d, files in sorted(by_date.items()):
        try:
            date.fromisoformat(d)
        except ValueError:
            fail(f"{d}: not a calendar date")
            continue
        missing = {"positions", "realized_ytd"} - set(files)
        if missing:
            fail(f"{d}: incomplete pair, missing {sorted(missing)}")
            continue
        pos = parse_positions(files["positions"])
        for e in pos["errors"]:
            fail(f"{files['positions']}: {e}")
        if pos["fx_dates"] and pos["fx_dates"] != {ymd(d)}:
            fail(f"{files['positions']}: FX block is dated "
                 f"{sorted(pos['fx_dates'])}, filename says {ymd(d)}")
        rea = parse_realized(files["realized_ytd"])
        if 'ActivitySchemaVersion' in files['realized_ytd'].read_text().splitlines()[0]:
            if not (EXPORTS / f'{d}.activity.json').exists():
                fail(f'{d}: derived activity exports require their .activity.json evidence')
        for e in rea["errors"]:
            fail(f"{files['realized_ytd']}: {e}")
        if rea["max_trade_date"] and rea["max_trade_date"] > ymd(d):
            fail(f"{files['realized_ytd']}: last trade "
                 f"{rea['max_trade_date']} is after the filename date")
        if not pos["errors"] and not rea["errors"]:
            n, total, cash = lot_stats(pos)
            ok(f"export {d}: {n} lots, PositionValue {total:,.2f}, "
               f"EndingCash {cash:,.2f}, {rea['trades']} realized rows")
            pairs[d] = {"positions": pos, "realized": rea}
    return pairs


# ── household.yaml ────────────────────────────────────────────────────────


def load_plan() -> dict | None:
    if not PLAN.exists():
        fail(f"{PLAN} missing")
        return None
    return yaml.safe_load(PLAN.read_text())


def check_pin(plan: dict, pairs: dict[str, dict]) -> str | None:
    """The plan must pin an existing dated export. Returns the pinned date."""
    pinned = None
    for acct in plan.get("accounts") or []:
        lots = acct.get("lots_file")
        if not lots:
            continue
        p = PLAN.parent / lots
        if not p.exists():
            fail(f"account '{acct.get('name')}': lots_file {lots} does not exist")
            continue
        manifest = p.with_name(p.name.replace('.positions.csv', '.activity.json'))
        if 'broker_reports' in p.parts:
            from flex import verify_bundle
            try:
                audit = verify_bundle(manifest)
                pinned = audit['report_date']
                check_basis_snapshot(acct, p)
                ok(f"account '{acct['name']}': one Flex XML and its derivatives verified ({pinned})")
            except (ValueError, KeyError, OSError, ArithmeticError) as error:
                fail(f'{manifest.name}: {error}')
            continue
        if manifest.exists():
            import json
            if json.loads(manifest.read_text()).get('schema_version') == 2:
                from flex import verify_bundle
                try:
                    audit = verify_bundle(manifest)
                    pinned = audit['report_date']
                    check_basis_snapshot(acct, p)
                    ok(f"account '{acct['name']}': one Flex XML and its derivatives verified ({pinned})")
                except (ValueError, KeyError, OSError, ArithmeticError) as error:
                    fail(f'{manifest.name}: {error}')
                continue
        if p.parent.resolve() == EXPORTS.resolve():
            m = DATED.match(p.name)
            if not m or m.group(2) != "positions":
                fail(f"account '{acct.get('name')}': lots_file {lots} is not a "
                     "dated positions export")
                continue
            pinned = m.group(1)
            ok(f"account '{acct.get('name')}' pins export {pinned}")
            if acct.get('opening_basis_file'):
                check_basis_snapshot(acct, p)
            manifest = EXPORTS / f'{pinned}.activity.json'
            if manifest.exists():
                import json
                audit = json.loads(manifest.read_text())
                opening = plan.get('opening_tax_year') or {}
                if str(opening.get('as_of')) != pinned:
                    fail('Opening tax year date differs from pinned activity statement')
                for character, key in [('stcg', 'reported_short_term'), ('ltcg', 'reported_long_term')]:
                    entries = [r['usd'] for r in opening.get('income', []) if r.get('member') == acct['owner'] and r.get('tax_character') == character]
                    amount = sum((Decimal(str(e['value'])) for e in entries), Decimal(0))
                    if (not entries or any(e['low'] != e['high'] for e in entries)
                            or abs(amount - Decimal(audit[key])) > Decimal('.005')):
                        fail(f'Opening {character} differs from broker activity summary')
            age = (date.today() - date.fromisoformat(pinned)).days
            if age > 35:
                note(f"export {pinned} is {age} days old — re-export from IBKR before "
                     "the next box run (README 'After an IBKR export')")
        else:
            ok(f"account '{acct.get('name')}' lots_file {lots} exists")
    if pairs:
        newest = max(pairs)
        if pinned and newest != pinned:
            note(f"newest export is {newest}; the plan pins {pinned} "
                 "(bump lots_file when the sim should see it — it moves the "
                 "plan fingerprint, ADR 0108)")
    return pinned


def check_basis_snapshot(account: dict, positions: Path) -> None:
    """Check the basis-to-lot binding even on data-only lands, without Rust."""
    import json
    from activity import previous_lots, sha
    basis_path = PLAN.parent / account['opening_basis_file']
    try:
        basis = yaml.safe_load(basis_path.read_text())
        rows = previous_lots(positions)
        if basis['lots_sha256'] != sha(positions) or len(basis['lots']) != len(rows):
            raise ValueError('basis source hash/count mismatch')
        if any(entry['row'] != i or entry['symbol'] != row['Symbol']
               for i, (entry, row) in enumerate(zip(basis['lots'], rows, strict=True))):
            raise ValueError('basis row/symbol mismatch')
        audit_path = basis_path.with_suffix('.audit.json')
        if re.fullmatch(r'ibkr-native-cad-\d{4}-\d{2}-\d{2}\.yaml', basis_path.name) or basis_path.name == 'opening-basis.yaml':
            from refresh_basis import reconcile
            audit = json.loads(audit_path.read_text())
            source_basis = PLAN.parent / audit['source_basis']
            previous = PLAN.parent / audit['previous_positions']
            if (sha(source_basis) != audit['source_basis_sha256']
                    or (PLAN.parent / audit['positions']).resolve() != positions.resolve()):
                raise ValueError('refresh audit input mismatch')
            rebuilt, evidence = reconcile(yaml.safe_load(source_basis.read_text()),
                                          previous, positions, audit['rules'],
                                          previous.name[:10], positions.name[:10])
            if rebuilt != basis or any(audit[k] != v for k, v in evidence.items()):
                raise ValueError('basis or audit differs from replayed refresh')
        ok(f"{basis_path.name}: CAD basis binds to all {len(rows)} lots; refresh audit verified when present")
    except (ValueError, KeyError, OSError, ArithmeticError) as error:
        fail(f'{basis_path.name}: {error}')


def report_delta(pairs: dict[str, dict], pinned: str | None) -> None:
    if not pairs or not pinned or pinned not in pairs:
        return
    newest = max(pairs)
    if newest == pinned:
        return
    n0, v0, c0 = lot_stats(pairs[pinned]["positions"])
    n1, v1, c1 = lot_stats(pairs[newest]["positions"])
    note(f"{pinned} → {newest}: lots {n0} → {n1} ({n1 - n0:+d}), "
         f"PositionValue {v0:,.2f} → {v1:,.2f} ({v1 - v0:+,.2f}), "
         f"EndingCash {c0:,.2f} → {c1:,.2f} ({c1 - c0:+,.2f})")


# ── FX and incomes ────────────────────────────────────────────────────────


def read_fx_pin() -> Decimal | None:
    """Ask the installed engine for its calibration; never parse Rust source."""
    from tools.runtime import binary
    try:
        result = subprocess.run([str(binary('finplan')), 'runtime-info'],
                                check=True, capture_output=True, text=True, timeout=30)
        info = json.loads(result.stdout)
        if info.get('schema_version') != 1:
            raise ValueError('Unsupported runtime information schema')
        value = Decimal(info['reference_cad_usd'])
        if not value.is_finite() or value <= 0:
            raise ValueError('Invalid reference CAD/USD rate')
        return value
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError,
            InvalidOperation):
        fail('Cannot verify reference CAD/USD calibration from configured finplan binary')
        return None


def check_fx(plan: dict | None, pairs: dict[str, dict], pinned: str | None) -> Decimal | None:
    """Three CAD→USD rates exist here: the pinned export's own FX row (what
    IBKR marked the book at, and what ibkr-transition converts the plan's
    CAD incomes at), the rate the CAD account balances were typed in at,
    and the tax-seam pin in fx.rs. They serve different purposes, so this
    reports gaps rather than forcing one number."""
    if plan is None or not pinned or pinned not in pairs:
        return None
    fx = pairs[pinned]["positions"]["fx"].get(("CAD", "USD"))
    if fx is None:
        fail(f"export {pinned}: FX block has no CAD→USD row")
        return None
    ok(f"export {pinned} CAD→USD {fx}")
    off = []
    for acct in plan.get("accounts") or []:
        if str(acct.get("currency") or "").lower() != "cad" or not acct.get("native_balance"):
            continue
        implied = Decimal(str(acct["balance"])) / Decimal(str(acct["native_balance"]))
        if abs(implied / fx - 1) > Decimal("0.01"):
            off.append((acct.get("name"), implied))
    if off:
        note(f"{len(off)} CAD account(s) typed at a rate >1% from export {pinned}'s "
             f"{fx}: " + ", ".join(f"{n} @ {r:.5f}" for n, r in off) +
             " — balances carry an older export's rate; retype at the pin or accept")
    else:
        ok(f"CAD account balances agree with export {pinned} CAD→USD within 1%")
    pin = read_fx_pin()
    if pin is not None:
        gap = (fx / pin - 1) * 100
        if abs(gap) > 5:
            note(f"tax-seam pin fx.rs = {pin} is {gap:+.1f}% from the export's {fx}; "
                 "it is a sim constant, not spot — refresh it with the bracket year")
        else:
            ok(f"tax-seam pin {pin} within 5% of the export's {fx}")
    return fx


def report_incomes(plan: dict, fx: Decimal) -> None:
    """The income streams active this year, as ibkr-transition reads them
    (its tax_profile.yaml no longer carries incomes; 2026-09-02)."""
    year = date.today().year
    rows = []
    for inc in plan.get("income") or []:
        start, end = inc.get("start_year"), inc.get("end_year")
        if (start is not None and start > year) or (end is not None and end < year):
            continue
        amt = Decimal(str(inc.get("amount_per_yr", 0)))
        cur = str(inc.get("currency") or "usd").lower()
        usd = amt * fx if cur == "cad" else amt
        rows.append(f"{inc.get('name')} [{inc.get('member')}, {inc.get('tax_character')}] "
                    f"{cur.upper()} {amt:,.0f} ≈ US$ {usd:,.0f}")
    note(f"{year} income streams the rebalancer reads (CAD at {fx}): " +
         ("; ".join(rows) if rows else "none"))


# ── CRA loss-bank ledger ──────────────────────────────────────────────────


def check_ledger(plan: dict | None) -> None:
    if not NOTICES.exists():
        fail(f"{NOTICES} missing")
        return
    ledger = yaml.safe_load(NOTICES.read_text())
    if ledger.get("basis") != "allowable":
        fail("ledger basis must be 'allowable' (CRA states net capital losses "
             "after the inclusion rate)")
    member = ledger.get("member")
    if not member:
        fail("ledger has no `member:` — whose bank is this?")
    entries = ledger.get("notices") or []
    if not entries:
        fail("ledger has no notices")
        return
    governing = None
    for n in entries:
        yr = n.get("tax_year")
        prov = n.get("provenance")
        bal = n.get("unused_balance_cad")
        if prov not in ("document", "attested"):
            fail(f"{yr}: provenance must be 'document' or 'attested'")
            continue
        if bal is None or f"{bal:,}" not in (n.get("quote") or ""):
            fail(f"{yr}: quote does not contain its own balance")
        if prov == "document":
            doc = NOTICES_DIR / (n.get("document") or "")
            if not n.get("document") or not doc.exists():
                fail(f"{yr}: document {n.get('document')} missing")
                continue
            actual = hashlib.sha256(doc.read_bytes()).hexdigest()
            if actual != n.get("sha256"):
                fail(f"{yr}: {doc.name} sha256 {actual[:12]}… != ledger "
                     f"{str(n.get('sha256'))[:12]}…")
                continue
            ok(f"{yr} {n.get('kind')}: {doc.name} hash matches, balance {bal:,}")
            if governing is None or yr > governing["tax_year"]:
                governing = n
        else:
            if not (n.get("attested_by") and n.get("attested_on")):
                fail(f"{yr}: attested entry needs attested_by and attested_on")
            note(f"{yr}: attested balance {bal:,} by {n.get('attested_by')} on "
                 f"{n.get('attested_on')} — recorded, does not govern")
    if governing is None:
        fail("no document-backed entry; nothing can set the bank")
        return
    if plan is None or not member:
        return
    banks = plan.get("ca_net_capital_loss_carryforward") or {}
    have = banks.get(member)
    want = Decimal(str(governing["unused_balance_cad"]))
    if have is None:
        fail(f"household.yaml has no ca_net_capital_loss_carryforward.{member}")
    elif Decimal(str(have)) != want:
        fail(f"household.yaml ca_net_capital_loss_carryforward.{member} is "
             f"{Decimal(str(have)):,} but the governing notice "
             f"({governing['tax_year']}) says {want:,}")
    else:
        ok(f"household.yaml carryforward.{member} = {want:,} = "
           f"{governing['tax_year']} {governing.get('kind')} (governing)")


def main() -> int:
    parser = argparse.ArgumentParser(description="Validate explicitly selected private household evidence")
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--exports', type=Path)
    parser.add_argument('--notices', type=Path)
    args = parser.parse_args()
    configure(args.plan, exports=args.exports, notices=args.notices)
    plan = load_plan()
    # An active XML bundle is self-contained. Historical exports are an archive,
    # not an additional required broker source or a candidate for auto-selection.
    private = [PLAN.parent / a['lots_file'] for a in (plan or {}).get('accounts', [])
               if 'broker_reports' in Path(a.get('lots_file', '')).parts]
    pairs = ({p.name[:10]: {'positions': parse_positions(p)} for p in private if p.exists()}
             if private else check_exports())
    pinned = check_pin(plan, pairs) if plan else None
    if not private:
        report_delta(pairs, pinned)
    fx = check_fx(plan, pairs, pinned)
    if plan is not None and fx is not None:
        report_incomes(plan, fx)
    check_ledger(plan)
    if _failures:
        print(f"\n{len(_failures)} FAIL")
        return 1
    print("\nall facts checks pass")
    return 0


if __name__ == "__main__":
    sys.exit(main())
