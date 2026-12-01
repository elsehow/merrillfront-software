#!/usr/bin/env python3
"""Refresh a selected plan from an explicitly selected spreadsheet and mapping.

Dry run by default. Supply --plan, --sheet and --mapping; --write activates the
verified account updates. Lots-derived accounts are compared, never overwritten.
Mappings are private input files. The generic parser does not scan Downloads or
contain household column/account names.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
import sys
from datetime import date, datetime
from decimal import ROUND_HALF_UP, Decimal
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as facts_check
from check import DATED, lot_stats, parse_positions  # noqa: E402

try:
    import openpyxl
except ImportError:  # pragma: no cover
    openpyxl = None

EXPORT_MAX_AGE_DAYS = 35
CENT = Decimal("0.01")

# ── the contract: sheet column header → what it is ────────────────────────

SHEETS = {}  # Explicit per-household mapping supplied by --mapping.
SMALL = Decimal("100")  # an unmapped column under this is reported, not fatal

_failures: list[str] = []


def fail(msg: str) -> None:
    _failures.append(msg)
    print(f"FAIL {msg}")


def note(msg: str) -> None:
    print(f"NOTE {msg}")


def money(x: Decimal) -> Decimal:
    return x.quantize(CENT, rounding=ROUND_HALF_UP)


# ── reading a cell ────────────────────────────────────────────────────────

CAD_FORMULA = re.compile(r"^=\(?(?P<expr>[0-9.\s+\-*/()]+?)\)?\*(?P<col>[A-Z]{1,3})(?P<row>\d+)$")
USD_FORMULA = re.compile(r"^=(?P<expr>[0-9.\s+\-*/()]+)$")


def arith(expr: str) -> Decimal:
    """Evaluate a literal-only arithmetic expression in Decimal."""
    def ev(n):
        if isinstance(n, ast.Expression):
            return ev(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)):
            return Decimal(str(n.value))
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return -ev(n.operand)
        if isinstance(n, ast.BinOp):
            a, b = ev(n.left), ev(n.right)
            if isinstance(n.op, ast.Add):
                return a + b
            if isinstance(n.op, ast.Sub):
                return a - b
            if isinstance(n.op, ast.Mult):
                return a * b
            if isinstance(n.op, ast.Div):
                return a / b
        raise ValueError(f"unsupported arithmetic {expr!r}")
    return ev(ast.parse(expr.strip(), mode="eval"))


def read_cell(raw, fx_col: str, row: int, where: str) -> tuple[str, Decimal] | None:
    """→ ("usd", amount) | ("cad", native) | None for an empty cell."""
    if raw is None or raw == "":
        return None
    if isinstance(raw, (int, float)):
        return "usd", Decimal(str(raw))
    if not isinstance(raw, str) or not raw.startswith("="):
        fail(f"{where}: cannot read {raw!r}")
        return None
    m = CAD_FORMULA.match(raw.replace(" ", ""))
    if m:
        if m.group("col") != fx_col or int(m.group("row")) != row:
            fail(f"{where}: {raw!r} multiplies by {m.group('col')}{m.group('row')}, "
                 f"not this row's FX cell {fx_col}{row}")
            return None
        return "cad", arith(m.group("expr"))
    m = USD_FORMULA.match(raw)
    if m:
        return "usd", arith(m.group("expr"))
    fail(f"{where}: {raw!r} is not a literal, `=<arith>` or `=<arith>*{fx_col}{row}`")
    return None


# ── one sheet ─────────────────────────────────────────────────────────────


def col_letter(c: int) -> str:
    return openpyxl.utils.get_column_letter(c)


def read_sheet(wb_f, wb_v, name: str, spec: dict) -> dict:
    """Returns {"month": date, "row": int, "fx_sheet": Decimal,
    "accounts": {yaml_name: ("usd"|"cad", amount)}, "lots": {yaml_name: usd},
    "excluded": [(header, usd)]}."""
    ws, wv = wb_f[name], wb_v[name]
    headers = {c: ws.cell(1, c).value for c in range(1, ws.max_column + 1)}
    by_header = {h: c for c, h in headers.items() if h is not None}
    for h in list(spec["map"]) + list(spec["lots"]) + list(spec["excluded"]) + [spec["fx_header"]]:
        if h not in by_header:
            fail(f"{name}: no column headed {h!r} (the sheet changed — update the map)")
    if _failures:
        return {}
    fx_col = col_letter(by_header[spec["fx_header"]])
    watched = [by_header[h] for h in spec["map"]]
    row = None
    for r in range(ws.max_row, 1, -1):
        if any(ws.cell(r, c).value not in (None, "") for c in watched):
            row = r
            break
    if row is None:
        fail(f"{name}: no row carries any mapped balance")
        return {}
    when = wv.cell(row, 1).value
    month = when.date() if isinstance(when, datetime) else when
    fx_sheet = wv.cell(row, by_header[spec["fx_header"]]).value
    if not isinstance(fx_sheet, (int, float)):
        fail(f"{name} row {row}: FX cell {fx_col}{row} is {fx_sheet!r}")
        return {}
    fx_sheet = Decimal(str(fx_sheet))
    out = {"month": month, "row": row, "fx_sheet": fx_sheet,
           "accounts": {}, "lots": {}, "excluded": []}
    for c, h in headers.items():
        if h is None or h in spec["derived"]:
            continue
        where = f"{name}!{col_letter(c)}{row} [{h}]"
        parsed = read_cell(ws.cell(r := row, c).value, fx_col, r, where)
        cached = wv.cell(row, c).value
        if parsed is not None and isinstance(cached, (int, float)):
            kind, amt = parsed
            usd = amt * fx_sheet if kind == "cad" else amt
            if abs(usd - Decimal(str(cached))) > CENT:
                fail(f"{where}: parsed {kind} {amt} → US$ {usd:.2f} but the sheet "
                     f"shows {cached} — formula misread")
        if h in spec["map"]:
            if parsed is None:
                fail(f"{where}: empty — the {month:%Y-%m} row is not finished")
            else:
                out["accounts"][spec["map"][h]] = parsed
        elif h in spec["lots"]:
            if parsed is None:
                fail(f"{where}: empty")
            elif parsed[0] != "usd":
                fail(f"{where}: expected a USD figure")
            else:
                out["lots"][spec["lots"][h]] = parsed[1]
        elif h in spec["excluded"]:
            if parsed is not None:
                kind, amt = parsed
                out["excluded"].append((h, amt * fx_sheet if kind == "cad" else amt))
        elif parsed is not None:
            kind, amt = parsed
            usd = amt * fx_sheet if kind == "cad" else amt
            if abs(usd) >= SMALL:
                fail(f"{where}: US$ {usd:,.2f} in a column that is neither mapped nor "
                     "excluded — a new account on the sheet; map it or exclude it")
            elif usd != 0:
                note(f"{where}: US$ {usd:,.2f}, under {SMALL} — not modeled")
    return out


# ── the plan side ─────────────────────────────────────────────────────────


def pinned_export(plan: dict) -> tuple[str, Decimal, Decimal, Decimal] | None:
    """(date, CAD→USD, PositionValue, EndingCash) of the export the plan pins."""
    for acct in plan.get("accounts") or []:
        lots = acct.get("lots_file")
        if not lots:
            continue
        p = PLAN.parent / lots
        m = DATED.match(p.name)
        if not m or p.parent.resolve() != EXPORTS.resolve():
            continue
        pos = parse_positions(p)
        fx = pos["fx"].get(("CAD", "USD"))
        if fx is None:
            fail(f"export {m.group(1)}: no CAD→USD row")
            return None
        _, total, cash = lot_stats(pos)
        return m.group(1), fx, total, cash
    fail("household.yaml pins no dated IBKR export")
    return None


ACCOUNT_LINE = re.compile(r"^(\s*- \{ name: )(?P<name>.+?),(\s.*\})(?P<trail>\s*(?:#.*)?)$")
BALANCE = re.compile(r"(?<![a-z_])(balance: )(?P<num>\d+(?:\.\d+)?)(?P<comma>,?)(?P<ws> +)")
NATIVE = re.compile(r"(native_balance: )(\d+(?:\.\d+)?)")


def rewrite_line(line: str, kind: str, balance: Decimal, native: Decimal | None) -> str:
    def sub_balance(m: re.Match) -> str:
        new = f"{balance:.2f}"
        ws = max(1, len(m.group("num")) + len(m.group("ws")) - len(new))
        return f"{m.group(1)}{new}{m.group('comma')}{' ' * ws}"
    if not BALANCE.search(line):
        raise ValueError(f"no balance on: {line.rstrip()}")
    line = BALANCE.sub(sub_balance, line, count=1)
    if kind == "cad":
        assert native is not None
        if NATIVE.search(line):
            line = NATIVE.sub(lambda m: f"{m.group(1)}{native:.2f}", line, count=1)
        elif "currency:" in line:
            raise ValueError(f"currency without native_balance on: {line.rstrip()}")
        else:
            line = re.sub(r" \}(\s*(?:#.*)?)$",
                          lambda m: f", currency: cad, native_balance: {native:.2f} }}{m.group(1)}",
                          line, count=1)
    elif "currency: cad" in line:
        raise ValueError(f"sheet says USD but the plan line is CAD: {line.rstrip()}")
    return line


def main() -> int:
    global PLAN, EXPORTS, SHEETS
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--plan", type=Path, required=True)
    ap.add_argument("--mapping", type=Path, required=True)
    ap.add_argument("--sheet", type=Path, required=True, help="explicit .xlsx input")
    ap.add_argument("--write", action="store_true", help="update the selected plan")
    args = ap.parse_args()
    facts_check.configure(args.plan)
    PLAN, EXPORTS = facts_check.PLAN, facts_check.EXPORTS
    SHEETS = json.loads(args.mapping.read_text())
    if not isinstance(SHEETS, dict) or not SHEETS:
        ap.error("mapping must declare at least one sheet")
    if not args.sheet.exists():
        sys.exit(f"balances.py: {args.sheet} not found")

    if openpyxl is None:
        raise ValueError("Install the declared runtime dependencies before reading spreadsheets")
    wb_f = openpyxl.load_workbook(args.sheet, data_only=False)
    wb_v = openpyxl.load_workbook(args.sheet, data_only=True)
    sha = hashlib.sha256(args.sheet.read_bytes()).hexdigest()
    read = {name: read_sheet(wb_f, wb_v, name, spec) for name, spec in SHEETS.items()}
    if _failures:
        print(f"\n{len(_failures)} FAIL — nothing written")
        return 1
    months = {r["month"] for r in read.values()}
    if len(months) != 1:
        fail("the sheets' newest rows are different months: " +
             ", ".join(f"{n} {r['month']:%Y-%m}" for n, r in read.items()))
        return 1
    month = months.pop()

    plan = yaml.safe_load(PLAN.read_text())
    pinned = pinned_export(plan)
    if pinned is None:
        return 1
    export_date, fx, pos_value, cash = pinned
    fx_sheet = {n: r["fx_sheet"] for n, r in read.items()}
    downloaded = datetime.fromtimestamp(args.sheet.stat().st_mtime)
    print(f"sheet {args.sheet.name} (downloaded {downloaded:%Y-%m-%d %H:%M}) sha256 {sha[:12]}… "
          f"· row {month:%Y-%m} "
          f"({', '.join(f"{name} row {value['row']}" for name, value in read.items())}) · "
          f"sheet CAD/USD {fx_sheet} → converting at export {export_date}'s {fx}")
    if plan.get("evaluation_date"):
        note(f"household.yaml evaluation_date stays {plan['evaluation_date']} "
             f"(deliberate; see its comment) — balances are as of the {month:%Y-%m} row")

    targets: dict[str, tuple[str, Decimal, Decimal | None]] = {}
    for r in read.values():
        for yname, (kind, amt) in r["accounts"].items():
            if kind == "cad":
                targets[yname] = ("cad", money(amt * fx), money(amt))
            else:
                targets[yname] = ("usd", money(amt), None)

    by_name = {a["name"]: a for a in plan.get("accounts") or []}
    for yname in targets:
        if yname not in by_name:
            fail(f"household.yaml has no account named {yname!r}")
    if _failures:
        return 1

    print(f"\n{'account':28} {'was (USD)':>14} {'now (USD)':>14} {'Δ':>12}  native")
    old_total = new_total = Decimal("0")
    for yname, (kind, bal, native) in targets.items():
        was = Decimal(str(by_name[yname]["balance"]))
        old_total += was
        new_total += bal
        nat = f"CAD {native:,.2f}" if kind == "cad" else ""
        print(f"{yname:28} {was:>14,.2f} {bal:>14,.2f} {bal - was:>+12,.2f}  {nat}")
    for r in read.values():
        for yname, usd in r["lots"].items():
            nav = pos_value + cash
            gap = (usd / nav - 1) * 100
            print(f"{yname:28} {pos_value:>14,.2f} {'(lots-derived)':>14} {'':>12}  "
                  f"sheet says {usd:,.2f}; export {export_date} PositionValue + cash = "
                  f"{nav:,.2f} ({gap:+.2f}%)")
            due = []
            if abs(gap) > 1:
                due.append(f"the sheet is {gap:+.1f}% from the export")
            exp = date.fromisoformat(export_date)
            if exp < month.replace(day=1):
                due.append(f"export {export_date} predates the {month:%Y-%m} row")
            age = (date.today() - exp).days
            if age > EXPORT_MAX_AGE_DAYS:
                due.append(f"the export is {age} days old")
            if due:
                print(f"DUE  refresh the single IBKR Flex XML report — {'; '.join(due)}. "
                      "Import it with tools/facts/import_report.py for the selected plan.")
            else:
                print(f"OK   IBKR export {export_date} is current ({age} days old, sheet {gap:+.2f}%)")
    print(f"{'typed accounts total':28} {old_total:>14,.2f} {new_total:>14,.2f} "
          f"{new_total - old_total:>+12,.2f}")
    for name, r in read.items():
        for h, usd in r["excluded"]:
            note(f"{name} · {h}: US$ {usd:,.2f} on the sheet, not modeled — "
                 f"{SHEETS[name]['excluded'][h]}")

    if not args.write:
        print("\ndry run — pass --write to update the selected plan")
        return 0

    lines = PLAN.read_text().splitlines(keepends=True)
    done: set[str] = set()
    for i, line in enumerate(lines):
        m = ACCOUNT_LINE.match(line)
        if not m or m.group("name") not in targets:
            continue
        kind, bal, native = targets[m.group("name")]
        lines[i] = rewrite_line(line, kind, bal, native)
        done.add(m.group("name"))
    missing = set(targets) - done
    if missing:
        fail(f"could not find a one-line account entry for {sorted(missing)}")
        return 1
    PLAN.write_text("".join(lines))

    # prove the file still parses and says what we meant
    after = {a["name"]: a for a in yaml.safe_load(PLAN.read_text())["accounts"]}
    for yname, (kind, bal, native) in targets.items():
        a = after[yname]
        if Decimal(str(a["balance"])) != bal:
            fail(f"{yname}: wrote {bal} but the file reads {a['balance']}")
        if kind == "cad" and (str(a.get("currency")).lower() != "cad"
                              or Decimal(str(a.get("native_balance"))) != native):
            fail(f"{yname}: CAD fields did not land ({a})")
        if kind == "usd" and a.get("currency") not in (None, "usd"):
            fail(f"{yname}: currency is {a.get('currency')}")
    if _failures:
        return 1
    print(f"\nwrote {PLAN} — now: python3 tools/facts/check.py, then commit "
          f"`data(plan): balances from the family sheet, {month:%Y-%m} row`")
    return 0


if __name__ == "__main__":
    sys.exit(main())
