"""Shiller real-rate + inflation series vendoring for V7 calendar.

Note on library choice: Shiller ships `ie_data.xls` as a legacy binary
BIFF/CFB workbook (not OOXML `.xlsx`). The spec's `openpyxl` does not
read legacy `.xls`; we use `xlrd` (Python's mirror of the `calamine::Xls`
reader the Rust crate uses for the same file).
"""

import io
import re
from pathlib import Path

import numpy as np
import pandas as pd
import requests
import xlrd

SHILLER_LANDING = "http://www.econ.yale.edu/~shiller/data.htm"
SHILLERDATA_LANDING = "https://shillerdata.com/"
USER_AGENT = "merrillfront-vendor-rate-inflation/0.1 (one-shot)"

V7_START_YEAR = 1871
V7_START_MONTH = 1
V7_END_YEAR = 2025
V7_END_MONTH = 9
V7_LENGTH = 1857  # months from 1871-01 inclusive to 2025-09 inclusive


def fetch_shiller_workbook() -> xlrd.book.Book:
    """Resolve Shiller's current ie_data.xls URL and load the workbook.

    The Shiller xls is served from a CDN (img1.wsimg.com) with a rotating
    `?ver=` cache-buster; the landing page at `shillerdata.com` carries
    the current href. Mirrors the logic in
    `crates/market/src/calibration/fetch.rs::fetch_shiller_xls`.
    """
    headers = {"User-Agent": USER_AGENT, "Cache-Control": "no-cache"}
    landing = requests.get(SHILLERDATA_LANDING, headers=headers, timeout=30)
    landing.raise_for_status()
    # Shiller publishes protocol-relative (`//img1.wsimg.com/...`) or
    # absolute URLs ending in `ie_data.xls?ver=...`. Match either.
    match = re.search(
        r'(?:https?:)?//[^"\'<>\s]+/ie_data\.xls[^"\'<>\s]*',
        landing.text,
    )
    if not match:
        raise RuntimeError(
            "Could not find ie_data.xls link on shillerdata.com landing — "
            "Shiller may have changed the layout; inspect manually."
        )
    raw = match.group(0)
    xls_url = raw if raw.startswith("http") else f"https:{raw}"
    print(f"[vendor] fetching {xls_url}")
    xls = requests.get(xls_url, headers=headers, timeout=120)
    xls.raise_for_status()
    if len(xls.content) < 100_000:
        raise RuntimeError(
            f"Shiller xls returned only {len(xls.content)} bytes from {xls_url} — "
            f"too small; expected >= 100 KB. CDN URL may be stale."
        )
    return xlrd.open_workbook(file_contents=xls.content)


def extract_monthly_series(wb: xlrd.book.Book) -> pd.DataFrame:
    """Pull (date, cpi, nominal_10yr) from Shiller's Data sheet.

    Shiller's `Data` sheet has columns roughly:
      A: Date (1871.01 = 1871-Jan format; float)
      B: S&P Comp. P
      ...
      E: CPI
      ...
      G: Long Interest Rate GS10
      ...
    Use header detection to be robust — Shiller occasionally adds columns.
    """
    sheet = wb.sheet_by_name("Data")
    rows = [sheet.row_values(i) for i in range(sheet.nrows)]
    # Header row: find the row containing a cell whose string includes "CPI"
    header_row_idx = next(
        i for i, row in enumerate(rows)
        if row and any(isinstance(c, str) and "CPI" in c for c in row)
    )
    headers = [str(c) if c else "" for c in rows[header_row_idx]]
    date_col = next(i for i, h in enumerate(headers) if "Date" in h)
    cpi_col = next(i for i, h in enumerate(headers) if h.strip() == "CPI")
    rate_col = next(
        i for i, h in enumerate(headers)
        if "Long Interest Rate" in h or "GS10" in h or "Rate GS10" in h
    )
    data_rows = []
    for row in rows[header_row_idx + 1 :]:
        date_val = row[date_col]
        # xlrd returns empty cells as "" (text) and missing as None.
        if date_val is None or date_val == "" or not isinstance(date_val, (int, float)):
            break  # End-of-data sentinel
        year = int(date_val)
        month = round((date_val - year) * 100)
        if month == 0:
            month = 1  # 1871.0 == Jan 1871
        cpi = row[cpi_col]
        rate = row[rate_col]
        if cpi is None or cpi == "" or rate is None or rate == "":
            continue
        if not isinstance(cpi, (int, float)) or not isinstance(rate, (int, float)):
            continue
        data_rows.append({
            "year": year,
            "month": month,
            "cpi": float(cpi),
            "nominal_10yr_pct": float(rate),
        })
    df = pd.DataFrame(data_rows)
    df["ym"] = df["year"] * 100 + df["month"]
    return df


def compute_derived_series(df: pd.DataFrame) -> pd.DataFrame:
    """Align to V7 calendar and compute real_rate and inflation columns.

    - inflation[i]: monthly CPI change as a fraction (e.g., 0.003 = 0.3%)
    - real_rate[i]: nominal_10yr_pct / 100 - (cpi[i] / cpi[i-12] - 1)
                    (Fisher approximation; ex-post 12-mo trailing inflation)

    Edge-case fill rule (ADR 0029 §"Edge-case fill rule"): the first 12
    entries lack 12-mo trailing inflation history; use 12 × contemporaneous
    monthly inflation as the proxy. The first entry has no prior month, so
    its monthly inflation is set to 0.0 (no observable change; better than
    fabricating).
    """
    df = df.sort_values("ym").reset_index(drop=True)
    df["nominal_10yr"] = df["nominal_10yr_pct"] / 100.0
    df["inflation"] = df["cpi"].pct_change()
    df["cpi_12mo_trailing"] = df["cpi"].pct_change(periods=12)
    df["real_rate"] = df["nominal_10yr"] - df["cpi_12mo_trailing"]
    start_ym = V7_START_YEAR * 100 + V7_START_MONTH
    end_ym = V7_END_YEAR * 100 + V7_END_MONTH
    aligned = df[(df["ym"] >= start_ym) & (df["ym"] <= end_ym)].reset_index(drop=True)
    if len(aligned) != V7_LENGTH:
        raise RuntimeError(
            f"Expected {V7_LENGTH} months in V7 window, got {len(aligned)}. "
            f"Calendar misalignment — investigate before vendoring."
        )
    # First 12 entries: use 12 × monthly inflation as proxy for trailing
    # (ADR 0029 §"Edge-case fill rule").
    mask = aligned.index < 12
    aligned.loc[mask, "cpi_12mo_trailing"] = aligned.loc[mask, "inflation"] * 12
    aligned.loc[mask, "real_rate"] = (
        aligned.loc[mask, "nominal_10yr"] - aligned.loc[mask, "cpi_12mo_trailing"]
    )
    # First entry still has NaN inflation (no prior month) — set to 0.0
    # (no observable change; better than fabricating).
    aligned.loc[0, "inflation"] = 0.0
    # Re-derive real_rate for the first entry now that inflation is 0.0
    # (12 × 0.0 = 0.0, so real_rate[0] == nominal_10yr[0]).
    aligned.loc[0, "cpi_12mo_trailing"] = 0.0
    aligned.loc[0, "real_rate"] = aligned.loc[0, "nominal_10yr"]
    if aligned["inflation"].isna().any() or aligned["real_rate"].isna().any():
        nan_count = int(aligned["inflation"].isna().sum() + aligned["real_rate"].isna().sum())
        raise RuntimeError(
            f"{nan_count} NaN values remain after fill rule — unexpected. "
            f"Investigate before vendoring."
        )
    return aligned[["year", "month", "inflation", "real_rate"]]


def _f32_literal(value: float) -> str:
    """Format a value as an f32-clean Rust literal.

    Uses numpy's shortest-round-trip representation: round the value to its
    f32 bits, then emit the shortest decimal string that uniquely identifies
    that f32. This is exactly the precision clippy's `excessive_precision`
    lint considers acceptable (no more digits than needed to round-trip),
    while preserving the same f32 bits the older 9-significant-digit emit
    produced (since both go through `np.float32(value)`).
    """
    v32 = np.float32(value)
    s = np.format_float_positional(v32, unique=True, trim="0", fractional=True)
    return f"{s}_f32"


def emit_rust_constants(aligned: pd.DataFrame, output_path: Path) -> None:
    """Write crates/market/src/historical/v7_extension.rs with f32 literals."""
    lines = [
        "//! Real-rate + inflation series aligned to V7's 1871-01 → 2025-09 calendar.",
        "//!",
        "//! Vendored 2026-05-20 by `tools/vendor_rate_inflation/` (one-shot).",
        "//! Source: Shiller `ie_data.xls` (see `data/vendored/shiller_real_rate_inflation_1871_2025.csv`).",
        "//!",
        "//! - `real_rate[i]` = nominal 10-yr Treasury (decimal) − 12-mo trailing CPI change",
        "//! - `inflation[i]` = monthly CPI change as decimal fraction",
        "//!",
        "//! First entry (1871-01): inflation set to 0.0 (no prior month).",
        "//! First 12 entries: 12-mo trailing inflation proxied by 12×monthly. See ADR 0029.",
        "",
        f"pub const REAL_RATE_SERIES: &[f32] = &[",
    ]
    for _, row in aligned.iterrows():
        lines.append(f"    {_f32_literal(float(row['real_rate']))},")
    lines.append("];")
    lines.append("")
    lines.append(f"pub const INFLATION_SERIES: &[f32] = &[")
    for _, row in aligned.iterrows():
        lines.append(f"    {_f32_literal(float(row['inflation']))},")
    lines.append("];")
    lines.append("")
    output_path.write_text("\n".join(lines))
    print(f"[vendor] wrote {output_path} ({len(aligned)} entries × 2 series)")


def emit_csv_audit(aligned: pd.DataFrame, output_path: Path) -> None:
    """Write the full computed series to a CSV for audit trail."""
    aligned.to_csv(output_path, index=False, float_format="%.6f")
    print(f"[vendor] wrote {output_path}")


def _print_anchor(aligned: pd.DataFrame, year: int, month: int) -> None:
    row = aligned[(aligned["year"] == year) & (aligned["month"] == month)]
    if row.empty:
        print(f"[vendor] sanity {year}-{month:02d}: NOT FOUND")
        return
    r = row.iloc[0]
    print(
        f"[vendor] sanity {year}-{month:02d}: "
        f"inflation={float(r['inflation']):+.6f}  "
        f"real_rate={float(r['real_rate']):+.6f}"
    )


def main() -> None:
    repo_root = Path(__file__).resolve().parents[4]
    wb = fetch_shiller_workbook()
    df = extract_monthly_series(wb)
    print(f"[vendor] {len(df)} monthly rows (raw)")
    print(
        f"[vendor] first: {int(df.iloc[0]['year'])}-{int(df.iloc[0]['month']):02d}  "
        f"cpi={df.iloc[0]['cpi']:.3f}  rate={df.iloc[0]['nominal_10yr_pct']:.3f}"
    )
    print(
        f"[vendor] last:  {int(df.iloc[-1]['year'])}-{int(df.iloc[-1]['month']):02d}  "
        f"cpi={df.iloc[-1]['cpi']:.3f}  rate={df.iloc[-1]['nominal_10yr_pct']:.3f}"
    )
    aligned = compute_derived_series(df)
    print(f"[vendor] {len(aligned)} aligned rows (V7 calendar 1871-01 → 2025-09)")
    _print_anchor(aligned, 1980, 1)
    _print_anchor(aligned, 2009, 12)
    rust_out = repo_root / "crates" / "market" / "src" / "historical" / "v7_extension.rs"
    csv_out = repo_root / "data" / "vendored" / "shiller_real_rate_inflation_1871_2025.csv"
    csv_out.parent.mkdir(parents=True, exist_ok=True)
    emit_rust_constants(aligned, rust_out)
    emit_csv_audit(aligned, csv_out)


if __name__ == "__main__":
    main()
