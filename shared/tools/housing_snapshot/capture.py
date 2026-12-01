#!/usr/bin/env python3
"""Capture the home-cost valuation snapshot from the Houski API (ADR 0116).

Offline capture tool per the ADR 0090 vendored-calibration pattern: queries
Houski `/aggregate` (server-side stats, 1c/call) and writes an explicitly selected
external dataset for the private build:

    OUTPUT/snapshot.toml     — per-stratum quantiles + rent medians
    OUTPUT/PROVENANCE.toml   — vintage, query recipe, sanity checks

Strata (ADR 0116):
  - price:     (neighbourhood x type x bedrooms), empirical q10/25/50/75/90 of
               `estimate_sale_price` over the real stock (bedroom_eq).
  - rent:      (neighbourhood x type x bedrooms), q10/25/50/75/90 of
               `estimate_rent_monthly` — read at the SAME niceness percentile as
               price, so nicer specs rent higher with no fitted shape.
               DETACHED-type rent rows are OMITTED BY DESIGN: Houski's House rent
               is a per-unit figure, not a whole-house lease (adjudication note
               2026-07-07) — a detached RENTAL spec is World-B, honestly.
  - spec_rent: (neighbourhood x bedrooms) pooled across residential types
               (House + Townhouse + Apartment + Duplex) — the rental
               counterfactual for OWNED homes per the household framing ruling.
               Per-unit House rents ARE legitimate members of this pool (renting
               the main unit of a house delivers the spec).

Rows with n < MIN_N are omitted (thin stratum -> NoRentAnchor / no price anchor
downstream). The tool hard-fails on sanity-band violations so a bad vintage
never lands silently.

Usage:
  export HOUSKI_API_KEY=...   # or source .env
  tools/housing_snapshot/capture.py          # quote-only: projected cost
  tools/housing_snapshot/capture.py --live --output /absolute/new/private-dataset

The sim never imports this. A private build explicitly selects the dataset with
MERRILLFRONT_HOUSING_DATA_DIR. Development uses independent synthetic observations.
"""

import argparse
import datetime
import json
import os
from pathlib import Path
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

BASE = "https://api.houski.ca"
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

MIN_N = 30
BEDS_PRICE = (1, 2, 3, 4, 5)
BEDS_RENT = (0, 1, 2, 3, 4, 5)
QUANTS = {10: "quantile-10", 25: "quantile-25", 50: "median",
          75: "quantile-75", 90: "quantile-90"}

# neighbourhood key -> (city, houski community display name or None = city-wide)
HOODS = {
    "riley_park": ("vancouver", "Riley Park"),
    "mount_pleasant": ("vancouver", "Mount Pleasant"),
    "burnaby": ("burnaby", None),
}
# our property_type -> houski property_type ('Condo' does not exist; condos are 'Apartment')
TYPES = {"detached": "House", "townhouse": "Townhouse", "condo": "Apartment"}
# rent rows omitted for these types (per-unit artifact — adjudication 2026-07-07)
RENT_OMIT_TYPES = {"detached"}
# the spec-rent pool: residential inventory that can deliver a bedroom spec
SPEC_RENT_POOL = "House,Townhouse,Apartment,Duplex"

# Hard sanity bands (CAD) — capture FAILS if a captured value falls outside.
# Anchored to the ADR 0116 validation (MLS HPI May-2026 / CMHC Oct-2025 x 1.22).
SANITY = [
    ("price", "riley_park", "detached", 4, 50, 1_600_000, 3_000_000),
    ("price", "burnaby", "condo", 2, 50, 550_000, 1_000_000),
    ("rent", "riley_park", "condo", 2, None, 2_300, 3_600),
]

# Uncertainty bands from Houski's published model metrics (2026-07 validation):
# sale-price MdAPE ~5.7% (Vancouver); rent model median_mape 13.3%.
PRICE_UNCERTAINTY = 0.06
RENT_UNCERTAINTY = 0.13

# StatCan Vancouver "rented accommodation" CPI (WDS vector) — the rent drift
# signal carried over from the CMHC-era anchors (scripts/rent_drift.sh).
RENT_CPI_VECTOR = 41692932


class Api:
    def __init__(self, key, live):
        self.key, self.live, self.cost_cents, self.calls = key, live, 0.0, 0

    def agg(self, geo, field, aggregation, **filters):
        params = {**geo, "field": field, "aggregation": aggregation, **filters,
                  "api_key": self.key}
        if not self.live:
            params["price_quote"] = "true"
        url = f"{BASE}/aggregate?{urllib.parse.urlencode(params)}"
        req = urllib.request.Request(url, headers={"User-Agent": "merrillfront-capture/1.0"})
        for attempt in range(3):
            try:
                with urllib.request.urlopen(req, timeout=60) as r:
                    data = json.loads(r.read())
                break
            except urllib.error.HTTPError as e:
                data = json.loads(e.read())
                break
            except urllib.error.URLError:
                if attempt == 2:
                    raise
                time.sleep(2.0)
        if data.get("error"):
            raise RuntimeError(f"aggregate {field}/{aggregation} {filters}: {data['error']}")
        self.cost_cents += float(data.get("cost_cents") or 0)
        self.calls += 1
        time.sleep(0.1)
        if not self.live:
            return None
        v = (data.get("data") or [{}])[0].get("value", "")
        return float(v) if v not in ("", None) else None


def geo_for(hood):
    city, community = HOODS[hood]
    geo = {"country_abbreviation": "ca", "province_abbreviation": "bc", "city": city}
    if community:
        geo["community"] = community
    return geo


def capture(api):
    price_rows, rent_rows, spec_rows = [], [], []
    for hood in HOODS:
        geo = geo_for(hood)
        for ptype, htype in TYPES.items():
            tf = {"property_type_eq": htype}
            # --- price strata ---
            for beds in BEDS_PRICE:
                n = api.agg(geo, "estimate_sale_price", "count", **tf, bedroom_eq=beds)
                if not api.live:
                    continue
                if not n or n < MIN_N:
                    continue
                qs = {p: api.agg(geo, "estimate_sale_price", a, **tf, bedroom_eq=beds)
                      for p, a in QUANTS.items()}
                if any(v is None for v in qs.values()):
                    continue
                price_rows.append({"neighbourhood": hood, "property_type": ptype,
                                   "bedrooms": beds, "n": int(n), "quantiles": qs})
            # --- rent strata (typed; detached omitted by design) ---
            if ptype in RENT_OMIT_TYPES:
                continue
            for beds in BEDS_RENT:
                n = api.agg(geo, "estimate_rent_monthly", "count", **tf, bedroom_eq=beds)
                if not api.live:
                    continue
                if not n or n < MIN_N:
                    continue
                qs = {p: api.agg(geo, "estimate_rent_monthly", a, **tf, bedroom_eq=beds)
                      for p, a in QUANTS.items()}
                if any(v is None for v in qs.values()):
                    continue
                rent_rows.append({"neighbourhood": hood, "property_type": ptype,
                                  "bedrooms": beds, "n": int(n), "quantiles": qs})
        # --- spec-rent strata (pooled residential types) ---
        for beds in BEDS_PRICE:
            pool = {"property_type_in": SPEC_RENT_POOL}
            n = api.agg(geo, "estimate_rent_monthly", "count", **pool, bedroom_eq=beds)
            if not api.live:
                continue
            if not n or n < MIN_N:
                continue
            qs = {p: api.agg(geo, "estimate_rent_monthly", a, **pool, bedroom_eq=beds)
                  for p, a in QUANTS.items()}
            if any(v is None for v in qs.values()):
                continue
            spec_rows.append({"neighbourhood": hood, "bedrooms": beds,
                              "n": int(n), "quantiles": qs})
    return price_rows, rent_rows, spec_rows


def check_sanity(price_rows, rent_rows):
    failures = []
    for kind, hood, ptype, beds, p, lo, hi in SANITY:
        if kind == "price":
            row = next((r for r in price_rows if r["neighbourhood"] == hood
                        and r["property_type"] == ptype and r["bedrooms"] == beds), None)
            v = row["quantiles"][p] if row else None
        else:
            row = next((r for r in rent_rows if r["neighbourhood"] == hood
                        and r["property_type"] == ptype and r["bedrooms"] == beds), None)
            v = row["quantiles"][50] if row else None
        if v is None or not (lo <= v <= hi):
            failures.append(f"{kind} {hood}/{ptype}/{beds}BR = {v} outside [{lo}, {hi}]")
    return failures


def fetch_rent_cpi_baseline():
    """Latest StatCan CPI point for the rent-drift signal. Best-effort."""
    try:
        body = json.dumps([{"vectorId": RENT_CPI_VECTOR, "latestN": 1}]).encode()
        req = urllib.request.Request(
            "https://www150.statcan.gc.ca/t1/wds/rest/getDataFromVectorsAndLatestNPeriods",
            data=body, headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=30) as r:
            data = json.loads(r.read())
        pt = data[0]["object"]["vectorDataPoint"][0]
        return float(pt["value"]), pt["refPer"][:7]  # (value, "YYYY-MM")
    except Exception:
        return None, None


def toml_snapshot(price_rows, rent_rows, spec_rows, vintage_ym, cpi_value, cpi_ym):
    L = []
    L.append("# ============================================================================")
    L.append("# home-cost valuation snapshot — GENERATED by tools/housing_snapshot/capture.py")
    L.append("# DO NOT hand-edit rows; refresh = re-run the capture tool (ADR 0116).")
    L.append("# Provenance, query recipe, and sanity checks: PROVENANCE.toml (sibling).")
    L.append("# Currency: CAD throughout. Rent rows for DETACHED are omitted by design")
    L.append("# (vendor House rent is per-unit, not whole-house — adjudication 2026-07-07);")
    L.append("# owned-home counterfactual rent is [[spec_rent]] (pooled residential types).")
    L.append("# ============================================================================")
    L.append("")
    L.append("[meta]")
    L.append('source = "Houski property-data API, /aggregate server-side stats"')
    L.append('source_url = "https://www.houski.ca/api-documentation/aggregate"')
    L.append(f'price_vintage = "{vintage_ym} (Houski capture)"')
    L.append(f'rent_vintage = "{vintage_ym} (Houski capture)"')
    L.append(f'price_vintage_ym = "{vintage_ym}"')
    L.append(f'rent_vintage_ym = "{vintage_ym}"')
    L.append("max_age_months = 6            # capture is ~$3 — refresh at least semi-annually")
    L.append(f"price_uncertainty_pct = {PRICE_UNCERTAINTY}   # Houski Vancouver sale MdAPE ~5.7%")
    L.append(f"rent_uncertainty_pct = {RENT_UNCERTAINTY}    # Houski rent model median MAPE ~13.3%")
    if cpi_value is not None:
        L.append(f"rent_cpi_vector = {RENT_CPI_VECTOR}")
        L.append(f"rent_cpi_baseline_value = {cpi_value}")
        L.append(f'rent_cpi_baseline_ym = "{cpi_ym}"')
    L.append("")
    for r in price_rows:
        L.append("[[price]]")
        L.append(f'neighbourhood = "{r["neighbourhood"]}"')
        L.append(f'property_type = "{r["property_type"]}"')
        L.append(f"bedrooms = {r['bedrooms']}")
        L.append(f"n = {r['n']}")
        qs = ", ".join(f"{{p={p}, cad={r['quantiles'][p]:.0f}.0}}" for p in sorted(r["quantiles"]))
        L.append(f"quantiles = [ {qs} ]")
        L.append("")
    for r in rent_rows:
        L.append("[[rent]]")
        L.append(f'neighbourhood = "{r["neighbourhood"]}"')
        L.append(f'property_type = "{r["property_type"]}"')
        L.append(f"bedrooms = {r['bedrooms']}")
        L.append(f"n = {r['n']}")
        qs = ", ".join(f"{{p={p}, cad={r['quantiles'][p]:.0f}.0}}" for p in sorted(r["quantiles"]))
        L.append(f"quantiles = [ {qs} ]")
        L.append("")
    for r in spec_rows:
        L.append("[[spec_rent]]")
        L.append(f'neighbourhood = "{r["neighbourhood"]}"')
        L.append(f"bedrooms = {r['bedrooms']}")
        L.append(f"n = {r['n']}")
        qs = ", ".join(f"{{p={p}, cad={r['quantiles'][p]:.0f}.0}}" for p in sorted(r["quantiles"]))
        L.append(f"quantiles = [ {qs} ]")
        L.append("")
    return "\n".join(L)


def toml_provenance(api, vintage_ym, capture_date, n_price, n_rent, n_spec):
    sanity = "\n".join(
        f'  {{kind="{k}", neighbourhood="{h}", property_type="{t}", bedrooms={b}, '
        f'quantile={p if p is not None else 50}, lo={lo}, hi={hi}}},'
        for k, h, t, b, p, lo, hi in SANITY)
    return f"""# Provenance for crates/home-cost/data/snapshot.toml (ADR 0116)
# Generated by tools/housing_snapshot/capture.py — regenerate both files together.

[capture]
tool = "tools/housing_snapshot/capture.py"
vendor = "Houski Inc. (api.houski.ca)"
endpoint = "/aggregate"
date = "{capture_date}"
vintage_ym = "{vintage_ym}"
api_calls = {api.calls}
cost_usd = {api.cost_cents / 100:.2f}
price_rows = {n_price}
rent_rows = {n_rent}
spec_rent_rows = {n_spec}

[recipe]
# Strata are EXACT bedroom matches (bedroom_eq) over the live property stock.
# price:     q10/25/50/75/90 of estimate_sale_price per (neighbourhood x type x beds)
# rent:      q10/25/50/75/90 of estimate_rent_monthly per (neighbourhood x type x beds);
#            DETACHED OMITTED (vendor House rent is per-unit, not whole-house —
#            docs/architecture/notes/2026-07-07-detached-rent-adjudication.md)
# spec_rent: q10/25/50/75/90 of estimate_rent_monthly per (neighbourhood x beds), pooled
#            property_type_in = "{SPEC_RENT_POOL}" (the rental counterfactual
#            for owned homes — household framing ruling, ADR 0116 SS5)
min_n = {MIN_N}                      # thinner strata omitted (-> World-B on rent)
taxonomy = "Houski: condos are 'Apartment'; community filter takes display names"
communities = "riley_park='Riley Park', mount_pleasant='Mount Pleasant', burnaby=city-wide"

[cross_checks]
# Independent anchors this vintage was validated against at capture time.
# CMHC RMS Oct-2025 Zone-8 2BR x 1.22 secondary = 2928 CAD/mo (riley_park condo 2BR)
# GVR MLS HPI May-2026 benchmarks: riley_park detached 1_937_200 (type-level;
# ADR 0116 validation: bedroom-conditioned medians within ~+/-5-11%)
# Hard sanity bands enforced by the capture tool (fails, never lands silently):
sanity_bands = [
{sanity}
]
"""


def output_directory(value):
    if value is None or not value.is_absolute():
        raise ValueError('Live capture requires an absolute --output directory')
    output = value.resolve()
    if output.is_relative_to(Path(REPO).resolve()):
        raise ValueError('Captured datasets must remain outside installed software')
    if value.is_symlink() or output.exists():
        raise ValueError('Capture requires a new output directory; retain previous vintages')
    return output


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--live", action="store_true", help="spend money + write files")
    ap.add_argument("--output", type=Path, help="new external private dataset directory")
    args = ap.parse_args()
    # Reject an unsafe destination before any network calls or charges.
    try:
        output = output_directory(args.output) if args.live else None
    except ValueError as error:
        ap.error(str(error))
    key = os.environ.get("HOUSKI_API_KEY")
    if not key:
        sys.exit("set HOUSKI_API_KEY (or `set -a && source .env && set +a`)")

    api = Api(key, args.live)
    price_rows, rent_rows, spec_rows = capture(api)
    if not args.live:
        # count-phase quote only; live adds ~2.5x for quantile/median calls
        est = api.calls * 2.5
        print(f"quote: {api.calls} count-calls probed; full live capture ≈ {est:.0f} calls "
              f"≈ ${est / 100:.2f}. Rerun with --live.")
        return

    failures = check_sanity(price_rows, rent_rows)
    if failures:
        for f in failures:
            print(f"SANITY FAIL: {f}", file=sys.stderr)
        sys.exit(f"{len(failures)} sanity-band violations — snapshot NOT written")

    today = datetime.date.today()
    vintage_ym = f"{today.year:04d}-{today.month:02d}"
    cpi_value, cpi_ym = fetch_rent_cpi_baseline()
    snap = toml_snapshot(price_rows, rent_rows, spec_rows, vintage_ym, cpi_value, cpi_ym)
    prov = toml_provenance(api, vintage_ym, today.isoformat(),
                           len(price_rows), len(rent_rows), len(spec_rows))
    output.mkdir(parents=True, exist_ok=False, mode=0o700)
    with (output/"snapshot.toml").open("x") as f:
        f.write(snap)
    with (output/"PROVENANCE.toml").open("x") as f:
        f.write(prov)
    print(f"wrote {len(price_rows)} price + {len(rent_rows)} rent + {len(spec_rows)} spec_rent "
          f"rows to {output}\nspent: {api.calls} calls, ${api.cost_cents / 100:.2f} USD")


if __name__ == "__main__":
    main()
