"""Corporate actions (mergers, spinoffs) for the exact Canadian ACB replay.

1099-Bs cannot express a merger or spinoff: the source position simply
stops appearing and the successor's shares show up with US-carryover
basis and inherited open dates. Left unmodeled, the source pool strands
in the terminal reconciliation (the pre-2026-08 replay flagged DISCA,
PXD, HES, FBHS this way). ``config/corporate_actions.yaml`` records each
such event explicitly — with share quantities derived from the trade
record, documented per entry — and ``build_acb_pools_exact`` replays
them as dated events:

- ``conversion`` (stock-for-stock merger): on ``date`` the source pool's
  ENTIRE remaining cost rolls into the target pool and ``target_shares``
  enter it; the source pool zeroes. No CA gain is booked — we assume the
  ITA 87(8) foreign-merger rollover applies (flag for accountant review
  per event if in doubt).
- ``spinoff``: ``target_shares`` enter the target pool carrying
  ``basis_fraction`` of the source pool's cost at that date; source
  shares are unchanged. No CA gain — assumes an ITA 86.1 eligible
  distribution (election required on the return for the year of the
  spinoff; flag for review).

Ticker RENAMES (same corporation, 1:1, no basis event) do not belong
here — they live in ``acb_reset._TICKER_RENAMES`` so both eras share one
pool identity from the start.

The two share-routing knobs exist because the successor shares reach us
through different doors and each door already has its own accounting:

- ``pot_shares``: portion later sold under aggregated ("Various") 1099
  rows. Those rows draw on this pot instead of synthesizing phantom
  post-reset buys at US cost.
- ``reclaim_shares``: portion that survives as current IBKR lots (or
  dated 1099 legs) carrying PRE-reset open dates inherited from the
  source. Those claims currently pin the target's deemed-FMV seed via
  the reservation pass; the reclaim releases that reservation since the
  event now supplies the shares.

Anything not routed through either knob is expected to be self-contained
in the record (e.g. a cash-in-lieu fractional that appears as its own
dated buy+sell pair at US basis).
"""

from dataclasses import dataclass
from datetime import date
from decimal import Decimal
from pathlib import Path

import yaml


@dataclass(frozen=True)
class CorporateAction:
    """One merger/spinoff event, in event-date share units."""

    date: date
    kind: str  # "conversion" | "spinoff"
    source: str
    target: str
    target_shares: Decimal
    basis_fraction: Decimal | None  # spinoff only; conversion moves all
    pot_shares: Decimal
    reclaim_shares: Decimal


def load_corporate_actions(path: Path) -> tuple[CorporateAction, ...]:
    """Load the corporate-action record, or () when the file is absent."""
    if not path.exists():
        return ()
    raw = yaml.safe_load(path.read_text())
    out = []
    for a in raw.get("actions", []):
        kind = a["kind"]
        if kind not in ("conversion", "spinoff"):
            raise ValueError(f"{path}: unknown corporate-action kind {kind!r}")
        if not isinstance(a["source"], str) or not isinstance(a["target"], str):
            raise ValueError(f"{path}: non-string ticker in {a!r} — quote it "
                             f"(YAML 1.1 parses bare ON/OFF/YES/NO as booleans)")
        fraction = a.get("basis_fraction")
        if (kind == "spinoff") != (fraction is not None):
            raise ValueError(f"{path}: basis_fraction is required for "
                             f"spinoffs and forbidden for conversions: {a!r}")
        out.append(CorporateAction(
            date=a["date"],
            kind=kind,
            source=a["source"],
            target=a["target"],
            target_shares=Decimal(str(a["target_shares"])),
            basis_fraction=None if fraction is None else Decimal(str(fraction)),
            pot_shares=Decimal(str(a.get("pot_shares", 0))),
            reclaim_shares=Decimal(str(a.get("reclaim_shares", 0))),
        ))
    return tuple(sorted(out, key=lambda a: a.date))
