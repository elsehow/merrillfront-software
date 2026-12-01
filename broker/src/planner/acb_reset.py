"""Deemed-acquisition (ACB reset) snapshot — load and query.

On becoming Canadian tax residents, ITA 128.1(1) deems every asset
acquired at fair market value. ``config/acb_reset.yaml`` records that
snapshot (see its header for provenance and decisions); this module loads
it and answers the one question the ACB machinery asks: *what is the
deemed USD cost of shares that predate the reset?*

Units contract: the snapshot's ``shares``/``fmv_usd`` are in RESET-DATE
share units, pre any later split. Callers joining against post-split data
(current IBKR lots, recent realized trades) must pass the cumulative split
factor since ``as_of`` so the per-share FMV is restated into today's units
(a 2:1 split halves the deemed per-share cost; total cost is invariant).
"""

from dataclasses import dataclass
from datetime import date
from decimal import Decimal
from pathlib import Path

import yaml


@dataclass(frozen=True)
class ResetPosition:
    """One symbol's holdings at the reset date, in reset-date units."""

    shares: Decimal
    fmv_usd: Decimal  # per-share closing price on as_of


# Ticker renames (same corporation, continuous 1:1 position): the old
# and new symbols must share one ACB pool and one snapshot entry.
# Mergers and spinoffs that ALLOCATE basis live in
# config/corporate_actions.yaml as dated events instead.
_TICKER_RENAMES = {
    "ANTM": "ELV",   # Anthem -> Elevance Health (2022-06)
    "FB": "META",    # Facebook -> Meta Platforms (2022-06)
    "VIAC": "PARA",  # ViacomCBS -> Paramount (2022-02)
    "NLOK": "GEN",   # NortonLifeLock -> Gen Digital (2022-11)
    "FISV": "FI",    # Fiserv (2023-06)
    "ABC": "COR",    # AmerisourceBergen -> Cencora (2023-08)
    # Discovery -> Warner Bros. Discovery (2022-04): 1 WBD per DISCA /
    # DISCK share, and the 1099s report even PRE-merger Discovery sales
    # under the WBD name — so all three are one pool. (Both snapshot
    # entries canon to WBD; deemed_cost_usd("WBD") resolves to one of
    # them, which only the lot-based fallback would consult and no
    # pre-reset WBD lots exist.) AT&T's WBD distribution is separate
    # and lives in corporate_actions.yaml as a spinoff.
    "DISCA": "WBD",
    "DISCK": "WBD",
    # Fortune Brands Home & Security renamed Fortune Brands Innovations
    # at the 2022-12 MasterBrand spinoff; we exited in 2022-08, before
    # the spinoff, so the rename is the whole story (no MBC event).
    "FBHS": "FBIN",
}


def _canon(symbol: str) -> str:
    """Canonical share-class notation for cross-source symbol joins.

    The same security is written three ways across our sources: IBKR
    exports "BRK B", the brokerage statements "BRK.B", yfinance "BRK-B".
    Collapse the separator so the snapshot join does not report a
    share-class holding as a coverage gap; then resolve ticker renames
    so both eras of a renamed company share one identity.
    """
    c = symbol.replace(" ", "-").replace(".", "-").upper()
    return _TICKER_RENAMES.get(c, c)


@dataclass(frozen=True)
class AcbReset:
    """The full deemed-acquisition snapshot."""

    as_of: date
    positions: dict[str, ResetPosition]

    def __post_init__(self) -> None:
        # Canonical-notation index; the YAML keeps the statements' spelling.
        object.__setattr__(
            self, "_by_canon",
            {_canon(sym): pos for sym, pos in self.positions.items()},
        )

    def __contains__(self, symbol: str) -> bool:
        return _canon(symbol) in self._by_canon

    def deemed_cost_usd(
        self,
        symbol: str,
        shares_current_units: Decimal,
        split_factor: Decimal = Decimal("1"),
    ) -> Decimal:
        """Deemed USD cost for pre-reset shares expressed in TODAY'S units.

        ``split_factor`` is the cumulative shares-multiplier since as_of
        (2 for a 2:1 split). Total cost is split-invariant, so the deemed
        per-share cost in current units is fmv_usd / split_factor.

        Raises KeyError for a symbol absent from the snapshot — a pre-reset
        holding we have no FMV for is a data hole that must be fixed in the
        snapshot file, never silently priced at its US basis. Lookup is
        notation-insensitive ("BRK B" == "BRK.B" == "BRK-B").
        """
        pos = self._by_canon[_canon(symbol)]  # KeyError is the contract
        return shares_current_units * pos.fmv_usd / split_factor


def load_acb_reset(path: Path) -> AcbReset | None:
    """Load the reset snapshot, or None when the file does not exist.

    Absence is a supported configuration (pre-immigration portfolios, or
    a vault that has not captured the snapshot yet); callers degrade to
    US-basis behavior and should say so loudly in their own docs.
    """
    if not path.exists():
        return None
    raw = yaml.safe_load(path.read_text())
    for sym in raw["positions"]:
        if not isinstance(sym, str):
            # YAML 1.1 parses unquoted ON/OFF/YES/NO/Y/N as booleans, and
            # ON is a real ticker (ON Semiconductor). The original spelling
            # is unrecoverable from a bool — the key must be quoted.
            raise ValueError(
                f"{path}: position key {sym!r} parsed as a non-string — "
                f"quote the ticker in the YAML (e.g. \"ON\")."
            )
    positions = {
        sym: ResetPosition(
            shares=Decimal(str(p["shares"])),
            fmv_usd=Decimal(str(p["fmv_usd"])),
        )
        for sym, p in raw["positions"].items()
    }
    return AcbReset(as_of=raw["as_of"], positions=positions)
