"""Module-level state for the offline allocation snapshot.

State.py owns the loaded configuration and the one portfolio snapshot, and
reloads both together whenever an input file changes.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import os
from pathlib import Path

import yaml as _yaml

from src.planner import clock
from src.planner.config import load_all
from src.planner.facts import active_export_pair
from src.planner.loader import load_portfolio
from src.planner.prices import refresh_portfolio_prices
from src.planner.types import Portfolio


# ---------------------------------------------------------------------------
# Planning constants (loaded once per process)
# ---------------------------------------------------------------------------


from src.planner.runtime import config_dir

CONFIG_DIR = config_dir()
_bundle = load_all(CONFIG_DIR)
CONFIG = _bundle.config
MAPPING = _bundle.mapping
EQUIVALENTS = _bundle.equivalents

if CONFIG.facts is None:
    raise RuntimeError(
        "config.yaml needs a `facts:` block (household_plan + account): the "
        "IBKR exports and loss banks are read from merrillfront's tree")


def _csv_paths() -> tuple[Path, Path]:
    """The validated report selected by the shared household plan."""
    if CONFIG.facts is None:
        raise RuntimeError('Shared household plan is required')
    return active_export_pair(CONFIG.facts)


# ---------------------------------------------------------------------------
# Portfolio state — frozen snapshot, all-or-nothing reload
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PortfolioState:
    """The portfolio of one CSV load. Immutable — all-or-nothing reload."""

    portfolio: Portfolio
    csv_mtimes: tuple


_state: PortfolioState | None = None


def _input_files():
    """The same complete input set for cache invalidation and retained orders."""
    positions, realized = _csv_paths()
    paths = [*CONFIG_DIR.rglob("*.yaml"), positions, realized]
    from src.planner.activity_source import activity_inputs
    paths += activity_inputs(realized)
    if CONFIG.facts is not None:
        facts = CONFIG.facts
        plan = _yaml.safe_load(facts.plan_path.read_text())
        account = next(a for a in plan['accounts'] if a['name'] == facts.account)
        paths += [facts.plan_path, facts.plan_path.parent / account['opening_basis_file']]
        paths += list(facts.notices_dir.glob('*.yaml'))
        paths += list(facts.tax_data_dir.rglob("*.yaml"))
    from src.planner import offline
    if offline.enabled():
        from src.planner.runtime import location
        paths.append(location('IBKR_DEMO_OBSERVATIONS'))
    return sorted(set(paths))


def _csv_mtimes() -> tuple:
    """Revision of every planning input, including sibling facts and date."""
    digest = hashlib.sha256()
    for path in _input_files():
        digest.update(str(path).encode())
        digest.update(path.read_bytes())
    return (clock.today().isoformat(), digest.hexdigest())


def _reload_config():
    global CONFIG, MAPPING, EQUIVALENTS
    bundle = load_all(CONFIG_DIR)
    CONFIG, MAPPING, EQUIVALENTS = bundle.config, bundle.mapping, bundle.equivalents


def _get_state(*, allow_stale_prices: bool = True) -> PortfolioState:
    """Return current state, reloading if CSVs changed.

    The caller controls whether cached observations may be reused.
    Demo mode reads only the explicit offline observation fixture.
    """
    global _state
    mtimes = _csv_mtimes()
    if _state is None or _state.csv_mtimes != mtimes:
        _reload_config()
        positions, realized = _csv_paths()
        workspace = os.environ.get('IBKR_REBALANCE_WORKSPACE')
        if workspace:
            portfolio = load_portfolio(positions, realized, evidence_path=CONFIG_DIR / 'source_evidence.yaml')
        else:
            portfolio = load_portfolio(positions, realized)
            portfolio = refresh_portfolio_prices(portfolio, allow_stale=allow_stale_prices)
        _state = PortfolioState(portfolio=portfolio, csv_mtimes=mtimes)
    return _state
