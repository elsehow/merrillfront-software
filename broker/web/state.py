"""Module-level state, caches, and invalidators for the web layer.

State.py owns the globals and the contracts that mutate them. All cache
invalidation goes through named functions here so every reload path is
enforced in one place.
"""

from __future__ import annotations

import uuid as _uuid
from dataclasses import dataclass, replace
from datetime import datetime
import hashlib
import os
from src.planner import clock
from src.planner.shared_basis import shared_us_ytd
from src.planner.realized_reconciliation import RealizedReconciliation, reconcile_realized
from src.planner.optimizer.joint_tax import load_joint_tax, assess_joint_plan
from src.planner.tax import PortfolioTaxProfile
from pathlib import Path

import yaml as _yaml

from src.planner.config import load_all
from src.planner.facts import active_export_pair
from src.planner.consolidation import YtdTaxPosition, compute_ytd_tax_position
from src.planner.dashboard_data import DividendView, compute_dividend_view
from src.planner.loader import load_portfolio
from src.planner.optimizer import BuyOrder, OptimizerInputs
from src.planner.transition import compute_transition_plan
from src.planner.optimizer.trade_plan import TradePlan
from src.planner.prices import (
    _hist_cache,
    _price_cache,
    refresh_portfolio_prices,
)
from src.planner.tax_engine import TaxEngine, load_tax_profile
from src.planner.types import Portfolio
from src.planner.views import compute_buy_orders, compute_holdings, finalize_buy_orders


# ---------------------------------------------------------------------------
# App-wide constants (loaded once at startup)
# ---------------------------------------------------------------------------


# Boot ID — changes on every server restart, used to invalidate frontend cache.
BOOT_ID = str(_uuid.uuid4())[:8]

from src.planner.runtime import config_dir

CONFIG_DIR = config_dir()
_bundle = load_all(CONFIG_DIR)
CONFIG = _bundle.config
MAPPING = _bundle.mapping
EQUIVALENTS = _bundle.equivalents
TAX_PROFILE: PortfolioTaxProfile = _bundle.tax_profile
# Canadian deemed-acquisition snapshot (config/acb_reset.yaml); None when
# absent. Runtime Canadian pricing requires the shared native-CAD basis.
ACB_RESET = _bundle.acb_reset
# Mergers/spinoffs replayed by the exact ACB machinery.
CORPORATE_ACTIONS = _bundle.corporate_actions

# Capital market assumptions for the optimizer surrogate and config display.
# Wealth comparisons use Merrillfront calibration directly.
with open(CONFIG_DIR / "config.yaml") as _f:
    _raw = _yaml.safe_load(_f)
CMA = _raw.get("capital_market_assumptions", {})

if CONFIG.facts is None:
    raise RuntimeError(
        "config.yaml needs a `facts:` block (household_plan + account): the "
        "IBKR exports and loss banks are read from merrillfront's tree")
_EXPORTS_DIR = CONFIG.facts.exports_dir


def _csv_paths() -> tuple[Path, Path]:
    """The validated report selected by the shared household plan."""
    if CONFIG.facts is None:
        raise RuntimeError('Shared household plan is required')
    return active_export_pair(CONFIG.facts)

_TAX_PROFILE_PATH = CONFIG_DIR / "tax_profile.yaml"


# ---------------------------------------------------------------------------
# Portfolio state — frozen snapshot, all-or-nothing reload
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PortfolioState:
    """Everything derived from one CSV load. Immutable — all-or-nothing reload."""

    portfolio: Portfolio
    csv_mtimes: tuple
    loaded_at: str
    hist_values: dict[str, float]
    ytd: YtdTaxPosition  # computed once per load
    ytd_activity: RealizedReconciliation | None = None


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
    global CONFIG, MAPPING, EQUIVALENTS, TAX_PROFILE, ACB_RESET, CORPORATE_ACTIONS, CMA, _EXPORTS_DIR
    bundle = load_all(CONFIG_DIR)
    CONFIG, MAPPING, EQUIVALENTS = bundle.config, bundle.mapping, bundle.equivalents
    TAX_PROFILE, ACB_RESET, CORPORATE_ACTIONS = bundle.tax_profile, bundle.acb_reset, bundle.corporate_actions
    CMA = (_yaml.safe_load((CONFIG_DIR / "config.yaml").read_text()) or {}).get("capital_market_assumptions", {})
    if CONFIG.facts is not None:
        _EXPORTS_DIR = CONFIG.facts.exports_dir
    _plan_cache.clear()
    _household_selection.clear()
    _div_view_for.clear()


def _get_state(*, allow_stale_prices: bool = True) -> PortfolioState:
    """Return current state, reloading if CSVs changed.

    On first load, uses stale cached prices (allow_stale_prices=True)
    so the server starts in ~1s instead of ~2min. Explicit refresh
    via /api/refresh fetches live prices.
    """
    global _state
    mtimes = _csv_mtimes()
    if _state is None or _state.csv_mtimes != mtimes:
        _reload_config()
        positions, realized = _csv_paths()
        portfolio = load_portfolio(positions, realized)
        workspace = os.environ.get('IBKR_REBALANCE_WORKSPACE')
        if workspace:
            from src.planner.source_evidence import apply_position_evidence
            portfolio = apply_position_evidence(portfolio, positions, CONFIG_DIR / 'source_evidence.yaml')
        else:
            portfolio = refresh_portfolio_prices(portfolio, allow_stale=allow_stale_prices)
        ytd = compute_ytd_tax_position(portfolio.realized_trades, portfolio.wash_adjustments)
        if CONFIG.facts is not None:
            ytd, warnings = shared_us_ytd(CONFIG.facts)
            if not workspace:
                portfolio = replace(portfolio, data_warnings=portfolio.data_warnings + warnings)
        _state = PortfolioState(
            portfolio=portfolio,
            csv_mtimes=mtimes,
            loaded_at=datetime.now().isoformat(),
            hist_values={},
            ytd=ytd,
            ytd_activity=reconcile_realized(realized),
        )
    return _state


def _invalidate():
    """Drop the portfolio snapshot and every price-derived cache."""
    global _state
    _state = None
    _div_view_for.clear()
    _hist_cache.clear()
    _price_cache.clear()
    # The plan cache is keyed on csv_mtimes, which does NOT change on a
    # price refresh — without this clear, /api/optimizer keeps serving a
    # MIP solved against the pre-refresh prices.
    _plan_cache.clear()
    _household_selection.clear()


def _get_tax_profile():
    if _TAX_PROFILE_PATH.exists() and CONFIG.facts is not None:
        return load_tax_profile(_TAX_PROFILE_PATH, CONFIG.facts)
    return None


# ---------------------------------------------------------------------------
# Dividend view cache — keyed on portfolio state identity
# ---------------------------------------------------------------------------


_div_view_for: dict[tuple, DividendView] = {}


def _get_dividend_view(s: PortfolioState) -> DividendView:
    if s.csv_mtimes not in _div_view_for:
        _div_view_for.clear()  # only keep one entry
        _div_view_for[s.csv_mtimes] = compute_dividend_view(s.portfolio)
    return _div_view_for[s.csv_mtimes]


# ---------------------------------------------------------------------------
# Optimizer cache — plan cached (expensive MIP), buy orders regenerated
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class OptResult:
    """Cached optimizer output — TradePlan + executable buy orders."""

    plan: TradePlan
    buy_orders: list[BuyOrder]
    household_result: dict | None = None


_plan_cache: dict[tuple, TradePlan] = {}
_household_selection: dict[tuple, OptResult] = {}


import threading
_optimizer_lock = threading.RLock()


def _get_opt(s: PortfolioState, target_name: str, target: dict,
             simplification: float, *, allocation_only: bool = False) -> OptResult:
    if simplification != 0:
        raise ValueError("Simplification bonuses are retired")
    # Concurrent chart/trade-list requests share one solve per snapshot.
    with _optimizer_lock:
        workspace = os.environ.get('IBKR_REBALANCE_WORKSPACE')
        if workspace and not allocation_only:
            from src.planner.rebalance.selected import selected_orders
            plan, orders = selected_orders(workspace, CONFIG_DIR, s.portfolio, target)
            return OptResult(plan, orders)
        return _compute_opt(s, target_name, target, simplification,
                            allocation_only=allocation_only)


def _selection_key(s, name, target):
    from src.planner.merrillfront_tax import engine_revision
    from src.planner.optimizer.composition import configured_policy, policy_id
    return (id(s), s.csv_mtimes, name, tuple(sorted(target.items())), engine_revision(), policy_id(configured_policy(CONFIG)))


def _publish_household_selection(s, name, target, result):
    with _optimizer_lock:
        if _state is not s or _csv_mtimes() != s.csv_mtimes:
            raise ValueError('Household or brokerage inputs changed during scoring; rerun search')
        if name.startswith('merrillfront:'):
            from src.planner.plan_allocation import target as plan_target
            current=plan_target(s.portfolio,CONFIG,MAPPING)
            if name != 'merrillfront:'+current['allocation_id']:
                raise ValueError('Plan selection changed during scoring; refresh Optimize')
        _check_household_selection(result)
        _household_selection.clear()
        _household_selection[_selection_key(s, name, target)] = result


def _check_household_selection(result):
    from src.planner.optimizer.composition import configured_policy, validate_review
    validate_review(result.plan, _get_state().portfolio, policy=configured_policy(CONFIG))
    if result.household_result is not None:
        if CONFIG.default_allocation == 'merrillfront':
            from src.planner.plan_allocation import target as plan_target
            current=plan_target(_get_state().portfolio,CONFIG,MAPPING)
            if result.household_result.get('allocation_id') != current['allocation_id']:
                raise ValueError('Recommendation does not match the current Plan allocation; refresh Optimize')
        from src.planner.merrillfront_trades import module
        decision = result.household_result['recommendation']
        if (result.plan.household_recommendation_id != decision['recommendation_id'] or
                result.plan.source_revision != decision['source_revision']):
            raise ValueError('Reviewed orders do not match the native household recommendation')
        facts = CONFIG.facts
        if facts is None:
            raise ValueError('Shared household facts are unavailable; rerun search after configuring them')
        module('scoring').ensure_current(result.household_result, facts.plan_path)


def _optimizer_inputs(s: PortfolioState, target: dict) -> OptimizerInputs:
    from src.planner.optimizer.composition import configured_policy
    dv = _get_dividend_view(s)
    profile = _get_tax_profile()
    joint = load_joint_tax(s.portfolio, CONFIG, TAX_PROFILE, dv.projected_eoy-dv.projected_capital_gains,
                          dv.projected_qualified, s.ytd, capital_gain_distributions=dv.projected_capital_gains)
    return OptimizerInputs(joint_tax=joint,portfolio=s.portfolio,mapping=MAPPING,equivalents=EQUIVALENTS,
        config=CONFIG,target_allocation=target,simplification_value=0,ytd=s.ytd,
        tax_engine=TaxEngine(profile) if profile else None,projected_dividends=float(dv.projected_investment_income),
        composition_policy=configured_policy(CONFIG))


def _compute_opt(s: PortfolioState, target_name: str, target: dict,
             simplification: float, *, allocation_only: bool = False) -> OptResult:
    """Return optimizer result, caching only the expensive MIP solve.

    Buy orders depend on live prices (e.g., BSV fetched from yfinance)
    and must be regenerated each request — a failed price fetch shouldn't
    be cached permanently.
    """
    if simplification != 0:
        raise ValueError("Simplification bonuses are retired")
    from src.planner.merrillfront_tax import engine_revision
    tax_revision = engine_revision()
    from src.planner.optimizer.composition import configured_policy, policy_id
    composition_policy = configured_policy(CONFIG)
    key = (s.csv_mtimes, target_name, tuple(sorted(target.items())),
           allocation_only, tax_revision, policy_id(composition_policy))
    if key not in _plan_cache:
        inputs = replace(_optimizer_inputs(s, target), allocation_only=allocation_only,
                         composition_policy=composition_policy)
        joint = inputs.joint_tax
        _plan_cache[key] = compute_transition_plan(inputs)
        plan = _plan_cache[key]
        if joint is not None:
            assessment = assess_joint_plan(joint, plan, s.portfolio, CONFIG)
            _plan_cache[key] = replace(plan, tax_scenarios=assessment,
                                      planning_warnings=(joint.provenance,),
                                      source_revision=hashlib.sha256(repr((s.csv_mtimes, s.portfolio.lots, s.portfolio.cash, target_name, target, tax_revision, policy_id(composition_policy))).encode()).hexdigest())
    plan = _plan_cache[key]
    buy_orders = compute_buy_orders(plan, s.portfolio, CONFIG)
    plan = finalize_buy_orders(plan, s.portfolio, buy_orders, CONFIG, MAPPING, target)
    return OptResult(plan, buy_orders)
