"""Data types for the portfolio optimizer."""

from dataclasses import dataclass, field
from datetime import date as date_type
from decimal import Decimal
from typing import Any

import cvxpy as cp

from ..config import Config


# ---------------------------------------------------------------------------
# Data types
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class OptLot:
    """Lot data for the optimizer."""

    idx: int  # position in the lots list
    symbol: str
    quantity: Decimal
    market_value: Decimal
    pnl: Decimal
    is_long_term: bool
    asset_class: str
    is_etf: bool
    swap_target: str | None
    wash_restricted: bool
    days_to_lt: int | None = None
    exposure: tuple[tuple[str, Decimal], ...] = ()


@dataclass(frozen=True)
class SymbolInfo:
    """Aggregated data per stock symbol for consolidation decisions."""

    symbol: str
    total_mv: Decimal
    total_gain: Decimal  # sum of pnl for lots with pnl > 0
    total_loss: Decimal  # sum of |pnl| for lots with pnl < 0
    st_gain: Decimal  # ST gains (held ≤ 365 days)
    lt_gain: Decimal  # LT gains (held > 365 days)
    lot_count: int
    losing_lot_indices: tuple[int, ...]  # indices into stk_loss_lots
    all_lt_by: date_type | None  # date when ALL lots become LT, None if already all LT
    # The symbol's gain lots (pnl >= 0), kept whole rather than just summed.
    # Consolidation (consol[s]=1) means "sell every lot of s": loss lots are
    # forced through the harvest variable (C4), but gain lots have no lot-level
    # decision variable — so assemble_plan needs the actual lots to emit their
    # sell orders, C10 needs their market value as budget proceeds, and C11
    # needs their per-class MV for drift accounting. Dropping these after
    # summing is what let consol gains be priced (C6) but never executed.
    gaining_lots: tuple[OptLot, ...] = ()


@dataclass(frozen=True)
class LotAction:
    """A proposed action on a specific lot.

    quantity is the shares actually sold — the full lot for binary
    decisions (sell/harvest), possibly fewer for fractional rebal sells,
    where market_value and pnl are scaled to the shares sold.
    """

    lot_idx: int
    symbol: str
    action: str  # "sell", "harvest", "consolidate"
    market_value: Decimal
    pnl: Decimal
    quantity: Decimal = Decimal("0")


@dataclass(frozen=True)
class OptimizerResult:
    """Result of the MIP optimization."""

    etf_sells: tuple[LotAction, ...]
    stock_harvests: tuple[LotAction, ...]
    consolidations: tuple[str, ...]  # symbols fully consolidated
    deferred_for_lt: tuple[tuple[str, str], ...]  # (symbol, lt_date_iso) — wait for LT rate
    buys: dict[str, Decimal]  # {asset_class: dollars}
    buy_symbols: dict[str, str]  # {asset_class: specific symbol to buy (wash-safe)}
    total_losses_harvested: Decimal
    total_gains_realized: Decimal
    net_tax_change: Decimal
    transaction_cost: Decimal
    simplification_value: Decimal
    net_benefit: Decimal
    tax_alpha: Decimal
    solver_status: str
    etf_rebal_sells: tuple[LotAction, ...] = ()
    # Independent-verification note from solver._cross_check: "verified:
    # within $X of optimal ..." on the happy path; "unverified: ..." when
    # the proof stopped short; "DISAGREEMENT: ..." when one solver's plan
    # beat the optimum the other claimed.
    verification: str = ""
    symbol_buys: dict[str, Decimal] = field(default_factory=dict)


@dataclass(frozen=True)
class BuyOrder:
    """A proposed buy order for the basket."""

    symbol: str
    asset_class: str
    shares: int
    price: Decimal
    limit_price: Decimal
    dollars: Decimal
    quote_as_of: str | None = None


# ---------------------------------------------------------------------------
# MIP internal types
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _Vars:
    """Decision variables for the MIP.

    Lot-based variables (sell, swap, harvest, consol, rebal) are None
    when no lots of that type exist. Code guards on data-list emptiness
    rather than variable nullness (the invariant v.X is None ⟺
    len(data_list) == 0 is maintained by _create_variables).
    """

    sell: cp.Variable | None
    harvest: cp.Variable | None
    consol: cp.Variable | None
    buy: cp.Variable | None
    total_losses: cp.Variable
    total_gains: cp.Variable
    absorbed: cp.Variable
    excess_absorbed: cp.Variable
    rebal: cp.Variable | None
    drift_dev: cp.Variable | None
    # Binary per buy symbol NOT currently held: 1 if the plan opens it.
    # Carries the mirror of the simplification credit (C16 / objective).
    opens: cp.Variable | None = None
    # Binary selecting which side of min(total_gains, total_losses+free_room)
    # binds absorbed (C7b). Only created when the objective would otherwise
    # under-absorb — see _c7b_absorption_is_mandatory.
    absorb_side: cp.Variable | None = None


@dataclass(frozen=True)
class _Rates:
    """Computed tax rates and constants."""

    rate_st: float
    rate_lt: float
    cv_st: float  # carryforward value per dollar of ST loss
    cv_lt: float  # carryforward value per dollar of LT loss
    free_room: float
    blended_gain_rate: float
    V: float
    # PV per gain dollar of the future tax a realization extinguishes.
    # 0.0 under a US step-up at death (deferral escapes the tax entirely,
    # so realizing forfeits the full rate). Under deemed disposition
    # (step_up_at_death: false) it is rate_lt discounted over
    # expected_holding_years — deferral is then only an interest-free
    # loan, and this credit is what shrinks the DSZ no-trade band.
    gain_deferral_credit: float = 0.0
    # Carryforward value per loss dollar BEFORE the basis-reset penalty.
    # cv_st/cv_lt net that penalty out, which is right for the harvest
    # credit (the reset happens whether or not the loss is ever used). It
    # is wrong for the absorption cost: a loss absorbed by a plan gain
    # forgoes only its carryforward value — the reset already happened —
    # so charging the net figure refunded the penalty and manufactured
    # gain_deferral_credit x G of value on every harvest-and-absorb pair.
    # None = fall back to the net figures (legacy fixtures).
    cv_st_gross: float | None = None
    cv_lt_gross: float | None = None


@dataclass(frozen=True)
class ProblemData:
    """All portfolio data the MIP operates on."""

    etf_loss_lots: list[OptLot]
    stk_loss_lots: list[OptLot]
    symbols_list: list[str]
    sym_idx: dict[str, int]
    symbol_infos: dict[str, SymbolInfo]
    classes: list[str]
    cls_idx: dict[str, int]
    allocation: dict[str, Decimal]
    target_pct: dict[str, Decimal]
    config: Config
    cash_available: Decimal
    drift_band: float
    etf_rebal_lots: list[OptLot]
    simplification_value: float
    # Minimum post-trade bond allocation in dollars. Ensures the solver
    # preserves enough bonds to fund upcoming cash outflows while
    # maintaining target allocation. Set to 0.0 when no reserve needed.
    # Ref: Jones et al. (2009) "Integrating Asset-Liability Risk
    # Management with Portfolio Optimization for Individual Investors".
    cashflow_bond_floor: float
    # Symbol-level buy routing from Moehle Stage 1 (direction.py).
    # Each entry is (symbol, asset_class) for a buyable fund.
    buy_symbols_list: list[tuple[str, str]]
    buy_sym_idx: dict[str, int]  # symbol -> index in buy variable
    target_forward_pct: dict[str, Decimal] | None = field(default=None)
    # Symbols with any current lot (ETF or stock). A buy symbol outside
    # this set is a NEW ticker, and opening one costs what closing one
    # earns (simplification_value) — otherwise the solver is indifferent
    # between a held fund and its swap target and picks at random.
    held_symbols: frozenset[str] = field(default_factory=frozenset)
    new_buy_idx: tuple[int, ...] = ()
    buy_exposures: dict[str, dict[str, Decimal]] = field(default_factory=dict)
    joint_tax: Any = None
    # Full source book, including lots outside the sale candidate set. Needed
    # to distinguish a complete exit from a partial specific-lot sale.
    source_quantities: dict[int, tuple[str, Decimal]] = field(default_factory=dict)
    allocation_anchor: dict[str, float] | None = None
    minimum_turnover: bool = False
    required_exits: frozenset[str] = frozenset()
    composition_model: dict | None = None

    @classmethod
    def build(
        cls,
        etf_loss_lots: list[OptLot],
        stk_loss_lots: list[OptLot],
        symbol_infos: dict[str, SymbolInfo],
        allocation: dict[str, Decimal],
        target_pct: dict[str, Decimal],
        config: "Config",
        cash_available: Decimal,
        simplification_value: float,
        buy_symbols_list: list[tuple[str, str]],
        drift_band: float = 0.05,
        etf_rebal_lots: list[OptLot] | None = None,
        cashflow_bond_floor: float = 0.0,
        target_forward_pct: dict[str, Decimal] | None = None,
        held_symbols: frozenset[str] | None = None,
        buy_exposures: dict[str, dict[str, Decimal]] | None = None,
    ) -> "ProblemData":
        """Build ProblemData, computing index dicts automatically.

        `buy_symbols_list` is the (symbol, asset_class) routing from
        direction.py (Moehle Stage 1). `held_symbols` is every symbol with
        a current lot; None (legacy fixtures that build ProblemData
        directly) disables the new-ticker cost rather than guessing.
        """
        symbols_list = sorted(symbol_infos.keys())
        classes = sorted(target_pct.keys())
        buy_sym_idx = {sym: i for i, (sym, _) in enumerate(buy_symbols_list)}

        return cls(
            buy_exposures=buy_exposures or {},
            etf_loss_lots=etf_loss_lots,
            stk_loss_lots=stk_loss_lots,
            symbols_list=symbols_list,
            sym_idx={s: i for i, s in enumerate(symbols_list)},
            symbol_infos=symbol_infos,
            classes=classes,
            cls_idx={c: i for i, c in enumerate(classes)},
            allocation=allocation,
            target_pct=target_pct,
            target_forward_pct=target_forward_pct,
            config=config,
            cash_available=cash_available,
            drift_band=drift_band,
            etf_rebal_lots=etf_rebal_lots or [],
            simplification_value=simplification_value,
            cashflow_bond_floor=cashflow_bond_floor,
            buy_symbols_list=buy_symbols_list,
            buy_sym_idx=buy_sym_idx,
            held_symbols=frozenset(held_symbols or ()),
            new_buy_idx=tuple(
                j for j, (sym, _) in enumerate(buy_symbols_list)
                if sym not in held_symbols
            ) if held_symbols is not None else (),
        )
