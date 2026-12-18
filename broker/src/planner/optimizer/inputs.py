"""The planning inputs the rebalance workflow bundles into one value."""

from dataclasses import dataclass
from decimal import Decimal

from ..config import Config, Equivalents, SymbolMapping
from ..consolidation import YtdTaxPosition
from ..types import Portfolio
from .composition import CompositionPolicy
from .joint_tax import JointTaxModel


@dataclass(frozen=True)
class OptimizerInputs:
    """Everything the rebalancing rule and its order review need, bundled into one value.

    Routes/CLI build one of these once; tests pin individual fields with
    fixture builders.
    """

    portfolio: Portfolio
    mapping: SymbolMapping
    equivalents: Equivalents
    config: Config
    target_allocation: dict[str, Decimal]
    # The drift-band confirmation record still carries this; no planner step reads it.
    drift_band: float = 0.05
    ytd: YtdTaxPosition | None = None
    joint_tax: JointTaxModel | None = None
    blocked_sales: frozenset[int] = frozenset()
    composition_policy: CompositionPolicy | None = None
