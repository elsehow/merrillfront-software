"""Typed payload schemas for /api/* routes.

Two patterns coexist; pick by where the dict gets built:

1. Dataclass + asdict — when the route itself constructs the response from
   individual values. The dataclass encodes the contract and mypy enforces
   field types at the constructor call (caught by `make typecheck-py`).
   Example: ConfigPayload (in :mod:`.misc`).

2. TypedDict mirror — when a helper function in src/planner/ builds the dict
   dynamically, often via numpy aggregations or many-step mutation. The
   TypedDict documents the shape but Python doesn't enforce it at
   construction; drift is caught downstream by `make typecheck` (frontend
   access via JSDoc) or by mypy on a route that wraps the helper's output.

The portfolio cluster re-exports directly from src/planner/views.py — same
pattern, the helper just lives in a different module and already declared
the type.

The codegen script (scripts/gen_frontend_types.py) emits TypeScript
interfaces from everything in ALL_PAYLOADS into src/types/generated/api.d.ts.

To add a new payload:
  1. Define a frozen dataclass (preferred — enforced) or TypedDict in the
     submodule that matches its cluster.
  2. Re-export it from this ``__init__`` and append to ``ALL_PAYLOADS``
     at the position your sub-shape ordering requires.
  3. Run `make types`.
  4. If using a dataclass, refactor the route to construct + asdict it.
"""

from __future__ import annotations

# Portfolio cluster types are already TypedDicts in views.py — re-export so
# they appear in api.d.ts without duplicating definitions.
from src.planner.views import (
    AllocationRowView,
    CanadianLedgerView,
    CashBuy,
    HarvestSell,
    LiquidationView,
    ExitScenariosView,
    HarvestStats,
    MovesView,
    PortfolioView,
    TaxView,
)
from src.planner.realized_reconciliation import (
    RealizedReconciliation, ReconciliationDifference, SummaryOnlyGain,
)

from web.schemas.misc import (
    ConfigPayload,
    CompanyExposureChange,
    TradeExposureComparison,
    HouseholdTradeExposures,
    SecurityRiskReceipt,
    HouseholdGoalDelta,
    HouseholdGoalComparison,
    HouseholdTaxCosts, CashCompensation, SearchProposal, ExcludedProposal, ProposalReceipt, ResourceComparison, HouseholdSearch,
    HouseholdComparisonResponse,
    RefreshPricesAck,
)


# The codegen iterates this list to produce api.d.ts. Order = render order.
# Sub-shapes (HarvestStats, HouseholdGoalDelta, ...) come before the parent shapes that
# reference them so the generated .d.ts reads top-down.
ALL_PAYLOADS: list[type] = [
    ConfigPayload,
    CompanyExposureChange,
    TradeExposureComparison,
    HouseholdTradeExposures,
    SecurityRiskReceipt,
    HouseholdGoalDelta,
    HouseholdGoalComparison,
    HouseholdTaxCosts, CashCompensation, SearchProposal, ExcludedProposal, ProposalReceipt, ResourceComparison, HouseholdSearch,
    HouseholdComparisonResponse,
    RefreshPricesAck,
    # Portfolio cluster (TypedDicts from src.planner.views)
    ReconciliationDifference,
    SummaryOnlyGain,
    RealizedReconciliation,
    PortfolioView,
    AllocationRowView,
    LiquidationView,
    ExitScenariosView,
    TaxView,
    CashBuy,
    HarvestSell,
    HarvestStats,
    CanadianLedgerView,
    MovesView,
]


__all__ = [
    "ALL_PAYLOADS",
    # misc
    "ConfigPayload",
    "HouseholdGoalDelta",
    "HouseholdGoalComparison",
    "HouseholdComparisonResponse",
    "RefreshPricesAck",
    # views.py re-exports
    "PortfolioView",
    "AllocationRowView",
    "TaxView",
    "CashBuy",
    "HarvestSell",
    "HarvestStats",
    "CanadianLedgerView",
    "LiquidationView",
    "ExitScenariosView",
    "MovesView",
]
