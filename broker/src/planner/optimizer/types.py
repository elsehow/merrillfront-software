"""Order and status types shared by the rebalancing rule and its order review."""

from dataclasses import dataclass
from decimal import Decimal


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


def search_passed(status):
    """Only the rebalancing rule's own basket passes; a saved record of any other status is stale."""
    return status == 'rule'
