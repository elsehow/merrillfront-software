"""The year-to-date realized tax position."""

from dataclasses import dataclass
from decimal import Decimal


@dataclass(frozen=True)
class YtdTaxPosition:
    """Year-to-date realized tax position with ST/LT breakdown."""

    st_gains: Decimal
    st_losses: Decimal
    lt_gains: Decimal
    lt_losses: Decimal

    @property
    def net_st(self) -> Decimal:
        return self.st_gains + self.st_losses

    @property
    def net_lt(self) -> Decimal:
        return self.lt_gains + self.lt_losses

    @property
    def net_total(self) -> Decimal:
        return self.net_st + self.net_lt
