"""Core immutable domain types for the IBKR portfolio transition planner."""

from dataclasses import dataclass
from datetime import date
from decimal import Decimal
from typing import Literal

from . import clock


def long_term_anniversary(acquired: date) -> date:
    """Merrillfront's calendar boundary, including leap-day acquisitions."""
    from .merrillfront_tax import compile_tax, evaluate
    result = evaluate(compile_tax('holding_period', acquired=acquired.isoformat()), {})
    return date.fromordinal(int(result['last_short_term_day']))


def is_long_term_holding(acquired: date, disposed: date) -> bool:
    """Whether a disposal on ``disposed`` of property acquired on
    ``acquired`` is long-term (IRC §1222(3))."""
    return disposed > long_term_anniversary(acquired)


@dataclass(frozen=True)
class TaxLot:
    """A tax lot representing a specific purchase of a security.

    Attributes:
        symbol: The ticker symbol of the security.
        quantity: Number of shares held.
        cost_basis: Total cost basis (not per-share).
        open_date: Date the lot was opened.
        market_price: Current market price per share.
        holding_period_date: Wash sale adjusted date for holding period calculation.
    """

    symbol: str
    quantity: Decimal
    cost_basis: Decimal
    open_date: date
    market_price: Decimal
    holding_period_date: date
    lot_id: str | None = None
    # An order or transaction can give rise to several adjusted tax lots.
    originating_reference: bool = False

    @property
    def market_value(self) -> Decimal:
        """Current market value of the lot."""
        return self.quantity * self.market_price

    @property
    def unrealized_pnl(self) -> Decimal:
        """Unrealized profit/loss (market value - cost basis)."""
        return self.market_value - self.cost_basis

    def is_long_term(self, as_of: date | None = None) -> bool:
        """Whether a sale on ``as_of`` is long-term: held MORE than one year,
        measured on the calendar (see :func:`long_term_anniversary`)."""
        as_of = as_of or clock.today()
        return is_long_term_holding(self.holding_period_date, as_of)

    def days_until_long_term(self, as_of: date | None = None) -> int | None:
        """Days from ``as_of`` until the first day a sale is long-term, or
        None if already long-term. 1 means "tomorrow"."""
        as_of = as_of or clock.today()
        anniversary = long_term_anniversary(self.holding_period_date)
        if as_of > anniversary:
            return None
        return (anniversary - as_of).days + 1


@dataclass(frozen=True)
class Cash:
    """Cash holdings, denominated in the account's base currency.

    IBKR reports cash per currency plus a BASE_SUMMARY row holding the
    cross-currency total already converted to the base currency. `amount`
    is that total for household valuation. USD orders use `usd_balance`;
    foreign currency cannot fund them without an explicit conversion.

    Attributes:
        currency: The base currency code.
        amount: Total cash across all currencies, in `currency`.
        balances: Per-currency detail as ((code, amount), ...) in the
            currency's own units. Empty when the source reported only one.

    Properties:
        usd: Alias for amount (convenience for USD-base portfolios).

    Supports:
        - Formatting: f"{cash:,.2f}" → "$1,234.56"
        - Arithmetic: cash + Decimal("100") or Decimal("100") + cash
        - Conversion: float(cash), Decimal(cash)
    """

    currency: Literal["USD"]
    amount: Decimal
    balances: tuple[tuple[str, Decimal], ...] = ()
    settled_balances: tuple[tuple[str, Decimal], ...] = ()

    @property
    def usd(self) -> Decimal:
        """Alias for amount - convenience for USD-base portfolios."""
        return self.amount

    @property
    def usd_balance(self) -> Decimal:
        """Actual USD units available for USD orders, without assumed FX.

        Older single-currency sources contain only the base amount. When
        per-currency rows exist, an absent USD row means no reported USD.
        The cross-currency valuation remains in `amount`.
        """
        return dict(self.balances).get('USD', Decimal(0)) if self.balances else self.amount

    @property
    def foreign(self) -> tuple[tuple[str, Decimal], ...]:
        """Per-currency balances excluding the base currency."""
        return tuple((c, a) for c, a in self.balances if c != self.currency)

    def __float__(self) -> float:
        """Enable float(cash) conversion."""
        return float(self.amount)

    def __format__(self, spec: str) -> str:
        """Enable f-string formatting like f'{cash:,.2f}'."""
        if spec:
            return format(float(self.amount), spec)
        return str(self.amount)

    def __add__(self, other: "Decimal | int | float | Cash") -> Decimal:
        """Enable cash + number arithmetic."""
        if isinstance(other, Cash):
            return self.amount + other.amount
        return self.amount + Decimal(str(other))

    def __radd__(self, other: "Decimal | int | float") -> Decimal:
        """Enable number + cash arithmetic."""
        return Decimal(str(other)) + self.amount


@dataclass(frozen=True)
class Trade:
    """A proposed trade to execute.

    Attributes:
        symbol: The ticker symbol of the security.
        quantity: Number of shares to trade.
        action: BUY or SELL.
        order_type: Order type (defaults to MKT).
    """

    symbol: str
    quantity: Decimal
    action: Literal["BUY", "SELL"]
    order_type: Literal["MKT", "LMT"] = "MKT"
    limit_price: Decimal | None = None


@dataclass(frozen=True)
class DividendPayment:
    """A dividend cash payment received."""

    symbol: str
    date: date
    amount: Decimal  # total cash received
    per_share: Decimal  # per-share rate from description
    tax_character: str = "unknown"  # ordinary, qualified, capital_gain, return_of_capital, unknown


@dataclass(frozen=True)
class RealizedTrade:
    """A completed trade with realized profit/loss.

    Attributes:
        symbol: The ticker symbol of the security.
        trade_date: Date the trade was executed.
        quantity: Number of shares traded.
        realized_pnl: Realized profit/loss from the trade.
        cost_basis: USD cost basis of the lot sold.
        open_date: Date the lot was originally opened.
    """

    symbol: str
    trade_date: date
    quantity: Decimal
    realized_pnl: Decimal
    cost_basis: Decimal
    open_date: date
    holding_period_date: date | None = None
    broker_tax_character: str | None = None

    def is_long_term(self, as_of: date | None = None) -> bool:
        """Whether the trade was long-term: sold after the one-year
        anniversary of the open date (calendar rule, not a day count)."""
        if self.broker_tax_character is not None:
            if self.broker_tax_character not in ('ST', 'LT'):
                raise ValueError('Invalid broker tax character')
            return self.broker_tax_character == 'LT'
        return is_long_term_holding(self.holding_period_date or self.open_date, self.trade_date)


@dataclass(frozen=True)
class WashAdjustment:
    """A loss IBKR disallowed under IRC §1091 and deferred into replacement basis.

    Flex realized-trade reports carry these as opening ('O') rows with a
    TradeID and a non-zero FifoPnlRealized: the disallowed amount, booked
    against the replacement purchase. The loss is not deductible this
    year — it lives in the replacement lot's basis instead (the positions
    export already shows that lot with the stepped-up basis and tacked
    holding period) — so the YTD tax position must add it back. Character
    follows the loss sale it reverses.

    Quacks like a RealizedTrade for bucket_pnl: `realized_pnl` and
    `is_long_term()`.
    """

    symbol: str
    date: date
    amount: Decimal  # positive: the disallowed loss added back
    long_term: bool

    @property
    def realized_pnl(self) -> Decimal:
        return self.amount

    def is_long_term(self, as_of: date | None = None) -> bool:
        return self.long_term


@dataclass(frozen=True)
class Portfolio:
    """A portfolio snapshot containing tax lots, cash, realized trades, and dividends.

    Attributes:
        lots: Tuple of all tax lots in the portfolio.
        cash: Cash holdings.
        realized_trades: Tuple of realized trades.
        dividends: Tuple of dividend payments received.
        export_date: Date of the portfolio export.
        wash_adjustments: Losses IBKR disallowed this year (IRC §1091),
            to be added back to the YTD position. Not sales — they never
            enter the Canadian ACB replay.

    Supports numeric formatting: f"{portfolio:,.2f}" formats total_value.
    """

    lots: tuple[TaxLot, ...]
    cash: Cash
    realized_trades: tuple[RealizedTrade, ...]
    dividends: tuple[DividendPayment, ...]
    export_date: date | None
    wash_adjustments: tuple[WashAdjustment, ...] = ()
    reported_stock_ytd: tuple[Decimal, Decimal] | None = None
    broker_interest_ytd: Decimal = Decimal(0)
    data_warnings: tuple[str, ...] = ()
    price_as_of: str | None = None

    @property
    def total_value(self) -> Decimal:
        """Total portfolio value (sum of lot market values + cash)."""
        return sum(lot.market_value for lot in self.lots) + self.cash.amount

    @property
    def total_cost_basis(self) -> Decimal:
        """Total cost basis across all lots."""
        return sum(lot.cost_basis for lot in self.lots)

    @property
    def gain_ratio(self) -> Decimal:
        """Portfolio-wide gain ratio: (market_value - cost_basis) / market_value.

        Clamped to 0 for net-loss portfolios. Returns 0 if portfolio is empty.
        """
        tv = sum((lot.market_value for lot in self.lots), Decimal(0))
        if tv <= 0:
            return Decimal("0")
        return max(Decimal("0"), (tv - self.total_cost_basis) / tv)

    def __float__(self) -> float:
        """Enable float(portfolio) - returns total_value."""
        return float(self.total_value)

    def __format__(self, spec: str) -> str:
        """Enable f-string formatting like f'{portfolio:,.2f}' for total_value."""
        if spec:
            return format(float(self.total_value), spec)
        return str(self.total_value)
