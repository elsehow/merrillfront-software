import Lean
import Merrillfront.Core.Books.Proof.Trades
import Merrillfront.Core.Books.Proof.Reading
import Merrillfront.Core.Books.Proof.Accounts
import Merrillfront.Household.BrokerExecution
import Merrillfront.Household.BrokerRounding
import Merrillfront.Household.BrokerSaleRows
import Merrillfront.Household.BrokerPurchases
import Merrillfront.Household.BrokerBasketCheck
import Merrillfront.Household.OneBasket
import Merrillfront.Household.OneBasketBand
import Merrillfront.Household.OneBasketBuys
import Merrillfront.Household.OneBasketCash
import Merrillfront.Household.OneBasketCompanies
import Merrillfront.Household.OneBasketHoldBack
import Merrillfront.Household.OneBasketSheltered
import Merrillfront.Household.CashOrder
import Merrillfront.Household.HouseholdRuleDecides
import Merrillfront.Household.HouseholdAnswer
import Merrillfront.Household.HouseholdExits
import Merrillfront.Household.BrokerLossCheck
import Merrillfront.Household.BrokerBandMeasure
import Merrillfront.Law.Engine.Returned.Holding
import Merrillfront.Law.Engine.Returned.Paying
import Merrillfront.Law.Engine.Returned.Assess
import Merrillfront.Law.Engine.Returned.Currency
import Merrillfront.Program.Proof.Law
import Merrillfront.Program.Proof.Rule
import Merrillfront.Household.BrokerWindow

/-!
# Rust operations with a direct proof

A small index for review, not a count of all the functions translated by Aeneas.
Each row must name a theorem whose statement mentions that exact translated
operation. Read the theorem for its preconditions and conclusion. In particular,
a proof for one part of a caller does not cover the whole caller.

Every row's theorem must assume nothing beyond Lean's standard three
(`propext`, `Classical.choice`, `Quot.sound`), so an assumption arriving
through an import, a translation's included, fails the build.
-/

open Lean Elab Command
open Merrillfront Merrillfront.Law

/-- Fails unless `proof` assumes nothing beyond Lean's standard three. -/
private def standardAxiomsOnly (proof : Name) : CommandElabM Unit := do
  let used ← collectAxioms proof
  let extra := used.toList.filter
    (fun a => a ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do
    throwError "{proof} assumes {extra}"

private def covers (operation proof : Name) : CommandElabM Unit := do
  let some (.thmInfo thm) := (← getEnv).find? proof
    | throwError "{proof} is not a theorem"
  unless thm.type.getUsedConstants.contains operation do
    throwError "{proof} does not state a result about {operation}"
  standardAxiomsOnly proof

run_cmd standardAxiomsOnly ``Merrillfront.OneBasket.sold_whole

run_cmd do
  -- Operations on a represented book, with the amount and index bounds
  -- in each contract. Selecting lots and converting quantities are separate.
  covers ``books.Books.new ``RustBooks.new_spec
  covers ``books.Books.open_account ``RustBooks.openAccount_spec
  covers ``books.Books.countries ``RustBooks.countries_spec
  covers ``books.Books.pooled ``RustBooks.pooled_spec
  covers ``books.Books.cash ``RustBooks.cash_spec
  covers ``books.Books.deposit ``RustBooks.deposit_spec
  covers ``books.divide ``RustBooks.divide_spec
  covers ``books.amount_of ``RustBooks.amount_of_spec
  covers ``books.Books.entry ``RustBooks.entry_spec
  covers ``books.Books.withdraw ``RustBooks.withdraw_spec
  covers ``books.Books.acquire ``RustBooks.acquire_spec
  covers ``books.Books.sell ``RustBooks.sell_spec

  -- The US holding period on dates that are days.
  covers ``taxes.holding.is_leap ``RustTaxes.Returned.Holding.is_leap
  covers ``taxes.holding.days_in ``RustTaxes.Returned.Holding.days_in
  covers ``taxes.holding.holding_anniversary ``RustTaxes.Returned.Holding.holding_anniversary

  -- Canada's figures at the year's rate, in whole cents.
  covers ``taxes.currency.nearest ``RustTaxes.Returned.Currency.nearest_
  covers ``taxes.currency.canada_at ``RustTaxes.Returned.Currency.canada_at
  covers ``taxes.currency.half_up ``RustTaxes.Returned.Currency.half_up

  -- A year's returns, whatever the engine is given, and each country's tax on them.
  covers ``taxes.returns.carry_none ``RustTaxes.Returned.Carry.carry_none
  covers ``taxes.returns.assess ``RustTaxes.Returned.assess_
  covers ``taxes.returns.net_due ``RustTaxes.Returned.net_due_

  -- A month of the household, under the law of the US and Canada.
  covers ``household.figures.figures ``Domain.Tax.Proof.Figures.figures_is
  covers ``household.law.bills ``Domain.Tax.Proof.bills_is
  covers ``household.act.live ``Domain.Tax.Proof.month_lived
  covers ``household.rule.trades ``Domain.Tax.Proof.Rules.trades_is

  -- Cent rounding, proportional commissions and execution of rounded orders.
  covers ``books.rounding.nearest ``Merrillfront.Rounding.nearest_spec
  covers ``books.rounding.units ``Merrillfront.Rounding.units_spec
  -- One part of an order: the order's value through it rounded once, less its value before it.
  covers ``books.rounding.part_cents ``Merrillfront.Rounding.part_cents_spec

  -- A part of an amount, a currency, and a withdrawal's withholding.
  covers ``books.postings.to_u64 ``Merrillfront.Postings.to_u64_spec
  covers ``books.postings.ratio ``Merrillfront.Postings.ratio_spec
  covers ``books.postings.ratio_up ``Merrillfront.Postings.ratio_up_spec
  covers ``books.postings.part ``Merrillfront.Postings.part_spec
  covers ``books.postings.convert ``Merrillfront.Postings.convert_spec
  covers ``books.postings.net_of ``Merrillfront.Postings.net_of_spec
  covers ``books.postings.gross_for ``Merrillfront.Postings.gross_for_spec

  -- When a year's tax is paid.
  covers ``taxes.paying.of ``RustTaxes.Returned.Paying.of_

  -- A broker's sales and purchases, by order and by account.
  covers ``books.broker_cash.price_group ``Merrillfront.BrokerCash.Native.price_group_spec
  covers ``books.broker_cash.assemble_sales ``Merrillfront.BrokerCash.Native.assemble_sales_spec
  covers ``books.rounding.split ``Merrillfront.Rounding.split_spec
  covers ``books.broker_cash.plan ``Merrillfront.BrokerCash.Native.plan_spec
  covers ``books.broker_cash.plan ``Merrillfront.BrokerCash.Native.plan_cash
  covers ``books.broker_cash.pool_room ``Merrillfront.BrokerCash.Native.pool_room_spec
  covers ``books.broker_cash.post ``Merrillfront.BrokerCash.Native.post_agrees
  covers ``books.broker_cash.execute ``Merrillfront.BrokerCash.Native.execute_agrees
  covers ``books.broker_cash.execute ``Merrillfront.BrokerCash.Native.executed_cash
  covers ``books.broker_cash.execute ``Merrillfront.BrokerCash.Native.reports_agree
  covers ``books.broker_cash.limit_price ``Merrillfront.BrokerCash.Native.limit_price_spec
  covers ``books.broker_cash.price ``Merrillfront.BrokerCash.Native.price_spec
  covers ``books.broker_cash.cost ``Merrillfront.BrokerCash.Native.cost_spec
  covers ``books.broker_cash.size ``Merrillfront.BrokerCash.Native.size_spec
  covers ``books.broker_cash.plan ``Merrillfront.BrokerCash.Native.purchases_funded
  covers ``books.broker_cash.plan ``Merrillfront.BrokerCash.Native.plan_returns
  -- The sale and purchase checks of an order review: when each accepts, the property holds.
  covers ``books.basket.check_buys ``Merrillfront.BrokerCash.Native.check_buys_spec
  -- The loss check: when it accepts, no sale at a loss stands beside a purchase or a recent
  -- acquisition that bars it. And the distance stock ends outside its band.
  covers ``books.basket.check_losses ``Merrillfront.BrokerCash.Native.check_losses_spec
  covers ``books.basket.near ``Merrillfront.BrokerCash.Native.near_spec
  covers ``books.basket.REPLACEMENT_DAYS ``Merrillfront.BrokerCash.Native.replacement_days_spec
  covers ``books.basket.SCREENING_DAYS ``Merrillfront.BrokerCash.Native.screening_days_spec
  covers ``books.basket.outside ``Merrillfront.BrokerCash.Native.outside_spec
  covers ``books.basket.outside ``Merrillfront.BrokerCash.Native.outside_total
  covers ``books.basket.band_shortfall ``Merrillfront.BrokerCash.Native.band_shortfall_spec
  covers ``books.choice.reached_before ``Merrillfront.OneBasket.reached_before_spec
  covers ``books.choice.distance ``Merrillfront.OneBasket.distance_spec
  covers ``books.choice.rank ``Merrillfront.OneBasket.rank_spec
  covers ``books.choice.walk ``Merrillfront.OneBasket.walk_spec
  covers ``books.choice.units_sold ``Merrillfront.OneBasket.units_sold_spec
  covers ``books.choice.sell_down ``Merrillfront.OneBasket.sell_down_spec
  covers ``books.choice.shift ``Merrillfront.OneBasket.shift_spec
  covers ``books.choice.asked ``Merrillfront.OneBasket.asked_spec
  covers ``books.choice.split_spare ``Merrillfront.OneBasket.split_spare_spec
  covers ``books.choice.brings ``Merrillfront.OneBasket.brings_spec
  covers ``books.choice.needs ``Merrillfront.OneBasket.needs_spec
  covers ``books.choice.could_lose ``Merrillfront.OneBasket.could_lose_spec
  covers ``books.choice.invest ``Merrillfront.OneBasket.invest_spec
  covers ``books.choice.exchange ``Merrillfront.OneBasket.exchange_spec
  covers ``books.choice.purchases ``Merrillfront.OneBasket.purchases_spec
  covers ``books.choice.order ``Merrillfront.OneBasket.order_spec
  covers ``books.choice.book ``Merrillfront.OneBasket.book_spec
  covers ``books.choice.set_aside ``Merrillfront.OneBasket.set_aside_spec
  covers ``books.choice.turns ``Merrillfront.OneBasket.turns_spec
  covers ``books.choice.raise ``Merrillfront.OneBasket.raise_spec
  covers ``books.companies.trim ``Merrillfront.OneBasket.trim_spec
  -- The whole rule: when it gives a basket, that is right and nothing else is.
  covers ``books.decide.shelter ``Merrillfront.OneBasket.shelter_spec
  covers ``books.decide.decide ``Merrillfront.OneBasket.one_basket
  -- Which lots it is asked about, when it is asked again, and that no sale of the answer could be
  -- at a loss the wash-sale rules bar.
  covers ``books.basket.bars ``Merrillfront.BrokerCash.Native.bars_spec
  covers ``books.answer.held_back ``Merrillfront.OneBasket.held_back_spec
  covers ``books.answer.answer ``Merrillfront.OneBasket.one_answer
