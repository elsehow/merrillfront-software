import Lean
import Merrillfront.Core.Books.Proof.Trades
import Merrillfront.Core.Books.Proof.Rules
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
import Merrillfront.Law.Engine.Proof.Year
import Merrillfront.Law.Engine.Proof.Sales
import Merrillfront.Law.Engine.Proof.SalesAssembly
import Merrillfront.Law.Engine.Proof.SalesAllocation
import Merrillfront.Law.Engine.Proof.Holding
import Merrillfront.Law.Engine.Proof.Currency
import Merrillfront.Law.Engine.Proof.Payroll
import Merrillfront.Law.Engine.Proof.AtRate
import Merrillfront.Law.Engine.Proof.NetDue
import Merrillfront.Law.Engine.Proof.Paying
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
  covers ``books.Books.slots ``RustBooks.slots_spec
  covers ``books.Books.shares ``RustBooks.shares_spec
  covers ``books.Books.entry ``RustBooks.entry_spec
  covers ``books.Books.withdraw ``RustBooks.withdraw_spec
  covers ``books.Books.retitle ``RustBooks.retitle_spec
  covers ``books.Books.rebase ``RustBooks.rebase_spec
  covers ``books.Books.acquire ``RustBooks.acquire_spec
  covers ``books.Books.sell ``RustBooks.sell_spec
  covers ``books.Books.pass ``RustBooks.pass_spec

  -- The US holding period on dates that are days.
  covers ``taxes.holding.is_leap ``RustTaxes.holding_is_leap_spec
  covers ``taxes.holding.days_in ``RustTaxes.holding_days_in_spec
  covers ``taxes.holding.before ``RustTaxes.holding_before_spec
  covers ``taxes.holding.holding_anniversary ``RustTaxes.holding_anniversary_spec
  covers ``taxes.holding.long_term ``RustTaxes.holding_long_term_spec
  covers ``taxes.holding.inherited_holding_start ``RustTaxes.holding_inherited_spec

  -- What an employer deducts from a payment, each year's maxima, and the weekly benefit.
  covers ``taxes.payroll.period_exemption ``RustTaxes.payroll_period_exemption_spec
  covers ``taxes.payroll.max_cpp ``RustTaxes.payroll_max_cpp_spec
  covers ``taxes.payroll.max_cpp2 ``RustTaxes.payroll_max_cpp2_spec
  covers ``taxes.payroll.max_ei ``RustTaxes.payroll_max_ei_spec
  covers ``taxes.payroll.pay ``RustTaxes.payroll_pay_spec
  covers ``taxes.payroll.weekly_benefit ``RustTaxes.payroll_weekly_benefit_spec

  -- What of a currency's gain the US recognizes.
  covers ``taxes.currency.us_recognized ``RustTaxes.us_recognized_spec

  -- Canada's figures at the year's rate, in whole cents.
  covers ``taxes.currency.nearest ``RustTaxes.currency_nearest_spec
  covers ``taxes.currency.canada_at ``RustTaxes.canada_at_spec
  covers ``taxes.currency.half_up ``RustTaxes.half_up_spec

  -- What a year begins with, and what its returns come to: each country's tax.
  covers ``taxes.returns.carry_none ``RustTaxes.carry_none_spec
  covers ``taxes.returns.net_due ``RustTaxes.net_due_spec

  -- A valid common-unit year, and the reusable settlement of an assembled year.
  covers ``taxes.returns.assess ``RustTaxes.assess_spec
  covers ``taxes.returns.settle ``RustTaxes.settle_spec

  -- The year's returns in one assembly, with each disposition sourced.
  covers ``taxes.returns.assemble ``RustTaxes.assemble_spec
  covers ``taxes.returns.sales.prepare ``RustTaxes.prepare_rows_spec
  covers ``taxes.returns.sales.preferred_cells ``RustTaxes.preferred_cells_spec
  covers ``taxes.returns.sales.prepare ``RustTaxes.prepare_preserves_filing_tables
  covers ``taxes.returns.sales.prepare ``RustTaxes.prepare_preserves_shape

  -- Classify sales within each person's annual return.
  covers ``taxes.returns.sales.gain_source ``RustTaxes.reported_gain_source
  covers ``taxes.returns.sales.gain_source ``RustTaxes.projection_gain_source
  covers ``taxes.returns.sales.Sale.projection ``RustTaxes.residual_disposition_spec
  covers ``taxes.returns.sales.classify_sale ``RustTaxes.classify_sale_spec
  covers ``taxes.returns.sales.classify ``RustTaxes.classify_sales_spec
  covers ``taxes.returns.sales.prepare_loop0_loop0 ``RustTaxes.linked_gain_totals_spec
  covers ``taxes.returns.sales.prepare_loop0 ``RustTaxes.first_pass_spec
  covers ``taxes.returns.sales.prepare_loop0 ``RustTaxes.prepare_first_pass_summaries
  covers ``taxes.returns.sales.prepare_loop0 ``RustTaxes.prepare_first_pass_credit_rows
  covers ``taxes.returns.sales.prepare_loop0 ``RustTaxes.prepare_first_pass_paid_rows
  covers ``taxes.returns.sales.prepare_loop0 ``RustTaxes.prepare_first_pass_basis

  -- Allocate allowed losses across each filing group.
  covers ``taxes.returns.sales.prepare_loop1 ``RustTaxes.allocate_filing_groups_spec
  covers ``taxes.returns.sales.allocate ``RustTaxes.allocate_spec
  covers ``taxes.returns.sales.allocate ``RustTaxes.allocate_lossless_spec
  covers ``taxes.returns.sales.reduce ``RustTaxes.reduce_balance_spec
  covers ``taxes.returns.sales.capital_weights ``RustTaxes.capital_weights_spec
  covers ``taxes.returns.sales.allocate_loop0 ``RustTaxes.allocation_totals_spec
  covers ``taxes.returns.sales.allocate_loop1 ``RustTaxes.remove_capital_basis_spec
  covers ``taxes.returns.sales.allocate_loop2 ``RustTaxes.restore_capital_basis_spec
  covers ``taxes.returns.sales.allocate_loop3 ``RustTaxes.reduction_totals_spec
  covers ``taxes.returns.sales.allocate_loop4 ``RustTaxes.reduce_ordinary_spec
  covers ``taxes.returns.sales.allocate_loop5 ``RustTaxes.reduce_other_spec
  covers ``taxes.returns.sales.allocate_loop6 ``RustTaxes.reduce_domestic_spec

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

  -- When a year's tax is paid: each country's instalments and its balance.
  covers ``taxes.paying.share_of ``RustTaxes.Paying.share_of_spec
  covers ``taxes.paying.of ``RustTaxes.Paying.of_eq
  covers ``taxes.paying.us ``RustTaxes.Paying.us_eq
  covers ``taxes.paying.canada ``RustTaxes.Paying.canada_eq

  -- A broker's sales and purchases, by order and by account.
  covers ``books.broker_cash.price_group ``Merrillfront.BrokerCash.Native.price_group_spec
  covers ``books.broker_cash.assemble_sales ``Merrillfront.BrokerCash.Native.assemble_sales_spec
  covers ``books.rounding.split ``Merrillfront.Rounding.split_spec
  covers ``books.broker_cash.reconciles ``Merrillfront.BrokerCash.reconciles_spec
  covers ``books.broker_cash.reconciles ``Merrillfront.BrokerCash.read_and_reconcile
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
  covers ``books.broker_cash.buying_power ``Merrillfront.BrokerCash.Native.buying_power_spec
  covers ``books.broker_cash.size ``Merrillfront.BrokerCash.Native.size_spec
  covers ``books.broker_cash.buying_power ``Merrillfront.BrokerCash.Native.purchases_funded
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
  covers ``books.choice.whole_shares ``Merrillfront.OneBasket.whole_shares_spec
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
