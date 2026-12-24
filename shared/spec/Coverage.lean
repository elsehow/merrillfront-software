import Lean
import Merrillfront.Core.Books.Proof.Trades
import Merrillfront.Core.Books.Proof.Rules
import Merrillfront.Core.Books.Proof.Accounts
import Merrillfront.Simulator.Run.Scheduled
import Merrillfront.Simulator.Run.HoldingsJournal
import Merrillfront.Simulator.Run.ShardedHoldings
import Merrillfront.Simulator.Run.Tickets
import Merrillfront.Household.BrokerExecution
import Merrillfront.Household.BrokerRounding
import Merrillfront.Simulator.Ledger.Withholding
import Merrillfront.Simulator.Ledger.RealSales
import Merrillfront.Simulator.Ledger.TieLastDeaths
import Merrillfront.Simulator.Ledger.TieLastGain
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
import Merrillfront.Simulator.Funding.CashOrder
import Merrillfront.Simulator.Funding.HouseholdRuleDecides
import Merrillfront.Simulator.Funding.HouseholdAnswer
import Merrillfront.Simulator.Funding.HouseholdExits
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
import Merrillfront.Law.Engine.Proof.Account
import Merrillfront.Law.Engine.Proof.AccountAssess
import Merrillfront.Simulator.Ledger.AccountReturn
import Merrillfront.Simulator.Ledger.ForecastTax
import Merrillfront.Household.BrokerWindow
import Merrillfront.Simulator.Ledger.Amounts
import Merrillfront.Simulator.Ledger.Year
import Merrillfront.Simulator.Ledger.Flows
import Merrillfront.Simulator.Ledger.Journal
import Merrillfront.Simulator.Ledger.Sleeves
import Merrillfront.Simulator.Ledger.LotsHeld
import Merrillfront.Simulator.Ledger.Request
import Merrillfront.Simulator.Ledger.RuledMonth
import Merrillfront.Simulator.Ledger.Figures
import Merrillfront.Simulator.Ledger.Trade
import Merrillfront.Simulator.Ledger.Closes
import Merrillfront.Simulator.Ledger.Withdraw
import Merrillfront.Simulator.Ledger.PayCash
import Merrillfront.Simulator.Ledger.TiePayCash
import Merrillfront.Simulator.Ledger.LotsSale
import Merrillfront.Simulator.Ledger.LotsOpen
import Merrillfront.Simulator.Ledger.LedgerOpen
import Merrillfront.Simulator.Ledger.Execute
import Merrillfront.Simulator.Ledger.LotsListed
import Merrillfront.Simulator.Ledger.TieAny
import Merrillfront.Simulator.Ledger.RealPair
import Merrillfront.Simulator.Ledger.RealClose
import Merrillfront.Simulator.Ledger.RealYearExample
import Merrillfront.Simulator.Ledger.RealWinterExample
import Merrillfront.Simulator.Ledger.FinishExamples
import Merrillfront.Simulator.Ledger.DuesFall
import Merrillfront.Simulator.Ledger.SettleUp
import Merrillfront.Simulator.Ledger.TieFallDue

/-!
# Rust operations with a direct proof

A small index for review, not a count of all the functions translated by Aeneas.
Each row must name a theorem whose statement mentions that exact translated
operation. Read the theorem for its preconditions and conclusion. In particular,
a proof for one part of a caller does not cover the whole caller.

Every row's theorem, the run theorems `TieAny.opening_tied`,
`RealPair.real_tied` and `RealPair.real_restated`, and `RealClose.real_assesses` must assume nothing beyond Lean's standard three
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
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.TieAny.opening_tied
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.RealPair.real_tied
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.RealPair.real_restated
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.RealClose.real_assesses
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.RealYearExample.filed
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.RealWinterExample.opening_ties
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.RealWinterExample.winter_ran
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.FinishExamples.winter_called
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.FinishExamples.g_called
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.FinishExamples.last_called
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.TieExamples.last_ran
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.Request.request_fit
run_cmd standardAxiomsOnly ``Merrillfront.Simulator.Ledger.TieExamples.ld_ran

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

  -- The ledger's year, as the engine is given it, and its assessment.
  covers ``taxes.account.filing ``RustTaxes.filing_spec
  covers ``taxes.account.input ``RustTaxes.input_spec
  covers ``taxes.returns.carry_none ``RustTaxes.carry_none_spec
  covers ``taxes.returns.assess ``RustTaxes.input_assess_spec
  covers ``taxes.account.filing ``RustTaxes.filing_index_spec
  covers ``taxes.account.takes ``RustTaxes.takes_spec
  covers ``taxes.account.net_due ``RustTaxes.net_due_spec
  covers ``taxes.account.clear_capital ``RustTaxes.clear_capital_spec
  covers ``taxes.account.keep ``RustTaxes.keep_spec
  covers ``taxes.account.tax ``RustTaxes.account_tax_spec
  covers ``taxes.account.assess ``RustTaxes.account_assess_spec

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

  -- The runner passes state through the supplied callbacks in order.
  -- Each callback's own accounting still needs its own contract.
  covers ``monthly.step_turn_in_place ``Merrillfront.Monthly.step_turn_in_place
  covers ``monthly.step_turn ``Merrillfront.Monthly.step_turn
  covers ``monthly.advance_in_place ``Merrillfront.Monthly.advance_in_place
  covers ``monthly.advance_in_place ``Merrillfront.Monthly.advance_with_turns
  covers ``monthly.advance_in_place ``Merrillfront.Monthly.advance_books_balance
  covers ``monthly.advance_in_place ``Merrillfront.Monthly.Scheduled.advance_books_balance
  covers ``monthly.scheduled.AccountTurn.Insts.MonthlyMonthStep ``Merrillfront.Monthly.Scheduled.callback_agrees
  covers ``monthly.scheduled.run ``Merrillfront.Monthly.Scheduled.run_agrees
  covers ``books.Books.sell_and_sweep ``Merrillfront.Monthly.Scheduled.sell_and_sweep_journal
  covers ``books.Books.sell_and_sweep ``Merrillfront.Monthly.Scheduled.sell_and_sweep_refused
  covers ``books.Books.acquire ``Merrillfront.Monthly.Scheduled.receive_journal
  covers ``books.Books.rebase ``Merrillfront.Monthly.Scheduled.rebase_journal
  covers ``books.Books.pass ``Merrillfront.Monthly.Scheduled.pass_at_cost_journal
  covers ``books.Books.retitle ``Merrillfront.Monthly.Scheduled.retitle_journal
  covers ``monthly.advance ``Merrillfront.Monthly.advance

  -- Cent rounding, proportional commissions and execution of rounded orders.
  covers ``books.rounding.nearest ``Merrillfront.Rounding.nearest_spec
  covers ``books.rounding.units ``Merrillfront.Rounding.units_spec
  -- One part of an order: the order's value through it rounded once, less its value before it.
  covers ``books.rounding.part_cents ``Merrillfront.Rounding.part_cents_spec

  -- Ledger amounts, payments, the bill and the sale order of lots.
  covers ``books.postings.to_u64 ``Merrillfront.Simulator.Ledger.to_u64_spec
  covers ``books.postings.ratio ``Merrillfront.Simulator.Ledger.ratio_spec
  covers ``books.postings.ratio_up ``Merrillfront.Simulator.Ledger.ratio_up_spec
  covers ``books.postings.worth ``Merrillfront.Simulator.Ledger.worth_spec
  covers ``books.postings.part_worth ``Merrillfront.Simulator.Ledger.part_worth_spec
  covers ``books.withholding.most_withheld_percent ``Merrillfront.Simulator.Ledger.most_withheld_percent_spec
  covers ``books.withholding.withheld_toward ``Merrillfront.Simulator.Ledger.withheld_toward_spec
  covers ``books.postings.cost_of_a_share ``Merrillfront.Simulator.Ledger.cost_of_a_share_spec
  covers ``books.postings.units_for ``Merrillfront.Simulator.Ledger.units_for_spec
  covers ``books.postings.units_to_raise ``Merrillfront.Simulator.Ledger.units_to_raise_spec
  covers ``books.postings.part ``Merrillfront.Simulator.Ledger.part_spec
  covers ``books.postings.convert ``Merrillfront.Simulator.Ledger.convert_spec
  covers ``books.postings.sum ``Merrillfront.Simulator.Ledger.sum_spec
  covers ``books.postings.narrow ``Merrillfront.Simulator.Ledger.narrow_spec
  covers ``books.postings.owe ``Merrillfront.Simulator.Ledger.owe_spec
  covers ``books.postings.payments ``Merrillfront.Simulator.Ledger.payments_spec
  covers ``books.postings.payments ``Merrillfront.Simulator.Ledger.payments_properties
  covers ``books.postings.carry ``Merrillfront.Simulator.Ledger.carry_spec
  covers ``books.postings.sells_before ``Merrillfront.Simulator.Ledger.sells_before_spec
  covers ``books.postings.sells_before ``Merrillfront.Simulator.Ledger.sells_before_irrefl
  covers ``books.postings.sells_before ``Merrillfront.Simulator.Ledger.sells_before_total
  -- Ledger flows: withholding, what can be spent, the month's growth.
  covers ``books.postings.net_of ``Merrillfront.Simulator.Ledger.net_of_spec
  covers ``books.postings.gross_for ``Merrillfront.Simulator.Ledger.gross_for_spec
  covers ``books.postings.grown_cash ``Merrillfront.Simulator.Ledger.grown_cash_spec
  covers ``books.postings.grow ``Merrillfront.Simulator.Ledger.grow_spec
  covers ``books.postings.grow ``Merrillfront.Simulator.Ledger.grow_laws
  -- The ledger's month of growth, as postings to the books.
  covers ``books.ledger.grow ``Merrillfront.Simulator.Ledger.Journal.ledger_grow_spec
  -- The year's pay and income figures, and the pretax withdrawal into them.
  covers ``books.ledger.record_pay ``Merrillfront.Simulator.Ledger.Figures.record_pay_spec
  covers ``books.ledger.record_facts ``Merrillfront.Simulator.Ledger.Figures.record_facts_spec
  covers ``books.ledger.record_facts ``Merrillfront.Simulator.Ledger.Figures.record_facts_ok
  covers ``books.ledger.record_income ``Merrillfront.Simulator.Ledger.Figures.record_income_spec
  covers ``books.ledger.record_income ``Merrillfront.Simulator.Ledger.TieIncome.record_income_adds
  covers ``books.ledger.payee ``Merrillfront.Simulator.Ledger.Figures.payee_spec
  covers ``books.ledger.distribute ``Merrillfront.Simulator.Ledger.Figures.distribute_spec
  -- The ledger's year as the engine is given it, its tax back, and the open year's estimate.
  covers ``books.ledger.account_year ``Merrillfront.Simulator.Ledger.AccountReturn.account_year_spec
  covers ``books.ledger.account_year ``Merrillfront.Simulator.Ledger.AccountReturn.year_tax_spec
  covers ``books.ledger.tax_of ``Merrillfront.Simulator.Ledger.AccountReturn.tax_of_spec
  covers ``books.ledger.assess ``Merrillfront.Simulator.Ledger.RealEngine.year_tax
  covers ``books.ledger.assess_year ``Merrillfront.Simulator.Ledger.RealPair.real_close
  covers ``books.ledger.estimate_open ``Merrillfront.Simulator.Ledger.AccountReturn.estimate_open_spec
  covers ``books.ledger.month_of ``Merrillfront.Simulator.Ledger.BeginMonth.month_of_eq
  covers ``books.ledger.closes_year ``Merrillfront.Simulator.Ledger.BeginMonth.closes_year_eq
  covers ``books.ledger.estimate_ahead ``Merrillfront.Simulator.Ledger.BeginMonth.begin_month_estimate
  covers ``books.ledger.close ``Merrillfront.Simulator.Ledger.Closes.ledger_close_cash
  covers ``books.ledger.close ``Merrillfront.Simulator.Ledger.Closes.ledger_close_accounts
  covers ``books.ledger.close ``Merrillfront.Simulator.Ledger.IndexedLaw.close_records
  covers ``books.ledger.close ``Merrillfront.Simulator.Ledger.CloseOk.close_ok
  covers ``books.ledger.pass ``Merrillfront.Simulator.Ledger.Closes.ledger_pass_spec
  covers ``books.ledger.pass ``Merrillfront.Simulator.Ledger.Closes.ledger_pass_death_spec
  covers ``books.ledger.pass ``Merrillfront.Simulator.Ledger.Closes.ledger_pass_death_fails
  covers ``books.ledger.pass_loop ``Merrillfront.Simulator.Ledger.Closes.pass_loop_spec
  covers ``books.ledger.pass ``Merrillfront.Simulator.Ledger.Closes.ledger_pass_died
  covers ``books.ledger.execute ``Merrillfront.Simulator.Ledger.Closes.ledger_execute_died
  covers ``books.ledger.pay_cash ``Merrillfront.Simulator.Ledger.Closes.ledger_pay_cash_died
  covers ``books.ledger.close ``Merrillfront.Simulator.Ledger.Closes.ledger_close_died
  -- The year's figures of a state: the day of the assessment, the days of the deaths, the state's tables.
  covers ``books.ledger.day_of ``Merrillfront.Simulator.Ledger.RealEngine.day_of_spec
  covers ``books.ledger.year_return ``Merrillfront.Simulator.Ledger.RealEngine.year_return_read
  covers ``books.ledger.year_return ``Merrillfront.Simulator.Ledger.RealEngine.year_return_returns
  -- A sleeve's passing at a death: the books it leaves, and the gain it returns, each pool the dead
  -- owner holds at its value less its cost; with the other sleeve's, what the specification's death
  -- realizes for the dead owner in Canada beyond their sales (`Tie.deemed_residual`, in `passes_gains`).
  covers ``books.lots.pass ``Merrillfront.Simulator.Ledger.Lots.pass_spec'
  -- The year's tax: withholding toward each country, the nominal amounts, what is left to pay.
  covers ``books.ledger.withheld_toward ``Merrillfront.Simulator.Ledger.Closes.withheld_toward_spec
  covers ``books.ledger.nominal ``Merrillfront.Simulator.Ledger.Closes.nominal_spec
  covers ``books.ledger.left_of ``Merrillfront.Simulator.Ledger.Closes.left_of_spec
  -- The month's dues: each returns, and in a month with no tax day nothing falls due.
  covers ``books.paying.share_of ``Merrillfront.Simulator.Ledger.Dues.share_of_spec
  covers ``books.paying.of ``Merrillfront.Simulator.Ledger.Dues.of_spec
  covers ``books.ledger.instalments_loop ``Merrillfront.Simulator.Ledger.Dues.instalments_loop_spec
  covers ``books.ledger.instalments ``Merrillfront.Simulator.Ledger.Dues.instalments_spec
  covers ``books.ledger.fall_due_loop ``Merrillfront.Simulator.Ledger.Dues.fall_due_loop_spec
  covers ``books.ledger.fits ``Merrillfront.Simulator.Ledger.Dues.ledger_fits_spec
  covers ``books.ledger.fall_due ``Merrillfront.Simulator.Ledger.Dues.fall_due_spec
  covers ``books.ledger.post_dues ``Merrillfront.Simulator.Ledger.Dues.post_dues_spec
  covers ``books.ledger.post_dues ``Merrillfront.Simulator.Ledger.Dues.post_dues_ok
  -- The month's dues exactly: each country's instalments and balance, the total.
  covers ``books.paying.share_of ``Merrillfront.Simulator.Ledger.DuesFall.share_of_val
  covers ``books.paying.of ``Merrillfront.Simulator.Ledger.DuesFall.of_eq
  covers ``books.paying.us ``Merrillfront.Simulator.Ledger.DuesFall.us_eq
  covers ``books.paying.canada ``Merrillfront.Simulator.Ledger.DuesFall.canada_eq
  covers ``books.ledger.instalments_loop ``Merrillfront.Simulator.Ledger.DuesFall.instalments_loop_val
  covers ``books.ledger.instalments ``Merrillfront.Simulator.Ledger.DuesFall.instalments_val
  covers ``books.ledger.fall_due_loop ``Merrillfront.Simulator.Ledger.DuesFall.fall_due_loop_val
  covers ``books.ledger.fall_due ``Merrillfront.Simulator.Ledger.DuesFall.fall_due_val
  -- The month's dues are the law's, country by country, from a tax owing that stands for the household's.
  covers ``books.ledger.fall_due ``Merrillfront.Simulator.Ledger.TieFallDue.fall_due_dues
  -- The end of a run: what of the closed years' tax has not fallen due, into the bill.
  covers ``books.ledger.left_over_loop ``Merrillfront.Simulator.Ledger.SettleUp.left_over_loop_val
  covers ``books.ledger.left_over ``Merrillfront.Simulator.Ledger.SettleUp.left_over_val
  covers ``books.ledger.settle_up ``Merrillfront.Simulator.Ledger.SettleUp.settle_up_spec
  -- The draw for spending: the steps proved so far.
  covers ``books.postings.units_sold ``Merrillfront.Simulator.Ledger.units_sold_spec
  covers ``books.postings.sell_sleeve ``Merrillfront.Simulator.Ledger.sell_sleeve_spec
  covers ``books.postings.sell_sleeve ``Merrillfront.Simulator.Ledger.sell_sleeve_rep
  -- The review's trades.
  covers ``books.postings.buy_sleeve ``Merrillfront.Simulator.Ledger.buy_sleeve_spec
  covers ``books.postings.trade_account_loop0.body ``Merrillfront.Simulator.Ledger.trade_account_loop0_body_spec
  covers ``books.postings.trade_account_loop0 ``Merrillfront.Simulator.Ledger.trade_account_loop0_spec
  covers ``books.postings.trade_account_loop1.body ``Merrillfront.Simulator.Ledger.trade_account_loop1_body_spec
  covers ``books.postings.trade_account_loop1 ``Merrillfront.Simulator.Ledger.trade_account_loop1_spec
  covers ``books.postings.trade_account ``Merrillfront.Simulator.Ledger.trade_account_spec
  covers ``books.postings.trade_loop.body ``Merrillfront.Simulator.Ledger.trade_loop_body_spec
  covers ``books.postings.trade_loop ``Merrillfront.Simulator.Ledger.trade_loop_spec
  covers ``books.postings.trade ``Merrillfront.Simulator.Ledger.trade_spec
  covers ``books.postings.trade ``Merrillfront.Simulator.Ledger.trade_laws
  covers ``books.postings.sell_sleeve ``Merrillfront.Simulator.Ledger.sell_sleeve_gen
  -- The listed order: its sales, its purchases, and the whole order under the lots' contract.
  covers ``books.ledger.sell_picks ``Merrillfront.Simulator.Ledger.Execute.sell_picks_spec
  covers ``books.ledger.buy_whole ``Merrillfront.Simulator.Ledger.Execute.buy_whole_spec
  covers ``books.ledger.execute ``Merrillfront.Simulator.Ledger.Execute.execute_spec
  -- A plan's withdrawal and the month's payment from cash: each call, its laws, its journal form,
  -- and the payment tied to the specification's tax and spending.
  covers ``books.ledger.move_cash ``Merrillfront.Simulator.Ledger.Withdraw.move_cash_spec
  covers ``books.ledger.withdraw ``Merrillfront.Simulator.Ledger.Withdraw.withdraw_spec
  covers ``books.ledger.withdraw ``Merrillfront.Simulator.Ledger.Withdraw.withdraw_laws
  covers ``books.ledger.withdraw ``Merrillfront.Simulator.Ledger.Withdraw.withdraw_posts
  covers ``books.ledger.cash_in_loop.body ``Merrillfront.Simulator.Ledger.PayCash.cash_in_loop_body_spec
  covers ``books.ledger.cash_in_loop ``Merrillfront.Simulator.Ledger.PayCash.cash_in_loop_spec
  covers ``books.ledger.cash_in ``Merrillfront.Simulator.Ledger.PayCash.cash_in_spec
  covers ``books.ledger.take_cash_loop.body ``Merrillfront.Simulator.Ledger.PayCash.take_cash_loop_body_spec
  covers ``books.ledger.take_cash_loop ``Merrillfront.Simulator.Ledger.PayCash.take_cash_loop_spec
  covers ``books.ledger.take_cash ``Merrillfront.Simulator.Ledger.PayCash.take_cash_spec
  covers ``books.ledger.bank_or_take ``Merrillfront.Simulator.Ledger.PayCash.bank_or_take_spec
  covers ``books.ledger.pay_cash ``Merrillfront.Simulator.Ledger.PayCash.pay_cash_spec
  covers ``books.ledger.pay_cash ``Merrillfront.Simulator.Ledger.PayCash.pay_cash_laws
  covers ``books.ledger.pay_cash ``Merrillfront.Simulator.Ledger.PayCash.pay_cash_posts
  covers ``books.ledger.pay_cash ``Merrillfront.Simulator.Ledger.TiePayCash.pay_cash_slice
  -- A month of the simulator, its two calls: the phases that `TieAny` ties to the specification's step, and a run
  -- of months from the opening.
  covers ``books.ledger.cash_needed ``Merrillfront.Simulator.Ledger.FinishMonth.cash_needed_spec
  covers ``books.ledger.begin_month ``Merrillfront.Simulator.Ledger.FinishMonth.begins
  covers ``books.ledger.cash_of ``Merrillfront.Simulator.Ledger.FinishMonth.cash_read
  covers ``books.ledger.withdraw_each_loop ``Merrillfront.Simulator.Ledger.FinishMonth.withdraw_loop
  covers ``books.ledger.withdraw_each ``Merrillfront.Simulator.Ledger.FinishMonth.withdraws
  covers ``books.ledger.receive_and_pay ``Merrillfront.Simulator.Ledger.FinishMonth.receives
  covers ``books.ledger.grow_held ``Merrillfront.Simulator.Ledger.FinishMonth.grows
  covers ``books.ledger.pass_deaths ``Merrillfront.Simulator.Ledger.FinishMonth.dies
  covers ``books.ledger.close_year ``Merrillfront.Simulator.Ledger.FinishMonth.closes
  covers ``books.ledger.close_month ``Merrillfront.Simulator.Ledger.FinishMonth.closes_month
  covers ``books.ledger.finish_month ``Merrillfront.Simulator.Ledger.FinishMonth.finishes
  covers ``books.ledger.month_at ``Merrillfront.Simulator.Ledger.FinishMonth.state_deaths_spec
  covers ``books.ledger.state_deaths ``Merrillfront.Simulator.Ledger.FinishMonth.state_deaths_spec
  covers ``books.ledger.events_of ``Merrillfront.Simulator.Ledger.FinishMonth.months_called
  covers ``books.ledger.paid_living ``Merrillfront.Simulator.Ledger.FinishMonth.receives
  covers ``books.ledger.open ``Merrillfront.Simulator.Ledger.FinishMonth.months_called

  -- What a month asks of the household's rule: the household's own request.
  covers ``books.request.moved ``Merrillfront.Simulator.Ledger.Request.moved_spec
  covers ``books.request.settings ``Merrillfront.Simulator.Ledger.Request.settings_spec
  covers ``books.request.offer ``Merrillfront.Simulator.Ledger.Request.offer_spec
  covers ``books.request.holds ``Merrillfront.Simulator.Ledger.Request.holds_spec
  covers ``books.request.offers ``Merrillfront.Simulator.Ledger.Request.offers_spec
  covers ``books.request.first ``Merrillfront.Simulator.Ledger.Request.first_spec
  covers ``books.request.merged ``Merrillfront.Simulator.Ledger.Request.merged_spec
  covers ``books.request.sorted ``Merrillfront.Simulator.Ledger.Request.sorted_spec
  covers ``books.request.account ``Merrillfront.Simulator.Ledger.Request.account_spec
  covers ``books.request.accounts ``Merrillfront.Simulator.Ledger.Request.accounts_spec
  covers ``books.request.totals ``Merrillfront.Simulator.Ledger.Request.totals_spec
  covers ``books.request.fund ``Merrillfront.Simulator.Ledger.Request.fund_spec
  covers ``books.request.whole ``Merrillfront.Simulator.Ledger.Request.whole_spec
  covers ``books.request.alike ``Merrillfront.Simulator.Ledger.Request.alike_spec
  covers ``books.request.one_company ``Merrillfront.Simulator.Ledger.Request.one_company_spec
  covers ``books.request.lost ``Merrillfront.Simulator.Ledger.Request.lost_spec
  covers ``books.request.open ``Merrillfront.Simulator.Ledger.Request.open_spec
  covers ``books.request.offered ``Merrillfront.Simulator.Ledger.Request.offered_spec
  covers ``books.request.bought ``Merrillfront.Simulator.Ledger.Request.bought_spec
  covers ``books.request.turns ``Merrillfront.Simulator.Ledger.Request.turns_spec
  covers ``books.request.today ``Merrillfront.Simulator.Ledger.Request.today_spec
  covers ``books.request.request ``Merrillfront.Simulator.Ledger.Request.request_own
  -- The household's month: what the rule is told, its answer as the ledger is told it, and the whole.
  covers ``books.month.near_lots ``Merrillfront.Simulator.Ledger.RuledMonth.near_lots_val
  covers ``books.month.near_fund ``Merrillfront.Simulator.Ledger.RuledMonth.near_fund_val
  covers ``books.month.near_funds ``Merrillfront.Simulator.Ledger.RuledMonth.near_funds_val
  covers ``books.month.more_of ``Merrillfront.Simulator.Ledger.RuledMonth.more_of_val
  covers ``books.month.sheltered ``Merrillfront.Simulator.Ledger.RuledMonth.sheltered_val
  covers ``books.month.watch ``Merrillfront.Simulator.Ledger.RuledMonth.watch_places
  covers ``books.month.gate ``Merrillfront.Simulator.Ledger.RuledMonth.gate_reads
  covers ``books.month.units_of ``Merrillfront.Simulator.Ledger.RuledMonth.units_of_val
  covers ``books.month.placed ``Merrillfront.Simulator.Ledger.RuledMonth.placed_val
  covers ``books.month.charge ``Merrillfront.Simulator.Ledger.RuledMonth.charge_val
  covers ``books.month.charged ``Merrillfront.Simulator.Ledger.RuledMonth.charged_val
  covers ``books.month.picks ``Merrillfront.Simulator.Ledger.RuledMonth.picks_val
  covers ``books.month.sales ``Merrillfront.Simulator.Ledger.RuledMonth.sales_told
  covers ``books.month.purchase ``Merrillfront.Simulator.Ledger.RuledMonth.purchase_val
  covers ``books.month.moves ``Merrillfront.Simulator.Ledger.RuledMonth.moves_val
  covers ``books.month.trades ``Merrillfront.Simulator.Ledger.RuledMonth.trades_val
  covers ``books.month.give ``Merrillfront.Simulator.Ledger.RuledMonth.give_val
  covers ``books.month.order_of ``Merrillfront.Simulator.Ledger.RuledMonth.order_told
  covers ``books.month.check ``Merrillfront.Simulator.Ledger.RuledMonth.check_val
  covers ``books.month.ask ``Merrillfront.Simulator.Ledger.RuledMonth.asked_heard
  covers ``books.month.month ``Merrillfront.Simulator.Ledger.RuledMonth.month_ruled
  covers ``books.broker_cash.price_group ``Merrillfront.BrokerCash.Native.price_group_spec
  covers ``books.broker_cash.assemble_sales ``Merrillfront.BrokerCash.Native.assemble_sales_spec
  covers ``books.rounding.split ``Merrillfront.Rounding.split_spec
  covers ``books.broker_cash.keeps_reserve ``Merrillfront.BrokerCash.keeps_reserve_spec
  covers ``books.broker_cash.keeps_reserve ``Merrillfront.BrokerCash.funded_iff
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
  covers ``books.broker_cash.keeps_reserve ``Merrillfront.BrokerCash.Native.reserve_kept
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
  covers ``books.lots.sell_lot ``Merrillfront.Monthly.Scheduled.sell_lot_journal
  covers ``books.lots.through ``Merrillfront.Monthly.Scheduled.through_spec
  -- A pool's lots are one order: the running totals of the units sold, and each lot's part.
  covers ``books.lots.sold_of ``Merrillfront.Simulator.Ledger.Lots.sold_of_spec
  covers ``books.lots.add_sold ``Merrillfront.Simulator.Ledger.Lots.add_sold_spec
  -- An order's charge (the broker's commission and the spread): each lot's part of it by the
  -- order's running worth, rounded once, and what the lot is paid after it.
  covers ``books.lots.charge_part ``Merrillfront.Simulator.Ledger.Lots.charge_part_spec
  covers ``books.lots.Order.Insts.BooksLotsProceeds.cents ``Merrillfront.Simulator.Ledger.Lots.order_cents_spec
  covers ``books.lots.title ``Merrillfront.Simulator.Ledger.Lots.title_spec
  covers ``books.lots.pooled ``Merrillfront.Simulator.Ledger.Lots.pooled_spec
  covers ``books.lots.blank ``Merrillfront.Simulator.Ledger.Lots.blank_spec
  covers ``books.lots.blanks ``Merrillfront.Simulator.Ledger.Lots.blanks_some
  covers ``books.lots.open ``Merrillfront.Simulator.Ledger.Lots.open_spec
  covers ``books.lots.shard ``Merrillfront.Monthly.Scheduled.shard_spec
  covers ``books.lots.refresh_entry ``Merrillfront.Monthly.Scheduled.refresh_entry_spec
  covers ``books.lots.refresh_pool_entry ``Merrillfront.Monthly.Scheduled.refresh_pool_entry_spec
  covers ``books.lots.Ticket.select ``Merrillfront.Monthly.Scheduled.ticket_selection_spec
  -- The two calls of a listed order on a sleeve's lots.
  covers ``books.lots.sell_listed_loop ``Merrillfront.Simulator.Ledger.Lots.sell_listed_loop_spec
  covers ``books.lots.sell_listed ``Merrillfront.Simulator.Ledger.Lots.sell_listed_spec
  covers ``books.lots.note_loss ``Merrillfront.Simulator.Ledger.Lots.note_loss_spec
  covers ``books.lots.losses_of ``Merrillfront.Simulator.Ledger.Lots.losses_of_spec
  covers ``books.lots.buy_units ``Merrillfront.Simulator.Ledger.Lots.buy_units_spec
  -- The month's order and death, on the state and the lots the ledger holds.
  covers ``books.lots.date_losses ``Merrillfront.Simulator.Ledger.Lots.SaleLift.date_losses_spec
  covers ``books.ledger.first_of ``Merrillfront.Simulator.Ledger.Lots.Held.first_of_spec
  covers ``books.ledger.steps_at ``Merrillfront.Simulator.Ledger.Lots.Held.steps_at_spec
  covers ``books.ledger.end_month ``Merrillfront.Simulator.Ledger.Lots.Held.end_month_spec
  covers ``books.ledger.note_bought ``Merrillfront.Simulator.Ledger.Lots.Held.note_bought_spec
  covers ``books.ledger.carry_out ``Merrillfront.Simulator.Ledger.Lots.Held.carry_out_spec
  covers ``books.ledger.receive_lot ``Merrillfront.Simulator.Ledger.Lots.receive_lot_reads
  covers ``books.ledger.receive_lots_loop ``Merrillfront.Simulator.Ledger.Lots.receive_loop_reads
  covers ``books.ledger.unrealized_in ``Merrillfront.Simulator.Ledger.Lots.Held.unrealized_in_spec
  covers ``books.ledger.unrealized ``Merrillfront.Simulator.Ledger.Lots.Held.unrealized_spec
  covers ``books.ledger.open ``Merrillfront.Simulator.Ledger.Lots.open_returns
  -- The year's tax arithmetic in whole cents: what each function computes, and when it gives no value.
  covers ``books.year.to_u64 ``Merrillfront.Simulator.Ledger.Year.to_u64_spec
  covers ``books.year.scale_u ``Merrillfront.Simulator.Ledger.Year.scale_u_spec
  covers ``books.year.scaled ``Merrillfront.Simulator.Ledger.Year.scaled_spec
  covers ``books.year.clamp ``Merrillfront.Simulator.Ledger.Year.clamp_spec
  covers ``books.year.deflate ``Merrillfront.Simulator.Ledger.Year.deflate_spec
  covers ``books.year.inflate ``Merrillfront.Simulator.Ledger.Year.inflate_spec
  covers ``books.year.deflate ``Merrillfront.Simulator.Ledger.Year.round_trip
  covers ``books.year.inflate ``Merrillfront.Simulator.Ledger.Year.round_trip
  covers ``books.year.deflate_at ``Merrillfront.Simulator.Ledger.Year.deflate_at_spec
  covers ``books.year.deflate_u ``Merrillfront.Simulator.Ledger.Year.deflate_u_spec
  covers ``books.year.inflate_u ``Merrillfront.Simulator.Ledger.Year.inflate_u_spec
  covers ``books.year.gain_of ``Merrillfront.Simulator.Ledger.Year.gain_of_spec
  covers ``books.year.gain_of ``Merrillfront.Simulator.Ledger.Year.gain_of_exact
  covers ``books.year.record ``Merrillfront.Simulator.Ledger.Year.record_spec
  covers ``books.year.add_canadian ``Merrillfront.Simulator.Ledger.Year.add_canadian_spec
  covers ``books.year.clear ``Merrillfront.Simulator.Ledger.Year.clear_spec
  covers ``books.year.divide ``Merrillfront.Simulator.Ledger.Year.divide_spec
  covers ``books.year.add ``Merrillfront.Simulator.Ledger.Year.add_spec
  covers ``books.year.whole ``Merrillfront.Simulator.Ledger.Year.whole_spec
  covers ``books.year.tally_payouts ``Merrillfront.Simulator.Ledger.Year.tally_payouts_spec
  covers ``books.year.tally_payouts_loop ``Merrillfront.Simulator.Ledger.Year.tally_loop_spec
  covers ``books.year.tally_payouts_loop.body ``Merrillfront.Simulator.Ledger.Year.tally_body_spec
  covers ``books.year.view_payouts ``Merrillfront.Simulator.Ledger.Year.view_payouts_spec
  covers ``books.year.view_payouts_loop ``Merrillfront.Simulator.Ledger.Year.view_loop_spec
  covers ``books.year.add_pay ``Merrillfront.Simulator.Ledger.Year.add_pay_spec
  covers ``books.year.credit ``Merrillfront.Simulator.Ledger.Year.credit_spec
  covers ``books.year.to_usd ``Merrillfront.Simulator.Ledger.Year.to_usd_spec
  covers ``books.year.to_cad ``Merrillfront.Simulator.Ledger.Year.to_cad_spec
  covers ``books.year.accrue ``Merrillfront.Simulator.Ledger.Year.accrue_spec
  covers ``books.year.due ``Merrillfront.Simulator.Ledger.Year.due_spec
  covers ``books.year.due ``Merrillfront.Simulator.Ledger.Year.due_agrees
  covers ``books.year.post_bill ``Merrillfront.Simulator.Ledger.Year.post_bill_spec
  covers ``books.year.post_bill ``Merrillfront.Simulator.Ledger.Year.post_bill_adds_due
  covers ``books.year.carry_us ``Merrillfront.Simulator.Ledger.Year.carry_us_spec
  covers ``books.year.real_us ``Merrillfront.Simulator.Ledger.Year.real_us_spec
  covers ``books.year.spread_real ``Merrillfront.Simulator.Ledger.Year.spread_real_spec
  covers ``books.year.real_row ``Merrillfront.Simulator.Ledger.Year.real_row_spec
  covers ``books.year.real_sales ``Merrillfront.Simulator.Ledger.Year.real_sales_spec
  covers ``books.year.step_up ``Merrillfront.Simulator.Ledger.Year.step_up_spec
  covers ``books.year.step_up ``Merrillfront.Simulator.Ledger.Year.step_up_whole
  covers ``books.year.step_up ``Merrillfront.Simulator.Ledger.Year.step_up_share
  covers ``books.year.deemed ``Merrillfront.Simulator.Ledger.Year.deemed_spec
  covers ``books.year.deemed_gain ``Merrillfront.Simulator.Ledger.Year.deemed_gain_spec
