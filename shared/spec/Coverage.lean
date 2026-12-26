import Lean
import Merrillfront.Law.Engine.Returned.Dates
import Merrillfront.Law.Engine.Returned.Paying
import Merrillfront.Law.Engine.Returned.Assess
import Merrillfront.Law.Engine.Returned.Enacted
import Merrillfront.Program.Proof.Law
import Merrillfront.Program.Proof.Rule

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

private def covers (operation proof : Name) : CommandElabM Unit := do
  let some (.thmInfo thm) := (← getEnv).find? proof
    | throwError "{proof} is not a theorem"
  unless thm.type.getUsedConstants.contains operation do
    throwError "{proof} does not state a result about {operation}"
  let extra := (← collectAxioms proof).toList.filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do
    throwError "{proof} assumes {extra}"

run_cmd do
  -- The calendar.
  covers ``taxes.dates.is_leap ``RustTaxes.Returned.Dates.is_leap
  covers ``taxes.dates.days_in ``RustTaxes.Returned.Dates.days_in

  -- What each country has enacted for a year, and Canada's at the year's rate, in whole cents.
  covers ``taxes.enacted.us ``RustTaxes.Returned.Enacted.us_
  covers ``taxes.enacted.canada ``RustTaxes.Returned.Enacted.canada_
  covers ``taxes.currency.nearest ``RustTaxes.Returned.Currency.nearest_
  covers ``taxes.canada.at_rate.canada_at ``RustTaxes.Returned.Currency.canada_at
  covers ``taxes.currency.half_up ``RustTaxes.Returned.Currency.half_up

  -- A year's returns, whatever the engine is given, and each country's tax on them.
  covers ``taxes.returns.carry_none ``RustTaxes.Returned.carry_none
  covers ``taxes.returns.assess ``RustTaxes.Returned.assess_
  covers ``taxes.returns.net_due ``RustTaxes.Returned.net_due_

  -- A month of the household, under the law of the US and Canada.
  covers ``household.figures.figures ``Domain.Tax.Proof.Figures.figures_is
  covers ``household.law.bills ``Domain.Tax.Proof.bills_is
  covers ``household.act.live ``Domain.Tax.Proof.month_lived
  covers ``household.rule.trades ``Domain.Tax.Proof.Rules.trades_is

  -- When a year's tax is paid.
  covers ``taxes.paying.of ``RustTaxes.Returned.Paying.of_
