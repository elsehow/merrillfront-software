import Lean
import Merrillfront.Core.Books.Proof.Trades
import Merrillfront.Core.Books.Proof.Accounts
import Merrillfront.Core.Cash.Proof
import Merrillfront.Law.Engine.Proof.Year
import Merrillfront.Law.Engine.Proof.NativeTreaty
import Merrillfront.Law.Engine.Proof.Sales

/-!
# Rust operations with a direct proof

A small index for review, not a count of all the functions translated by Aeneas.
Each row must name a theorem whose statement mentions that exact translated
operation. Read the theorem for its preconditions and conclusion. In particular,
a proof for one part of a caller does not cover the whole caller.
-/

open Lean Elab Command
open Merrillfront Merrillfront.Law

private def covers (operation proof : Name) : CommandElabM Unit := do
  let some (.thmInfo thm) := (← getEnv).find? proof
    | throwError "{proof} is not a theorem"
  unless thm.type.getUsedConstants.contains operation do
    throwError "{proof} does not state a result about {operation}"

run_cmd do
  -- Operations on a represented book, with the amount and index bounds
  -- in each contract. Selecting lots and converting quantities are separate.
  covers ``books.Books.acquire ``RustBooks.acquire_spec
  covers ``books.Books.sell ``RustBooks.sell_spec
  covers ``books.Books.transfer ``RustBooks.transfer_spec
  covers ``books.Books.pass ``RustBooks.pass_spec
  covers ``books.foreign_debit ``RustBooks.foreign_debit_spec
  covers ``books.exchange_proceeds ``RustBooks.exchange_proceeds_spec
  covers ``books.exchange_currency ``RustBooks.exchange_currency_spec

  -- A valid common-unit year, and the reusable settlement of an assembled year.
  covers ``taxes.returns.assess ``RustTaxes.assess_spec
  covers ``taxes.returns.settle ``RustTaxes.settle_spec

  -- The dated assembly takes aligned amounts and exchange-rate evidence.
  covers ``taxes.returns.assemble_native ``RustTaxes.assemble_native_dated

  -- Parts of sale projection. These do not prove sales::project itself.
  covers ``taxes.returns.sales.gain_source ``RustTaxes.reported_gain_source
  covers ``taxes.returns.sales.gain_source ``RustTaxes.estimated_gain_source
  covers ``taxes.returns.sales.capital_weights ``RustTaxes.capital_weights_spec
