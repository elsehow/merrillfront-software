module

public import Merrillfront.Simulator.Ledger.Lots
public import Merrillfront.Simulator.Run.Tickets

/-! # The sale of the taxable lots

A sale takes lots one ticket at a time, with the observer of `Effects` refreshing the cache and
recording gains after each lot. Each lot is paid its part of the sale's cash, and the parts add up to
it. -/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type}

/-! ## What each lot of a sale is paid -/

/-- What `take` units are paid after `before` units of the same order at `quote`: the order's
worth through them rounded once less its worth before them (`partWorthV`); the largest amount when
that does not fit. -/
def partPaid (quote before take : ℕ) : ℕ :=
  (partWorthV quote before take).getD top

/-- **A lot's proceeds are its part of the order**, at an integer quote; the call never fails. -/
theorem cents_spec (quote before take : U64) :
    books.U64.Insts.BooksLotsProceeds.cents quote before take ⦃ c =>
      c.val = partPaid quote.val before.val take.val ⦄ := by
  unfold books.U64.Insts.BooksLotsProceeds.cents
  apply WP.spec_bind (part_worth_spec quote before take)
  intro o ho
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    simp [WP.spec_ok, partPaid, ← ho, top, core.num.U64.MAX, U64.rMax]
  | some c =>
    simp only [Option.map_some] at ho
    simp [WP.spec_ok, partPaid, ← ho]

/-! ## Books that stand for the same Rust books read alike -/

end Merrillfront.Simulator.Ledger.Lots
