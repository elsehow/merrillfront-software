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

/-- More units are paid no less, also where a worth does not fit. -/
theorem lotsWorth_mono (quote : ℕ) : Monotone fun units => lotsWorth units quote := by
  intro u u' le
  show lotsWorth u quote ≤ lotsWorth u' quote
  unfold lotsWorth
  cases h' : worthV u' quote with
  | none =>
    cases h : worthV u quote with
    | none => exact le_rfl
    | some w => exact (worthV_eq h).2
  | some w' =>
    obtain ⟨w, h⟩ := worth_defined_of_le le le_rfl h'
    rw [h]
    exact worth_mono le le_rfl h h'

theorem worth_of_spec (units quote : U64) :
    books.lots.worth_of units quote ⦃ c => c.val = lotsWorth units.val quote.val ⦄ := by
  unfold books.lots.worth_of
  step with Merrillfront.Simulator.Ledger.worth_spec units quote as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    simp [WP.spec_ok, lotsWorth, ← ho, top, U64.rMax]
  | some c =>
    simp only [Option.map_some] at ho
    simp [WP.spec_ok, lotsWorth, ← ho]

/-- What `take` units are paid after `before` units of the same sale at `quote`: what the units
sold through them are worth less what those sold before them were. A worth that does not fit is
the largest amount (`lotsWorth`) and a count that does not fit the largest count (`soldThrough`),
so the difference is never negative. -/
def partPaid (quote before take : ℕ) : ℕ :=
  lotsWorth (soldThrough before take) quote - lotsWorth before quote

/-- **A lot's proceeds are its part of the sale**, at an integer quote; the call never fails. -/
theorem cents_spec (quote before take : U64) :
    books.U64.Insts.BooksLotsProceeds.cents quote before take ⦃ c =>
      c.val = partPaid quote.val before.val take.val ⦄ := by
  unfold books.U64.Insts.BooksLotsProceeds.cents
  step with through_spec before take as ⟨through, counted⟩
  step with worth_of_spec through quote as ⟨later, laterEq⟩
  step with worth_of_spec before quote as ⟨earlier, earlierEq⟩
  have le : earlier.val ≤ later.val := by
    rw [laterEq, earlierEq, counted]
    exact lotsWorth_mono quote.val (Nat.le_min.mpr ⟨Nat.le_add_right _ _, by scalar_tac⟩)
  step with U64.sub_spec le as ⟨c, cEq, _⟩
  rw [cEq, laterEq, earlierEq, counted, partPaid]

/-! ## Books that stand for the same Rust books read alike -/

end Merrillfront.Simulator.Ledger.Lots
