module

public import Merrillfront.Core.Shares.Spec

/-!
# Worked examples

Invented owners, used the way unit tests are used: each `example` is a small
claim that Lean checks when the file builds.
-/

@[expose] public section

namespace Merrillfront.SharesExamples

open Merrillfront

/-! ## Income divided among owners -/

/-- Three owners who put in the same. A dollar does not divide by three, so
one of them gets the extra cent, and the parts still add up to the dollar. -/
example : (Shares.mk [1, 1, 1] (by decide)).parts 100 = [33, 33, 34] := by decide

/-- Rounding each share down on its own would lose that cent. -/
example : ([1, 1, 1].map (100 * · / 3)).sum = 99 := by decide

/-- One owner put in a quarter and the other three quarters, so $90.00 of
income divides as $22.50 and $67.50. -/
example : (Shares.mk [25, 75] (by decide)).parts 9000 = [2250, 6750] := by decide

/-- An owner who put in nothing gets nothing. -/
example : (Shares.mk [0, 3] (by decide)).parts 9000 = [0, 9000] := by decide

/-- Giving all of it to the first owner adds up, but is not their share. -/
example : ¬ List.Forall₂ (fun weight part =>
      part * 100 < 9000 * weight + 100 ∧ 9000 * weight < part * 100 + 100)
    [25, 75] [9000, 0] := by
  intro near
  cases near
  omega

/-- Weights that are all zero cannot be written down, and neither can an
account with no owners. -/
example : ¬ ∃ shares : Shares, shares.weights = [0, 0] := by
  rintro ⟨⟨weights, some⟩, rfl⟩
  simp at some

example : ¬ ∃ shares : Shares, shares.weights = [] := by
  rintro ⟨⟨weights, some⟩, rfl⟩
  simp at some

end Merrillfront.SharesExamples
