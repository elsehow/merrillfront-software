module

public import Merrillfront.Core.Extracted.Books
public import Merrillfront.Law.US.WashSale
public import Merrillfront.Law.Canada.SuperficialLoss

/-!
# The replacement window of an order review

The order review states the days within which an acquisition replaces a sale
once, in `books::basket`: `REPLACEMENT_DAYS`, which is the window of both laws,
and `SCREENING_DAYS`, the window its loss check uses, one day more.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.BrokerCash.Native

/-- The review's replacement days are the 30 days of IRC §1091(a) and of ITA s.
54 "superficial loss". -/
theorem replacement_days_spec :
    books.basket.REPLACEMENT_DAYS.val = Law.US.replacing.days ∧
      books.basket.REPLACEMENT_DAYS.val = Law.Canada.replacing.days := by
  unfold books.basket.REPLACEMENT_DAYS
  exact ⟨rfl, rfl⟩

/-- The loss check's window is the replacement days and one spare day. -/
theorem screening_days_spec :
    books.basket.SCREENING_DAYS ⦃ r =>
      r.val = Law.US.replacing.days + 1 ∧ r.val = Law.Canada.replacing.days + 1 ⦄ := by
  unfold books.basket.SCREENING_DAYS books.basket.REPLACEMENT_DAYS
  step as ⟨r, r_eq⟩
  have : r.val = 31 := by scalar_tac
  exact ⟨this, this⟩

end Merrillfront.BrokerCash.Native
