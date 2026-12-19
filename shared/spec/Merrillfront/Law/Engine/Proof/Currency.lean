module

public import Merrillfront.Law.Currency
public import Merrillfront.Law.Extracted.Taxes

/-! # The translated Rust currency calculations meet the specification -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-- Recognition per US transaction, including all representable losses. -/
theorem us_recognized_spec (p : Purpose) (g : I128) :
    taxes.currency.us_recognized (p == .personal) g ⦃ r => r.val = US.recognized p g.val ⦄ := by
  cases p <;> simp [taxes.currency.us_recognized, US.recognized, US.personalExclusion]
  split
  · rename_i h; simp [Int.not_lt.mpr h]
  · rename_i h; simp [Int.lt_of_not_ge h]

end Merrillfront.Law.RustTaxes
