module

public import Merrillfront.Law.Engine.Proof.Canada
public import Merrillfront.Law.Canada.SelfEmployed

/-!
# Tax and CPP on self-employment earnings

The caller establishes coverage and that the return has no gifts, dividends
or applicable minimum tax.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.Canada

namespace Return

/-- Regular federal or BC tax, for a domestic return within this assessment's
scope. The CPP credit base can include the allowable self-employment
contribution. Gifts and dividends are absent. Tax reduction reads the return's net
income, which a taxable-income deduction does not change. -/
def domesticRegular (r : Rates) (x : Return) (p : Part)
    (taxable cppCredit : ℕ) : ℕ :=
  (p.owed taxable - p.lowest.millionths * (x.amounts r p + cppCredit)) / 1000000 -
    x.reduction r p

end Return
end Merrillfront.Law.Canada

namespace Merrillfront.Law.RustTaxes

theorem self_employed_cpp_spec (p : taxes.canada.Payroll) (earnings : U128)
    (ok : payrollOk p) (small : earnings.val ≤ big) :
    taxes.canadian_claims.self_employed_cpp p earnings ⦃ y =>
      y.1.val = Canada.SelfEmployed.original (payroll p) earnings.val ∧
      y.2.val = Canada.SelfEmployed.additional (payroll p) earnings.val ⦄ := by
  unfold taxes.canadian_claims.self_employed_cpp
  have := big_eq
  have fits : 1000000 * earnings.val ≤ U128.max := by scalar_tac
  step with canada_base_cpp_spec p ok.1 as ⟨base, base_eq, base_ok⟩
  step with owed_all_spec base earnings base_ok fits as ⟨original, original_eq⟩
  step with canada_enhanced_schedule_spec p ok.2.1 ok.2.2.1 as ⟨extra, extra_eq, extra_ok⟩
  step with owed_all_spec extra earnings extra_ok fits as ⟨additional, additional_eq⟩
  have baseLe : original.val ≤ 1000000 * earnings.val := by rw [original_eq]; exact owed_le _ _ _
  have extraLe : additional.val ≤ 1000000 * earnings.val := by rw [additional_eq]; exact owed_le _ _ _
  step as ⟨b, b_eq⟩
  step as ⟨o, o_eq⟩
  step as ⟨e, e_eq⟩
  step as ⟨a, a_eq⟩
  simp [o_eq, b_eq, a_eq, e_eq, original_eq, additional_eq, base_eq, extra_eq,
    Canada.SelfEmployed.original, Canada.SelfEmployed.additional, Canada.SelfEmployed.bothShares]

theorem self_employed_cpp_split_spec (p : Canada.Payroll) (earnings : ℕ) (original additional : U128)
    (original_eq : original.val = Canada.SelfEmployed.original p earnings)
    (additional_eq : additional.val = Canada.SelfEmployed.additional p earnings)
    (fits : original.val + additional.val ≤ U128.max) :
    taxes.canadian_claims.self_employed_cpp_split original additional ⦃ y =>
      y.1.val = Canada.SelfEmployed.contribution p earnings ∧
      y.2.1.val = Canada.SelfEmployed.deduction p earnings ∧
      y.2.2.val = Canada.SelfEmployed.creditBase p earnings ⦄ := by
  unfold taxes.canadian_claims.self_employed_cpp_split
  step as ⟨total, total_eq⟩
  step as ⟨half, half_eq⟩
  step as ⟨deduction, deduction_eq⟩
  step as ⟨credit, credit_eq⟩
  simp [total_eq, half_eq, deduction_eq, credit_eq, original_eq, additional_eq,
    Canada.SelfEmployed.contribution, Canada.SelfEmployed.deduction, Canada.SelfEmployed.creditBase]

theorem domestic_regular_spec (r : taxes.canada.Rates) (x : taxes.canada.Return)
    (p : taxes.canada.Part) (t cpp : U128) (h : ReturnSmall r x) (hp : PartSmall p)
    (tSmall : t.val ≤ big) (cppSmall : cpp.val ≤ big) :
    taxes.canadian_claims.domestic_regular r x p t cpp ⦃ y =>
      y.val = (canadaReturn x).domesticRegular (canadaRates r) (part p) t.val cpp.val ⦄ := by
  unfold taxes.canadian_claims.domestic_regular
  have := big_eq
  have := amounts_small h hp
  step with canada_amounts_spec r x p h hp as ⟨a, a_eq⟩
  step as ⟨credit, credit_eq⟩
  have tFits : 1000000 * t.val ≤ U128.max := by scalar_tac
  have creditFits : 1000000 * credit.val ≤ U128.max := by scalar_tac
  step with canada_regular_tax_spec p t credit 0#u128 0#u128 hp.ok.1 tFits creditFits as ⟨regular, regular_eq⟩
  step with canada_reduction_spec r x p h hp as ⟨reduction, reduction_eq⟩
  step as ⟨y, y_eq⟩
  simp [y_eq, regular_eq, credit_eq, a_eq, reduction_eq, Canada.Return.domesticRegular]

end Merrillfront.Law.RustTaxes
