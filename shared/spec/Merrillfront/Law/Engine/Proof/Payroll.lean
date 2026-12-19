module

public import Merrillfront.Law.Engine.Proof.Canada
public import Merrillfront.Law.Canada.Deductions

/-!
# What the Rust deductions compute

`taxes/src/payroll.rs`, read through `Reading.lean`, computes what
`Law/Canada/Deductions.lean` says: for each function of the translation
(`taxes.payroll.*`) a `@[step]` lemma `payroll_<name>_spec` gives its result as
the specification's function of the readings.

**Overflow.** Rust's `u128` is the specification's `ℕ` only while nothing
overflows. Each lemma assumes `PayrollSmall`: every rate at most 100% and every
figure of the year (exemption, contributory and additional earnings, maximum
insurable earnings) at most `big` (2⁵⁶); each amount (a payment, what has been
paid, what has been deducted) at most `big`. Everything else is derived.
`period_exemption` with no periods is nothing, as Lean's `n / 0`.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-- A year's figures: every rate at most 100% and every width at most `big`. -/
def PayrollSmall (p : taxes.canada.Payroll) : Prop :=
  payrollOk p ∧ p.exemption.val ≤ big ∧ p.contributory.val ≤ big ∧ p.additional.val ≤ big ∧
    p.insurable.val ≤ big

theorem le_max_of_big {x : ℕ} (h : x ≤ 8 * big) : x ≤ U128.max := by
  rw [big_eq] at h
  scalar_tac

theorem le_max_of_mul {x : ℕ} (h : x ≤ 2000000 * big) : x + 500000 ≤ U128.max := by
  rw [big_eq] at h
  scalar_tac

theorem fits_big {x : ℕ} (h : x ≤ 8 * big) : 1000000 * x ≤ U128.max := by
  rw [big_eq] at h
  scalar_tac

/-- A Rust year-to-date record, read. -/
def sofar (s : taxes.payroll.Sofar) : Canada.Payroll.Sofar := ⟨s.paid.val, s.cpp.val, s.cpp2.val, s.ei.val⟩

@[step]
theorem payroll_nearest_spec (m : U128) (fits : m.val + 500000 ≤ U128.max) :
    taxes.payroll.nearest m ⦃ r => r.val = Canada.Payroll.nearest m.val ⦄ := by
  unfold taxes.payroll.nearest
  step as ⟨a, a_eq⟩
  step as ⟨r, r_eq⟩
  simp [Canada.Payroll.nearest, r_eq, a_eq]

@[step]
theorem payroll_period_exemption_spec (p : taxes.canada.Payroll) (periods : U128) :
    taxes.payroll.period_exemption p periods ⦃ r =>
      r.val = (payroll p).periodExemption periods.val ⦄ := by
  unfold taxes.payroll.period_exemption
  step as ⟨r, r_eq⟩
  simp [Canada.Payroll.periodExemption, payroll, r_eq]

@[step]
theorem payroll_ceiling_spec (p : taxes.canada.Payroll) (ok : PayrollSmall p) :
    taxes.payroll.ceiling p ⦃ r => r.val = (payroll p).ceiling ∧ r.val ≤ 2 * big ⦄ := by
  unfold taxes.payroll.ceiling
  have h1 := ok.2.1
  have h2 := ok.2.2.1
  rw [big_eq] at h1 h2 ⊢
  step as ⟨r, r_eq⟩
  simp [Canada.Payroll.ceiling, payroll]
  omega

@[step]
theorem payroll_max_cpp_spec (p : taxes.canada.Payroll) (ok : PayrollSmall p) :
    taxes.payroll.max_cpp p ⦃ r => r.val = (payroll p).maxCpp ⦄ := by
  unfold taxes.payroll.max_cpp
  step with payroll_ceiling_spec p ok as ⟨top, top_eq, top_le⟩
  step with canada_base_cpp_spec p ok.1.1 as ⟨s, s_eq, s_ok⟩
  step with tax_spec s top s_ok (fits_big (by omega)) as ⟨i, i_eq⟩
  step with canada_enhanced_schedule_spec p ok.1.2.1 ok.1.2.2.1 as ⟨s1, s1_eq, s1_ok⟩
  step with tax_spec s1 top s1_ok (fits_big (by omega)) as ⟨i1, i1_eq⟩
  have := tax_le (schedule s) top.val
  have := tax_le (schedule s1) top.val
  have : i.val + i1.val ≤ U128.max := le_max_of_big (by omega)
  step as ⟨r, r_eq⟩
  simp only [Canada.Payroll.maxCpp, r_eq, i_eq, i1_eq, s_eq, s1_eq, top_eq]

@[step]
theorem payroll_max_cpp2_spec (p : taxes.canada.Payroll) (ok : PayrollSmall p) :
    taxes.payroll.max_cpp2 p ⦃ r => r.val = (payroll p).maxCpp2 ⦄ := by
  unfold taxes.payroll.max_cpp2
  step with payroll_ceiling_spec p ok as ⟨top, top_eq, top_le⟩
  step with canada_enhanced_schedule_spec p ok.1.2.1 ok.1.2.2.1 as ⟨s, s_eq, s_ok⟩
  have h3 := ok.2.2.2.1
  have : top.val + p.additional.val ≤ U128.max := le_max_of_big (by omega)
  step as ⟨i, i_eq⟩
  step with tax_spec s i s_ok (fits_big (by omega)) as ⟨i1, i1_eq⟩
  step with canada_enhanced_schedule_spec p ok.1.2.1 ok.1.2.2.1 as ⟨s1, s1_eq, s1_ok⟩
  step with tax_spec s1 top s1_ok (fits_big (by omega)) as ⟨i2, i2_eq⟩
  step as ⟨r, r_eq⟩
  simp only [Canada.Payroll.maxCpp2, r_eq, i1_eq, i2_eq, s_eq, s1_eq, i_eq, top_eq]
  rfl

@[step]
theorem payroll_max_ei_spec (p : taxes.canada.Payroll) (ok : PayrollSmall p) :
    taxes.payroll.max_ei p ⦃ r => r.val = (payroll p).maxEi ⦄ := by
  unfold taxes.payroll.max_ei
  step with canada_premium_spec p ok.1.2.2.2 as ⟨s, s_eq, s_ok⟩
  step with tax_spec s p.insurable s_ok (fits_big (by have := ok.2.2.2.2; omega)) as ⟨r, r_eq⟩
  simp only [Canada.Payroll.maxEi, r_eq, s_eq]
  rfl

@[step]
theorem payroll_cheque_cpp_spec (p : taxes.canada.Payroll) (periods pay deducted : U128) (ok : PayrollSmall p)
    (small : pay.val ≤ big) :
    taxes.payroll.cheque_cpp p periods pay deducted ⦃ r =>
      r.val = (payroll p).chequeCpp periods.val pay.val deducted.val ⦄ := by
  unfold taxes.payroll.cheque_cpp
  step with payroll_period_exemption_spec p periods as ⟨e, e_eq⟩
  step as ⟨over, over_eq⟩
  have over_le : over.val ≤ big := by omega
  split
  · rename_i zero
    have zero' : over.val = 0 := by rw [zero]; rfl
    step with payroll_max_cpp_spec p ok as ⟨m, m_eq⟩
    step as ⟨i, i_eq⟩
    step as ⟨r, r_eq⟩
    simp [Canada.Payroll.chequeCpp, r_eq, i_eq, m_eq]
    left
    omega
  · rename_i nonzero
    have nz : over.val ≠ 0 := fun h => nonzero (UScalar.eq_equiv _ _ |>.mpr (by simp [h]))
    have b := ok.1.1
    have f := ok.1.2.1
    have s2 : p.base.val + p.first.val ≤ 2000000 := by omega
    step as ⟨sum, sum_eq⟩
    have mul_le : sum.val * over.val ≤ 2000000 * big := Nat.mul_le_mul (by omega) over_le
    have : sum.val * over.val ≤ U128.max := by have := le_max_of_mul mul_le; omega
    step as ⟨prod, prod_eq⟩
    step with payroll_nearest_spec prod (by rw [prod_eq]; exact le_max_of_mul mul_le) as ⟨n, n_eq⟩
    step as ⟨due, due_eq⟩
    step with payroll_max_cpp_spec p ok as ⟨m, m_eq⟩
    step as ⟨i, i_eq⟩
    step as ⟨r, r_eq⟩
    have hb : (payroll p).base.millionths = p.base.val := rate_millionths b
    have hf : (payroll p).first.millionths = p.first.val := rate_millionths f
    have nz' : ¬ (pay.val - (payroll p).periodExemption periods.val = 0) := by omega
    simp only [Canada.Payroll.chequeCpp, hb, hf, nz', r_eq, i_eq, m_eq, due_eq, n_eq, prod_eq, sum_eq,
      over_eq, e_eq]
    simp

@[step]
theorem payroll_cheque_cpp2_spec (p : taxes.canada.Payroll) (pay paid deducted : U128) (ok : PayrollSmall p)
    (payS : pay.val ≤ big) (paidS : paid.val ≤ big) :
    taxes.payroll.cheque_cpp2 p pay paid deducted ⦃ r =>
      r.val = (payroll p).chequeCpp2 pay.val paid.val deducted.val ⦄ := by
  unfold taxes.payroll.cheque_cpp2
  have sc := ok.1.2.2.1
  have : paid.val + pay.val ≤ U128.max := le_max_of_big (by omega)
  step as ⟨sum, sum_eq⟩
  step with payroll_ceiling_spec p ok as ⟨top, top_eq, top_le⟩
  step as ⟨hi, hi_eq⟩
  step as ⟨over, over_eq⟩
  have over_le : over.val ≤ 2 * big := by omega
  have mul_le : p.second.val * over.val ≤ 2000000 * big := by
    have := Nat.mul_le_mul (show p.second.val ≤ 1000000 from sc) over_le
    omega
  have : p.second.val * over.val ≤ U128.max := by have := le_max_of_mul mul_le; omega
  step as ⟨prod, prod_eq⟩
  step with payroll_nearest_spec prod (by rw [prod_eq]; exact le_max_of_mul mul_le) as ⟨n, n_eq⟩
  step with payroll_max_cpp2_spec p ok as ⟨m, m_eq⟩
  step as ⟨i, i_eq⟩
  step as ⟨r, r_eq⟩
  have hs : (payroll p).second.millionths = p.second.val := rate_millionths sc
  simp only [Canada.Payroll.chequeCpp2, hs, r_eq, i_eq, m_eq, n_eq, prod_eq, over_eq, hi_eq, top_eq, sum_eq]

@[step]
theorem payroll_cheque_ei_spec (p : taxes.canada.Payroll) (insurable deducted : U128) (ok : PayrollSmall p)
    (small : insurable.val ≤ big) :
    taxes.payroll.cheque_ei p insurable deducted ⦃ r =>
      r.val = (payroll p).chequeEi insurable.val deducted.val ⦄ := by
  unfold taxes.payroll.cheque_ei
  have e := ok.1.2.2.2
  split
  · rename_i zero
    have zero' : insurable.val = 0 := by rw [zero]; rfl
    step with payroll_max_ei_spec p ok as ⟨m, m_eq⟩
    step as ⟨i, i_eq⟩
    step as ⟨r, r_eq⟩
    simp [Canada.Payroll.chequeEi, r_eq, i_eq, m_eq, zero']
  · rename_i nonzero
    have nz : insurable.val ≠ 0 := fun h => nonzero (UScalar.eq_equiv _ _ |>.mpr (by simp [h]))
    have mul_le : p.ei.val * insurable.val ≤ 2000000 * big :=
      le_trans (Nat.mul_le_mul e small) (by omega)
    have : p.ei.val * insurable.val ≤ U128.max := by have := le_max_of_mul mul_le; omega
    step as ⟨prod, prod_eq⟩
    step with payroll_nearest_spec prod (by rw [prod_eq]; exact le_max_of_mul mul_le) as ⟨n, n_eq⟩
    step as ⟨due, due_eq⟩
    step with payroll_max_ei_spec p ok as ⟨m, m_eq⟩
    step as ⟨i, i_eq⟩
    step as ⟨r, r_eq⟩
    have he : (payroll p).ei.millionths = p.ei.val := rate_millionths e
    simp only [Canada.Payroll.chequeEi, he, nz, r_eq, i_eq, m_eq, due_eq, n_eq, prod_eq]
    simp

/-- The year's maxima are at most the ceilings they are taken at. -/
theorem payroll_maxima_le (p : taxes.canada.Payroll) (ok : PayrollSmall p) :
    (payroll p).maxCpp ≤ 4 * big ∧ (payroll p).maxCpp2 ≤ 4 * big ∧ (payroll p).maxEi ≤ big := by
  have h1 := ok.2.1
  have h2 := ok.2.2.1
  have h3 := ok.2.2.2.1
  have h4 := ok.2.2.2.2
  have c : (payroll p).ceiling ≤ 2 * big := by simp [Canada.Payroll.ceiling, payroll]; omega
  have a := tax_le (payroll p).baseCpp (payroll p).ceiling
  have b := tax_le (payroll p).enhanced (payroll p).ceiling
  have b2 := tax_le (payroll p).enhanced ((payroll p).ceiling + (payroll p).additional)
  have e := tax_le (payroll p).premium (payroll p).insurable
  have ad : (payroll p).additional ≤ big := h3
  have ins : (payroll p).insurable ≤ big := h4
  refine ⟨?_, ?_, ?_⟩
  · simp only [Canada.Payroll.maxCpp]; omega
  · simp only [Canada.Payroll.maxCpp2]; omega
  · simp only [Canada.Payroll.maxEi]; omega

@[step]
theorem payroll_pay_spec (p : taxes.canada.Payroll) (periods : U128) (s : taxes.payroll.Sofar) (amount : U128)
    (ok : PayrollSmall p) (amountS : amount.val ≤ big) (paidS : s.paid.val ≤ big) (cppS : s.cpp.val ≤ big)
    (cpp2S : s.cpp2.val ≤ big) (eiS : s.ei.val ≤ big) :
    taxes.payroll.pay p periods s amount ⦃ r =>
      sofar r = (payroll p).pay periods.val (sofar s) amount.val ⦄ := by
  unfold taxes.payroll.pay
  have ⟨m1, m2, m3⟩ := payroll_maxima_le p ok
  have : s.paid.val + amount.val ≤ U128.max := le_max_of_big (by omega)
  step as ⟨paid, paid_eq⟩
  step with payroll_cheque_cpp_spec p periods amount s.cpp ok amountS as ⟨c1, c1_eq⟩
  have l1 : c1.val ≤ 4 * big := by
    rw [c1_eq]; simp only [Canada.Payroll.chequeCpp]; omega
  have : s.cpp.val + c1.val ≤ U128.max := le_max_of_big (by omega)
  step as ⟨cpp, cpp_eq⟩
  step with payroll_cheque_cpp2_spec p amount s.paid s.cpp2 ok amountS paidS as ⟨c2, c2_eq⟩
  have l2 : c2.val ≤ 4 * big := by
    rw [c2_eq]; simp only [Canada.Payroll.chequeCpp2]; omega
  have : s.cpp2.val + c2.val ≤ U128.max := le_max_of_big (by omega)
  step as ⟨cpp2, cpp2_eq⟩
  step with payroll_cheque_ei_spec p amount s.ei ok amountS as ⟨c3, c3_eq⟩
  have l3 : c3.val ≤ big := by
    rw [c3_eq]; simp only [Canada.Payroll.chequeEi]; omega
  have : s.ei.val + c3.val ≤ U128.max := le_max_of_big (by omega)
  step as ⟨ei, ei_eq⟩
  simp [sofar, Canada.Payroll.pay, paid_eq, cpp_eq, cpp2_eq, ei_eq, c1_eq, c2_eq, c3_eq]

@[step]
theorem payroll_weekly_benefit_spec (p : taxes.canada.Payroll) (replacement annual : U128)
    (ok : PayrollSmall p) (rep : replacement.val ≤ 1000000) :
    taxes.payroll.weekly_benefit p replacement annual ⦃ r =>
      r.val = (payroll p).weeklyBenefit (rate replacement) annual.val ⦄ := by
  unfold taxes.payroll.weekly_benefit
  have ins := ok.2.2.2.2
  step as ⟨m, m_eq⟩
  have mul_le : replacement.val * m.val ≤ 1000000 * big := Nat.mul_le_mul rep (by omega)
  have : replacement.val * m.val ≤ U128.max := by
    have := le_max_of_mul (x := replacement.val * m.val) (by omega); omega
  step as ⟨prod, prod_eq⟩
  have : prod.val + 2600000000 ≤ U128.max := by
    rw [prod_eq]; rw [big_eq] at mul_le; scalar_tac
  step as ⟨sum, sum_eq⟩
  step as ⟨r, r_eq⟩
  simp only [Canada.Payroll.weeklyBenefit, rate_millionths rep, r_eq, sum_eq, prod_eq, m_eq]
  rfl

end Merrillfront.Law.RustTaxes
