module

public import Merrillfront.Law.Engine.Proof.Canada
public import Merrillfront.Law.Canada.ByCountry
public import Merrillfront.Law.Canada.Estate
public import Merrillfront.Law.Canada.RRSPDeath
public import Merrillfront.Law.Canada.SelfEmployed
public import Merrillfront.Law.Canada.TerminalLoss

/-!
# Canadian assessments with explicit claim evidence

These are the translated kernels used by the separate Canadian assessment
entry points. The caller supplies established coverage, taxpayer identity,
valuation and loss history, and checks its scope before invoking the kernels.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.Canada

namespace Return

/-- Regular federal or BC tax, for a domestic return within this assessment's
scope. The base can reflect a terminal loss deduction. The CPP credit base
can include the allowable self-employment contribution. Gifts and dividends
are absent from these assessments. Tax reduction reads the return's net
income, which a taxable-income deduction does not change. -/
def domesticRegular (r : Rates) (x : Return) (p : Part)
    (taxable cppCredit : ℕ) : ℕ :=
  (p.owed taxable - p.lowest.millionths * (x.amounts r p + cppCredit)) / 1000000 -
    x.reduction r p

theorem domesticRegular_ordinary (r : Rates) (x : Return) (p : Part)
    (gifts : x.gifts = 0) (other : x.income.other = 0) (eligible : x.income.eligible = 0) :
    x.domesticRegular r p (x.taxable r) 0 = x.regular r p 0 - x.reduction r p := by
  simp [domesticRegular, regular, beforeForeign_giftless r x p gifts, foreignCredit, credit,
    Part.dividendCredit, Fraction.millionths, Income.otherUp, Income.eligibleUp, Rate.of, Schedule.tax_zero,
    other, eligible]

end Return
end Merrillfront.Law.Canada

namespace Merrillfront.Law.RustTaxes

theorem estate_tax_spec (r : taxes.canada.Rates) (x : taxes.canada.Income) (graduated : Bool)
    (ok : scheduleOk r.federal.schedule) (smallInterest : x.interest.val ≤ big)
    (smallGains : x.gains.val ≤ big) :
    taxes.canadian_claims.estate_tax r.federal x graduated ⦃ y =>
      let regime := if graduated then Canada.EstateRate.graduated else Canada.EstateRate.highest
      y.1.val = (canadaIncome x).interest + (canadaIncome x).capital ∧
      y.2.val = regime.federalBeforeCredits (canadaRates r) (canadaIncome x) ⦄ := by
  unfold taxes.canadian_claims.estate_tax
  have : (canadaIncome x).capital ≤ x.gains.val := by
    simp only [Canada.Income.capital, Canada.taxableCapitalGain, canadaIncome]
    omega
  have := big_eq
  step with canada_capital_spec x as ⟨capital, capital_eq⟩
  step as ⟨taxable, taxable_eq⟩
  cases graduated
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have fits : r.federal.schedule.top.val * taxable.val ≤ U128.max :=
      le_trans (Nat.mul_le_mul_right _ ok.2) (by scalar_tac)
    step with rate_of_spec _ _ fits as ⟨tax, tax_eq⟩
    rw [taxable_eq, capital_eq, tax_eq, taxable_eq, capital_eq]
    simp [Canada.EstateRate.federalBeforeCredits, canadaRates, part, schedule, Rate.of, Schedule.tax, Schedule.owed,
      canadaIncome, rate_millionths ok.2]
  · simp only [↓reduceIte]
    have fits : 1000000 * taxable.val ≤ U128.max := by scalar_tac
    step with tax_spec _ _ ok fits as ⟨tax, tax_eq⟩
    rw [taxable_eq, capital_eq, tax_eq, taxable_eq, capital_eq]
    exact ⟨rfl, rfl⟩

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

theorem country_credit_spec (r : Canada.Rates) (x : Canada.Return)
    (f b t income paid : U128)
    (f_eq : f.val = x.otherwise r r.federal) (b_eq : b.val = x.otherwise r r.province)
    (t_eq : t.val = x.taxable r)
    (fFits : f.val * min income.val t.val ≤ U128.max)
    (bFits : b.val * min income.val t.val ≤ U128.max) :
    taxes.canadian_claims.country_credit f b t income paid ⦃ y =>
      let row : Canada.CountryTax := ⟨income.val, paid.val⟩
      y.1.val = row.federal r x ∧ y.2.val = row.bc r x ⦄ := by
  unfold taxes.canadian_claims.country_credit
  step with credit_spec f t income paid fFits as ⟨federal, federal_eq⟩
  step as ⟨residual, residual_eq⟩
  step with credit_spec b t income residual bFits as ⟨bc, bc_eq⟩
  simp [bc_eq, residual_eq, federal_eq, f_eq, b_eq, t_eq, Canada.CountryTax.federal, Canada.CountryTax.bc]

theorem rrsp_death_spec (value interest qualifying remaining paid requested : U128)
    (included : qualifying.val ≤ paid.val) (sumFits : remaining.val + paid.val ≤ U128.max)
    (productFits : qualifying.val * min value.val (remaining.val + paid.val) ≤ U128.max) :
    taxes.canadian_claims.rrsp_death value interest qualifying remaining paid requested ⦃ y =>
      let plan : Canada.RRSPDeath := ⟨value.val, some interest.val⟩
      let claim : Canada.RRSPDeath.Claim := ⟨qualifying.val, remaining.val, paid.val, included, requested.val⟩
      y.1.val = plan.taxable claim ∧ y.2.val = plan.deduction claim ⦄ := by
  unfold taxes.canadian_claims.rrsp_death
  step as ⟨benefit, benefit_eq⟩
  step as ⟨total, total_eq⟩
  have fits : qualifying.val * min value.val total.val ≤ U128.max := by rwa [total_eq]
  step with share_spec qualifying value total fits as ⟨limit, limit_eq⟩
  step as ⟨requested, requested_eq⟩
  step as ⟨deduction, deduction_eq⟩
  step as ⟨taxable, taxable_eq⟩
  simp [taxable_eq, deduction_eq, requested_eq, limit_eq, total_eq, benefit_eq,
    Canada.RRSPDeath.taxable, Canada.RRSPDeath.deduction, Canada.RRSPDeath.benefit, Canada.RRSPDeath.limit]

theorem death_loss_deductions_spec (p f pc fc g : U128)
    (claims : Canada.DeathLossClaims) (preceding final : Canada.Return)
    (p_eq : p.val = claims.preceding) (f_eq : f.val = claims.final)
    (pc_eq : pc.val = preceding.income.capital) (fc_eq : fc.val = final.income.capital) :
    taxes.canadian_claims.death_loss_deductions p f pc fc g ⦃ y =>
      claims.deductions preceding final g.val = (⟨y.1.1.val, y.1.2.val⟩, ⟨y.2.1.val, y.2.2.val⟩) ⦄ := by
  unfold taxes.canadian_claims.death_loss_deductions
  step as ⟨capitalBefore, capitalBefore_eq⟩
  step as ⟨capitalFinal, capitalFinal_eq⟩
  step as ⟨excessBefore, excessBefore_eq⟩
  step as ⟨excessFinal, excessFinal_eq⟩
  step as ⟨otherBefore, otherBefore_eq⟩
  step as ⟨barred, barred_eq⟩
  step as ⟨otherFinal, otherFinal_eq⟩
  simp [otherFinal_eq, barred_eq, otherBefore_eq, excessBefore_eq, excessFinal_eq, capitalBefore_eq,
    capitalFinal_eq, p_eq, f_eq, pc_eq, fc_eq, Canada.DeathLossClaims.deductions]

end Merrillfront.Law.RustTaxes
