module

public import Merrillfront.Law.Engine.Proof.Reading

/-!
# What the Rust Canadian return computes

`canada.rs`, read through `Reading.lean`, computes what `Law/Canada/*` says.
For each function of the translation (`taxes.canada.*`) a `@[step]` lemma
`canada_<name>_spec` gives its result as the specification's function of the
readings: a fraction's millionths, a tapered amount, a part's lowest rate,
basic amount and dividend credit; the CPP, CPP2 and EI schedules, the
credited contributions and what a person pays on wages
(`canada_contributions_spec`); an income's received amount, gross-ups and
capital; a return's enhanced contributions, adjusted and net income, OAS
recovery, exempt and taxable income, pension income, amounts, reduction, the
tax foreign tax is limited by, the foreign credit, tax before it and regular
tax, the federal credit, adjusted taxable income, the minimum amount and
minimum tax, the special credit, the federal regular tax, the carry room and
carryover, the additional tax, federal tax, BC's share, minimum and carryover,
BC tax, and the return's tax (`canada_return_tax_spec`); the foreign tax
credit's pieces (`from_property`, `over_fifteen`, `deducts`,
`non_business_income_tax`, `taxable_capital_gain`); the RRSP's new room and
deduction.

**Overflow.** Rust's `u128` is the specification's `ℕ` only while nothing
overflows. The return's lemmas assume `ReturnSmall`: every rate at most 100%
and every fraction over more than nothing (`canadaRatesOk`), every amount of
the figures and the return (each income, the RRSP deduction, the foreign
income and tax, the tax carried, each band width, basic amount and its cut,
start and width, tapered amount and start, pension and employment amount,
payroll figure, OAS threshold and minimum exemption) at most `big` (2⁵⁶), and
each fraction's terms at most 2²⁰. Everything else is derived: adjusted
income is at most fourteen times `big`, the amounts a part credits six, the
adjusted taxable income and the additional tax twelve, BC's share at most
2,001,000,000 thousandths, and so on. The smaller pieces assume only what
their own arithmetic needs, an amount at most `big` or a product that fits.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

theorem big_eq : big = 72057594037927936 := rfl

/-- A schedule's tax is at most the income. -/
theorem tax_le (s : Schedule) (income : ℕ) : s.tax income ≤ income := by
  simpa [Schedule.tax_zero] using Schedule.tax_raise s 0 income

@[step]
theorem canada_millionths_spec (f : taxes.canada.Fraction) (amount : U128) (den : 0 < f.den.val)
    (small : amount.val ≤ big) (num : f.num.val ≤ 2 ^ 20) :
    taxes.canada.millionths f amount ⦃ r => r.val = (fraction f).millionths amount.val ⦄ := by
  unfold taxes.canada.millionths
  rw [big_eq] at small
  step as ⟨a, a_eq⟩
  have : a.val * f.num.val ≤ (72057594037927936 * 1000000) * 2 ^ 20 := Nat.mul_le_mul (by omega) num
  step as ⟨b, b_eq⟩
  step as ⟨c, c_eq⟩
  simp [Canada.Fraction.millionths, fraction, c_eq, b_eq, a_eq, Nat.max_eq_left den]

theorem millionths_le (f : Canada.Fraction) (amount : ℕ) : f.millionths amount ≤ amount * 1000000 * f.num :=
  Nat.div_le_self _ _

@[step]
theorem canada_amount_at_spec (t : taxes.canada.Tapered) (income : U128) (ok : t.rate.val ≤ 1000000)
    (fits : 1000000 * income.val ≤ U128.max) :
    taxes.canada.amount_at t income ⦃ r => r.val = (tapered t).amountAt income.val ⦄ := by
  unfold taxes.canada.amount_at
  step as ⟨d, d_eq⟩
  have : t.rate.val * d.val ≤ U128.max := by
    have := Nat.mul_le_mul ok (show d.val ≤ income.val by omega); omega
  step as ⟨p, p_eq⟩
  step as ⟨r, r_eq⟩
  simp only [Canada.Tapered.amountAt, tapered, Rate.of_eq, rate_millionths ok]
  rw [r_eq, p_eq, d_eq]

@[step]
theorem canada_lowest_spec (p : taxes.canada.Part) (ok : scheduleOk p.schedule) :
    taxes.canada.lowest p ⦃ r => r.val = (part p).lowest.millionths ∧ r.val ≤ 1000000 ⦄ := by
  unfold taxes.canada.lowest
  dsimp only
  split
  · have lt : (0#usize).val < p.schedule.bands.length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨b, b_eq⟩
    obtain ⟨xs, xs_eq⟩ : ∃ xs, p.schedule.bands.val = xs := ⟨_, rfl⟩
    cases xs with
    | nil => simp [xs_eq] at lt
    | cons y rest =>
      have y_ok : y.rate.val ≤ 1000000 := ok.1 y (by simp [xs_eq])
      simp only [xs_eq] at b_eq
      simp [part, Canada.Part.lowest, schedule, xs_eq, b_eq, band, rate_millionths y_ok, y_ok]
  · have : p.schedule.bands.length = 0 := by scalar_tac
    have nil : p.schedule.bands.val = [] := by simpa using this
    simp [part, Canada.Part.lowest, schedule, nil, rate_millionths ok.2, ok.2]

@[step]
theorem canada_basic_amount_spec (p : taxes.canada.Part) (income : U128)
    (fits : p.basic_cut.val * p.basic_width.val ≤ U128.max) :
    taxes.canada.basic_amount p income ⦃ r => r.val = (part p).basicAmount income.val ⦄ := by
  unfold taxes.canada.basic_amount
  step as ⟨d, d_eq⟩
  step as ⟨m, m_eq⟩
  have : p.basic_cut.val * m.val ≤ U128.max := by
    have := Nat.mul_le_mul_left p.basic_cut.val (show m.val ≤ p.basic_width.val by omega); omega
  step as ⟨c, c_eq⟩
  step as ⟨q, q_eq⟩
  step as ⟨r, r_eq⟩
  simp only [Canada.Part.basicAmount, part]
  rw [r_eq, q_eq, c_eq, m_eq, d_eq]

@[step]
theorem canada_dividend_credit_spec (p : taxes.canada.Part) (other eligible : U128)
    (otherDen : 0 < p.other_credit.den.val) (eligibleDen : 0 < p.eligible_credit.den.val)
    (otherNum : p.other_credit.num.val ≤ 2 ^ 20) (eligibleNum : p.eligible_credit.num.val ≤ 2 ^ 20)
    (otherSmall : other.val ≤ big) (eligibleSmall : eligible.val ≤ big) :
    taxes.canada.dividend_credit p other eligible ⦃ r => r.val = (part p).dividendCredit other.val eligible.val ⦄ := by
  unfold taxes.canada.dividend_credit
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  have ha : a.val ≤ big * 1000000 * 2 ^ 20 := by
    rw [a_eq]
    exact le_trans (millionths_le _ _) (Nat.mul_le_mul (Nat.mul_le_mul_right 1000000 otherSmall) otherNum)
  have hb : b.val ≤ big * 1000000 * 2 ^ 20 := by
    rw [b_eq]
    exact le_trans (millionths_le _ _) (Nat.mul_le_mul (Nat.mul_le_mul_right 1000000 eligibleSmall) eligibleNum)
  rw [big_eq] at ha hb
  step as ⟨r, r_eq⟩
  simp only [Canada.Part.dividendCredit, part]
  rw [r_eq, a_eq, b_eq]

/-! ## CPP, CPP2 and EI -/

/-- The rate nothing. -/
theorem rate_zero : rate 0#u128 = Canada.nil := rfl

@[step]
theorem canada_contribution_spec (floor width r : U128) (ok : r.val ≤ 1000000) :
    taxes.canada.contribution floor width r ⦃ s =>
      schedule s = Canada.contribution floor.val width.val (rate r) ∧ scheduleOk s ⦄ := by
  unfold taxes.canada.contribution
  step as ⟨b1, b1_eq⟩
  step as ⟨b2, b2_eq⟩
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at b1_eq
  rw [b1_eq] at b2_eq
  refine ⟨?_, ?_, ?_⟩
  · simp [schedule, b2_eq, band, Canada.contribution, rate_zero]
  · intro b mem
    simp only [b2_eq, List.cons_append, List.nil_append, List.mem_cons] at mem
    rcases mem with rfl | rfl | nope
    · simp
    · exact ok
    · simp at nope
  · simp

@[step]
theorem canada_base_cpp_spec (p : taxes.canada.Payroll) (ok : p.base.val ≤ 1000000) :
    taxes.canada.base_cpp p ⦃ s => schedule s = (payroll p).baseCpp ∧ scheduleOk s ⦄ := by
  unfold taxes.canada.base_cpp
  step as ⟨s, s_eq, s_ok⟩
  exact ⟨s_eq, s_ok⟩

@[step]
theorem canada_premium_spec (p : taxes.canada.Payroll) (ok : p.ei.val ≤ 1000000) :
    taxes.canada.premium p ⦃ s => schedule s = (payroll p).premium ∧ scheduleOk s ⦄ := by
  unfold taxes.canada.premium
  step as ⟨s, s_eq, s_ok⟩
  exact ⟨s_eq, s_ok⟩

@[step]
theorem canada_enhanced_schedule_spec (p : taxes.canada.Payroll) (first : p.first.val ≤ 1000000)
    (second : p.second.val ≤ 1000000) :
    taxes.canada.enhanced_schedule p ⦃ s => schedule s = (payroll p).enhanced ∧ scheduleOk s ⦄ := by
  unfold taxes.canada.enhanced_schedule
  step as ⟨b1, b1_eq⟩
  step as ⟨b2, b2_eq⟩
  step as ⟨b3, b3_eq⟩
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at b1_eq
  rw [b2_eq, b1_eq] at b3_eq
  refine ⟨?_, ?_, ?_⟩
  · simp [schedule, b3_eq, band, Canada.Payroll.enhanced, payroll, rate_zero]
  · intro b mem
    simp only [b3_eq, List.cons_append, List.nil_append, List.mem_cons] at mem
    rcases mem with rfl | rfl | rfl | nope
    · simp
    · exact first
    · exact second
    · simp at nope
  · simp

/-- Every payroll rate is at most 100%. -/
def payrollOk (p : taxes.canada.Payroll) : Prop :=
  p.base.val ≤ 1000000 ∧ p.first.val ≤ 1000000 ∧ p.second.val ≤ 1000000 ∧ p.ei.val ≤ 1000000

@[step]
theorem canada_credited_spec (p : taxes.canada.Payroll) (wages topUp : U128) (ok : payrollOk p)
    (fits : 1000000 * wages.val ≤ U128.max) :
    taxes.canada.credited p wages topUp ⦃ r => r.val = (payroll p).credited wages.val topUp.val ⦄ := by
  unfold taxes.canada.credited
  split
  · have zero : wages.val = 0 := by scalar_tac
    simp [Canada.Payroll.credited, zero, Schedule.tax_zero]
  step as ⟨above, h⟩
  step as ⟨cpp, hc⟩
  have base := Nat.mul_le_mul ok.1 (show cpp.val ≤ wages.val by omega)
  step as ⟨a, ha⟩
  step as ⟨insured, insured_eq⟩
  step as ⟨ei, hi⟩
  have premium := Nat.mul_le_mul ok.2.2.2 (show ei.val ≤ wages.val by omega)
  step as ⟨b, hb⟩
  step as ⟨total, ht⟩
  simp [ht, ha, hb, hi, insured_eq, hc, h, Canada.Payroll.credited, Canada.Payroll.baseCpp,
    Canada.Payroll.premium, Canada.contribution, Schedule.tax, Schedule.owed,
    Canada.nil, payroll, rate, min_eq_left ok.1, min_eq_left ok.2.2.2]

/-- **What a person pays on wages**: CPP, CPP2 and EI. -/
@[step]
theorem canada_contributions_spec (p : taxes.canada.Payroll) (wages topUp : U128) (ok : payrollOk p)
    (fits : 1000000 * wages.val ≤ U128.max) :
    taxes.canada.contributions p wages topUp ⦃ r =>
      r.val = (payroll p).baseCpp.tax wages.val + (payroll p).enhanced.tax wages.val +
        (payroll p).premium.tax (wages.val - topUp.val) ⦄ := by
  unfold taxes.canada.contributions
  split
  · have zero : wages.val = 0 := by scalar_tac
    simp [zero, Schedule.tax_zero]
  step with canada_base_cpp_spec p ok.1 as ⟨s, s_eq, s_ok⟩
  step as ⟨a, a_eq⟩
  step with canada_enhanced_schedule_spec p ok.2.1 ok.2.2.1 as ⟨e, e_eq, e_ok⟩
  step as ⟨b, b_eq⟩
  have := tax_le (schedule s) wages.val
  have := tax_le (schedule e) wages.val
  step as ⟨c, c_eq⟩
  step with canada_premium_spec p ok.2.2.2 as ⟨t, t_eq, t_ok⟩
  step as ⟨insured, insured_eq⟩
  have : 1000000 * insured.val ≤ U128.max := by omega
  step as ⟨d, d_eq⟩
  have := tax_le (schedule t) insured.val
  step as ⟨r, r_eq⟩
  rw [r_eq, c_eq, a_eq, b_eq, d_eq, s_eq, e_eq, t_eq, insured_eq]

/-! ## The foreign tax credit's pieces, registered plans -/

theorem fifteen_val : taxes.canada.FIFTEEN.val = 150000 := by
  unfold taxes.canada.FIFTEEN; rfl

theorem minimum_rate_val : taxes.canada.MINIMUM_RATE.val = 205000 := by
  unfold taxes.canada.MINIMUM_RATE; rfl

@[step]
theorem canada_taxable_capital_gain_spec (gain : U128) :
    taxes.canada.taxable_capital_gain gain ⦃ r => r.val = Canada.taxableCapitalGain gain.val ⦄ := by
  unfold taxes.canada.taxable_capital_gain
  step as ⟨r, r_eq⟩
  simp [Canada.taxableCapitalGain, r_eq]

@[step]
theorem canada_from_property_spec (k : taxes.Kind) :
    taxes.canada.from_property k ⦃ b => b = Canada.fromProperty (kind k) ⦄ := by
  cases k <;> simp [taxes.canada.from_property, Canada.fromProperty, kind]

@[step]
theorem canada_over_fifteen_spec (k : taxes.Kind) (income paid : U128) (small : income.val ≤ big) :
    taxes.canada.over_fifteen k income paid ⦃ r => r.val = Canada.overFifteen (kind k) income.val paid.val ⦄ := by
  unfold taxes.canada.over_fifteen
  step as ⟨b, b_eq⟩
  split
  · rename_i yes
    have := big_eq
    have : taxes.canada.FIFTEEN.val * income.val ≤ U128.max := by rw [fifteen_val]; scalar_tac
    step as ⟨f, f_eq⟩
    step as ⟨r, r_eq⟩
    simp only [Canada.overFifteen, ← b_eq, yes, ↓reduceIte, Rate.of_eq]
    rw [r_eq, f_eq, fifteen_val]
    rfl
  · rename_i no
    simp only [WP.spec_ok, Canada.overFifteen, ← b_eq, no]
    rfl

@[step]
theorem canada_deducts_spec (k : taxes.Kind) (income paid claim : U128) (small : income.val ≤ big) :
    taxes.canada.deducts k income paid claim ⦃ r =>
      r.val = Canada.deducts (kind k) income.val paid.val claim.val ⦄ := by
  unfold taxes.canada.deducts
  step as ⟨o, o_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, d_eq, o_eq]
  rfl

@[step]
theorem canada_non_business_income_tax_spec (k : taxes.Kind) (income paid claim : U128) (small : income.val ≤ big) :
    taxes.canada.non_business_income_tax k income paid claim ⦃ r =>
      r.val = Canada.nonBusinessIncomeTax (kind k) income.val paid.val claim.val ⦄ := by
  unfold taxes.canada.non_business_income_tax
  step as ⟨o, o_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨c, c_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, d_eq, c_eq, o_eq]
  rfl

@[step]
theorem canada_new_room_spec (dollarLimit earned adjustment : U128) (small : earned.val ≤ big) :
    taxes.canada.new_room dollarLimit earned adjustment ⦃ r =>
      r.val = Canada.newRoom dollarLimit.val earned.val adjustment.val ⦄ := by
  unfold taxes.canada.new_room
  have := big_eq
  have : (180000#u128).val * earned.val ≤ U128.max := by scalar_tac
  step as ⟨e, e_eq⟩
  step as ⟨m, m_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, m_eq, e_eq]
  simp [Canada.newRoom, Rate.of_eq, Canada.eighteen]

@[step]
theorem canada_deduction_spec (claim premiums limit : U128) :
    taxes.canada.deduction claim premiums limit ⦃ r => r.val = Canada.deduction claim.val premiums.val limit.val ⦄ := by
  unfold taxes.canada.deduction
  step as ⟨m, m_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, m_eq]
  rfl

/-! ## The bounds the return's lemmas assume -/

/-- **A part that keeps the Rust's integers in range**: its rates at most 100%
and its fractions over more than nothing (`partOk`), every amount and band
width at most `big`, and each fraction's terms at most 2²⁰. -/
structure PartSmall (p : taxes.canada.Part) : Prop where
  ok : partOk p
  widths : ∀ b ∈ p.schedule.bands.val, b.width.val ≤ big
  basic : p.basic.val ≤ big
  basicCut : p.basic_cut.val ≤ big
  basicFrom : p.basic_from.val ≤ big
  basicWidth : p.basic_width.val ≤ big
  age : p.age.amount.val ≤ big
  ageStart : p.age.start.val ≤ big
  pension : p.pension.val ≤ big
  employment : p.employment.val ≤ big
  reduction : p.reduction.amount.val ≤ big
  reductionStart : p.reduction.start.val ≤ big
  otherNum : p.other_credit.num.val ≤ 2 ^ 20
  otherDen : p.other_credit.den.val ≤ 2 ^ 20
  eligibleNum : p.eligible_credit.num.val ≤ 2 ^ 20
  eligibleDen : p.eligible_credit.den.val ≤ 2 ^ 20

/-- **A year's figures that keep the Rust's integers in range**: every rate
valid (`canadaRatesOk`), both parts small, and every amount at most `big`. -/
structure RatesSmall (r : taxes.canada.Rates) : Prop where
  ok : canadaRatesOk r
  rrspLimit : r.rrsp_limit.val ≤ big
  federal : PartSmall r.federal
  province : PartSmall r.province
  exemption : r.payroll.exemption.val ≤ big
  contributory : r.payroll.contributory.val ≤ big
  additional : r.payroll.additional.val ≤ big
  insurable : r.payroll.insurable.val ≤ big
  oasThreshold : r.oas_threshold.val ≤ big
  minimumExemption : r.minimum_exemption.val ≤ big

/-- Every amount of an income at most `big`. -/
structure IncomeSmall (i : taxes.canada.Income) : Prop where
  employment : i.employment.val ≤ big
  pension : i.pension.val ≤ big
  arrangement : i.arrangement.val ≤ big
  cpp : i.cpp.val ≤ big
  oas : i.oas.val ≤ big
  socialSecurity : i.social_security.val ≤ big
  rrsp : i.rrsp.val ≤ big
  rrif : i.rrif.val ≤ big
  interest : i.interest.val ≤ big
  eligible : i.eligible.val ≤ big
  other : i.other.val ≤ big
  gains : i.gains.val ≤ big
  losses : i.losses.val ≤ big
  pay : i.employment.val + i.parental_ei.val ≤ big

/-- **A return and its year's figures that keep the Rust's integers in
range**: the figures small (`RatesSmall`), and every amount of the return at
most `big`. -/
structure ReturnSmall (r : taxes.canada.Rates) (x : taxes.canada.Return) : Prop where
  rates : RatesSmall r
  income : IncomeSmall x.income
  rrspDeduction : x.rrsp_deduction.val ≤ big
  foreign : x.foreign.val ≤ big
  foreignTax : x.foreign_tax.val ≤ big
  carried : x.carried.val ≤ big
  netCapitalLosses : x.net_capital_losses.val ≤ big
  gifts : x.gifts.val ≤ big
  donated : x.donated.val ≤ big

theorem RatesSmall.payrollOk {r : taxes.canada.Rates} (h : RatesSmall r) : payrollOk r.payroll :=
  ⟨h.ok.2.2.1, h.ok.2.2.2.1, h.ok.2.2.2.2.1, h.ok.2.2.2.2.2⟩

/-! ## Bounds in the specification's terms -/

section Bounds

variable (R : Canada.Rates) (X : Canada.Return)

theorem adjusted_le_income :
    Canada.Return.adjusted R X ≤ X.income.received + X.income.other + X.income.eligible + X.income.gains := by
  have := Canada.rateOf_le Canada.Income.grossUpOther X.income.other
  have := Canada.rateOf_le Canada.Income.grossUpEligible X.income.eligible
  simp only [Canada.Return.adjusted, Canada.Income.otherUp, Canada.Income.eligibleUp, Canada.Income.capital,
    Canada.taxableCapitalGain]
  omega

theorem net_le_adjusted : Canada.Return.net R X ≤ Canada.Return.adjusted R X := Nat.sub_le _ _

theorem taxable_le_adjusted : Canada.Return.taxable R X ≤ Canada.Return.adjusted R X :=
  le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (net_le_adjusted R X))

theorem amounts_le_parts (p : Canada.Part) :
    Canada.Return.amounts R X p ≤ p.basic + p.age.amount + p.pension + p.employment + 2 * X.income.employment := by
  have := Canada.Return.applicable_le X (p.basicAmount (Canada.Return.net R X))
  have := Canada.Return.applicable_le X (if X.aged then p.age.amountAt (Canada.Return.net R X) else 0)
  have : p.basicAmount (Canada.Return.net R X) ≤ p.basic := Nat.sub_le _ _
  have : (if X.aged then p.age.amountAt (Canada.Return.net R X) else 0) ≤ p.age.amount := by
    split
    · exact Canada.Tapered.amountAt_le _ _
    · exact Nat.zero_le _
  have := Nat.min_le_left p.pension (Canada.Return.pensionIncome X)
  have := Nat.min_le_left p.employment X.income.employment
  have := tax_le R.payroll.baseCpp X.income.employment
  have := tax_le R.payroll.premium (X.income.employment - X.income.topUp)
  simp only [Canada.Return.amounts, Canada.Payroll.credited]
  omega

theorem owed_div_le (p : Canada.Part) (t : ℕ) : p.owed t / 1000000 ≤ t := Nat.div_le_of_le_mul (owed_le _ _ _)

theorem otherwise_le (p : Canada.Part) : Canada.Return.otherwise R X p ≤ Canada.Return.taxable R X :=
  le_trans (Nat.div_le_div_right (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))) (owed_div_le p _)

theorem beforeForeign_le (p : Canada.Part) : Canada.Return.beforeForeign R X p ≤ Canada.Return.taxable R X :=
  le_trans (Nat.div_le_div_right (le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))))
    (owed_div_le p _)

theorem adjustedTaxable_le :
    Canada.Return.adjustedTaxable R X ≤ X.income.received + X.income.gains + X.donated := by
  have := Canada.rateOf_le Canada.Return.threeTenths X.donated
  simp only [Canada.Return.adjustedTaxable]
  omega

theorem minimumAmount_le : Canada.Return.minimumAmount R X ≤ Canada.Return.adjustedTaxable R X := by
  simp only [Canada.Return.minimumAmount]
  apply Nat.div_le_of_le_mul
  have : Canada.minimumRate.millionths = 205000 := rfl
  rw [this]
  omega

theorem specialCredit_le : Canada.Return.specialCredit R X ≤ X.foreignTax := by
  have := (credit_le (Canada.Return.otherwise R X R.federal) (Canada.Return.taxable R X) X.foreign X.foreignTax).1
  have := Nat.min_le_left (2 * X.foreignTax / 3) (Canada.minimumRate.of X.foreign)
  simp only [Canada.Return.specialCredit, Canada.Return.federalCredit, Canada.Return.foreignCredit]
  omega

theorem provincialShare_le : Canada.Return.provincialShare R ≤ 2001000000 := by
  have := R.province.lowest.le_whole
  have := R.federal.lowest.le_whole
  have := Nat.div_le_self (2000 * R.province.lowest.millionths + R.federal.lowest.millionths)
    (2 * R.federal.lowest.millionths)
  simp only [Canada.Return.provincialShare]
  omega

theorem provincialMinimum_le :
    Canada.Return.provincialMinimum R X ≤ Canada.Return.additionalTax R X * 2001000000 := by
  simp only [Canada.Return.provincialMinimum]
  split
  · exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (provincialShare_le R))
  · exact Nat.zero_le _

theorem provincialCarryover_le : Canada.Return.provincialCarryover R X ≤ X.carried * 2001000000 := by
  simp only [Canada.Return.provincialCarryover]
  exact le_trans (Nat.div_le_self _ _)
    (Nat.mul_le_mul (Nat.min_le_left _ _) (provincialShare_le R))

end Bounds

section Small

variable {r : taxes.canada.Rates} {x : taxes.canada.Return}

theorem received_small {i : taxes.canada.Income} (h : IncomeSmall i) : (canadaIncome i).received ≤ 11 * big := by
  have := h.employment; have := h.pension; have := h.arrangement; have := h.cpp; have := h.oas
  have := h.socialSecurity; have := h.rrsp; have := h.rrif; have := h.interest; have := h.eligible
  have := h.other; have := h.pay
  simp only [Canada.Income.received, canadaIncome]
  omega

theorem adjusted_small (h : ReturnSmall r x) : Canada.Return.adjusted (canadaRates r) (canadaReturn x) ≤ 14 * big := by
  have := adjusted_le_income (canadaRates r) (canadaReturn x)
  have : (canadaReturn x).income.received ≤ 11 * big := received_small h.income
  have : (canadaReturn x).income.other ≤ big := h.income.other
  have : (canadaReturn x).income.eligible ≤ big := h.income.eligible
  have : (canadaReturn x).income.gains ≤ big := h.income.gains
  omega

theorem net_small (h : ReturnSmall r x) : Canada.Return.net (canadaRates r) (canadaReturn x) ≤ 14 * big :=
  le_trans (net_le_adjusted _ _) (adjusted_small h)

theorem taxable_small (h : ReturnSmall r x) : Canada.Return.taxable (canadaRates r) (canadaReturn x) ≤ 14 * big :=
  le_trans (taxable_le_adjusted _ _) (adjusted_small h)

theorem amounts_small {p : taxes.canada.Part} (h : ReturnSmall r x) (hp : PartSmall p) :
    Canada.Return.amounts (canadaRates r) (canadaReturn x) (part p) ≤ 6 * big := by
  have := amounts_le_parts (canadaRates r) (canadaReturn x) (part p)
  have : (part p).basic ≤ big := hp.basic
  have : (part p).age.amount ≤ big := hp.age
  have : (part p).pension ≤ big := hp.pension
  have : (part p).employment ≤ big := hp.employment
  have : (canadaReturn x).income.employment ≤ big := h.income.employment
  omega

theorem adjustedTaxable_small (h : ReturnSmall r x) :
    Canada.Return.adjustedTaxable (canadaRates r) (canadaReturn x) ≤ 13 * big := by
  have := adjustedTaxable_le (canadaRates r) (canadaReturn x)
  have : (canadaReturn x).income.received ≤ 11 * big := received_small h.income
  have : (canadaReturn x).income.gains ≤ big := h.income.gains
  have : (canadaReturn x).donated ≤ big := h.donated
  omega

theorem minimumAmount_small (h : ReturnSmall r x) :
    Canada.Return.minimumAmount (canadaRates r) (canadaReturn x) ≤ 13 * big :=
  le_trans (minimumAmount_le _ _) (adjustedTaxable_small h)

theorem additionalTax_small (h : ReturnSmall r x) :
    Canada.Return.additionalTax (canadaRates r) (canadaReturn x) ≤ 13 * big := by
  have := minimumAmount_small h
  simp only [Canada.Return.additionalTax] at *
  split <;> omega

end Small

/-! ## A Canadian return -/

@[step]
theorem canada_received_spec (i : taxes.canada.Income) (h : IncomeSmall i) :
    taxes.canada.received i ⦃ r => r.val = (canadaIncome i).received ⦄ := by
  unfold taxes.canada.received
  have := big_eq
  have := h.employment; have := h.pension; have := h.arrangement; have := h.cpp; have := h.oas
  have := h.socialSecurity; have := h.rrsp; have := h.rrif; have := h.interest; have := h.eligible
  have := h.other; have := h.pay
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  step as ⟨a3, e3⟩
  step as ⟨a4, e4⟩
  step as ⟨a5, e5⟩
  step as ⟨a6, e6⟩
  step as ⟨a7, e7⟩
  step as ⟨a8, e8⟩
  step as ⟨a9, e9⟩
  step as ⟨a10, e10⟩
  step as ⟨a11, e11⟩
  rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
  rfl

@[step]
theorem canada_other_up_spec (i : taxes.canada.Income) (small : i.other.val ≤ big) :
    taxes.canada.other_up i ⦃ r => r.val = (canadaIncome i).otherUp ⦄ := by
  unfold taxes.canada.other_up
  have := big_eq
  have : (150000#u128).val * i.other.val ≤ U128.max := by scalar_tac
  step as ⟨r, r_eq⟩
  rw [r_eq]
  simp [Canada.Income.otherUp, Rate.of_eq, Canada.Income.grossUpOther, canadaIncome]

@[step]
theorem canada_eligible_up_spec (i : taxes.canada.Income) (small : i.eligible.val ≤ big) :
    taxes.canada.eligible_up i ⦃ r => r.val = (canadaIncome i).eligibleUp ⦄ := by
  unfold taxes.canada.eligible_up
  have := big_eq
  have : (380000#u128).val * i.eligible.val ≤ U128.max := by scalar_tac
  step as ⟨r, r_eq⟩
  rw [r_eq]
  simp [Canada.Income.eligibleUp, Rate.of_eq, Canada.Income.grossUpEligible, canadaIncome]

@[step]
theorem canada_capital_spec (i : taxes.canada.Income) :
    taxes.canada.capital i ⦃ r => r.val = (canadaIncome i).capital ⦄ := by
  unfold taxes.canada.capital
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, a_eq, b_eq]
  rfl

@[step]
theorem canada_enhanced_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (ok : payrollOk r.payroll)
    (small : x.income.employment.val ≤ big) :
    taxes.canada.enhanced r x ⦃ e => e.val = Canada.Return.enhanced (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.enhanced
  split
  · have zero : x.income.employment.val = 0 := by scalar_tac
    simp [Canada.Return.enhanced, canadaReturn, canadaIncome, zero, Schedule.tax_zero]
  step as ⟨above, ha⟩
  step as ⟨first, hf⟩
  step as ⟨rest, hr⟩
  step as ⟨second, hs⟩
  have f := Nat.mul_le_mul ok.2.1 (show first.val ≤ big by omega)
  have s := Nat.mul_le_mul ok.2.2.1 (show second.val ≤ big by omega)
  rw [big_eq] at f s
  step as ⟨a, he⟩
  step as ⟨b, hb⟩
  step as ⟨sum, hsum⟩
  step as ⟨deduction, hd⟩
  simp [hd, hsum, he, hb, hs, hr, hf, ha, Canada.Return.enhanced, canadaRates, canadaReturn,
    canadaIncome, Canada.Payroll.enhanced, Schedule.tax, Schedule.owed, Canada.nil,
    payroll, rate, min_eq_left ok.2.1, min_eq_left ok.2.2.1]

@[step]
theorem canada_adjusted_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.adjusted r x ⦃ a => a.val = Canada.Return.adjusted (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.adjusted
  have := big_eq
  have := received_small h.income
  have : (canadaIncome x.income).otherUp ≤ big := le_trans (Canada.rateOf_le _ _) h.income.other
  have : (canadaIncome x.income).eligibleUp ≤ big := le_trans (Canada.rateOf_le _ _) h.income.eligible
  have : (canadaIncome x.income).capital ≤ big := by
    have := h.income.gains
    simp only [Canada.Income.capital, Canada.taxableCapitalGain, canadaIncome]
    omega
  step with canada_received_spec x.income h.income as ⟨a, a_eq⟩
  step with canada_other_up_spec x.income h.income.other as ⟨b, b_eq⟩
  step as ⟨c, c_eq⟩
  step with canada_eligible_up_spec x.income h.income.eligible as ⟨d, d_eq⟩
  step as ⟨e, e_eq⟩
  step as ⟨f, f_eq⟩
  step as ⟨g, g_eq⟩
  step as ⟨k, k_eq⟩
  step with canada_enhanced_spec r x h.rates.payrollOk h.income.employment as ⟨m, m_eq⟩
  step as ⟨n, n_eq⟩
  rw [n_eq, k_eq, g_eq, e_eq, c_eq, a_eq, b_eq, d_eq, f_eq, m_eq]
  rfl

private theorem canada_recovery_from_adjusted_spec (r : taxes.canada.Rates) (x : taxes.canada.Return)
    (a : U128) (h : ReturnSmall r x)
    (a_eq : a.val = Canada.Return.adjusted (canadaRates r) (canadaReturn x)) :
    taxes.canada.recovery_from_adjusted r x a
      ⦃ due => due.val = Canada.Return.recovery (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.recovery_from_adjusted
  have := big_eq
  have := adjusted_small h
  step as ⟨b, b_eq⟩
  have : taxes.canada.FIFTEEN.val * b.val ≤ U128.max := by rw [fifteen_val]; scalar_tac
  step as ⟨c, c_eq⟩
  step as ⟨d, d_eq⟩
  rw [d_eq, c_eq, fifteen_val, b_eq, a_eq]
  rfl

private theorem canada_recovery_without_oas (r : taxes.canada.Rates) (x : taxes.canada.Return)
    (zero : x.income.oas.val = 0) : Canada.Return.recovery (canadaRates r) (canadaReturn x) = 0 := by
  simp [Canada.Return.recovery, canadaReturn, canadaIncome, zero]

@[step]
theorem canada_recovery_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.recovery r x ⦃ a => a.val = Canada.Return.recovery (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.recovery
  split
  · have zero : x.income.oas.val = 0 := by scalar_tac
    simp [canada_recovery_without_oas r x zero]
  step with canada_adjusted_spec r x h as ⟨a, a_eq⟩
  step with canada_recovery_from_adjusted_spec r x a h a_eq as ⟨due, due_eq⟩
  exact due_eq

@[step]
theorem canada_net_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.net r x ⦃ a => a.val = Canada.Return.net (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.net
  step with canada_adjusted_spec r x h as ⟨a, a_eq⟩
  split
  · have zero : x.income.oas.val = 0 := by scalar_tac
    simp [Canada.Return.net, a_eq, canada_recovery_without_oas r x zero]
  step with canada_recovery_from_adjusted_spec r x a h a_eq as ⟨b, b_eq⟩
  step as ⟨c, c_eq⟩
  rw [c_eq, a_eq, b_eq]
  rfl

@[step]
theorem canada_exempt_spec (x : taxes.canada.Return) (small : x.income.social_security.val ≤ big) :
    taxes.canada.exempt x ⦃ a => a.val = Canada.Return.exempt (canadaReturn x) ⦄ := by
  unfold taxes.canada.exempt
  have := big_eq
  have : taxes.canada.FIFTEEN.val * x.income.social_security.val ≤ U128.max := by rw [fifteen_val]; scalar_tac
  step as ⟨a, a_eq⟩
  rw [a_eq, fifteen_val]
  rfl

@[step]
theorem canada_loss_deduction_spec (x : taxes.canada.Return) :
    taxes.canada.loss_deduction x ⦃ a => a.val = (canadaReturn x).lossDeduction ⦄ := by
  unfold taxes.canada.loss_deduction
  step as ⟨c, c_eq⟩
  step as ⟨a, a_eq⟩
  rw [a_eq, c_eq]
  rfl

@[step]
theorem canada_net_capital_loss_spec (x : taxes.canada.Return) :
    taxes.canada.net_capital_loss x ⦃ a => a.val = (canadaReturn x).netCapitalLoss ⦄ := by
  unfold taxes.canada.net_capital_loss
  step as ⟨l, l_eq⟩
  step as ⟨g, g_eq⟩
  step as ⟨a, a_eq⟩
  rw [a_eq, l_eq, g_eq]
  rfl

@[step]
theorem canada_losses_out_spec (x : taxes.canada.Return) (h : x.net_capital_losses.val ≤ big)
    (hl : x.income.losses.val ≤ big) :
    taxes.canada.losses_out x ⦃ a => a.val = (canadaReturn x).lossesOut ⦄ := by
  have := big_eq
  unfold taxes.canada.losses_out
  step with canada_loss_deduction_spec x as ⟨d, d_eq⟩
  step as ⟨s, s_eq⟩
  step with canada_net_capital_loss_spec x as ⟨l, l_eq⟩
  have : s.val + l.val ≤ U128.max := by
    rw [s_eq, l_eq]; simp only [canadaReturn, Canada.Return.netCapitalLoss, canadaIncome, Canada.taxableCapitalGain]
    scalar_tac
  step as ⟨a, a_eq⟩
  rw [a_eq, s_eq, l_eq, d_eq]
  rfl

@[step]
theorem canada_taxable_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.taxable r x ⦃ a => a.val = Canada.Return.taxable (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.taxable
  step with canada_net_spec r x h as ⟨a, a_eq⟩
  step with canada_exempt_spec x h.income.socialSecurity as ⟨b, b_eq⟩
  step as ⟨c, c_eq⟩
  step with canada_loss_deduction_spec x as ⟨d, d_eq⟩
  step as ⟨e, e_eq⟩
  rw [e_eq, c_eq, a_eq, b_eq, d_eq]
  rfl

@[step]
theorem canada_pension_income_spec (x : taxes.canada.Return) (pension : x.income.pension.val ≤ big)
    (rrif : x.income.rrif.val ≤ big) :
    taxes.canada.pension_income x ⦃ a => a.val = Canada.Return.pensionIncome (canadaReturn x) ⦄ := by
  unfold taxes.canada.pension_income
  split
  · rename_i aged
    have := big_eq
    step as ⟨a, a_eq⟩
    rw [a_eq]
    simp [Canada.Return.pensionIncome, canadaReturn, canadaIncome, aged]
  · rename_i aged
    simp [Canada.Return.pensionIncome, canadaReturn, canadaIncome, aged]

theorem amounts_aged_spec (x : taxes.canada.Return) (p : taxes.canada.Part) (n : U128) (valid : p.age.rate.val ≤ 1000000)
    (fits : 1000000 * n.val ≤ U128.max) :
    (if x.aged then do
        let i2 ← taxes.canada.amount_at p.age n
        Result.ok (p, i2)
      else Result.ok (p, 0#u128)) ⦃ q => q.1 = p ∧ q.2.val = if x.aged then (tapered p.age).amountAt n.val else 0 ⦄ := by
  split
  · rename_i aged
    step as ⟨a, a_eq⟩
    simp [a_eq]
  · simp

@[step]
theorem canada_amounts_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (p : taxes.canada.Part)
    (h : ReturnSmall r x) (hp : PartSmall p) :
    taxes.canada.amounts r x p ⦃ a => a.val = Canada.Return.amounts (canadaRates r) (canadaReturn x) (part p) ⦄ := by
  unfold taxes.canada.amounts
  have := big_eq
  have := net_small h
  step with canada_net_spec r x h as ⟨n, n_eq⟩
  have : p.basic_cut.val * p.basic_width.val ≤ U128.max := by
    have := Nat.mul_le_mul hp.basicCut hp.basicWidth
    rw [big_eq] at this
    scalar_tac
  step with canada_basic_amount_spec p n this as ⟨i, i_eq⟩
  have hi : i.val ≤ big := by rw [i_eq]; exact le_trans (Nat.sub_le _ _) hp.basic
  have fits : 1000000 * n.val ≤ U128.max := by scalar_tac
  step with amounts_aged_spec x p n hp.ok.2.1 fits as ⟨p1, i1, p1_eq, i1_eq⟩
  have hq : i1.val ≤ big := by
    rw [i1_eq]
    split
    · exact le_trans (Canada.Tapered.amountAt_le _ _) hp.age
    · exact Nat.zero_le _
  subst p1_eq
  step as ⟨i2, i2_eq⟩
  step with canada_pension_income_spec x h.income.pension h.income.rrif as ⟨i3, i3_eq⟩
  step as ⟨i4, i4_eq⟩
  have := hp.pension
  step as ⟨i5, i5_eq⟩
  step as ⟨i6, i6_eq⟩
  have := hp.employment
  step as ⟨i7, i7_eq⟩
  have := h.income.employment
  have : 1000000 * x.income.employment.val ≤ U128.max := by scalar_tac
  step with canada_credited_spec r.payroll x.income.employment x.income.top_up h.rates.payrollOk this as ⟨i8, i8_eq⟩
  have : (payroll r.payroll).credited x.income.employment.val x.income.top_up.val ≤ 2 * big := by
    have := tax_le (payroll r.payroll).baseCpp x.income.employment.val
    have := tax_le (payroll r.payroll).premium (x.income.employment.val - x.income.top_up.val)
    simp only [Canada.Payroll.credited]
    omega
  step as ⟨a, a_eq⟩
  rw [a_eq, i8_eq, i7_eq, i6_eq, i5_eq, i4_eq, i3_eq, i2_eq, i1_eq, i_eq, n_eq]
  rfl

@[step]
theorem canada_reduction_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (p : taxes.canada.Part)
    (h : ReturnSmall r x) (hp : PartSmall p) :
    taxes.canada.reduction r x p ⦃ a => a.val = Canada.Return.reduction (canadaRates r) (canadaReturn x) (part p) ⦄ := by
  unfold taxes.canada.reduction
  have := big_eq
  have := net_small h
  step with canada_net_spec r x h as ⟨n, n_eq⟩
  have fits : 1000000 * n.val ≤ U128.max := by scalar_tac
  step with canada_amount_at_spec p.reduction n hp.ok.2.2.1 fits as ⟨a, a_eq⟩
  rw [a_eq, n_eq]
  rfl

theorem top_from_take_succ (p : taxes.canada.Part) (i : ℕ) (lt : i < p.schedule.bands.val.length) :
    ((p.schedule.bands.val.take (i + 1)).map (·.width.val)).sum =
      ((p.schedule.bands.val.take i).map (·.width.val)).sum + (p.schedule.bands.val[i]'lt).width.val := by
  rw [List.take_succ_eq_append_getElem lt, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

@[step]
theorem canada_top_from_spec (p : taxes.canada.Part) (hp : ∀ b ∈ p.schedule.bands.val, b.width.val ≤ big) :
    taxes.canada.top_from p ⦃ r => r.val = (part p).topFrom ⦄ := by
  have := big_eq
  unfold taxes.canada.top_from taxes.canada.top_from_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => p.schedule.bands.length - i.val)
    (inv := fun (sum, i) => i.val ≤ p.schedule.bands.length ∧
      sum.val = ((p.schedule.bands.val.take i.val).map (·.width.val)).sum ∧ sum.val ≤ i.val * 72057594037927936)
  · rintro ⟨sum, i⟩ ⟨le, sum_eq, sum_le⟩
    simp only
    unfold taxes.canada.top_from_loop.body
    dsimp only
    split
    · have lt : i.val < p.schedule.bands.length := by scalar_tac
      have lt' : i.val < p.schedule.bands.val.length := by simpa using lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨b, b_eq⟩
      have hb : b.width.val ≤ big := hp b (by rw [b_eq]; exact List.getElem_mem _)
      have : i.val < 2 ^ 64 := by
        have h1 : i.val ≤ Usize.max := by scalar_tac
        have := Usize.max_succ_eq_pow
        rcases System.Platform.numBits_eq with h | h <;> rw [h] at this <;> omega
      have : sum.val + b.width.val ≤ U128.max := by rw [U128.max_eq]; omega
      step as ⟨s1, s1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [s1_eq, sum_eq, i1_eq, top_from_take_succ p i.val lt', ← b_eq]
      · rw [s1_eq, i1_eq, Nat.add_mul, Nat.one_mul]; omega
    · have all : i.val = p.schedule.bands.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [sum_eq, all]
      simp [Canada.Part.topFrom, part, schedule, band, Function.comp_def]
  · simp

@[step]
theorem canada_total_gifts_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.total_gifts r x ⦃ a => a.val = Canada.Return.totalGifts (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.total_gifts
  have := big_eq
  have := net_small h
  step with canada_net_spec r x h as ⟨n, n_eq⟩
  have : (750000#u128).val * n.val ≤ U128.max := by scalar_tac
  step with rate_of_spec _ _ this as ⟨q, q_eq⟩
  step as ⟨a, a_eq⟩
  rw [a_eq, q_eq, n_eq]
  simp only [Canada.Return.totalGifts, Rate.of_eq, Canada.Return.threeQuarters, canadaReturn]

theorem totalGifts_small (h : ReturnSmall r x) :
    Canada.Return.totalGifts (canadaRates r) (canadaReturn x) ≤ big :=
  le_trans (Canada.Return.totalGifts_le _ _).1 h.gifts

@[step]
theorem canada_gift_credit_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (p : taxes.canada.Part)
    (h : ReturnSmall r x) (hp : PartSmall p) :
    taxes.canada.gift_credit r x p ⦃ a =>
      a.val = Canada.Return.giftCredit (canadaRates r) (canadaReturn x) (part p) ∧ a.val ≤ 1000000 * big ⦄ := by
  unfold taxes.canada.gift_credit
  split
  · have zero : x.gifts.val = 0 := by scalar_tac
    simp [Canada.Return.giftCredit, Canada.Return.totalGifts, canadaReturn, zero]
  have := big_eq
  have hg := totalGifts_small h
  have hle := Canada.Return.giftCredit_le (canadaRates r) (canadaReturn x) (part p)
  step with canada_total_gifts_spec r x h as ⟨g, g_eq⟩
  step as ⟨i, i_eq⟩
  step with canada_taxable_spec r x h as ⟨t, t_eq⟩
  step with canada_top_from_spec p hp.widths as ⟨tf, tf_eq⟩
  step as ⟨i3, i3_eq⟩
  step as ⟨top, top_eq⟩
  step with canada_lowest_spec p hp.ok.1 as ⟨l, l_eq, l_le⟩
  step as ⟨i5, i5_eq⟩
  have : l.val * i5.val ≤ U128.max := by
    have := Nat.mul_le_mul l_le (show i5.val ≤ big by omega)
    scalar_tac
  step as ⟨i6, i6_eq⟩
  have ht := hp.ok.1.2
  have : p.schedule.top.val * top.val ≤ U128.max := by
    have := Nat.mul_le_mul ht (show top.val ≤ big by omega)
    scalar_tac
  step as ⟨i7, i7_eq⟩
  have : i6.val + i7.val ≤ U128.max := by
    have := Nat.mul_le_mul ht (show top.val ≤ big by omega)
    have := Nat.mul_le_mul l_le (show i5.val ≤ big by omega)
    scalar_tac
  step as ⟨i8, i8_eq⟩
  step as ⟨i9, i9_eq⟩
  have hgr := hp.ok.2.2.2.2.2
  have : p.gift_rate.val * i9.val ≤ U128.max := by
    have := Nat.mul_le_mul hgr (show i9.val ≤ big by omega)
    scalar_tac
  step as ⟨i10, i10_eq⟩
  have : i8.val + i10.val ≤ U128.max := by
    have := Nat.mul_le_mul ht (show top.val ≤ big by omega)
    have := Nat.mul_le_mul l_le (show i5.val ≤ big by omega)
    have := Nat.mul_le_mul hgr (show i9.val ≤ big by omega)
    scalar_tac
  step as ⟨a, a_eq⟩
  have eq : a.val = Canada.Return.giftCredit (canadaRates r) (canadaReturn x) (part p) := by
    rw [a_eq, i8_eq, i10_eq, i6_eq, i7_eq, i9_eq, top_eq, i5_eq, i3_eq, i_eq, l_eq, g_eq, t_eq, tf_eq]
    simp only [Canada.Return.giftCredit, part, schedule, rate_millionths ht, rate_millionths hgr]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact le_trans hle (Nat.mul_le_mul_left _ hg)

@[step]
theorem canada_otherwise_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (p : taxes.canada.Part)
    (h : ReturnSmall r x) (hp : PartSmall p) :
    taxes.canada.otherwise r x p ⦃ a => a.val = Canada.Return.otherwise (canadaRates r) (canadaReturn x) (part p) ⦄ := by
  unfold taxes.canada.otherwise
  have := big_eq
  have := taxable_small h
  have := amounts_small h hp
  step with canada_taxable_spec r x h as ⟨t, t_eq⟩
  have : 1000000 * t.val ≤ U128.max := by scalar_tac
  step with owed_all_spec p.schedule t hp.ok.1 this as ⟨o, o_eq⟩
  step with canada_lowest_spec p hp.ok.1 as ⟨l, l_eq, l_le⟩
  step with canada_amounts_spec r x p h hp as ⟨a, a_eq⟩
  have : l.val * a.val ≤ U128.max := by
    have := Nat.mul_le_mul l_le (show a.val ≤ 6 * big by omega)
    scalar_tac
  step as ⟨m, m_eq⟩
  step as ⟨s, s_eq⟩
  step with canada_gift_credit_spec r x p h hp as ⟨gc, gc_eq, _gc_le⟩
  step as ⟨s2, s2_eq⟩
  step as ⟨d, d_eq⟩
  rw [d_eq, s2_eq, s_eq, m_eq, o_eq, l_eq, a_eq, t_eq, gc_eq]
  rfl

/-- What the credit's product needs: the tax limited times the foreign
income, both at most the taxable income. -/
theorem credit_fits {o t f : ℕ} (ho : o ≤ 14 * big) (ht : t ≤ 14 * big) : o * min f t ≤ U128.max := by
  have := Nat.mul_le_mul ho (le_trans (Nat.min_le_right f t) ht)
  rw [big_eq] at this
  scalar_tac

@[step]
theorem canada_foreign_credit_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (p : taxes.canada.Part)
    (paid : U128) (h : ReturnSmall r x) (hp : PartSmall p) :
    taxes.canada.foreign_credit r x p paid ⦃ a =>
      a.val = Canada.Return.foreignCredit (canadaRates r) (canadaReturn x) (part p) paid.val ⦄ := by
  unfold taxes.canada.foreign_credit
  split
  · have zero : paid.val = 0 := by scalar_tac
    simp [Canada.Return.foreignCredit, credit, zero]
  split
  · have zero : x.foreign.val = 0 := by scalar_tac
    simp [Canada.Return.foreignCredit, credit, share, canadaReturn, zero]
  have := taxable_small h
  have := otherwise_le (canadaRates r) (canadaReturn x) (part p)
  step with canada_otherwise_spec r x p h hp as ⟨o, o_eq⟩
  step with canada_taxable_spec r x h as ⟨t, t_eq⟩
  have : o.val * min x.foreign.val t.val ≤ U128.max := credit_fits (by omega) (by omega)
  step as ⟨c, c_eq⟩
  rw [c_eq, o_eq, t_eq]
  rfl

@[step]
theorem canada_regular_tax_spec (p : taxes.canada.Part) (t a gifts dividends : U128)
    (ok : scheduleOk p.schedule) (taxFits : 1000000 * t.val ≤ U128.max)
    (creditFits : 1000000 * a.val ≤ U128.max) :
    taxes.canada.regular_tax p t a gifts dividends ⦃ r =>
      r.val = ((part p).owed t.val - (part p).lowest.millionths * a.val - gifts.val - dividends.val) /
        1000000 ⦄ := by
  unfold taxes.canada.regular_tax
  step with owed_all_spec p.schedule t ok taxFits as ⟨o, o_eq⟩
  step with canada_lowest_spec p ok as ⟨l, l_eq, l_le⟩
  have : l.val * a.val ≤ U128.max := le_trans (Nat.mul_le_mul_right _ l_le) creditFits
  step as ⟨m, m_eq⟩
  step as ⟨s, s_eq⟩
  step as ⟨g, g_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, d_eq, g_eq, s_eq, m_eq, l_eq, o_eq]
  rfl

@[step]
theorem canada_before_foreign_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (p : taxes.canada.Part)
    (h : ReturnSmall r x) (hp : PartSmall p) :
    taxes.canada.before_foreign r x p ⦃ a =>
      a.val = Canada.Return.beforeForeign (canadaRates r) (canadaReturn x) (part p) ⦄ := by
  unfold taxes.canada.before_foreign
  have := big_eq
  have := taxable_small h
  have := amounts_small h hp
  step with canada_taxable_spec r x h as ⟨t, t_eq⟩
  step with canada_amounts_spec r x p h hp as ⟨a, a_eq⟩
  step with canada_gift_credit_spec r x p h hp as ⟨gc, gc_eq, _gc_le⟩
  step with canada_other_up_spec x.income h.income.other as ⟨u, u_eq⟩
  step with canada_eligible_up_spec x.income h.income.eligible as ⟨e, e_eq⟩
  have hu : u.val ≤ big := by rw [u_eq]; exact le_trans (Canada.rateOf_le _ _) h.income.other
  have he : e.val ≤ big := by rw [e_eq]; exact le_trans (Canada.rateOf_le _ _) h.income.eligible
  step with canada_dividend_credit_spec p u e hp.ok.2.2.2.1 hp.ok.2.2.2.2.1 hp.otherNum hp.eligibleNum hu he
    as ⟨c, c_eq⟩
  have tFits : 1000000 * t.val ≤ U128.max := by scalar_tac
  have aFits : 1000000 * a.val ≤ U128.max := by scalar_tac
  step with canada_regular_tax_spec p t a gc c hp.ok.1 tFits aFits as ⟨d, d_eq⟩
  rw [d_eq, a_eq, t_eq, c_eq, u_eq, e_eq, gc_eq]
  rfl

@[step]
theorem canada_regular_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (p : taxes.canada.Part)
    (paid : U128) (h : ReturnSmall r x) (hp : PartSmall p) :
    taxes.canada.regular r x p paid ⦃ a =>
      a.val = Canada.Return.regular (canadaRates r) (canadaReturn x) (part p) paid.val ⦄ := by
  unfold taxes.canada.regular
  step with canada_before_foreign_spec r x p h hp as ⟨b, b_eq⟩
  step with canada_foreign_credit_spec r x p paid h hp as ⟨c, c_eq⟩
  step as ⟨d, d_eq⟩
  rw [d_eq, b_eq, c_eq]
  rfl

@[step]
theorem canada_federal_credit_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.federal_credit r x ⦃ a => a.val = Canada.Return.federalCredit (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.federal_credit
  step with canada_foreign_credit_spec r x r.federal x.foreign_tax h h.rates.federal as ⟨c, c_eq⟩
  rw [c_eq]
  rfl

@[step]
theorem canada_adjusted_taxable_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.adjusted_taxable r x ⦃ a =>
      a.val = Canada.Return.adjustedTaxable (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.adjusted_taxable
  have := big_eq
  have := received_small h.income
  have := h.income.gains
  step with canada_received_spec x.income h.income as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  have : a.val + b.val ≤ U128.max := by scalar_tac
  step as ⟨c, c_eq⟩
  have := h.donated
  have : (300000#u128).val * x.donated.val ≤ U128.max := by scalar_tac
  step with rate_of_spec _ _ this as ⟨c1, c1_eq⟩
  have : c1.val ≤ big := by
    rw [c1_eq]; omega
  have : c.val + c1.val ≤ U128.max := by scalar_tac
  step as ⟨c2, c2_eq⟩
  step as ⟨d, d_eq⟩
  step with canada_enhanced_spec r x h.rates.payrollOk h.income.employment as ⟨e, e_eq⟩
  step as ⟨f, f_eq⟩
  step as ⟨g, g_eq⟩
  step with canada_recovery_spec r x h as ⟨k, k_eq⟩
  step as ⟨m, m_eq⟩
  step with canada_exempt_spec x h.income.socialSecurity as ⟨n, n_eq⟩
  step as ⟨q, q_eq⟩
  step with canada_loss_deduction_spec x as ⟨o, o_eq⟩
  step as ⟨u, u_eq⟩
  rw [u_eq, q_eq, m_eq, g_eq, d_eq, c2_eq, c_eq, a_eq, b_eq, f_eq, e_eq, k_eq, n_eq, o_eq, c1_eq]
  simp only [Canada.Return.adjustedTaxable, canadaReturn, Rate.of_eq, Canada.Return.threeTenths]
  rfl

@[step]
theorem canada_minimum_amount_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.minimum_amount r x ⦃ a =>
      a.val = Canada.Return.minimumAmount (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.minimum_amount
  have := big_eq
  have := adjustedTaxable_small h
  have := amounts_small h h.rates.federal
  step with canada_adjusted_taxable_spec r x h as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  have : taxes.canada.MINIMUM_RATE.val * b.val ≤ U128.max := by rw [minimum_rate_val]; scalar_tac
  step as ⟨c, c_eq⟩
  step with canada_lowest_spec r.federal h.rates.federal.ok.1 as ⟨l, l_eq, l_le⟩
  step with canada_amounts_spec r x r.federal h h.rates.federal as ⟨m, m_eq⟩
  have : l.val * m.val ≤ U128.max := by
    have := Nat.mul_le_mul l_le (show m.val ≤ 6 * big by omega)
    scalar_tac
  step as ⟨n, n_eq⟩
  step as ⟨q, q_eq⟩
  step as ⟨s, s_eq⟩
  step with canada_gift_credit_spec r x r.federal h h.rates.federal as ⟨gc, gc_eq, gc_le⟩
  step as ⟨g4, g4_eq⟩
  step as ⟨g5, g5_eq⟩
  step as ⟨s2, s2_eq⟩
  step as ⟨d, d_eq⟩
  rw [d_eq, s2_eq, g5_eq, g4_eq, s_eq, c_eq, minimum_rate_val, b_eq, a_eq, q_eq, n_eq, l_eq, m_eq, gc_eq]
  rfl

@[step]
theorem canada_special_credit_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.special_credit r x ⦃ a =>
      a.val = Canada.Return.specialCredit (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.special_credit
  have := big_eq
  have := h.foreignTax
  have := h.foreign
  step with canada_federal_credit_spec r x h as ⟨f, f_eq⟩
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  have : taxes.canada.MINIMUM_RATE.val * x.foreign.val ≤ U128.max := by rw [minimum_rate_val]; scalar_tac
  step as ⟨c, c_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨e, e_eq⟩
  rw [e_eq, f_eq, d_eq, b_eq, a_eq, c_eq, minimum_rate_val]
  rfl

@[step]
theorem canada_minimum_tax_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.minimum_tax r x ⦃ a => a.val = Canada.Return.minimumTax (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.minimum_tax
  split
  · rename_i terminal
    simp [Canada.Return.minimumTax, canadaReturn, terminal]
  rename_i alive
  simp only [Canada.Return.minimumTax, show (canadaReturn x).deathYear = false from
    Bool.eq_false_iff.mpr alive, Bool.false_eq_true, ↓reduceIte]
  step with canada_minimum_amount_spec r x h as ⟨a, a_eq⟩
  step with canada_special_credit_spec r x h as ⟨b, b_eq⟩
  step as ⟨c, c_eq⟩
  rw [c_eq, a_eq, b_eq]

@[step]
theorem canada_federal_regular_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.federal_regular r x ⦃ a =>
      a.val = Canada.Return.federalRegular (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.federal_regular
  step with canada_regular_spec r x r.federal x.foreign_tax h h.rates.federal as ⟨a, a_eq⟩
  rw [a_eq]
  rfl

@[step]
theorem canada_carry_room_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.carry_room r x ⦃ a => a.val = Canada.Return.carryRoom (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.carry_room
  step with canada_before_foreign_spec r x r.federal h h.rates.federal as ⟨a, a_eq⟩
  step with canada_minimum_amount_spec r x h as ⟨b, b_eq⟩
  step as ⟨c, c_eq⟩
  rw [c_eq, a_eq, b_eq]
  rfl

@[step]
theorem canada_carryover_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.carryover r x ⦃ a => a.val = Canada.Return.carryover (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.carryover
  step with canada_carry_room_spec r x h as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  rw [b_eq, a_eq]
  rfl

@[step]
theorem canada_additional_tax_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.additional_tax r x ⦃ a =>
      a.val = Canada.Return.additionalTax (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.additional_tax
  split
  · rename_i terminal
    simp [Canada.Return.additionalTax, canadaReturn, terminal]
  rename_i alive
  simp only [Canada.Return.additionalTax, show (canadaReturn x).deathYear = false from
    Bool.eq_false_iff.mpr alive, Bool.false_eq_true, ↓reduceIte]
  have := big_eq
  have := h.foreignTax
  have : Canada.Return.specialCredit (canadaRates r) (canadaReturn x) ≤ x.foreign_tax.val :=
    specialCredit_le _ _
  step with canada_minimum_amount_spec r x h as ⟨a, a_eq⟩
  step with canada_before_foreign_spec r x r.federal h h.rates.federal as ⟨b, b_eq⟩
  step as ⟨c, c_eq⟩
  step with canada_special_credit_spec r x h as ⟨d, d_eq⟩
  step with canada_federal_credit_spec r x h as ⟨e, e_eq⟩
  step as ⟨f, f_eq⟩
  have : 2 * f.val ≤ U128.max := by scalar_tac
  step as ⟨g, g_eq⟩
  step as ⟨k, k_eq⟩
  step as ⟨m, m_eq⟩
  rw [m_eq, c_eq, a_eq, b_eq, k_eq, g_eq, f_eq, d_eq, e_eq]
  rfl

@[step]
theorem canada_federal_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.federal r x ⦃ a => a.val = Canada.Return.federal (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.federal
  step with canada_federal_regular_spec r x h as ⟨a, a_eq⟩
  step with canada_minimum_tax_spec r x h as ⟨b, b_eq⟩
  step as ⟨c, c_eq⟩
  step with canada_reduction_spec r x r.federal h h.rates.federal as ⟨d, d_eq⟩
  step as ⟨e, e_eq⟩
  step with canada_carryover_spec r x h as ⟨f, f_eq⟩
  step as ⟨g, g_eq⟩
  rw [g_eq, e_eq, c_eq, a_eq, b_eq, d_eq, f_eq]
  rfl

@[step]
theorem canada_provincial_share_spec (r : taxes.canada.Rates) (ok : canadaRatesOk r) :
    taxes.canada.provincial_share r ⦃ a => a.val = Canada.Return.provincialShare (canadaRates r) ⦄ := by
  unfold taxes.canada.provincial_share
  step with canada_lowest_spec r.province ok.2.1.1 as ⟨a, a_eq, a_le⟩
  step as ⟨b, b_eq⟩
  step with canada_lowest_spec r.federal ok.1.1 as ⟨c, c_eq, c_le⟩
  step as ⟨d, d_eq⟩
  step as ⟨e, e_eq⟩
  step as ⟨f, f_eq⟩
  rw [f_eq, d_eq, e_eq, b_eq, a_eq, c_eq]
  rfl

@[step]
theorem canada_provincial_minimum_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.provincial_minimum r x ⦃ a =>
      a.val = Canada.Return.provincialMinimum (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.provincial_minimum
  step with canada_federal_regular_spec r x h as ⟨a, a_eq⟩
  step with canada_minimum_tax_spec r x h as ⟨b, b_eq⟩
  split
  · rename_i less
    have less' : a.val < b.val := by scalar_tac
    rw [a_eq, b_eq] at less'
    have := big_eq
    have := additionalTax_small h
    have := provincialShare_le (canadaRates r)
    step with canada_additional_tax_spec r x h as ⟨c, c_eq⟩
    step with canada_provincial_share_spec r h.rates.ok as ⟨s, s_eq⟩
    have : c.val * s.val ≤ U128.max := by
      have := Nat.mul_le_mul (show c.val ≤ 13 * big by omega) (show s.val ≤ 2001000000 by omega)
      scalar_tac
    step as ⟨d, d_eq⟩
    step as ⟨e, e_eq⟩
    rw [e_eq, d_eq, c_eq, s_eq]
    simp only [Canada.Return.provincialMinimum, less', ↓reduceIte]
  · rename_i more
    have more' : ¬ a.val < b.val := by scalar_tac
    rw [a_eq, b_eq] at more'
    simp only [WP.spec_ok, Canada.Return.provincialMinimum, more', ↓reduceIte]
    rfl

@[step]
theorem canada_provincial_carryover_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.provincial_carryover r x ⦃ a =>
      a.val = Canada.Return.provincialCarryover (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.provincial_carryover
  have := big_eq
  have := h.carried
  have : Canada.Return.carryover (canadaRates r) (canadaReturn x) ≤ x.carried.val := Nat.min_le_left _ _
  have := provincialShare_le (canadaRates r)
  step with canada_carryover_spec r x h as ⟨c, c_eq⟩
  step with canada_provincial_share_spec r h.rates.ok as ⟨s, s_eq⟩
  have : c.val * s.val ≤ U128.max := by
    have := Nat.mul_le_mul (show c.val ≤ big by omega) (show s.val ≤ 2001000000 by omega)
    scalar_tac
  step as ⟨d, d_eq⟩
  step as ⟨e, e_eq⟩
  rw [e_eq, d_eq, c_eq, s_eq]
  rfl

@[step]
theorem canada_provincial_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.provincial r x ⦃ a => a.val = Canada.Return.provincial (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.provincial
  have := big_eq
  have := taxable_small h
  have := additionalTax_small h
  have hmin := provincialMinimum_le (canadaRates r) (canadaReturn x)
  step with canada_federal_credit_spec r x h as ⟨f, f_eq⟩
  step as ⟨a, a_eq⟩
  step with canada_regular_spec r x r.province a h h.rates.province as ⟨b, b_eq⟩
  have : Canada.Return.regular (canadaRates r) (canadaReturn x) (part r.province) a.val ≤ 14 * big :=
    le_trans (Nat.sub_le _ _) (le_trans (beforeForeign_le _ _ _) (taxable_small h))
  step with canada_provincial_minimum_spec r x h as ⟨c, c_eq⟩
  have : c.val ≤ 13 * big * 2001000000 := by
    rw [c_eq]
    exact le_trans hmin (Nat.mul_le_mul_right _ (additionalTax_small h))
  step as ⟨d, d_eq⟩
  step with canada_provincial_carryover_spec r x h as ⟨e, e_eq⟩
  step as ⟨g, g_eq⟩
  step with canada_reduction_spec r x r.province h h.rates.province as ⟨k, k_eq⟩
  step as ⟨m, m_eq⟩
  rw [m_eq, g_eq, d_eq, b_eq, a_eq, f_eq, c_eq, e_eq, k_eq]
  rfl

/-- **The Rust return's tax is the specification's** (`Return.tax`), for a
return and figures whose amounts are at most `big` (`ReturnSmall`). -/
@[step]
theorem canada_return_tax_spec (r : taxes.canada.Rates) (x : taxes.canada.Return) (h : ReturnSmall r x) :
    taxes.canada.return_tax r x ⦃ a => a.val = Canada.Return.tax (canadaRates r) (canadaReturn x) ⦄ := by
  unfold taxes.canada.return_tax
  have := big_eq
  have := h.income.oas
  have hfr : Canada.Return.federalRegular (canadaRates r) (canadaReturn x) ≤ 14 * big := by
    unfold Canada.Return.federalRegular Canada.Return.regular
    exact le_trans (Nat.sub_le _ _) (le_trans (beforeForeign_le _ _ _) (taxable_small h))
  have hmt : Canada.Return.minimumTax (canadaRates r) (canadaReturn x) ≤ 13 * big :=
    le_trans (Canada.Return.minimumTax_le _ _) (minimumAmount_small h)
  have : Canada.Return.federal (canadaRates r) (canadaReturn x) ≤ 14 * big := by
    simp only [Canada.Return.federal]
    omega
  have hpr : Canada.Return.regular (canadaRates r) (canadaReturn x) (canadaRates r).province
      ((canadaReturn x).foreignTax - Canada.Return.federalCredit (canadaRates r) (canadaReturn x)) ≤ 14 * big :=
    le_trans (Nat.sub_le _ _) (le_trans (beforeForeign_le _ _ _) (taxable_small h))
  have hpm : Canada.Return.provincialMinimum (canadaRates r) (canadaReturn x) ≤ 13 * big * 2001000000 :=
    le_trans (provincialMinimum_le _ _) (Nat.mul_le_mul_right _ (additionalTax_small h))
  have : Canada.Return.provincial (canadaRates r) (canadaReturn x) ≤ 14 * big + 13 * big * 2001000000 := by
    simp only [Canada.Return.provincial]
    omega
  have : Canada.Return.recovery (canadaRates r) (canadaReturn x) ≤ x.income.oas.val := Nat.min_le_left _ _
  step with canada_federal_spec r x h as ⟨a, a_eq⟩
  step with canada_provincial_spec r x h as ⟨b, b_eq⟩
  step as ⟨c, c_eq⟩
  step with canada_recovery_spec r x h as ⟨d, d_eq⟩
  step as ⟨e, e_eq⟩
  rw [e_eq, c_eq, a_eq, b_eq, d_eq]
  rfl

end Merrillfront.Law.RustTaxes
