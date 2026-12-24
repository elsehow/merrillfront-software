module

public import Merrillfront.Law.Engine.Proof.Reading

/-!
# The Rust US return is the specification's

What the translated `us.rs` (`taxes.us.*` in `Extracted/Taxes.lean`) computes,
function by function, read through `Reading.lean`: each lemma says the Rust
function, run on any values, returns the reading of the specification's
function applied to the readings of its arguments. The carryover of unused
foreign tax (`Relief`, `Carried`, `Year`, `couple` and the rest) is proved
elsewhere.

Covered: what a member defers and may deduct (`catch_up_at`, `ira_at`,
`deferral_at`, `excluded_at`, `excluded_from`); a retirement distribution's
parts (`us_excluded_spec`, `us_taxable_spec`, `us_early_spec`) and their sums
over a member's distributions from the `i`th on (`taxable_from`,
`canadian_from`, `early_from`, `taxable_in_from`, `taxable_us_from`, each over
`List.drop i` of the read list, with `us_sumOf_drop_succ` to step it); what a
member's year adds to a return (`member_totals_spec`, for a member whose
qualified dividends are among the dividends and whose deferrals are among the
wages, `receivedValid`), and totals added (`us_add_spec`, `us_zero_spec`);
adjusted gross income, the standard and senior deductions, taxable income,
the regular tax, the minimum tax's base and tentative tax, the NIIT and the
additional tax; gross income by category and source, the part of a whole
each bears, the credit on the four baskets, a foreign tax's part on a basket
(`tax_on_spec`); and a return's tax in its parts (`us_owed_spec`) and its total.

The specification's functions take the year's `US.Rates`, which add to the
figures only that §1(h)'s rates rise; the lemmas hold for any rates whose
figures are the Rust figures' reading (`y'.toFigures = figures y`).
`us_owed_spec` holds for any members whose years add up to the totals the
Rust is given.

**Overflow.** Each lemma assumes bounds on what it is given, in the reading's
terms: every amount at most `big` (2⁵⁶ cents), every rate at most 100%
(`figuresOk`); a member's distributions each at most `big` and their amounts
together too (`usDistributionsWithin`); the year's figures and limits
(`usFiguresSmall`, `usLimitsSmall`) and everything a return reads
(`usTotalsWithin big`). Intermediate amounts are bounded inside. For callers
that chain, the bounds on the specification's results are exposed:
`us_agi_le` (four times the totals' bound), `us_taxableIncome_le`,
`us_regularTax_le`, `us_amti_le`, `us_amti_le_big` (five times `big`),
`us_taxableExcess_le`, `us_tentativeTax_le`, `us_benefitsIncluded_le`,
`us_grossIn_le`, `us_bears_le`, `us_owed_within` (each part of the tax), and
`us_received_totals_within`: a member's year whose amounts are at most `n`
adds at most `16 * n + 1` to each total, so two members with inputs under
2⁵⁰ stay within `big` (`usTotalsWithin.add`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-! ## Bounds -/

theorem us_big_eq : big = 72057594037927936 := rfl

/-- A product of two amounts, each a few times `big`, fits in 128 bits. -/
theorem us_fits {a b m n : ℕ} (ha : a ≤ m * big) (hb : b ≤ n * big) (hmn : m * n ≤ 32768) : a * b ≤ U128.max :=
  calc a * b ≤ (m * big) * (n * big) := Nat.mul_le_mul ha hb
    _ = (m * n) * (big * big) := by rw [Nat.mul_mul_mul_comm]
    _ ≤ 32768 * (big * big) := Nat.mul_le_mul_right _ hmn
    _ ≤ U128.max := by rw [U128.max_eq, us_big_eq]; decide

/-- A rate in millionths times an amount a few thousand times `big` fits. -/
theorem us_fits_rate {r a : ℕ} (hr : r ≤ 1000000) (ha : a ≤ 4096 * big) : r * a ≤ U128.max :=
  calc r * a ≤ 1000000 * (4096 * big) := Nat.mul_le_mul hr ha
    _ ≤ U128.max := by rw [U128.max_eq, us_big_eq]; decide

/-! ## Per source, category and filing -/

@[step]
theorem us_at_spec (x : taxes.PerSource U128) (s : taxes.Source) :
    taxes.at x s ⦃ r => r.val = amounts x (source s) ⦄ := by
  cases s <;> simp [taxes.at, amounts, perSource, source]

@[step]
theorem us_nothing_spec : taxes.nothing ⦃ r => r.us.val = 0 ∧ r.canada.val = 0 ∧ r.resourced.val = 0 ⦄ := by
  simp [taxes.nothing]

@[step]
theorem us_all_sources_spec (x : taxes.PerSource U128) (fits : x.us.val + x.canada.val + x.resourced.val ≤ U128.max) :
    taxes.all_sources x ⦃ r => r.val = x.us.val + x.canada.val + x.resourced.val ⦄ := by
  unfold taxes.all_sources
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  omega

@[simp] theorem us_amounts_us (x : taxes.PerSource U128) : amounts x .us = x.us.val := rfl
@[simp] theorem us_amounts_canada (x : taxes.PerSource U128) : amounts x .canada = x.canada.val := rfl
@[simp] theorem us_amounts_resourced (x : taxes.PerSource U128) : amounts x .resourced = x.resourced.val := rfl

theorem us_sumOf_sources (f : Source → ℕ) : US.sumOf Source.all f = f .us + f .canada + f .resourced := by
  simp [US.sumOf, Source.all, Nat.add_assoc]

@[step]
theorem filed_spec {T : Type} (x : taxes.us.PerFiling T) (f : taxes.us.Filing) :
    taxes.us.filed x f ⦃ r => r = perFiling id x (filing f) ⦄ := by
  cases f <;> simp [taxes.us.filed, perFiling, filing]

@[step]
theorem in_category_spec {T : Type} (x : taxes.us.PerCategory T) (c : taxes.us.Category) :
    taxes.us.in_category x c ⦃ r => r = perCategory id x (category c) ⦄ := by
  cases c <;> simp [taxes.us.in_category, perCategory, category]

@[step]
theorem basket_spec (x : taxes.us.PerCategory (taxes.PerSource U128)) (c : taxes.us.Category) (s : taxes.Source) :
    taxes.us.basket x c s ⦃ r => r.val = baskets x (category c) (source s) ⦄ := by
  cases c <;> cases s <;> simp [taxes.us.basket, taxes.us.in_category, taxes.at, baskets, perCategory, category,
    amounts, perSource, source]

@[step]
theorem same_category_spec (a b : taxes.us.Category) :
    taxes.us.same_category a b ⦃ r => r = decide (category a = category b) ⦄ := by
  cases a <;> cases b <;> simp [taxes.us.same_category, category]

@[step]
theorem is_separate_spec (f : taxes.us.Filing) :
    taxes.us.is_separate f ⦃ r => r = decide (filing f = .separate) ⦄ := by
  cases f <;> simp [taxes.us.is_separate, filing]

theorem us_decide_true {p : Prop} [Decidable p] {b : Bool} (e : b = decide p) (h : b = true) : p := by
  subst e; exact of_decide_eq_true h

theorem us_decide_false {p : Prop} [Decidable p] {b : Bool} (e : b = decide p) (h : ¬ b = true) : ¬ p := by
  subst e; simpa using h

/-! ## Limits -/

/-- Every limit at most `big`. -/
structure usLimitsSmall (l : taxes.us.Limits) : Prop where
  deferral : l.deferral.val ≤ big
  catchUp : l.catch_up.val ≤ big
  catchUpAt60 : l.catch_up_at60.val ≤ big
  ira : l.ira.val ≤ big
  iraCatchUp : l.ira_catch_up.val ≤ big

@[step]
theorem catch_up_at_spec (l : taxes.us.Limits) (age : U128) :
    taxes.us.catch_up_at l age ⦃ r => r.val = (limits l).catchUpAt age.val ⦄ := by
  unfold taxes.us.catch_up_at
  simp only [US.Limits.catchUpAt, limits]
  split_ifs <;> simp only [WP.spec_ok] <;> first | rfl | (exfalso; scalar_tac)

@[step]
theorem ira_at_spec (l : taxes.us.Limits) (age : U128) (small : usLimitsSmall l) :
    taxes.us.ira_at l age ⦃ r => r.val = (limits l).iraAt age.val ⦄ := by
  have := small.ira; have := small.iraCatchUp; have := us_big_eq
  unfold taxes.us.ira_at
  split
  · step as ⟨r, r_eq⟩
    have : 50 ≤ age.val := by scalar_tac
    simp [US.Limits.iraAt, limits, this, r_eq]
  · step as ⟨r, r_eq⟩
    have : ¬ 50 ≤ age.val := by scalar_tac
    simp [US.Limits.iraAt, limits, this, r_eq]

@[step]
theorem deferral_at_spec (l : taxes.us.Limits) (k : taxes.us.Deferring) (age prior : U128) (small : usLimitsSmall l) :
    taxes.us.deferral_at l k age prior ⦃ r => r.val = (limits l).deferralAt (deferring k) age.val prior.val ⦄ := by
  have := small.deferral; have := small.catchUp; have := small.catchUpAt60; have := us_big_eq
  unfold taxes.us.deferral_at
  cases k
  · simp only [deferring, US.Limits.deferralAt]
    split
    · step as ⟨r, r_eq⟩
      have : (limits l).rothCatchUp < prior.val := by simp only [limits]; scalar_tac
      simp only [this, ↓reduceIte]
      rw [r_eq]; simp [limits]
    · step as ⟨c, c_eq⟩
      have : c.val ≤ big := by
        rw [c_eq]; simp only [US.Limits.catchUpAt, limits]; split_ifs <;> omega
      step as ⟨r, r_eq⟩
      have : ¬ (limits l).rothCatchUp < prior.val := by simp only [limits]; scalar_tac
      simp only [this, ↓reduceIte]
      rw [r_eq, c_eq]; simp [limits]
  · simp [deferring, US.Limits.deferralAt, limits]

@[step]
theorem sale_at_home_spec (usPerson homeAbroad : Bool) (gain paid : U128) (small : paid.val ≤ big) :
    taxes.us.sale_at_home usPerson homeAbroad gain paid ⦃ r => r = US.saleAtHome usPerson homeAbroad gain.val paid.val ⦄ := by
  have := us_big_eq
  unfold taxes.us.sale_at_home
  cases homeAbroad <;> cases usPerson <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  · simp [US.saleAtHome]
  · simp [US.saleAtHome]
  · simp [US.saleAtHome]
  · step as ⟨p, p_eq⟩
    simp [US.saleAtHome, p_eq]

/-! ## Distributions -/

@[step]
theorem qualified_retirement_spec (p : taxes.us.Plan) :
    taxes.us.qualified_retirement p ⦃ r => r = (plan p).qualifiedRetirement ⦄ := by
  cases p <;> simp [taxes.us.qualified_retirement, plan, US.Plan.qualifiedRetirement]

@[step]
theorem applies_spec (e : taxes.us.Exception) (p : taxes.us.Plan) :
    taxes.us.applies e p ⦃ r => r = (exception e).applies (plan p) ⦄ := by
  cases e <;> cases p <;> simp [taxes.us.applies, plan, exception, US.Exception.applies]

/-- What a plan carries is at most `big`. -/
def usPlanSmall : taxes.us.Plan → Prop
  | .Employer (.Ratably after) => after.val ≤ big
  | .Employer (.Monthly cost _ months) => cost.val ≤ big ∧ months.val ≤ big
  | .Ira after => after.val ≤ big
  | _ => True

/-- A distribution's amounts are at most `big`. -/
structure usDistributionSmall (d : taxes.us.Distribution) : Prop where
  amount : d.amount.val ≤ big
  investment : d.investment.val ≤ big
  plan : usPlanSmall d.plan

@[step]
theorem us_excluded_spec (d : taxes.us.Distribution) (small : usDistributionSmall d) :
    taxes.us.excluded d ⦃ r => r.val = (distribution d).excluded ⦄ := by
  obtain ⟨p, amount, investment, e, c, s⟩ := d
  obtain ⟨ha, hi, hp⟩ := small
  have := us_big_eq
  simp only at ha hi hp
  unfold taxes.us.excluded
  cases p with
  | Employer r =>
    cases r with
    | Ratably after =>
      simp only [usPlanSmall] at hp
      simp only
      step as ⟨x, x_eq⟩
      have : amount.val * min investment.val x.val ≤ U128.max :=
        us_fits (m := 1) (n := 2) (by omega) (le_trans (Nat.min_le_right _ _) (by omega)) (by decide)
      step as ⟨y, y_eq⟩
      step as ⟨z, z_eq⟩
      simp [distribution, plan, recovery, US.Distribution.excluded, z_eq, y_eq, x_eq]
    | Monthly cost anticipated months =>
      simp only [usPlanSmall] at hp
      simp only
      step as ⟨q, q_eq⟩
      have hq : q.val ≤ cost.val := by rw [q_eq]; exact Nat.div_le_self _ _
      have : months.val * q.val ≤ U128.max := us_fits (m := 1) (n := 1) (by omega) (by omega) (by decide)
      step as ⟨x, x_eq⟩
      step as ⟨y, y_eq⟩
      step as ⟨z, z_eq⟩
      simp [distribution, plan, recovery, US.Distribution.excluded, z_eq, y_eq, x_eq, q_eq]
  | Governmental => simp [distribution, plan, US.Distribution.excluded]
  | Ira after =>
    simp only [usPlanSmall] at hp
    simp only
    step as ⟨x, x_eq⟩
    have : amount.val * min investment.val x.val ≤ U128.max :=
      us_fits (m := 1) (n := 2) (by omega) (le_trans (Nat.min_le_right _ _) (by omega)) (by decide)
    step as ⟨y, y_eq⟩
    step as ⟨z, z_eq⟩
    simp [distribution, plan, US.Distribution.excluded, z_eq, y_eq, x_eq]
  | Roth q =>
    simp only
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨z, z_eq⟩
      simp [distribution, plan, US.Distribution.excluded, z_eq]
    · simp [distribution, plan, US.Distribution.excluded]
  | Canadian value =>
    simp only
    step as ⟨x, x_eq⟩
    step as ⟨y, y_eq⟩
    step as ⟨z, z_eq⟩
    step as ⟨w, w_eq⟩
    simp [distribution, plan, US.Distribution.excluded, w_eq, z_eq, y_eq, x_eq]
  | Benefit => simp [distribution, plan, US.Distribution.excluded]

@[step]
theorem us_taxable_spec (d : taxes.us.Distribution) (small : usDistributionSmall d) :
    taxes.us.taxable d ⦃ r => r.val = (distribution d).taxable ⦄ := by
  unfold taxes.us.taxable
  step as ⟨x, x_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, x_eq]; rfl

theorem us_taxable_le (d : taxes.us.Distribution) : (distribution d).taxable ≤ d.amount.val :=
  US.Distribution.taxable_le _

@[step]
theorem us_early_spec (d : taxes.us.Distribution) (small : usDistributionSmall d) :
    taxes.us.early d ⦃ r => r.val = (distribution d).early ⦄ := by
  obtain ⟨p, amount, investment, e, c, s⟩ := d
  unfold taxes.us.early
  cases e with
  | none =>
    simp only
    step as ⟨b, b_eq⟩
    split
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step with us_taxable_spec _ small as ⟨r, r_eq⟩
      rw [r_eq]
      simp_all [US.Distribution.early, distribution]
    · simp_all [US.Distribution.early, distribution]
  | some e =>
    simp only
    step as ⟨x, x_eq⟩
    step as ⟨b, b_eq⟩
    split
    · split
      · simp_all [US.Distribution.early, distribution]
      · step with us_taxable_spec _ small as ⟨r, r_eq⟩
        rw [r_eq]
        simp_all [US.Distribution.early, distribution]
    · simp_all [US.Distribution.early, distribution]

/-! ## Income -/

/-- Each source's amount at most `n`. -/
def usSourcesWithin (n : ℕ) (x : taxes.PerSource U128) : Prop := x.us.val ≤ n ∧ x.canada.val ≤ n ∧ x.resourced.val ≤ n

theorem us_amounts_le {n : ℕ} {x : taxes.PerSource U128} (h : usSourcesWithin n x) (s : Source) : amounts x s ≤ n := by
  obtain ⟨a, b, c⟩ := h
  cases s <;> assumption

/-- Every amount of an income at most `n`. -/
structure usIncomeWithin (n : ℕ) (i : taxes.Income) : Prop where
  wages : usSourcesWithin n i.wages
  interest : usSourcesWithin n i.interest
  dividends : usSourcesWithin n i.dividends
  gains : usSourcesWithin n i.gains
  pensions : usSourcesWithin n i.pensions
  benefits : usSourcesWithin n i.benefits

theorem us_foreignIn_passive (i : taxes.Income) (s : Source) :
    US.foreignIn (income i) .passive s =
      amounts i.interest s + amounts i.dividends s + amounts i.gains s + amounts i.pensions s + amounts i.benefits s := by
  cases s <;> simp [US.foreignIn, Income.sum, Kind.all, Source.all, US.category, income] <;> omega

theorem us_foreignIn_general (i : taxes.Income) (s : Source) : US.foreignIn (income i) .general s = amounts i.wages s := by
  cases s <;> simp [US.foreignIn, Income.sum, Kind.all, Source.all, US.category, income]

theorem us_income_total (i : taxes.Income) :
    (income i).total = US.sumOf Source.all (amounts i.wages) + US.sumOf Source.all (amounts i.interest) +
      US.sumOf Source.all (amounts i.dividends) + US.sumOf Source.all (amounts i.gains) +
      US.sumOf Source.all (amounts i.pensions) + US.sumOf Source.all (amounts i.benefits) := by
  simp [Income.total, Income.sum, Kind.all, Source.all, US.sumOf, income]
  omega

@[step]
theorem foreign_in_spec (i : taxes.Income) (c : taxes.us.Category) (s : taxes.Source) (small : usIncomeWithin big i) :
    taxes.us.foreign_in i c s ⦃ r => r.val = US.foreignIn (income i) (category c) (source s) ⦄ := by
  have := us_big_eq
  have := us_amounts_le small.wages (source s)
  have := us_amounts_le small.interest (source s)
  have := us_amounts_le small.dividends (source s)
  have := us_amounts_le small.gains (source s)
  have := us_amounts_le small.pensions (source s)
  have := us_amounts_le small.benefits (source s)
  unfold taxes.us.foreign_in
  cases c
  · simp only
    step as ⟨a1, a1_eq⟩
    step as ⟨a2, a2_eq⟩
    step as ⟨b1, b1_eq⟩
    step as ⟨a3, a3_eq⟩
    step as ⟨b2, b2_eq⟩
    step as ⟨a4, a4_eq⟩
    step as ⟨b3, b3_eq⟩
    step as ⟨a5, a5_eq⟩
    step as ⟨r, r_eq⟩
    rw [category, us_foreignIn_passive]
    omega
  · simp only
    step as ⟨r, r_eq⟩
    rw [category, us_foreignIn_general, r_eq]

theorem us_foreignIn_le {n : ℕ} (i : taxes.Income) (small : usIncomeWithin n i) (c : US.Category) (s : Source) :
    US.foreignIn (income i) c s ≤ 5 * n := by
  have := us_amounts_le small.wages s
  have := us_amounts_le small.interest s
  have := us_amounts_le small.dividends s
  have := us_amounts_le small.gains s
  have := us_amounts_le small.pensions s
  have := us_amounts_le small.benefits s
  cases c
  · rw [us_foreignIn_passive]; omega
  · rw [us_foreignIn_general]; omega

@[step]
theorem us_income_total_spec (i : taxes.Income) (small : usIncomeWithin big i) :
    taxes.income_total i ⦃ r => r.val = (income i).total ⦄ := by
  have := us_big_eq
  obtain ⟨⟨w1, w2, w3⟩, ⟨n1, n2, n3⟩, ⟨d1, d2, d3⟩, ⟨g1, g2, g3⟩, ⟨p1, p2, p3⟩, ⟨b1, b2, b3⟩⟩ := small
  unfold taxes.income_total
  step as ⟨x1, x1_eq⟩
  step as ⟨x2, x2_eq⟩
  step as ⟨x3, x3_eq⟩
  step as ⟨x4, x4_eq⟩
  step as ⟨x5, x5_eq⟩
  step as ⟨x6, x6_eq⟩
  step as ⟨x7, x7_eq⟩
  step as ⟨x8, x8_eq⟩
  step as ⟨x9, x9_eq⟩
  step as ⟨x10, x10_eq⟩
  step as ⟨r, r_eq⟩
  rw [us_income_total]
  simp only [us_sumOf_sources, us_amounts_us, us_amounts_canada, us_amounts_resourced]
  omega

@[step]
theorem tax_on_spec (tax : U128) (base : taxes.Income) (c : taxes.us.Category) (s : taxes.Source)
    (small : usIncomeWithin big base) (taxSmall : tax.val ≤ 16 * big) :
    taxes.us.tax_on tax base c s ⦃ r => r.val = US.taxOn tax.val (income base) (category c) (source s) ⦄ := by
  unfold taxes.us.tax_on
  step as ⟨x, x_eq⟩
  step as ⟨w, w_eq⟩
  have := us_foreignIn_le base small (category c) (source s)
  have : tax.val * min x.val w.val ≤ U128.max :=
    us_fits (m := 16) (n := 5) taxSmall (le_trans (Nat.min_le_left _ _) (by omega)) (by decide)
  step as ⟨r, r_eq⟩
  rw [r_eq, x_eq, w_eq]; rfl

/-! ## The credit -/

/-- Each amount per category and source at most `n`. -/
def usBasketsWithin (n : ℕ) (x : taxes.us.PerCategory (taxes.PerSource U128)) : Prop :=
  usSourcesWithin n x.passive ∧ usSourcesWithin n x.general

theorem us_baskets_le {n : ℕ} {x : taxes.us.PerCategory (taxes.PerSource U128)} (h : usBasketsWithin n x)
    (c : US.Category) (s : Source) : baskets x c s ≤ n := by
  cases c
  · exact us_amounts_le h.1 s
  · exact us_amounts_le h.2 s

theorem us_credit_le (tax whole part paid : ℕ) : credit tax whole part paid ≤ paid := Nat.min_le_left _ _

theorem us_creditOn_eq (tax whole : ℕ) (foreign paid : taxes.us.PerCategory (taxes.PerSource U128)) :
    US.creditOn tax whole (baskets foreign) (baskets paid) =
      credit tax whole foreign.passive.canada.val (paid.passive.canada.val + paid.passive.us.val) +
        credit tax whole foreign.passive.resourced.val paid.passive.resourced.val +
        credit tax whole foreign.general.canada.val (paid.general.canada.val + paid.general.us.val) +
        credit tax whole foreign.general.resourced.val paid.general.resourced.val := by
  simp [US.creditOn, US.baskets, baskets, perCategory, Nat.add_assoc]

/-- The Rust credit on the baskets is the specification's, for products of the tax and each basket's part
that fit. -/
theorem credit_on_fits_spec (tax whole : U128) (foreign paid : taxes.us.PerCategory (taxes.PerSource U128))
    (fitsIn : ∀ c s, tax.val * min (baskets foreign c s) whole.val ≤ U128.max) (paidSmall : usBasketsWithin big paid) :
    taxes.us.credit_on tax whole foreign paid ⦃ r => r.val = US.creditOn tax.val whole.val (baskets foreign) (baskets paid) ⦄ := by
  have := us_big_eq
  obtain ⟨⟨p1, p2, p3⟩, ⟨g1, g2, g3⟩⟩ := paidSmall
  have fits : ∀ x ∈ [foreign.passive.canada, foreign.passive.resourced, foreign.general.canada,
      foreign.general.resourced], tax.val * min x.val whole.val ≤ U128.max := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact fitsIn .passive .canada
    · exact fitsIn .passive .resourced
    · exact fitsIn .general .canada
    · exact fitsIn .general .resourced
  unfold taxes.us.credit_on
  step as ⟨a, a_eq⟩
  have := fits foreign.passive.canada (by simp)
  step as ⟨c1, c1_eq⟩
  have := us_credit_le tax.val whole.val foreign.passive.canada.val a.val
  have := fits foreign.passive.resourced (by simp)
  step as ⟨c2, c2_eq⟩
  have := us_credit_le tax.val whole.val foreign.passive.resourced.val paid.passive.resourced.val
  step as ⟨s1, s1_eq⟩
  step as ⟨b, b_eq⟩
  have := fits foreign.general.canada (by simp)
  step as ⟨c3, c3_eq⟩
  have := us_credit_le tax.val whole.val foreign.general.canada.val b.val
  step as ⟨s2, s2_eq⟩
  have := fits foreign.general.resourced (by simp)
  step as ⟨c4, c4_eq⟩
  have := us_credit_le tax.val whole.val foreign.general.resourced.val paid.general.resourced.val
  step as ⟨r, r_eq⟩
  rw [us_creditOn_eq, ← a_eq, ← b_eq]
  omega

@[step]
theorem credit_on_spec (tax whole : U128) (foreign paid : taxes.us.PerCategory (taxes.PerSource U128))
    (taxSmall : tax.val ≤ 16 * big) (wholeSmall : whole.val ≤ 16 * big) (paidSmall : usBasketsWithin big paid) :
    taxes.us.credit_on tax whole foreign paid ⦃ r => r.val = US.creditOn tax.val whole.val (baskets foreign) (baskets paid) ⦄ :=
  credit_on_fits_spec tax whole foreign paid
    (fun _ _ => us_fits (m := 16) (n := 16) taxSmall (le_trans (Nat.min_le_right _ _) wholeSmall) (by decide)) paidSmall

/-! ## Totals -/

/-- Every amount a return reads at most `n`. -/
structure usTotalsWithin (n : ℕ) (t : US.Totals) : Prop where
  wages : t.wages ≤ n
  ordinary : t.ordinary ≤ n
  preferred : t.qualified + t.capital.gains ≤ n
  benefits : t.benefits ≤ n
  exempt : t.exempt ≤ n
  contributions : t.contributions ≤ n
  investment : t.investment ≤ n
  early : t.early ≤ n
  aged : t.aged ≤ n
  foreign : ∀ c s, t.foreign c s ≤ n
  short : t.capital.short ≤ n
  long : t.capital.long ≤ n
  cash : t.cash ≤ n
  currencyLoss : t.currencyLoss ≤ n
  preferredIn : ∀ c s, t.preferredIn c s ≤ n
  foreignLoss : t.foreignLoss ≤ n
  ownIncome : t.ownIncome ≤ n
  ownGain : t.ownGain ≤ n

theorem usTotalsWithin.mono {n m : ℕ} {t : US.Totals} (h : usTotalsWithin n t) (le : n ≤ m) : usTotalsWithin m t :=
  ⟨by have := h.wages; omega, by have := h.ordinary; omega, by have := h.preferred; omega,
    by have := h.benefits; omega, by have := h.exempt; omega, by have := h.contributions; omega,
    by have := h.investment; omega, by have := h.early; omega, by have := h.aged; omega,
    fun c s => by have := h.foreign c s; omega, by have := h.short; omega,
    by have := h.long; omega, by have := h.cash; omega,
    le_trans h.currencyLoss le, fun c s => le_trans (h.preferredIn c s) le,
    le_trans h.foreignLoss le, le_trans h.ownIncome le, le_trans h.ownGain le⟩

/-- **Added totals stay within the sum of the bounds.** -/
theorem usTotalsWithin.add {n m : ℕ} {t u : US.Totals} (ht : usTotalsWithin n t) (hu : usTotalsWithin m u) :
    usTotalsWithin (n + m) (t.add u) :=
  ⟨by have := ht.wages; have := hu.wages; simp only [US.Totals.add]; omega,
    by have := ht.ordinary; have := hu.ordinary; simp only [US.Totals.add]; omega,
    by have := ht.preferred; have := hu.preferred; simp only [US.Totals.add, US.Capital.add, US.Capital.gains] at *; omega,
    by have := ht.benefits; have := hu.benefits; simp only [US.Totals.add]; omega,
    by have := ht.exempt; have := hu.exempt; simp only [US.Totals.add]; omega,
    by have := ht.contributions; have := hu.contributions; simp only [US.Totals.add]; omega,
    by have := ht.investment; have := hu.investment; simp only [US.Totals.add]; omega,
    by have := ht.early; have := hu.early; simp only [US.Totals.add]; omega,
    by have := ht.aged; have := hu.aged; simp only [US.Totals.add]; omega,
    fun c s => by have := ht.foreign c s; have := hu.foreign c s; simp only [US.Totals.add]; omega,
    by have := ht.short; have := hu.short; simp only [US.Totals.add, US.Capital.add]; omega,
    by have := ht.long; have := hu.long; simp only [US.Totals.add, US.Capital.add]; omega,
    by have := ht.cash; have := hu.cash; simp only [US.Totals.add]; omega,
    Nat.add_le_add ht.currencyLoss hu.currencyLoss,
    fun c s => by have := ht.preferredIn c s; have := hu.preferredIn c s; simp only [US.Totals.add]; omega,
    Nat.add_le_add ht.foreignLoss hu.foreignLoss, Nat.add_le_add ht.ownIncome hu.ownIncome,
    Nat.add_le_add ht.ownGain hu.ownGain⟩

/-- The Rust facts of a totals' bound on the preferential cells. -/
theorem us_preferred_facts {n : ℕ} {t : taxes.us.Totals} (h : usTotalsWithin n (totals t)) :
    usBasketsWithin n t.preferred :=
  ⟨⟨h.preferredIn .passive .us, h.preferredIn .passive .canada, h.preferredIn .passive .resourced⟩,
    ⟨h.preferredIn .general .us, h.preferredIn .general .canada, h.preferredIn .general .resourced⟩⟩

/-- The Rust facts of a totals' bound. -/
theorem us_totals_facts {n : ℕ} {t : taxes.us.Totals} (h : usTotalsWithin n (totals t)) :
    t.wages.val ≤ n ∧ t.ordinary.val ≤ n ∧ t.qualified.val + (t.capital.long_gain.val + t.capital.short_gain.val) ≤ n ∧ t.benefits.val ≤ n ∧
      t.exempt.val ≤ n ∧ t.contributions.val ≤ n ∧ t.investment.val ≤ n ∧ t.early.val ≤ n ∧ t.aged.val ≤ n ∧
      usBasketsWithin n t.foreign :=
  ⟨h.wages, h.ordinary, h.preferred, h.benefits, h.exempt, h.contributions, h.investment, h.early, h.aged,
    ⟨⟨h.foreign .passive .us, h.foreign .passive .canada, h.foreign .passive .resourced⟩,
      ⟨h.foreign .general .us, h.foreign .general .canada, h.foreign .general .resourced⟩⟩⟩

@[step]
theorem add_sources_spec (a b : taxes.PerSource U128) (ha : usSourcesWithin big a) (hb : usSourcesWithin big b) :
    taxes.us.add_sources a b ⦃ r => ∀ s, amounts r s = amounts a s + amounts b s ⦄ := by
  have := us_big_eq
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  unfold taxes.us.add_sources
  step as ⟨x, x_eq⟩
  step as ⟨y, y_eq⟩
  step as ⟨z, z_eq⟩
  intro s
  cases s <;> simp [amounts, perSource, x_eq, y_eq, z_eq]

@[step]
theorem us_add_spec (t u : taxes.us.Totals) (ht : usTotalsWithin big (totals t)) (hu : usTotalsWithin big (totals u)) :
    taxes.us.add t u ⦃ r => totals r = (totals t).add (totals u) ⦄ := by
  have := us_big_eq
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, tp, tg⟩ := us_totals_facts ht
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, up, ug⟩ := us_totals_facts hu
  have c2 : t.capital.short.val ≤ big := ht.short
  have c3 : t.capital.long.val ≤ big := ht.long
  have d2 : u.capital.short.val ≤ big := hu.short
  have d3 : u.capital.long.val ≤ big := hu.long
  have e1 : t.cash.val ≤ big := ht.cash
  have e2 : u.cash.val ≤ big := hu.cash
  have f1 : t.currency_loss.val ≤ big := ht.currencyLoss
  have f2 : u.currency_loss.val ≤ big := hu.currencyLoss
  have g1 : t.foreign_loss.val ≤ big := ht.foreignLoss
  have g2 : u.foreign_loss.val ≤ big := hu.foreignLoss
  have h1 : t.own_income.val ≤ big := ht.ownIncome
  have h2 : u.own_income.val ≤ big := hu.ownIncome
  have i1 : t.own_gain.val ≤ big := ht.ownGain
  have i2 : u.own_gain.val ≤ big := hu.ownGain
  unfold taxes.us.add
  step as ⟨x1, x1_eq⟩
  step as ⟨x2, x2_eq⟩
  step as ⟨x3, x3_eq⟩
  step as ⟨y1, y1_eq⟩
  step as ⟨y0, y0_eq⟩
  step as ⟨y2, y2_eq⟩
  step as ⟨y3, y3_eq⟩
  step as ⟨x4, x4_eq⟩
  step as ⟨x5, x5_eq⟩
  step as ⟨x6, x6_eq⟩
  step as ⟨x7, x7_eq⟩
  step as ⟨x8, x8_eq⟩
  step as ⟨x9, x9_eq⟩
  obtain ⟨tq, tr⟩ := us_preferred_facts ht
  obtain ⟨uq, ur⟩ := us_preferred_facts hu
  step with add_sources_spec _ _ tp up as ⟨p, p_eq⟩
  step with add_sources_spec _ _ tg ug as ⟨g, g_eq⟩
  step with add_sources_spec _ _ tq uq as ⟨q, q_eq⟩
  step with add_sources_spec _ _ tr ur as ⟨r, r_eq⟩
  step as ⟨z, z_eq⟩
  step as ⟨fx, fx_eq⟩
  step as ⟨fl, fl_eq⟩
  step as ⟨oi, oi_eq⟩
  step as ⟨og, og_eq⟩
  simp only [totals, capital, US.Totals.add, US.Capital.add, US.Totals.mk.injEq, US.Capital.mk.injEq]
  refine ⟨x1_eq, x2_eq, x3_eq, ⟨y1_eq, y0_eq, y2_eq, y3_eq⟩, x4_eq, x5_eq, x6_eq, x7_eq, x8_eq, x9_eq, ?_, ?_, z_eq,
    fx_eq, fl_eq, oi_eq, og_eq⟩
  · funext c s
    cases c
    · exact p_eq s
    · exact g_eq s
  · funext c s
    cases c
    · exact q_eq s
    · exact r_eq s

@[step]
theorem us_zero_spec : taxes.us.zero ⦃ r => totals r = US.Totals.zero ⦄ := by
  unfold taxes.us.zero
  step as ⟨p, p1, p2, p3⟩
  simp only [totals, capital, US.Totals.zero, US.Totals.mk.injEq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩ <;>
  · funext c s
    cases c <;> cases s <;> simp [baskets, perCategory, amounts, perSource, p1, p2, p3]

/-! ## Capital losses -/

@[step]
theorem loss_limit_spec (f : taxes.us.Filing) : taxes.us.loss_limit f ⦃ r => r.val = US.lossLimit (filing f) ⦄ := by
  cases f <;> simp [taxes.us.loss_limit, filing, US.lossLimit]

@[step]
theorem long_taxable_spec (c : taxes.us.Capital) : taxes.us.long_taxable c ⦃ r => r.val = (capital c).netGain ⦄ := by
  unfold taxes.us.long_taxable
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, a_eq, b_eq]; rfl

@[step]
theorem short_taxable_spec (c : taxes.us.Capital) : taxes.us.short_taxable c ⦃ r => r.val = (capital c).ordinaryGain ⦄ := by
  unfold taxes.us.short_taxable
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, a_eq, b_eq]; rfl

theorem usTotalsWithin.gains {t : taxes.us.Totals} (small : usTotalsWithin big (totals t)) :
    t.capital.long_gain.val + t.capital.short_gain.val ≤ big :=
  le_trans (Nat.le_add_left _ t.qualified.val) small.preferred

@[step]
theorem capital_excess_spec (c : taxes.us.Capital) (hs : c.short.val ≤ big) (hl : c.long.val ≤ big)
    (hg : c.long_gain.val + c.short_gain.val ≤ big) :
    taxes.us.capital_excess c ⦃ r => r.val = (capital c).excess ⦄ := by
  have := us_big_eq
  unfold taxes.us.capital_excess
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, a_eq, b_eq]; rfl

@[step]
theorem absorbed_spec (c : taxes.us.Capital) (hs : c.short.val ≤ big) (hl : c.long.val ≤ big)
    (hg : c.long_gain.val + c.short_gain.val ≤ big) :
    taxes.us.absorbed c ⦃ r => r.val = (capital c).absorbed ⦄ := by
  have := us_big_eq
  unfold taxes.us.absorbed
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, a_eq, b_eq]; rfl

@[step]
theorem capital_allowed_spec (f : taxes.us.Filing) (c : taxes.us.Capital) (hs : c.short.val ≤ big)
    (hl : c.long.val ≤ big)
    (hg : c.long_gain.val + c.short_gain.val ≤ big) :
    taxes.us.capital_allowed f c ⦃ r => r.val = (capital c).allowed (filing f) ⦄ := by
  unfold taxes.us.capital_allowed
  step as ⟨l, l_eq⟩
  step with capital_excess_spec c hs hl hg as ⟨e, e_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, l_eq, e_eq]; rfl

theorem us_capitalAllowed_le (f : US.Filing) (c : US.Capital) : c.allowed f ≤ 300000 := by
  have := (c.allowed_le f).1
  cases f <;> simp only [US.lossLimit] at this <;> omega

@[step]
theorem carried_out_spec (c : taxes.us.Capital) (deemed : U128)
    (hg : c.long_gain.val + c.short_gain.val ≤ big) (hd : deemed.val ≤ 300000) :
    taxes.us.carried_out c deemed ⦃ r => losses r = (capital c).carriedOut deemed.val ⦄ := by
  have := us_big_eq
  unfold taxes.us.carried_out
  step as ⟨x, x_eq⟩
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  step as ⟨s, s_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨y, y_eq⟩
  step as ⟨e, e_eq⟩
  step as ⟨l, l_eq⟩
  simp only [losses, capital, US.Capital.carriedOut, US.Losses.mk.injEq]
  exact ⟨by rw [s_eq, a_eq, b_eq, x_eq], by rw [l_eq, d_eq, e_eq, y_eq]⟩

/-! ## Adjusted gross income -/

@[step]
theorem us_deducted_spec (t : taxes.us.Totals) : taxes.us.deducted t ⦃ r => r.val = US.deducted (totals t) ⦄ := by
  unfold taxes.us.deducted
  step as ⟨r, r_eq⟩
  rw [r_eq]; rfl

@[step]
theorem preferred_spec (t : taxes.us.Totals) (small : usTotalsWithin big (totals t)) :
    taxes.us.preferred t ⦃ r => r.val = (totals t).preferred ⦄ := by
  have := us_big_eq
  have := small.preferred
  have := U128.max_eq
  unfold taxes.us.preferred
  step as ⟨g, g_eq⟩
  have : t.qualified.val + g.val ≤ U128.max := by
    rw [g_eq]; simp only [capital, US.Capital.netGain, US.Capital.gains, totals] at *; omega
  step as ⟨r, r_eq⟩
  rw [r_eq, g_eq]; rfl

theorem us_preferred_le (t : US.Totals) : t.preferred ≤ t.qualified + t.capital.gains := by
  simp only [US.Totals.preferred, US.Capital.netGain, US.Capital.gains]; omega

@[step]
theorem before_loss_spec (t : taxes.us.Totals) (small : usTotalsWithin big (totals t)) :
    taxes.us.before_loss t ⦃ r => r.val = US.beforeLoss (totals t) ⦄ := by
  have := us_big_eq
  obtain ⟨t1, t2, -⟩ := us_totals_facts small
  have := us_preferred_le (totals t)
  have := small.preferred
  unfold taxes.us.before_loss
  step as ⟨x, x_eq⟩
  step with preferred_spec t small as ⟨p, p_eq⟩
  have : x.val + p.val ≤ U128.max := by rw [x_eq, p_eq]; simp only [totals] at *; scalar_tac
  step as ⟨y, y_eq⟩
  step as ⟨st, st_eq⟩
  have : y.val + st.val ≤ U128.max := by
    rw [y_eq, x_eq, p_eq, st_eq]
    simp only [US.Totals.preferred, US.Capital.netGain, US.Capital.ordinaryGain,
      US.Capital.gains, totals] at *
    scalar_tac
  step as ⟨z, z_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, z_eq, st_eq, y_eq, x_eq, p_eq, d_eq]; rfl

theorem us_beforeLoss_le (t : US.Totals) : US.beforeLoss t ≤ t.wages + t.ordinary + t.qualified + t.capital.gains := by
  simp only [US.beforeLoss, US.Totals.preferred, US.Capital.netGain, US.Capital.ordinaryGain, US.Capital.gains]
  omega

@[step]
theorem without_benefits_spec (f : taxes.us.Filing) (t : taxes.us.Totals) (small : usTotalsWithin big (totals t)) :
    taxes.us.without_benefits f t ⦃ r => r.val = US.withoutBenefits (filing f) (totals t) ⦄ := by
  unfold taxes.us.without_benefits
  step with before_loss_spec t small as ⟨b, b_eq⟩
  step with capital_allowed_spec f t.capital small.short small.long small.gains as ⟨a, a_eq⟩
  step as ⟨fx, fx_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, fx_eq, b_eq, a_eq]; rfl

@[step]
theorem base_amount_spec (f : taxes.us.Filing) : taxes.us.base_amount f ⦃ r => r.val = US.baseAmount (filing f) ⦄ := by
  cases f <;> simp [taxes.us.base_amount, filing, US.baseAmount]

@[step]
theorem adjusted_base_spec (f : taxes.us.Filing) :
    taxes.us.adjusted_base f ⦃ r => r.val = US.adjustedBase (filing f) ⦄ := by
  cases f <;> simp [taxes.us.adjusted_base, filing, US.adjustedBase]

@[step]
theorem inclusion_spec (base adjusted magi benefits : U128) (magiSmall : magi.val ≤ 16 * big)
    (benefitsSmall : benefits.val ≤ 16 * big) :
    taxes.us.inclusion base adjusted magi benefits ⦃ r => r.val = US.inclusion base.val adjusted.val magi.val benefits.val ⦄ := by
  have := us_big_eq
  unfold taxes.us.inclusion
  step as ⟨half, half_eq⟩
  step as ⟨i, i_eq⟩
  step as ⟨i1, i1_eq⟩
  step as ⟨i2, i2_eq⟩
  step as ⟨first, first_eq⟩
  split
  · have : magi.val + benefits.val / 2 ≤ adjusted.val := by scalar_tac
    simp only [WP.spec_ok, US.inclusion, this, ↓reduceIte]
    rw [first_eq, i2_eq, i1_eq, i_eq, half_eq]
  · have : ¬ magi.val + benefits.val / 2 ≤ adjusted.val := by scalar_tac
    step as ⟨i3, i3_eq⟩
    step as ⟨i4, i4_eq⟩
    step as ⟨i5, i5_eq⟩
    step as ⟨i6, i6_eq⟩
    step as ⟨i7, i7_eq⟩
    step as ⟨i8, i8_eq⟩
    step as ⟨i9, i9_eq⟩
    step as ⟨i10, i10_eq⟩
    step as ⟨i11, i11_eq⟩
    step as ⟨r, r_eq⟩
    simp only [US.inclusion, this, ↓reduceIte]
    rw [r_eq, i9_eq, i11_eq, i10_eq, i5_eq, i8_eq, i7_eq, i6_eq, i4_eq, i3_eq, first_eq, i2_eq, i1_eq, i_eq, half_eq]

@[step]
theorem us_included_spec (f : taxes.us.Filing) (magi benefits : U128) (magiSmall : magi.val ≤ 16 * big)
    (benefitsSmall : benefits.val ≤ 16 * big) :
    taxes.us.included f magi benefits ⦃ r => r.val = US.included (filing f) magi.val benefits.val ⦄ := by
  unfold taxes.us.included
  step as ⟨b, b_eq⟩
  step as ⟨a, a_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, b_eq, a_eq]; rfl

theorem us_withoutBenefits_le (f : US.Filing) (t : US.Totals) :
    US.withoutBenefits f t ≤ t.wages + t.ordinary + t.qualified + t.capital.gains :=
  le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (us_beforeLoss_le t))

theorem us_benefitsIncluded_le (f : US.Filing) (t : US.Totals) : US.benefitsIncluded f t ≤ t.benefits := by
  have := US.included_le f (US.withoutBenefits f t + t.exempt) t.benefits
  unfold US.benefitsIncluded
  omega

/-- **Adjusted gross income is at most four times the bound on what a return
reads.** -/
theorem us_agi_le {n : ℕ} (f : US.Filing) {t : US.Totals} (small : usTotalsWithin n t) : US.agi f t ≤ 4 * n := by
  have := us_beforeLoss_le t
  have := us_benefitsIncluded_le f t
  have := small.wages; have := small.ordinary; have := small.preferred; have := small.benefits
  unfold US.agi
  omega

@[step]
theorem benefits_included_spec (f : taxes.us.Filing) (t : taxes.us.Totals) (small : usTotalsWithin big (totals t)) :
    taxes.us.benefits_included f t ⦃ r => r.val = US.benefitsIncluded (filing f) (totals t) ⦄ := by
  have := us_big_eq
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := us_totals_facts small
  have := us_withoutBenefits_le (filing f) (totals t)
  unfold taxes.us.benefits_included
  step with without_benefits_spec f t small as ⟨w, w_eq⟩
  have : w.val ≤ 3 * big := by rw [w_eq]; simp only [totals, capital, US.Capital.gains] at this ⊢; omega
  step as ⟨m, m_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, m_eq, w_eq]; rfl

@[step]
theorem us_agi_spec (f : taxes.us.Filing) (t : taxes.us.Totals) (small : usTotalsWithin big (totals t)) :
    taxes.us.agi f t ⦃ r => r.val = US.agi (filing f) (totals t) ⦄ := by
  have := us_big_eq
  have := us_beforeLoss_le (totals t)
  have := us_benefitsIncluded_le (filing f) (totals t)
  have := small.wages; have := small.ordinary; have := small.preferred; have := small.benefits
  unfold taxes.us.agi
  step with before_loss_spec t small as ⟨b, b_eq⟩
  step with benefits_included_spec f t small as ⟨i, i_eq⟩
  have : b.val + i.val ≤ 4 * big := by rw [b_eq, i_eq]; omega
  step as ⟨s, s_eq⟩
  step with capital_allowed_spec f t.capital small.short small.long small.gains as ⟨a, a_eq⟩
  step as ⟨fx, fx_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, fx_eq, s_eq, b_eq, i_eq, a_eq]; rfl

/-! ## Gifts -/

@[step]
theorem gift_cap_spec (f : taxes.us.Filing) : taxes.us.gift_cap f ⦃ r => r.val = US.giftCap (filing f) ⦄ := by
  cases f <;> simp [taxes.us.gift_cap, filing, US.giftCap]

theorem us_charitable_le_agi (f : US.Filing) (t : US.Totals) : US.charitable f t ≤ US.agi f t := by
  have := (US.charitable_le f t).2.2
  rw [Rate.of_eq] at this
  simp only [US.pct] at this
  omega

@[step]
theorem charitable_spec (f : taxes.us.Filing) (t : taxes.us.Totals) (small : usTotalsWithin big (totals t)) :
    taxes.us.charitable f t ⦃ r => r.val = US.charitable (filing f) (totals t) ⦄ := by
  have := us_big_eq
  have := us_agi_le (filing f) small
  unfold taxes.us.charitable
  step with gift_cap_spec f as ⟨c, c_eq⟩
  step with us_agi_spec f t small as ⟨a, a_eq⟩
  have : (600000#u128).val * a.val ≤ U128.max := us_fits_rate (by simp) (by rw [a_eq]; omega)
  step with rate_of_spec _ _ this as ⟨q, q_eq⟩
  step as ⟨m, m_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, m_eq, q_eq, c_eq, a_eq]
  simp [US.charitable, totals, Rate.of_eq, US.pct]

/-! ## The year's figures -/

/-- Every amount of the year's figures at most `big`. -/
structure usFiguresSmall (y : taxes.us.Figures) : Prop where
  basic : ∀ f, (perFiling id y.basic_deduction f).val ≤ big
  aged : ∀ f, (perFiling id y.aged_deduction f).val ≤ big
  senior : y.senior.val ≤ big
  amount : ∀ f, (perFiling id y.exemption f).amount.val ≤ big
  phaseOutFrom : ∀ f, (perFiling id y.exemption f).phase_out_from.val ≤ big
  limits : usLimitsSmall y.limits

theorem us_figures_basic (y : taxes.us.Figures) (f : US.Filing) :
    (figures y).basicDeduction f = (perFiling id y.basic_deduction f).val := by cases f <;> rfl

theorem us_figures_aged (y : taxes.us.Figures) (f : US.Filing) :
    (figures y).agedDeduction f = (perFiling id y.aged_deduction f).val := by cases f <;> rfl

theorem us_figures_exemption (y : taxes.us.Figures) (f : US.Filing) :
    (figures y).exemption f = exemption (perFiling id y.exemption f) := by cases f <;> rfl

theorem us_figures_ordinary (y : taxes.us.Figures) (f : US.Filing) :
    (figures y).ordinary f = schedule (perFiling id y.ordinary f) := by cases f <;> rfl

theorem us_figures_capitalGains (y : taxes.us.Figures) (f : US.Filing) :
    (figures y).capitalGains f = schedule (perFiling id y.capital_gains f) := by cases f <;> rfl

theorem us_figures_minimum (y : taxes.us.Figures) (f : US.Filing) :
    (figures y).minimum f = schedule (perFiling id y.minimum f) := by cases f <;> rfl

theorem us_rate_eq {x : U128} {r : Rate} (h : x.val = r.millionths) : rate x = r := by
  obtain ⟨m, hm⟩ := r
  simp only at h
  simp only [rate, Rate.mk.injEq]
  omega

theorem us_rate_of_rate {x : U128} (ok : x.val ≤ 1000000) (a : ℕ) : (rate x).of a = x.val * a / 1000000 := by
  rw [Rate.of_eq, rate_millionths ok]

@[step]
theorem us_standard_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.standard y f t ⦃ r => r.val = US.standard y' (filing f) (totals t) ⦄ := by
  have := us_big_eq
  have hb := fs.basic (filing f)
  have ha := fs.aged (filing f)
  obtain ⟨-, -, -, -, -, -, -, -, t9, -⟩ := us_totals_facts small
  unfold taxes.us.standard
  step as ⟨b, b_eq⟩
  step as ⟨a, a_eq⟩
  have : t.aged.val * a.val ≤ U128.max := us_fits (m := 1) (n := 1) (by omega) (by rw [a_eq]; omega) (by decide)
  step as ⟨p, p_eq⟩
  have : p.val ≤ big * big := by rw [p_eq]; exact Nat.mul_le_mul (by omega) (by rw [a_eq]; omega)
  have : b.val + p.val ≤ U128.max := by
    rw [b_eq]; rw [us_big_eq] at this; rw [U128.max_eq]; omega
  step as ⟨r, r_eq⟩
  simp only [US.standard, hy, us_figures_basic, us_figures_aged]
  rw [r_eq, p_eq, b_eq, a_eq]; rfl

@[step]
theorem senior_from_spec (f : taxes.us.Filing) : taxes.us.senior_from f ⦃ r => r.val = US.seniorFrom (filing f) ⦄ := by
  cases f <;> simp [taxes.us.senior_from, filing, US.seniorFrom]

@[step]
theorem allowed_spec (e : taxes.us.Exemption) (r0 amti : U128) (ok : r0.val ≤ 1000000) (small : amti.val ≤ 4096 * big) :
    taxes.us.allowed e r0 amti ⦃ r => r.val = (exemption e).allowed (rate r0) amti.val ⦄ := by
  unfold taxes.us.allowed
  step as ⟨x, x_eq⟩
  have : r0.val * x.val ≤ U128.max := us_fits_rate ok (by omega)
  step as ⟨y, y_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, y_eq, x_eq, US.Exemption.allowed, us_rate_of_rate ok]; rfl

theorem us_allowed_le (e : US.Exemption) (r : Rate) (amti : ℕ) : e.allowed r amti ≤ e.amount := Nat.sub_le _ _

@[step]
theorem nil_from_spec (e : taxes.us.Exemption) (r0 : U128) (ok : r0.val ≤ 1000000) (amount : e.amount.val ≤ big)
    (from_ : e.phase_out_from.val ≤ big) :
    taxes.us.nil_from e r0 ⦃ r => r.val = (exemption e).nilFrom (rate r0) ⦄ := by
  have := us_big_eq
  unfold taxes.us.nil_from
  step as ⟨x, x_eq⟩
  step as ⟨y, y_eq⟩
  have : y.val ≤ x.val := by rw [y_eq]; exact Nat.div_le_self _ _
  step as ⟨r, r_eq⟩
  rw [r_eq, y_eq, x_eq, US.Exemption.nilFrom, rate_millionths ok]; rfl

@[step]
theorem us_separate_spec (e : taxes.us.Exemption) (r0 amti : U128) (ok : r0.val ≤ 1000000) (amount : e.amount.val ≤ big)
    (from_ : e.phase_out_from.val ≤ big) (small : amti.val ≤ 4096 * big) :
    taxes.us.separate e r0 amti ⦃ r => r.val = (exemption e).separate (rate r0) amti.val ⦄ := by
  unfold taxes.us.separate
  step as ⟨n, n_eq⟩
  step as ⟨x, x_eq⟩
  have : r0.val * x.val ≤ U128.max := us_fits_rate ok (by omega)
  step as ⟨y, y_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, y_eq, x_eq, n_eq, US.Exemption.separate, us_rate_of_rate ok]; rfl

theorem us_separate_le (e : US.Exemption) (r : Rate) (amti : ℕ) : e.separate r amti ≤ e.amount := Nat.min_le_right _ _

theorem us_rate_60000 : rate 60000#u128 = US.pct 6 := us_rate_eq (by simp [US.pct])

@[step]
theorem us_senior_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.senior y f t ⦃ r => r.val = US.senior y' (filing f) (totals t) ⦄ := by
  have := us_big_eq
  have := fs.senior
  obtain ⟨-, -, -, -, -, -, -, -, t9, -⟩ := us_totals_facts small
  have := us_agi_le (filing f) small
  unfold taxes.us.senior
  step as ⟨b, b_eq⟩
  split
  · rename_i hb
    have : filing f = .separate := by simpa [hb] using b_eq.symm
    simp [US.senior, this]
  · rename_i hb
    have hs : filing f ≠ .separate := by simpa [hb] using b_eq.symm
    step as ⟨i, i_eq⟩
    step as ⟨a, a_eq⟩
    step with allowed_spec { amount := y.senior, phase_out_from := i } 60000#u128 a (by scalar_tac)
      (by rw [a_eq]; omega) as ⟨w, w_eq⟩
    have : w.val ≤ y.senior.val := by rw [w_eq]; exact us_allowed_le _ _ _
    have : t.aged.val * w.val ≤ U128.max := us_fits (m := 1) (n := 1) (by omega) (by omega) (by decide)
    step as ⟨r, r_eq⟩
    simp only [US.senior, hs, ↓reduceIte, hy]
    rw [r_eq, w_eq, a_eq, us_rate_60000]
    simp only [exemption, i_eq]
    rfl

theorem us_taxableIncome_le (y : US.Rates) (f : US.Filing) (t : US.Totals) : US.taxableIncome y f t ≤ US.agi f t := by
  unfold US.taxableIncome; omega

@[step]
theorem taxable_income_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.taxable_income y f t ⦃ r => r.val = US.taxableIncome y' (filing f) (totals t) ⦄ := by
  unfold taxes.us.taxable_income
  step as ⟨a, a_eq⟩
  step with us_standard_spec y f t y' hy fs small as ⟨s, s_eq⟩
  step as ⟨d, d_eq⟩
  step with us_senior_spec y f t y' hy fs small as ⟨n, n_eq⟩
  step as ⟨e, e_eq⟩
  step with charitable_spec f t small as ⟨c, c_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, e_eq, d_eq, a_eq, s_eq, n_eq, c_eq]; rfl

@[step]
theorem regular_base_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.regular_base y f t ⦃ r => r.val = US.regularBase y' (filing f) (totals t) ⦄ := by
  unfold taxes.us.regular_base
  step with taxable_income_spec y f t y' hy fs small as ⟨i, i_eq⟩
  step with preferred_spec t small as ⟨p, p_eq⟩
  step as ⟨m, m_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, m_eq, i_eq, p_eq]; rfl

/-! ## Capital losses carried -/

@[step]
theorem deemed_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.deemed y f t ⦃ r => r.val = US.deemed y' (filing f) (totals t) ⦄ := by
  have := us_big_eq
  have := us_beforeLoss_le (totals t)
  have := us_benefitsIncluded_le (filing f) (totals t)
  have := small.wages; have := small.ordinary; have := small.preferred; have := small.benefits
  unfold taxes.us.deemed
  step with capital_allowed_spec f t.capital small.short small.long small.gains as ⟨a, a_eq⟩
  step with before_loss_spec t small as ⟨b, b_eq⟩
  step with benefits_included_spec f t small as ⟨i, i_eq⟩
  have : b.val + i.val ≤ 4 * big := by rw [b_eq, i_eq]; omega
  step as ⟨s, s_eq⟩
  step as ⟨fx, fx_eq⟩
  step with us_standard_spec y f t y' hy fs small as ⟨d, d_eq⟩
  step as ⟨e, e_eq⟩
  step with charitable_spec f t small as ⟨c, c_eq⟩
  step as ⟨e', e'_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, a_eq, e'_eq, e_eq, fx_eq, s_eq, b_eq, i_eq, d_eq, c_eq]; rfl

/-- **What a return carries out is the specification's**, each character at
most what it carried in and lost. -/
@[step]
theorem losses_out_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.losses_out y f t ⦃ r => losses r = US.lossesOut y' (filing f) (totals t) ∧
      r.short.val ≤ big ∧ r.long.val ≤ big ⦄ := by
  unfold taxes.us.losses_out
  step with deemed_spec y f t y' hy fs small as ⟨d, d_eq⟩
  have hd : d.val ≤ 300000 := by
    rw [d_eq, US.deemed]
    exact le_trans (min_le_left _ _) (us_capitalAllowed_le _ _)
  step with carried_out_spec t.capital d small.gains hd as ⟨r, r_eq⟩
  have hs := congrArg US.Losses.short r_eq
  have hl := congrArg US.Losses.long r_eq
  have h1 := small.short; have h2 := small.long
  simp only [losses, capital, US.Capital.carriedOut, totals] at hs hl h1 h2
  refine ⟨by rw [r_eq, d_eq]; rfl, by omega, by omega⟩

/-! ## The regular and the tentative minimum tax -/

@[step]
theorem stacked_spec (s c : taxes.schedule.Schedule) (base gain gainBase : U128) (sok : scheduleOk s)
    (cok : scheduleOk c) (hb : base.val ≤ 2048 * big) (hg : gain.val ≤ 1024 * big) (hgb : gainBase.val ≤ 1024 * big) :
    taxes.us.stacked s c base gain gainBase ⦃ r => r.val = US.stacked (schedule s) (schedule c) base.val gain.val gainBase.val ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  have := owed_le (schedule s).bands (schedule s).top base.val
  have := owed_le (schedule c).bands (schedule c).top (gainBase.val + gain.val)
  unfold taxes.us.stacked
  have : 1000000 * base.val ≤ U128.max := by omega
  step as ⟨o1, o1_eq⟩
  step as ⟨x, x_eq⟩
  have : 1000000 * x.val ≤ U128.max := by omega
  step as ⟨o2, o2_eq⟩
  have : 1000000 * gainBase.val ≤ U128.max := by omega
  step as ⟨o3, o3_eq⟩
  step as ⟨d, d_eq⟩
  have : o1.val + d.val ≤ U128.max := by rw [o1_eq, d_eq, o2_eq, x_eq]; omega
  step as ⟨r, r_eq⟩
  rw [r_eq, d_eq, o1_eq, o2_eq, o3_eq, x_eq]; rfl

theorem us_stacked_le (s c : Schedule) (base gain gainBase : ℕ) :
    US.stacked s c base gain gainBase ≤ 1000000 * base + 1000000 * (gainBase + gain) := by
  have := owed_le s.bands s.top base
  have := owed_le c.bands c.top (gainBase + gain)
  unfold US.stacked; omega

@[step]
theorem gains_tax_spec (s c : taxes.schedule.Schedule) (taxable gain : U128) (sok : scheduleOk s) (cok : scheduleOk c)
    (small : taxable.val ≤ 1024 * big) :
    taxes.us.gains_tax s c taxable gain ⦃ r => r.val = US.gainsTax (schedule s) (schedule c) taxable.val gain.val ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  unfold taxes.us.gains_tax
  step as ⟨g, g_eq⟩
  have : 1000000 * taxable.val ≤ U128.max := by omega
  step as ⟨o, o_eq⟩
  step as ⟨b, b_eq⟩
  step with stacked_spec s c b g b sok cok (by omega) (by omega) (by omega) as ⟨st, st_eq⟩
  step as ⟨m, m_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, m_eq, o_eq, st_eq, b_eq, g_eq]; rfl

/-- **The regular tax is at most the taxable income.** -/
theorem us_gainsTax_le (s c : Schedule) (taxable gain : ℕ) : US.gainsTax s c taxable gain ≤ taxable := by
  have := owed_le s.bands s.top taxable
  unfold US.gainsTax
  calc min (Schedule.owed s.bands s.top taxable) _ / 1000000 ≤ 1000000 * taxable / 1000000 :=
        Nat.div_le_div_right (le_trans (Nat.min_le_left _ _) this)
    _ = taxable := by omega

theorem us_regularTax_le (y : US.Rates) (f : US.Filing) (t : US.Totals) :
    US.regularTax y f t ≤ US.taxableIncome y f t := us_gainsTax_le _ _ _ _

@[step]
theorem regular_tax_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.regular_tax y f t ⦃ r => r.val = US.regularTax y' (filing f) (totals t) ⦄ := by
  have := us_big_eq
  unfold taxes.us.regular_tax
  step as ⟨s, s_eq⟩
  step as ⟨c, c_eq⟩
  step with taxable_income_spec y f t y' hy fs small as ⟨i, i_eq⟩
  have : i.val ≤ 4 * big := by
    rw [i_eq]; exact le_trans (us_taxableIncome_le _ _ _) (us_agi_le _ small)
  have hi : i.val ≤ 1024 * big := by omega
  subst s_eq c_eq
  step with preferred_spec t small as ⟨p, p_eq⟩
  step with gains_tax_spec _ _ i p (ok.1 (filing f)).1 (ok.1 (filing f)).2.1 hi as ⟨r, r_eq⟩
  rw [r_eq, i_eq, p_eq, US.regularTax, hy, us_figures_ordinary, us_figures_capitalGains]

@[step]
theorem increase_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (agi : U128) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : agi.val ≤ 1024 * big) :
    taxes.us.increase y f agi ⦃ r => r.val = US.increase y' (filing f) agi.val ⦄ := by
  unfold taxes.us.increase
  step as ⟨b, b_eq⟩
  split
  · rename_i hb
    have hs : filing f = .separate := by simpa [hb] using b_eq.symm
    step as ⟨e, e_eq⟩
    subst e_eq
    step with us_separate_spec _ y.phase_out agi ok.2 (fs.amount _) (fs.phaseOutFrom _) (by omega) as ⟨r, r_eq⟩
    rw [r_eq]
    simp only [US.increase, hs, ↓reduceIte, hy, us_figures_exemption]
    rfl
  · rename_i hb
    have hs : filing f ≠ .separate := by simpa [hb] using b_eq.symm
    simp [US.increase, hs]

theorem us_increase_le (y : US.Rates) (f : US.Filing) (agi : ℕ) : US.increase y f agi ≤ (y.exemption f).amount := by
  unfold US.increase
  split
  · exact us_separate_le _ _ _
  · exact Nat.zero_le _

/-- **Alternative minimum taxable income is at most adjusted gross income and
the exemption.** -/
theorem us_amti_le (y : US.Rates) (f : US.Filing) (t : US.Totals) :
    US.amti y f t ≤ US.agi f t + (y.exemption f).amount := by
  have := us_increase_le y f (US.agi f t - US.charitable f t)
  unfold US.amti; omega

@[step]
theorem amti_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.amti y f t ⦃ r => r.val = US.amti y' (filing f) (totals t) ⦄ := by
  have := us_big_eq
  have := us_agi_le (filing f) small
  have hinc := us_increase_le y' (filing f) (US.agi (filing f) (totals t) - US.charitable (filing f) (totals t))
  rw [hy, us_figures_exemption] at hinc
  have := fs.amount (filing f)
  unfold taxes.us.amti
  step with us_agi_spec f t small as ⟨a0, a0_eq⟩
  step with charitable_spec f t small as ⟨c, c_eq⟩
  step as ⟨a, a_eq⟩
  step with increase_spec y f a y' hy ok fs (by omega) as ⟨i, i_eq⟩
  have : a.val + i.val ≤ 5 * big := by
    rw [i_eq, a_eq, a0_eq, c_eq]; simp only [exemption] at *; omega
  step as ⟨r, r_eq⟩
  rw [r_eq, i_eq, a_eq, a0_eq, c_eq]; rfl

theorem us_amti_le_big (y : US.Rates) (f : US.Filing) (t : US.Totals) (small : usTotalsWithin big t)
    (amount : (y.exemption f).amount ≤ big) : US.amti y f t ≤ 5 * big := by
  have := us_amti_le y f t
  have := us_agi_le f small
  omega

@[step]
theorem taxable_excess_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.taxable_excess y f t ⦃ r => r.val = US.taxableExcess y' (filing f) (totals t) ⦄ := by
  have := us_amti_le_big y' (filing f) (totals t) small (by rw [hy, us_figures_exemption]; exact fs.amount _)
  unfold taxes.us.taxable_excess
  step with amti_spec y f t y' hy ok fs small as ⟨a, a_eq⟩
  step as ⟨e, e_eq⟩
  subst e_eq
  step with allowed_spec _ y.phase_out a ok.2 (by omega) as ⟨w, w_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, w_eq, a_eq, US.taxableExcess, hy, us_figures_exemption]; rfl

theorem us_taxableExcess_le (y : US.Rates) (f : US.Filing) (t : US.Totals) : US.taxableExcess y f t ≤ US.amti y f t :=
  Nat.sub_le _ _

@[step]
theorem us_tentative_spec (m c : taxes.schedule.Schedule) (excess gain regularBase : U128) (mok : scheduleOk m)
    (cok : scheduleOk c) (small : excess.val ≤ 1024 * big) (baseSmall : regularBase.val ≤ 1024 * big) :
    taxes.us.tentative m c excess gain regularBase ⦃ r =>
      r.val = US.tentative (schedule m) (schedule c) excess.val gain.val regularBase.val ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  unfold taxes.us.tentative
  step as ⟨g, g_eq⟩
  have : 1000000 * excess.val ≤ U128.max := by omega
  step as ⟨o, o_eq⟩
  step as ⟨b, b_eq⟩
  step with stacked_spec m c b g regularBase mok cok (by omega) (by omega) (by omega) as ⟨st, st_eq⟩
  step as ⟨n, n_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, n_eq, o_eq, st_eq, b_eq, g_eq]; rfl

theorem us_tentative_le (m c : Schedule) (excess gain regularBase : ℕ) :
    US.tentative m c excess gain regularBase ≤ excess := by
  have := owed_le m.bands m.top excess
  unfold US.tentative
  calc min (Schedule.owed m.bands m.top excess) _ / 1000000 ≤ 1000000 * excess / 1000000 :=
        Nat.div_le_div_right (le_trans (Nat.min_le_left _ _) this)
    _ = excess := by omega

theorem us_tentativeTax_le (y : US.Rates) (f : US.Filing) (t : US.Totals) :
    US.tentativeTax y f t ≤ US.taxableExcess y f t := us_tentative_le _ _ _ _ _

@[step]
theorem tentative_tax_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.tentative_tax y f t ⦃ r => r.val = US.tentativeTax y' (filing f) (totals t) ⦄ := by
  have := us_big_eq
  have := us_amti_le_big y' (filing f) (totals t) small (by rw [hy, us_figures_exemption]; exact fs.amount _)
  have := us_taxableExcess_le y' (filing f) (totals t)
  have := us_taxableIncome_le y' (filing f) (totals t)
  have := us_agi_le (filing f) small
  unfold taxes.us.tentative_tax
  step as ⟨s, s_eq⟩
  step as ⟨c, c_eq⟩
  step with taxable_excess_spec y f t y' hy ok fs small as ⟨x, x_eq⟩
  step with preferred_spec t small as ⟨p, p_eq⟩
  step with regular_base_spec y f t y' hy fs small as ⟨b, b_eq⟩
  have : b.val ≤ 4 * big := by rw [b_eq]; unfold US.regularBase; omega
  have hx : x.val ≤ 1024 * big := by omega
  have hb : b.val ≤ 1024 * big := by omega
  subst s_eq c_eq
  step with us_tentative_spec _ _ x p b (ok.1 (filing f)).2.2 (ok.1 (filing f)).2.1 hx hb as ⟨r, r_eq⟩
  rw [r_eq, x_eq, b_eq, p_eq, US.tentativeTax, hy, us_figures_minimum, us_figures_capitalGains]

/-! ## The NIIT and the additional tax -/

@[step]
theorem us_threshold_spec (f : taxes.us.Filing) : taxes.us.threshold f ⦃ r => r.val = US.threshold (filing f) ⦄ := by
  cases f <;> simp [taxes.us.threshold, filing, US.threshold]

@[step]
theorem us_niit_spec (f : taxes.us.Filing) (magi nii : U128) (small : nii.val ≤ 4096 * big) :
    taxes.us.niit f magi nii ⦃ r => r.val = US.niit (filing f) magi.val nii.val ⦄ := by
  unfold taxes.us.niit
  step as ⟨h, h_eq⟩
  step as ⟨x, x_eq⟩
  step as ⟨m, m_eq⟩
  have : 38000 * m.val ≤ U128.max := us_fits_rate (by decide) (by rw [m_eq]; omega)
  step as ⟨r, r_eq⟩
  rw [r_eq, m_eq, x_eq, h_eq, US.niit, Rate.of_eq]; rfl

@[step]
theorem niit_on_spec (f : taxes.us.Filing) (t : taxes.us.Totals) (small : usTotalsWithin big (totals t)) :
    taxes.us.niit_on f t ⦃ r => r.val = US.niitOn (filing f) (totals t) ⦄ := by
  have := us_big_eq
  obtain ⟨-, -, -, -, -, -, t7, -⟩ := us_totals_facts small
  unfold taxes.us.niit_on
  step as ⟨a, a_eq⟩
  step with absorbed_spec t.capital small.short small.long small.gains as ⟨b, b_eq⟩
  step as ⟨n, n_eq⟩
  step with capital_allowed_spec f t.capital small.short small.long small.gains as ⟨c, c_eq⟩
  step as ⟨m, m_eq⟩
  step as ⟨fx, fx_eq⟩
  have : fx.val ≤ 4096 * big := by rw [fx_eq, m_eq, n_eq]; omega
  step as ⟨r, r_eq⟩
  rw [r_eq, a_eq, fx_eq, m_eq, n_eq, b_eq, c_eq]; rfl

@[step]
theorem us_additional_spec (t : taxes.us.Totals) (small : usTotalsWithin big (totals t)) :
    taxes.us.additional t ⦃ r => r.val = US.additional (totals t) ⦄ := by
  have := us_big_eq
  obtain ⟨-, -, -, -, -, -, -, t8, -⟩ := us_totals_facts small
  unfold taxes.us.additional
  have : 100000 * t.early.val ≤ U128.max := us_fits_rate (by decide) (by omega)
  step as ⟨r, r_eq⟩
  rw [r_eq, US.additional, Rate.of_eq]; rfl

/-! ## Gross income and what each basket bears -/

@[step]
theorem gross_in_spec (f : taxes.us.Filing) (t : taxes.us.Totals) (c : taxes.us.Category) (s : taxes.Source)
    (small : usTotalsWithin big (totals t)) :
    taxes.us.gross_in f t c s ⦃ r => r.val = US.grossIn (filing f) (totals t) (category c) (source s) ⦄ := by
  have := us_big_eq
  obtain ⟨-, -, -, t4, -, -, -, -, -, tb⟩ := us_totals_facts small
  have := us_baskets_le tb (category c) (source s)
  have := us_benefitsIncluded_le (filing f) (totals t)
  unfold taxes.us.gross_in
  step as ⟨b, b_eq⟩
  step as ⟨g, g_eq⟩
  split
  · rename_i hg
    have hc : category c = .general := us_decide_true g_eq hg
    step as ⟨u, u_eq⟩
    split
    · rename_i hu
      have hs : source s = .us := us_decide_true u_eq hu
      step as ⟨i, i_eq⟩
      have : b.val + i.val ≤ 2 * big := by rw [b_eq, i_eq]; simp only [totals] at *; omega
      step as ⟨r, r_eq⟩
      rw [r_eq, b_eq, i_eq, US.grossIn, hc, hs]; simp [totals]
    · rename_i hu
      have hs : source s ≠ .us := us_decide_false u_eq hu
      step as ⟨r, r_eq⟩
      rw [r_eq, b_eq, US.grossIn, hc]; simp [totals, hs]
  · rename_i hg
    have hc : category c ≠ .general := us_decide_false g_eq hg
    step as ⟨r, r_eq⟩
    rw [r_eq, b_eq, US.grossIn]; simp [totals, hc]

theorem us_grossIn_le (f : US.Filing) (t : US.Totals) (c : US.Category) (s : Source) :
    US.grossIn f t c s ≤ t.foreign c s + t.benefits := by
  have := us_benefitsIncluded_le f t
  unfold US.grossIn; split <;> omega

theorem us_gross_eq (f : US.Filing) (t : US.Totals) :
    US.gross f t = US.grossIn f t .passive .us + US.grossIn f t .passive .canada + US.grossIn f t .passive .resourced +
      US.grossIn f t .general .us + US.grossIn f t .general .canada + US.grossIn f t .general .resourced := by
  simp [US.gross, US.sumOf, US.groupings]; omega

@[step]
theorem us_gross_spec (f : taxes.us.Filing) (t : taxes.us.Totals) (small : usTotalsWithin big (totals t)) :
    taxes.us.gross f t ⦃ r => r.val = US.gross (filing f) (totals t) ⦄ := by
  have := us_big_eq
  have h := fun c s => us_grossIn_le (filing f) (totals t) c s
  have hf := small.foreign
  have := small.benefits
  have := h .passive .us; have := h .passive .canada; have := h .passive .resourced
  have := h .general .us; have := h .general .canada; have := h .general .resourced
  have := hf .passive .us; have := hf .passive .canada; have := hf .passive .resourced
  have := hf .general .us; have := hf .general .canada; have := hf .general .resourced
  unfold taxes.us.gross
  step as ⟨x1, x1_eq⟩
  step as ⟨x2, x2_eq⟩
  simp only [category, source] at x1_eq x2_eq
  step as ⟨s1, s1_eq⟩
  step as ⟨x3, x3_eq⟩
  simp only [category, source] at x3_eq
  step as ⟨s2, s2_eq⟩
  step as ⟨x4, x4_eq⟩
  simp only [category, source] at x4_eq
  step as ⟨s3, s3_eq⟩
  step as ⟨x5, x5_eq⟩
  simp only [category, source] at x5_eq
  step as ⟨s4, s4_eq⟩
  step as ⟨x6, x6_eq⟩
  simp only [category, source] at x6_eq
  step as ⟨r, r_eq⟩
  rw [us_gross_eq]; omega

@[step]
theorem bears_spec (f : taxes.us.Filing) (t : taxes.us.Totals) (whole : U128) (c : taxes.us.Category) (s : taxes.Source)
    (small : usTotalsWithin big (totals t)) (wholeSmall : whole.val ≤ 16 * big) :
    taxes.us.bears f t whole c s ⦃ r => r.val = US.bears (filing f) (totals t) whole.val (category c) (source s) ⦄ := by
  have := us_big_eq
  have := us_grossIn_le (filing f) (totals t) (category c) (source s)
  have := small.foreign (category c) (source s)
  have := small.benefits
  unfold taxes.us.bears
  step as ⟨g, g_eq⟩
  step as ⟨w, w_eq⟩
  have : whole.val * min g.val w.val ≤ U128.max :=
    us_fits (m := 16) (n := 2) wholeSmall (le_trans (Nat.min_le_left _ _) (by rw [g_eq]; omega)) (by decide)
  step as ⟨r, r_eq⟩
  rw [r_eq, g_eq, w_eq]; rfl

theorem us_bears_le (f : US.Filing) (t : US.Totals) (whole : ℕ) (c : US.Category) (s : Source) :
    US.bears f t whole c s ≤ whole := share_le _ _ _

@[step]
theorem bears_sources_spec (f : taxes.us.Filing) (t : taxes.us.Totals) (whole : U128) (c : taxes.us.Category)
    (small : usTotalsWithin big (totals t)) (wholeSmall : whole.val ≤ 16 * big) :
    taxes.us.bears_sources f t whole c ⦃ r => ∀ s, amounts r s = US.bears (filing f) (totals t) whole.val (category c) s ⦄ := by
  unfold taxes.us.bears_sources
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  step as ⟨d, d_eq⟩
  intro s
  cases s
  · exact a_eq
  · exact b_eq
  · exact d_eq

@[step]
theorem bears_all_spec (f : taxes.us.Filing) (t : taxes.us.Totals) (whole : U128)
    (small : usTotalsWithin big (totals t)) (wholeSmall : whole.val ≤ 16 * big) :
    taxes.us.bears_all f t whole ⦃ r => baskets r = US.bears (filing f) (totals t) whole.val ⦄ := by
  unfold taxes.us.bears_all
  step as ⟨p, p_eq⟩
  step as ⟨g, g_eq⟩
  funext c s
  cases c
  · exact p_eq s
  · exact g_eq s

/-! ## A member's distributions -/

theorem us_sumOf_mono {α : Type} (l : List α) {f g : α → ℕ} (h : ∀ x ∈ l, f x ≤ g x) :
    US.sumOf l f ≤ US.sumOf l g := by
  induction l with
  | nil => simp [US.sumOf]
  | cons a rest ih =>
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [US.sumOf, List.map_cons, List.sum_cons] at *
    omega

theorem us_sumOf_drop_le {α : Type} (l : List α) (f : α → ℕ) (k : ℕ) : US.sumOf (l.drop k) f ≤ US.sumOf l f := by
  induction l generalizing k with
  | nil => simp [US.sumOf]
  | cons a rest ih =>
    cases k with
    | zero => simp
    | succ k =>
      have := ih k
      simp only [List.drop_succ_cons, US.sumOf, List.map_cons, List.sum_cons] at *
      omega

theorem us_sumOf_cons {α : Type} (a : α) (l : List α) (f : α → ℕ) : US.sumOf (a :: l) f = f a + US.sumOf l f := by
  simp [US.sumOf]

/-- A member's distributions: each small, and their amounts together at most `n`. -/
def usDistributionsWithin (n : ℕ) (ds : alloc.vec.Vec taxes.us.Distribution) : Prop :=
  (∀ d ∈ ds.val, usDistributionSmall d) ∧ US.sumOf (ds.val.map distribution) US.Distribution.amount ≤ n

theorem us_drop_cons (ds : alloc.vec.Vec taxes.us.Distribution) (i : ℕ) (lt : i < ds.length) :
    (ds.val.map distribution).drop i = distribution ds.val[i] :: (ds.val.map distribution).drop (i + 1) := by
  have lt' : i < (ds.val.map distribution).length := by simpa using lt
  rw [List.drop_eq_getElem_cons lt']
  simp

/-- The step of a sum over the distributions from the `i`th on. -/
theorem us_from_step (ds : alloc.vec.Vec taxes.us.Distribution) (small : usDistributionsWithin big ds)
    (f : US.Distribution → ℕ) (le : ∀ d, f d ≤ d.amount) (i : Usize) (lt : i.val < ds.length)
    (x rest : ℕ) (x_eq : x = f (distribution ds.val[i.val]))
    (rest_eq : rest = US.sumOf ((ds.val.map distribution).drop (i.val + 1)) f) :
    x + rest ≤ big ∧ x + rest = US.sumOf ((ds.val.map distribution).drop i.val) f := by
  have drop := us_drop_cons ds i.val lt
  have := us_sumOf_drop_le (ds.val.map distribution) US.Distribution.amount i.val
  rw [drop, us_sumOf_cons] at this
  have := us_sumOf_mono ((ds.val.map distribution).drop (i.val + 1)) (f := f) (g := US.Distribution.amount)
    (fun d _ => le d)
  have := le (distribution ds.val[i.val])
  have := small.2
  refine ⟨by omega, ?_⟩
  rw [drop, us_sumOf_cons, x_eq, rest_eq]

theorem us_from_done (ds : alloc.vec.Vec taxes.us.Distribution) (i : Usize) (ge : ds.length ≤ i.val)
    (f : US.Distribution → ℕ) : US.sumOf ((ds.val.map distribution).drop i.val) f = 0 := by
  have : (ds.val.map distribution).drop i.val = [] := by simp; scalar_tac
  simp [this, US.sumOf]

@[step]
theorem taxable_from_spec (ds : alloc.vec.Vec taxes.us.Distribution) (small : usDistributionsWithin big ds) :
    ∀ i : Usize, taxes.us.taxable_from ds i ⦃ r =>
      r.val = US.sumOf ((ds.val.map distribution).drop i.val) US.Distribution.taxable ⦄ := by
  intro i
  induction h : ds.length - i.val generalizing i with
  | zero =>
    rw [taxes.us.taxable_from]
    have : ¬ i < alloc.vec.Vec.len ds := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [us_from_done ds i (by scalar_tac)]; rfl
  | succ n ih =>
    have hbig := us_big_eq
    rw [taxes.us.taxable_from]
    have lt : i.val < ds.length := by omega
    have : i < alloc.vec.Vec.len ds := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨d, d_eq⟩
    step with us_taxable_spec d (small.1 d (by rw [d_eq]; exact List.getElem_mem _)) as ⟨x, x_eq⟩
    step as ⟨i1, i1_eq⟩
    step with ih i1 (by rw [i1_eq]; omega) as ⟨rest, rest_eq⟩
    rw [i1_eq] at rest_eq
    have := us_from_step ds small US.Distribution.taxable US.Distribution.taxable_le i lt x.val rest.val
      (by rw [x_eq, d_eq]) rest_eq
    step as ⟨r, r_eq⟩
    rw [r_eq, this.2]

@[step]
theorem early_from_spec (ds : alloc.vec.Vec taxes.us.Distribution) (small : usDistributionsWithin big ds) :
    ∀ i : Usize, taxes.us.early_from ds i ⦃ r =>
      r.val = US.sumOf ((ds.val.map distribution).drop i.val) US.Distribution.early ⦄ := by
  intro i
  induction h : ds.length - i.val generalizing i with
  | zero =>
    rw [taxes.us.early_from]
    have : ¬ i < alloc.vec.Vec.len ds := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [us_from_done ds i (by scalar_tac)]; rfl
  | succ n ih =>
    have hbig := us_big_eq
    rw [taxes.us.early_from]
    have lt : i.val < ds.length := by omega
    have : i < alloc.vec.Vec.len ds := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨d, d_eq⟩
    step with us_early_spec d (small.1 d (by rw [d_eq]; exact List.getElem_mem _)) as ⟨x, x_eq⟩
    step as ⟨i1, i1_eq⟩
    step with ih i1 (by rw [i1_eq]; omega) as ⟨rest, rest_eq⟩
    rw [i1_eq] at rest_eq
    have := us_from_step ds small US.Distribution.early
      (fun d => le_trans (US.Distribution.early_le d) (US.Distribution.taxable_le d)) i lt x.val rest.val
      (by rw [x_eq, d_eq]) rest_eq
    step as ⟨r, r_eq⟩
    rw [r_eq, this.2]

/-- The part included of a distribution from a Canadian plan. -/
def usCanadianPart (d : US.Distribution) : ℕ := match d.plan with | .canadian _ => d.taxable | _ => 0

theorem us_canadianPart_le (d : US.Distribution) : usCanadianPart d ≤ d.amount := by
  unfold usCanadianPart; split
  · exact US.Distribution.taxable_le d
  · exact Nat.zero_le _

@[step]
theorem canadian_from_spec (ds : alloc.vec.Vec taxes.us.Distribution) (small : usDistributionsWithin big ds) :
    ∀ i : Usize, taxes.us.canadian_from ds i ⦃ r =>
      r.val = US.sumOf ((ds.val.map distribution).drop i.val) usCanadianPart ⦄ := by
  intro i
  induction h : ds.length - i.val generalizing i with
  | zero =>
    rw [taxes.us.canadian_from]
    have : ¬ i < alloc.vec.Vec.len ds := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [us_from_done ds i (by scalar_tac)]; rfl
  | succ n ih =>
    have hbig := us_big_eq
    rw [taxes.us.canadian_from]
    have lt : i.val < ds.length := by omega
    have : i < alloc.vec.Vec.len ds := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨d, d_eq⟩
    have dsmall := small.1 d (by rw [d_eq]; exact List.getElem_mem _)
    have tail : ∀ x : U128, x.val = usCanadianPart (distribution d) →
        (do
          let i2 ← i + 1#usize
          let i3 ← taxes.us.canadian_from ds i2
          x + i3) ⦃ r => r.val = US.sumOf ((ds.val.map distribution).drop i.val) usCanadianPart ⦄ := by
      intro x x_eq
      step as ⟨i1, i1_eq⟩
      step with ih i1 (by rw [i1_eq]; omega) as ⟨rest, rest_eq⟩
      rw [i1_eq] at rest_eq
      have := us_from_step ds small usCanadianPart us_canadianPart_le i lt x.val rest.val
        (by rw [x_eq, d_eq]) rest_eq
      step as ⟨r, r_eq⟩
      rw [r_eq, this.2]
    split
    all_goals rename_i hp
    · simp only [Aeneas.Std.bind_ok]
      exact tail 0#u128 (by simp [usCanadianPart, distribution, plan, hp])
    · simp only [Aeneas.Std.bind_ok]
      exact tail 0#u128 (by simp [usCanadianPart, distribution, plan, hp])
    · simp only [Aeneas.Std.bind_ok]
      exact tail 0#u128 (by simp [usCanadianPart, distribution, plan, hp])
    · simp only [Aeneas.Std.bind_ok]
      exact tail 0#u128 (by simp [usCanadianPart, distribution, plan, hp])
    · step with us_taxable_spec d dsmall as ⟨x, x_eq⟩
      exact tail x (by rw [x_eq]; simp [usCanadianPart, distribution, plan, hp])
    · simp only [Aeneas.Std.bind_ok]
      exact tail 0#u128 (by simp [usCanadianPart, distribution, plan, hp])

/-- The part included of a distribution of category `c` from source `s`. -/
def usPartIn (c : US.Category) (s : Source) (d : US.Distribution) : ℕ :=
  if d.category = c ∧ d.source = s then d.taxable else 0

theorem us_partIn_le (c : US.Category) (s : Source) (d : US.Distribution) : usPartIn c s d ≤ d.amount := by
  unfold usPartIn; split
  · exact US.Distribution.taxable_le d
  · exact Nat.zero_le _

@[step]
theorem taxable_in_from_spec (ds : alloc.vec.Vec taxes.us.Distribution) (c : taxes.us.Category) (s : taxes.Source)
    (small : usDistributionsWithin big ds) :
    ∀ i : Usize, taxes.us.taxable_in_from ds c s i ⦃ r =>
      r.val = US.sumOf ((ds.val.map distribution).drop i.val) (usPartIn (category c) (source s)) ⦄ := by
  intro i
  induction h : ds.length - i.val generalizing i with
  | zero =>
    rw [taxes.us.taxable_in_from]
    have : ¬ i < alloc.vec.Vec.len ds := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [us_from_done ds i (by scalar_tac)]; rfl
  | succ n ih =>
    have hbig := us_big_eq
    rw [taxes.us.taxable_in_from]
    have lt : i.val < ds.length := by omega
    have : i < alloc.vec.Vec.len ds := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨d, d_eq⟩
    have dsmall := small.1 d (by rw [d_eq]; exact List.getElem_mem _)
    step as ⟨b, b_eq⟩
    have here : (if b then do
          let b1 ← taxes.same_source d.source s
          if b1 then taxes.us.taxable d else Result.ok 0#u128
        else Result.ok 0#u128) ⦃ x => x.val = usPartIn (category c) (source s) (distribution d) ⦄ := by
      split
      · rename_i hb
        step as ⟨b1, b1_eq⟩
        split
        · rename_i hb1
          step with us_taxable_spec _ dsmall as ⟨x, x_eq⟩
          have hp : (distribution d).category = category c ∧ (distribution d).source = source s :=
            ⟨us_decide_true b_eq hb, us_decide_true b1_eq hb1⟩
          rw [x_eq, usPartIn]
          simp only [hp, and_self, ↓reduceIte]
        · rename_i hb1
          have hp : ¬((distribution d).category = category c ∧ (distribution d).source = source s) :=
            fun h => us_decide_false b1_eq hb1 h.2
          simp [usPartIn, hp]
      · rename_i hb
        have hp : ¬((distribution d).category = category c ∧ (distribution d).source = source s) :=
          fun h => us_decide_false b_eq hb h.1
        simp [usPartIn, hp]
    step with here as ⟨x, x_eq⟩
    step as ⟨i1, i1_eq⟩
    step with ih i1 (by rw [i1_eq]; omega) as ⟨rest, rest_eq⟩
    rw [i1_eq] at rest_eq
    have := us_from_step ds small (usPartIn (category c) (source s)) (us_partIn_le _ _) i lt x.val rest.val
      (by rw [x_eq, d_eq]) rest_eq
    step as ⟨r, r_eq⟩
    rw [r_eq, this.2]

/-- The part included of a distribution arising in the US. -/
def usPartUS (d : US.Distribution) : ℕ := if d.source = .us then d.taxable else 0

theorem us_partUS_le (d : US.Distribution) : usPartUS d ≤ d.amount := by
  unfold usPartUS; split
  · exact US.Distribution.taxable_le d
  · exact Nat.zero_le _

/-- **The parts included of the distributions arising in the US, from the
`i`th on.** -/
@[step]
theorem taxable_us_from_spec (ds : alloc.vec.Vec taxes.us.Distribution) (small : usDistributionsWithin big ds) :
    ∀ i : Usize, taxes.us.taxable_us_from ds i ⦃ r =>
      r.val = US.sumOf ((ds.val.map distribution).drop i.val) usPartUS ⦄ := by
  intro i
  induction h : ds.length - i.val generalizing i with
  | zero =>
    rw [taxes.us.taxable_us_from]
    have : ¬ i < alloc.vec.Vec.len ds := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [us_from_done ds i (by scalar_tac)]; rfl
  | succ n ih =>
    have hbig := us_big_eq
    rw [taxes.us.taxable_us_from]
    have lt : i.val < ds.length := by omega
    have : i < alloc.vec.Vec.len ds := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨d, d_eq⟩
    have dsmall := small.1 d (by rw [d_eq]; exact List.getElem_mem _)
    step as ⟨b, b_eq⟩
    have here : (if b then taxes.us.taxable d else Result.ok 0#u128) ⦃ x => x.val = usPartUS (distribution d) ⦄ := by
      split
      · rename_i hb
        step with us_taxable_spec _ dsmall as ⟨x, x_eq⟩
        have hp : (distribution d).source = .us := us_decide_true b_eq hb
        rw [x_eq, usPartUS]
        simp only [hp, ↓reduceIte]
      · rename_i hb
        have hp : ¬ (distribution d).source = .us := us_decide_false b_eq hb
        simp [usPartUS, hp]
    step with here as ⟨x, x_eq⟩
    step as ⟨i1, i1_eq⟩
    step with ih i1 (by rw [i1_eq]; omega) as ⟨rest, rest_eq⟩
    rw [i1_eq] at rest_eq
    have := us_from_step ds small usPartUS us_partUS_le i lt x.val rest.val (by rw [x_eq, d_eq]) rest_eq
    step as ⟨r, r_eq⟩
    rw [r_eq, this.2]

/-- The parts included of the distributions arising in the US: those
distributions' taxable parts, added up. -/
theorem us_sumOf_partUS (l : List US.Distribution) :
    US.sumOf l usPartUS = US.sumOf (l.filter fun d => d.source = .us) US.Distribution.taxable := by
  induction l with
  | nil => rfl
  | cons d rest ih =>
    by_cases h : d.source = .us
    · simp [us_sumOf_cons, usPartUS, h, ih]
    · simp [us_sumOf_cons, usPartUS, h, ih]

/-- The sum over the distributions from the `i`th on, one at a time. -/
theorem us_sumOf_drop_succ (ds : alloc.vec.Vec taxes.us.Distribution) (f : US.Distribution → ℕ) (i : ℕ)
    (lt : i < ds.length) :
    US.sumOf ((ds.val.map distribution).drop i) f =
      f (distribution ds.val[i]) + US.sumOf ((ds.val.map distribution).drop (i + 1)) f := by
  rw [us_drop_cons ds i lt, us_sumOf_cons]

theorem us_sumOf_drop_length (ds : alloc.vec.Vec taxes.us.Distribution) (f : US.Distribution → ℕ) :
    US.sumOf ((ds.val.map distribution).drop ds.length) f = 0 := by
  simp [US.sumOf]

/-! ## A member's year -/

/-- What a member deferred into a kind of plan, by source. -/
def usDeferred (m : taxes.us.Received) : taxes.us.Deferring → taxes.PerSource U128
  | .Elective => m.deferred_elective
  | .Governmental => m.deferred_governmental

@[step]
theorem deferred_spec (m : taxes.us.Received) (k : taxes.us.Deferring) :
    taxes.us.deferred m k ⦃ r => r = usDeferred m k ⦄ := by
  cases k <;> simp [taxes.us.deferred, usDeferred]

theorem us_received_income (m : taxes.us.Received) : (received m).income = income m.income := rfl

theorem us_income_wages (i : taxes.Income) (s : Source) : (income i).amount .wages s = amounts i.wages s := rfl

theorem us_deferred_fun (m : taxes.us.Received) (valid : receivedValid m) (k : taxes.us.Deferring) :
    (received m).deferred (deferring k) = amounts (usDeferred m k) := by
  funext s
  have := (valid s).2
  cases k <;> simp only [received, deferring, usDeferred, us_income_wages] <;> omega

theorem us_qualified_fun (m : taxes.us.Received) (valid : receivedValid m) :
    (received m).qualified = amounts m.qualified := by
  funext s
  have := (valid s).1
  simp only [received, income]
  omega

theorem us_deferred_within (m : taxes.us.Received) (valid : receivedValid m) {n : ℕ}
    (small : usIncomeWithin n m.income) (k : taxes.us.Deferring) : usSourcesWithin n (usDeferred m k) := by
  have h := fun s => (valid s).2
  obtain ⟨w1, w2, w3⟩ := small.wages
  have := h .us; have := h .canada; have := h .resourced
  simp only [us_amounts_us, us_amounts_canada, us_amounts_resourced] at *
  cases k <;> refine ⟨?_, ?_, ?_⟩ <;> simp only [usDeferred] <;> omega

theorem us_catchUpAt_le (l : taxes.us.Limits) (ls : usLimitsSmall l) (age : ℕ) : (limits l).catchUpAt age ≤ big := by
  have := ls.catchUp; have := ls.catchUpAt60
  simp only [US.Limits.catchUpAt, limits]; split_ifs <;> omega

theorem us_deferralAt_le (l : taxes.us.Limits) (ls : usLimitsSmall l) (k : US.Deferring) (age prior : ℕ) :
    (limits l).deferralAt k age prior ≤ 2 * big := by
  have hd : (limits l).deferral ≤ big := ls.deferral
  have := us_catchUpAt_le l ls age
  cases k
  · show (limits l).deferral + (if (limits l).rothCatchUp < prior then 0 else (limits l).catchUpAt age) ≤ 2 * big
    split <;> omega
  · show (limits l).deferral ≤ 2 * big; omega

@[step]
theorem excluded_at_spec (l : taxes.us.Limits) (m : taxes.us.Received) (k : taxes.us.Deferring) (s : taxes.Source)
    (valid : receivedValid m) (ls : usLimitsSmall l) (small : usIncomeWithin big m.income) :
    taxes.us.excluded_at l m k s ⦃ r => r.val = (received m).excludedAt (limits l) (deferring k) (source s) ⦄ := by
  have hbig := us_big_eq
  have hd := us_deferred_within m valid small k
  obtain ⟨d1, d2, d3⟩ := id hd
  unfold taxes.us.excluded_at
  step as ⟨d, d_eq⟩
  subst d_eq
  step as ⟨i, i_eq⟩
  step with deferral_at_spec l k m.age m.sponsor_wages ls as ⟨a, a_eq⟩
  have ha : a.val ≤ 2 * big := by rw [a_eq]; exact us_deferralAt_le l ls _ _ _
  step as ⟨w, w_eq⟩
  have hi : i.val ≤ big := by rw [i_eq]; exact us_amounts_le hd _
  have : a.val * min i.val w.val ≤ U128.max :=
    us_fits (m := 2) (n := 1) ha (le_trans (Nat.min_le_left _ _) (by omega)) (by decide)
  step as ⟨sh, sh_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, sh_eq, i_eq, a_eq, w_eq, US.Received.excludedAt, us_deferred_fun m valid k, us_sumOf_sources]
  rfl

/-- What is excluded out of wages from a source is at most those wages. -/
theorem us_excludedFrom_le (l : US.Limits) (m : US.Received) (s : Source) :
    m.excludedFrom l s ≤ m.income.amount .wages s := by
  have := (US.Received.excluded_le l m .elective).2 s
  have := (US.Received.excluded_le l m .governmental).2 s
  have := m.deferred_le s
  unfold US.Received.excludedFrom; omega

@[step]
theorem excluded_from_spec (l : taxes.us.Limits) (m : taxes.us.Received) (s : taxes.Source)
    (valid : receivedValid m) (ls : usLimitsSmall l) (small : usIncomeWithin big m.income) :
    taxes.us.excluded_from l m s ⦃ r => r.val = (received m).excludedFrom (limits l) (source s) ⦄ := by
  have hbig := us_big_eq
  have := (US.Received.excluded_le (limits l) (received m) .elective).2 (source s)
  have := (US.Received.excluded_le (limits l) (received m) .governmental).2 (source s)
  have hdl := (received m).deferred_le (source s)
  rw [us_received_income, us_income_wages] at hdl
  have := us_amounts_le small.wages (source s)
  unfold taxes.us.excluded_from
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  have : a.val + b.val ≤ big := by
    rw [a_eq, b_eq]; simp only [deferring] at *; omega
  step as ⟨r, r_eq⟩
  rw [r_eq, a_eq, b_eq]; rfl

theorem us_nii_eq (i : taxes.Income) :
    US.netInvestmentIncome (income i) = US.sumOf Source.all (amounts i.interest) +
      US.sumOf Source.all (amounts i.dividends) + US.sumOf Source.all (amounts i.gains) := by
  simp [US.netInvestmentIncome, Income.sum, Kind.all, Source.all, US.sumOf, income]
  omega

@[step]
theorem net_investment_income_spec (i : taxes.Income) (small : usIncomeWithin big i) :
    taxes.us.net_investment_income i ⦃ r => r.val = US.netInvestmentIncome (income i) ⦄ := by
  have hbig := us_big_eq
  obtain ⟨-, ⟨n1, n2, n3⟩, ⟨d1, d2, d3⟩, ⟨g1, g2, g3⟩, -⟩ := small
  unfold taxes.us.net_investment_income
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩
  step as ⟨c, c_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨r, r_eq⟩
  rw [us_nii_eq]
  simp only [us_sumOf_sources, us_amounts_us, us_amounts_canada, us_amounts_resourced]
  omega

/-- A member's year's amounts at most `n`, its distributions each at most
`big`. -/
structure usReceivedWithin (n : ℕ) (m : taxes.us.Received) : Prop where
  income : usIncomeWithin n m.income
  distributions : usDistributionsWithin n m.distributions
  benefits : m.benefits.val ≤ n
  exempt : m.exempt_interest.val ≤ n
  contribution : m.contribution.val ≤ n
  loss : m.loss.val ≤ n
  short : m.carried.short.val ≤ n
  long : m.carried.long.val ≤ n
  cash : m.cash.val ≤ n
  currencyLoss : m.currency_loss.val ≤ n
  currencyGain : m.currency_gain.val ≤ n
  shortGain : m.short_gain.val ≤ n
  shortLoss : m.short_loss.val ≤ n

theorem us_sumOf_within {n : ℕ} {ds : alloc.vec.Vec taxes.us.Distribution} (small : usDistributionsWithin n ds)
    (f : US.Distribution → ℕ) (le : ∀ d, f d ≤ d.amount) (k : ℕ) :
    US.sumOf ((ds.val.map distribution).drop k) f ≤ n :=
  le_trans (us_sumOf_drop_le _ _ _) (le_trans (us_sumOf_mono _ (fun d _ => le d)) small.2)

@[step]
theorem currency_in_spec (m : taxes.us.Received) (c : taxes.us.Category) (s : taxes.Source) :
    taxes.us.currency_in m c s ⦃ r => r.val = (received m).currencyIn (category c) (source s) ⦄ := by
  have cast : (UScalar.cast .U128 m.currency_gain).val = m.currency_gain.val := by scalar_tac
  cases h : m.currency_abroad <;> cases c <;> cases s <;>
    simp [taxes.us.currency_in, US.Received.currencyIn, received, h, taxes.us.same_category,
      taxes.same_source, taxes.source_index, category, source, cast]

@[step]
theorem short_in_spec (m : taxes.us.Received) (c : taxes.us.Category) (s : taxes.Source) :
    taxes.us.short_in m c s ⦃ r => r.val =
      if category c = .passive ∧ source s = source m.gain_at then m.short_gain.val else 0 ⦄ := by
  have cast : (UScalar.cast .U128 m.short_gain).val = m.short_gain.val := by scalar_tac
  cases h : m.gain_at <;> cases c <;> cases s <;>
    simp [taxes.us.short_in, h, taxes.us.same_category, taxes.same_source, taxes.source_index, category, source, cast]

@[step]
theorem foreign_of_spec (l : taxes.us.Limits) (m : taxes.us.Received) (c : taxes.us.Category) (s : taxes.Source)
    (valid : receivedValid m) (ls : usLimitsSmall l) (small : usReceivedWithin big m) :
    taxes.us.foreign_of l m c s ⦃ r => r.val = (US.Received.totals (limits l) (received m)).foreign (category c) (source s) ⦄ := by
  have hbig := us_big_eq
  have := us_foreignIn_le m.income small.income (category c) (source s)
  unfold taxes.us.foreign_of
  step with foreign_in_spec m.income c s small.income as ⟨x, x_eq⟩
  step as ⟨b, b_eq⟩
  have here : (if b then taxes.us.excluded_from l m s else Result.ok 0#u128) ⦃ e =>
      e.val = if category c = .general then (received m).excludedFrom (limits l) (source s) else 0 ⦄ := by
    split
    · rename_i hb
      have hc : category c = .general := us_decide_true b_eq hb
      step with excluded_from_spec l m s valid ls small.income as ⟨e, e_eq⟩
      rw [e_eq]
      simp only [hc, ↓reduceIte]
    · rename_i hb
      have hc : category c ≠ .general := us_decide_false b_eq hb
      simp [hc]
  step with here as ⟨e, e_eq⟩
  step as ⟨y, y_eq⟩
  step with taxable_in_from_spec m.distributions c s small.distributions 0#usize as ⟨z, z_eq⟩
  have : z.val ≤ big := by rw [z_eq]; exact us_sumOf_within small.distributions _ (us_partIn_le _ _) _
  have : y.val ≤ 5 * big := by rw [y_eq]; omega
  step as ⟨r, r_eq⟩
  step with currency_in_spec m c s as ⟨fx, fx_eq⟩
  have : fx.val ≤ big := by
    rw [fx_eq, US.Received.currencyIn]
    split_ifs <;> first | exact small.currencyGain | exact Nat.zero_le _
  step as ⟨v, v_eq⟩
  step with short_in_spec m c s as ⟨st, st_eq⟩
  have : st.val ≤ big := by rw [st_eq]; split <;> first | exact small.shortGain | exact Nat.zero_le _
  step as ⟨w, w_eq⟩
  rw [w_eq, st_eq, v_eq, fx_eq, r_eq, y_eq, x_eq, e_eq, z_eq]
  rfl

@[step]
theorem foreign_sources_spec (l : taxes.us.Limits) (m : taxes.us.Received) (c : taxes.us.Category)
    (valid : receivedValid m) (ls : usLimitsSmall l) (small : usReceivedWithin big m) :
    taxes.us.foreign_sources l m c ⦃ r =>
      ∀ s, amounts r s = (US.Received.totals (limits l) (received m)).foreign (category c) s ⦄ := by
  unfold taxes.us.foreign_sources
  step with foreign_of_spec l m c .Us valid ls small as ⟨a, a_eq⟩
  step with foreign_of_spec l m c .Canada valid ls small as ⟨b, b_eq⟩
  step with foreign_of_spec l m c .Resourced valid ls small as ⟨d, d_eq⟩
  intro s
  cases s
  · exact a_eq
  · exact b_eq
  · exact d_eq

theorem us_income_sum_wages (i : taxes.Income) :
    (income i).sum (fun k _ => k == .wages) = i.wages.us.val + i.wages.canada.val + i.wages.resourced.val := by
  simp [Income.sum, Kind.all, Source.all, income]
  omega

theorem us_income_sum_ordinary (i : taxes.Income) :
    (income i).sum (fun k _ => k == .interest || k == .dividends || k == .pensions || k == .benefits) =
      i.interest.us.val + i.interest.canada.val + i.interest.resourced.val +
        (i.dividends.us.val + i.dividends.canada.val + i.dividends.resourced.val) +
        (i.pensions.us.val + i.pensions.canada.val + i.pensions.resourced.val) +
        (i.benefits.us.val + i.benefits.canada.val + i.benefits.resourced.val) := by
  simp [Income.sum, Kind.all, Source.all, income]
  omega

theorem us_income_sum_gains (i : taxes.Income) :
    (income i).sum (fun k _ => k == .gains) = i.gains.us.val + i.gains.canada.val + i.gains.resourced.val := by
  simp [Income.sum, Kind.all, Source.all, income]
  omega

theorem us_income_gains_at (i : taxes.Income) (s : Source) :
    (income i).sum (fun k s' => k == .gains && s' == s) = amounts i.gains s := by
  cases s <;> simp [Income.sum, Kind.all, Source.all, income]

theorem us_qualifiedTotal (m : taxes.us.Received) (valid : receivedValid m) :
    (received m).qualifiedTotal = m.qualified.us.val + m.qualified.canada.val + m.qualified.resourced.val := by
  rw [US.Received.qualifiedTotal, us_qualified_fun m valid, us_sumOf_sources]; rfl

theorem us_canadianPart_eq :
    (fun d : US.Distribution => match d.plan with | .canadian _ => d.taxable | _ => 0) = usCanadianPart := by
  funext d; rfl

set_option maxHeartbeats 450000 in
/-- **One member's year, added up as a return reads it.** -/
@[step]
theorem member_totals_spec (l : taxes.us.Limits) (m : taxes.us.Received) (valid : receivedValid m)
    (ls : usLimitsSmall l) (small : usReceivedWithin big m) :
    taxes.us.member_totals l m ⦃ r => totals r = US.Received.totals (limits l) (received m) ⦄ := by
  have hbig := us_big_eq
  have hi := small.income
  obtain ⟨⟨w1, w2, w3⟩, ⟨n1, n2, n3⟩, ⟨d1, d2, d3⟩, ⟨g1, g2, g3⟩, ⟨p1, p2, p3⟩, ⟨b1, b2, b3⟩⟩ := hi
  have q1 := (valid .us).1; have q2 := (valid .canada).1; have q3 := (valid .resourced).1
  simp only [us_amounts_us, us_amounts_canada, us_amounts_resourced] at q1 q2 q3
  have ef := fun s => us_excludedFrom_le (limits l) (received m) s
  simp only [us_received_income, us_income_wages] at ef
  have e1 := ef .us; have e2 := ef .canada; have e3 := ef .resourced
  simp only [us_amounts_us, us_amounts_canada, us_amounts_resourced] at e1 e2 e3
  have ds := small.distributions
  unfold taxes.us.member_totals
  step as ⟨qualified, q_eq⟩
  step with UScalar.cast_inBounds_spec .U128 m.currency_gain (by scalar_tac) as ⟨currency, currency_eq⟩
  have : currency.val ≤ big := by rw [currency_eq]; exact small.currencyGain
  step with foreign_sources_spec l m .Passive valid ls small as ⟨ps, ps_eq⟩
  step as ⟨i, i_eq⟩
  step with excluded_from_spec l m .Us valid ls small.income as ⟨i1, i1_eq⟩
  step with excluded_from_spec l m .Canada valid ls small.income as ⟨i2, i2_eq⟩
  simp only [source] at i1_eq i2_eq
  step as ⟨i3, i3_eq⟩
  step with excluded_from_spec l m .Resourced valid ls small.income as ⟨i4, i4_eq⟩
  simp only [source] at i4_eq
  step as ⟨i5, i5_eq⟩
  step as ⟨i6, i6_eq⟩
  step as ⟨i7, i7_eq⟩
  step as ⟨i8, i8_eq⟩
  step as ⟨i9, i9_eq⟩
  step as ⟨i10, i10_eq⟩
  step as ⟨i11, i11_eq⟩
  step as ⟨i12, i12_eq⟩
  step as ⟨i13, i13_eq⟩
  step as ⟨i14, i14_eq⟩
  step with taxable_from_spec m.distributions ds 0#usize as ⟨i15, i15_eq⟩
  have : i15.val ≤ big := by rw [i15_eq]; exact us_sumOf_within ds _ US.Distribution.taxable_le _
  step as ⟨i16, i16_eq⟩ by scalar_tac
  step as ⟨ordinary, ordinary_eq⟩ by scalar_tac
  step as ⟨i17, i17_eq⟩
  have := small.short; have := small.shortLoss; have := small.shortGain
  step with UScalar.cast_inBounds_spec .U128 m.short_gain (by scalar_tac) as ⟨sg, sg_eq⟩
  step with UScalar.cast_inBounds_spec .U128 m.short_loss (by scalar_tac) as ⟨sl, sl_eq⟩
  step as ⟨sh, sh_eq⟩
  have := small.loss; have := small.long
  step as ⟨i18, i18_eq⟩
  step with ira_at_spec l m.age ls as ⟨i19, i19_eq⟩
  step as ⟨i20, i20_eq⟩
  step with net_investment_income_spec m.income small.income as ⟨i21, i21_eq⟩
  rw [us_nii_eq] at i21_eq
  simp only [us_sumOf_sources, us_amounts_us, us_amounts_canada, us_amounts_resourced] at i21_eq
  step with canadian_from_spec m.distributions ds 0#usize as ⟨i22, i22_eq⟩
  have : i22.val ≤ big := by rw [i22_eq]; exact us_sumOf_within ds _ us_canadianPart_le _
  step as ⟨i23, i23_eq⟩
  step as ⟨inv, inv_eq⟩
  step with UScalar.cast_inBounds_spec .U128 m.short_gain (by scalar_tac) as ⟨sg2, sg2_eq⟩
  step as ⟨invest, invest_eq⟩
  step with early_from_spec m.distributions ds 0#usize as ⟨i24, i24_eq⟩
  have here : (if 65#u128 <= m.age then Result.ok 1#u128 else Result.ok 0#u128) ⦃ x =>
      x.val = if 65 ≤ m.age.val then 1 else 0 ⦄ := by
    split
    · have : 65 ≤ m.age.val := by scalar_tac
      simp [this]
    · have : ¬ 65 ≤ m.age.val := by scalar_tac
      simp [this]
  step with here as ⟨i25, i25_eq⟩
  step with foreign_sources_spec l m .General valid ls small as ⟨ps1, ps1_eq⟩
  have qs : usSourcesWithin big m.qualified := by
    obtain ⟨d1, d2, d3⟩ := small.income.dividends
    have v1 := (valid .us).1
    have v2 := (valid .canada).1
    have v3 := (valid .resourced).1
    simp only [us_amounts_us, us_amounts_canada, us_amounts_resourced] at v1 v2 v3
    exact ⟨le_trans v1 d1, le_trans v2 d2, le_trans v3 d3⟩
  step with add_sources_spec _ _ qs small.income.gains as ⟨pq, pq_eq⟩
  step as ⟨pg, pg1, pg2, pg3⟩
  step with UScalar.cast_inBounds_spec .U128 m.currency_loss (by scalar_tac) as ⟨fx, fx_eq⟩
  simp only [totals, capital, US.Received.totals, US.Totals.mk.injEq, US.Capital.mk.injEq]
  refine ⟨?_, ?_, ?_, ⟨?_, sg_eq, by rw [sh_eq, sl_eq]; rfl, i18_eq⟩, rfl, rfl, ?_, ?_, ?_, i25_eq, ?_, ?_, rfl, fx_eq, rfl, ?_, rfl⟩
  · rw [us_received_income, us_income_sum_wages, us_sumOf_sources]
    omega
  · rw [us_received_income, us_income_sum_ordinary, us_qualifiedTotal m valid]
    simp only [List.drop_zero] at i15_eq
    rw [ordinary_eq, currency_eq]
    congr 1
    show i16.val = _ - _ + US.sumOf (m.distributions.val.map distribution) US.Distribution.taxable
    omega
  · rw [us_qualifiedTotal m valid]
    omega
  · rw [us_received_income, us_income_sum_gains]
    omega
  · rw [i20_eq, i19_eq]; rfl
  · rw [us_received_income, us_nii_eq]
    simp only [List.drop_zero] at i22_eq
    simp only [us_sumOf_sources, us_amounts_us, us_amounts_canada, us_amounts_resourced]
    rw [invest_eq, sg2_eq, inv_eq, currency_eq]
    congr 2
    show i23.val = _ + US.sumOf (m.distributions.val.map distribution) usCanadianPart
    omega
  · simp only [List.drop_zero] at i24_eq
    exact i24_eq
  · funext c s
    cases c
    · exact ps_eq s
    · exact ps1_eq s
  · funext c s
    cases c
    · simp only [baskets, perCategory, ↓reduceIte, us_received_income, us_income_gains_at,
        us_qualified_fun m valid]
      exact pq_eq s
    · cases s <;> simp [baskets, perCategory, amounts, perSource, pg1, pg2, pg3]
  · exact (ps_eq .canada).trans (US.Received.totals_ownIncome (limits l) (received m)).symm

/-- **What one member's year adds to a return is at most sixteen times the
bound on its amounts**, and one member aged 65. -/
theorem us_received_totals_within {n : ℕ} (l : US.Limits) (m : taxes.us.Received) (valid : receivedValid m)
    (small : usReceivedWithin n m) : usTotalsWithin (16 * n + 1) (US.Received.totals l (received m)) := by
  obtain ⟨⟨w1, w2, w3⟩, ⟨n1, n2, n3⟩, ⟨d1, d2, d3⟩, ⟨g1, g2, g3⟩, ⟨p1, p2, p3⟩, ⟨b1, b2, b3⟩⟩ := small.income
  have q1 := (valid .us).1; have q2 := (valid .canada).1; have q3 := (valid .resourced).1
  simp only [us_amounts_us, us_amounts_canada, us_amounts_resourced] at q1 q2 q3
  have dt := us_sumOf_within small.distributions US.Distribution.taxable US.Distribution.taxable_le 0
  have dc := us_sumOf_within small.distributions usCanadianPart us_canadianPart_le 0
  have de := us_sumOf_within small.distributions US.Distribution.early
    (fun d => le_trans (US.Distribution.early_le d) (US.Distribution.taxable_le d)) 0
  simp only [List.drop_zero] at dt dc de
  have := small.benefits; have := small.exempt; have := small.contribution
  have := small.loss; have := small.short; have := small.long; have := small.cash
  have := small.currencyLoss; have := small.currencyGain
  have := small.shortGain; have := small.shortLoss
  have cell : ∀ c s, ((received m).totals l).foreign c s ≤ 16 * n + 1 := by
    intro c s
    have := us_foreignIn_le m.income small.income c s
    have := us_sumOf_within small.distributions (usPartIn c s) (us_partIn_le c s) 0
    simp only [List.drop_zero] at this
    simp only [US.Received.totals, us_received_income]
    have : (received m).currencyIn c s ≤ n := by
      unfold US.Received.currencyIn
      split_ifs <;> first | exact small.currencyGain | exact Nat.zero_le _
    show _ - _ + US.sumOf (m.distributions.val.map distribution) (usPartIn c s) + (received m).currencyIn c s +
      (if c = .passive ∧ s = (received m).gainAt then m.short_gain.val else 0) ≤ _
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cell, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _, ?_, Nat.zero_le _⟩
  · simp only [US.Received.totals, us_received_income, us_income_sum_wages]; omega
  · simp only [US.Received.totals, us_received_income, us_income_sum_ordinary]
    show _ - _ + US.sumOf (m.distributions.val.map distribution) US.Distribution.taxable + m.currency_gain.val ≤ _
    omega
  · simp only [US.Received.totals, us_received_income, us_income_sum_gains, us_qualifiedTotal m valid, US.Capital.gains]
    change _ + (_ + m.short_gain.val) ≤ _
    omega
  · show m.benefits.val ≤ _; omega
  · show m.exempt_interest.val ≤ _; omega
  · show min m.contribution.val _ ≤ _; omega
  · simp only [US.Received.totals, us_received_income, us_nii_eq, us_sumOf_sources,
      us_amounts_us, us_amounts_canada, us_amounts_resourced]
    show _ + US.sumOf (m.distributions.val.map distribution) usCanadianPart + m.currency_gain.val + m.short_gain.val ≤ _
    omega
  · show US.sumOf (m.distributions.val.map distribution) US.Distribution.early ≤ _; omega
  · simp only [US.Received.totals]; split <;> omega
  · show m.carried.short.val + m.short_loss.val ≤ _; omega
  · show m.loss.val + m.carried.long.val ≤ _; omega
  · show m.cash.val ≤ _; omega
  · show m.currency_loss.val ≤ _; omega
  · intro c s
    simp only [US.Received.totals, us_received_income, us_income_gains_at, us_qualified_fun m valid]
    split_ifs
    · cases s <;> simp only [us_amounts_us, us_amounts_canada, us_amounts_resourced] <;> omega
    · omega
  · rw [US.Received.totals_ownIncome]; exact cell .passive .canada

/-! ## The regular credit's limit -/

@[step]
theorem rate_at_spec (bands : alloc.vec.Vec taxes.schedule.Band) (top : U128)
    (rates : ∀ b ∈ bands.val, b.rate.val ≤ 1000000) (top_ok : top.val ≤ 1000000) :
    ∀ (i : Usize) (income : U128),
      taxes.schedule.rate_at bands i top income ⦃ r =>
        r.val = US.rateAt ((bands.val.map band).drop i.val) (rate top) income.val ⦄ := by
  intro i
  induction h : bands.length - i.val generalizing i with
  | zero =>
    intro income
    rw [taxes.schedule.rate_at]
    have : ¬ i < alloc.vec.Vec.len bands := by scalar_tac
    simp only [this, ↓reduceIte]
    have done : (bands.val.map band).drop i.val = [] := by simp; scalar_tac
    rw [done]
    simp [US.rateAt, rate_millionths top_ok]
  | succ n ih =>
    intro income
    rw [taxes.schedule.rate_at]
    have lt : i.val < bands.length := by omega
    have : i < alloc.vec.Vec.len bands := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨b, b_eq⟩
    have b_ok : b.rate.val ≤ 1000000 := rates b (by rw [b_eq]; exact List.getElem_mem _)
    have drop : (bands.val.map band).drop i.val = band b :: (bands.val.map band).drop (i.val + 1) := by
      have lt' : i.val < (bands.val.map band).length := by simpa using lt
      rw [b_eq, List.drop_eq_getElem_cons lt']
      simp
    rw [drop]
    split
    · rename_i hlt
      have : income.val < b.width.val := by scalar_tac
      simp [US.rateAt, band, this, rate_millionths b_ok]
    · rename_i hlt
      have : ¬ income.val < b.width.val := by scalar_tac
      step as ⟨i1, i1_eq⟩
      step as ⟨rest, rest_eq⟩
      step with ih i1 (by rw [i1_eq]; omega) rest as ⟨o, o_eq⟩
      simp only [US.rateAt, band, this, ↓reduceIte]
      rw [o_eq, i1_eq, rest_eq]

/-- The share of `tax` as its whole amounts per unit of `gain` and the rest. -/
theorem us_share_split (tax part gain : ℕ) :
    tax / gain * min part gain + share (tax - tax / gain * gain) part gain = share tax part gain := by
  unfold share
  rcases Nat.eq_zero_or_pos gain with h | h
  · subst h; simp
  · have e : tax - tax / gain * gain = tax % gain := by
      have := Nat.div_add_mod tax gain; rw [Nat.mul_comm] at this; omega
    rw [e]
    conv_rhs => rw [← Nat.div_add_mod tax gain]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_add_div h]

/-- **How much of a gain the limit counts is at most the gain's tax**, in millionths. -/
theorem us_counted_le (top : Rate) (rates : Schedule) (below gain part : ℕ) :
    US.counted top rates below gain part ≤ 1000000 * gain := by
  have := US.owed_raise_le rates.bands rates.top (fun b _ => b.rate.le_whole) rates.top.le_whole below gain
  have := share_le (Schedule.owed rates.bands rates.top (below + gain) - Schedule.owed rates.bands rates.top below)
    part gain
  have := Nat.div_le_self (share (Schedule.owed rates.bands rates.top (below + gain) -
    Schedule.owed rates.bands rates.top below) part gain) top.millionths
  unfold US.counted
  omega

@[step]
theorem counted_spec (top : U128) (rates : taxes.schedule.Schedule) (below gain part : U128) (ok : scheduleOk rates)
    (top_ok : top.val ≤ 1000000) (hb : below.val ≤ 4 * big) (hg : gain.val ≤ 4 * big) :
    taxes.us.counted top rates below gain part ⦃ r =>
      r.val = US.counted (rate top) (schedule rates) below.val gain.val part.val ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  have raise := US.owed_raise_le (schedule rates).bands (schedule rates).top (fun b _ => b.rate.le_whole)
    (schedule rates).top.le_whole below.val gain.val
  unfold taxes.us.counted
  step as ⟨x, x_eq⟩
  have : 1000000 * x.val ≤ U128.max := by omega
  step with owed_all_spec rates x ok this as ⟨o1, o1_eq⟩
  have : 1000000 * below.val ≤ U128.max := by omega
  step with owed_all_spec rates below ok this as ⟨o2, o2_eq⟩
  step as ⟨tax, tax_eq⟩
  have htax : tax.val ≤ gain.val * 1000000 := by
    rw [tax_eq, o1_eq, o2_eq, x_eq]; omega
  step as ⟨each, each_eq⟩
  have he : each.val ≤ 1000000 := by rw [each_eq]; exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; omega)
  step as ⟨m, m_eq⟩
  have hm : m.val ≤ gain.val := by rw [m_eq]; exact Nat.min_le_right _ _
  have : each.val * m.val ≤ U128.max := us_fits (m := 1) (n := 4) (by omega) (by omega) (by decide)
  step as ⟨p1, p1_eq⟩
  have hp2 : each.val * gain.val ≤ tax.val := by rw [each_eq]; exact Nat.div_mul_le_self _ _
  step as ⟨p2, p2_eq⟩
  step as ⟨rest, rest_eq⟩
  have hr : rest.val ≤ gain.val := by
    rw [rest_eq, p2_eq, each_eq]
    rcases Nat.eq_zero_or_pos gain.val with z | z
    · omega
    · have := Nat.div_add_mod tax.val gain.val
      have := Nat.mod_lt tax.val z
      have : tax.val / gain.val * gain.val = gain.val * (tax.val / gain.val) := Nat.mul_comm _ _
      omega
  have : rest.val * min part.val gain.val ≤ U128.max :=
    us_fits (m := 4) (n := 4) (by omega) (le_trans (Nat.min_le_right _ _) hg) (by decide)
  step with share_spec rest part gain this as ⟨s, s_eq⟩
  have := share_le rest.val part.val gain.val
  have : p1.val + s.val ≤ U128.max := by
    have : p1.val ≤ 1000000 * gain.val := by
      rw [p1_eq]; exact le_trans (Nat.mul_le_mul_right _ he) (Nat.mul_le_mul_left _ hm)
    omega
  step as ⟨sum, sum_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, sum_eq, p1_eq, s_eq, rest_eq, p2_eq, each_eq, m_eq, tax_eq, o1_eq, o2_eq, x_eq]
  simp only [US.counted, rate_millionths top_ok]
  rw [us_share_split]

theorem us_preferredTaxed_le (y : US.Rates) (f : US.Filing) (t : US.Totals) :
    US.preferredTaxed y f t ≤ US.taxableIncome y f t := Nat.min_le_right _ _

theorem us_regularBase_le (y : US.Rates) (f : US.Filing) (t : US.Totals) :
    US.regularBase y f t ≤ US.taxableIncome y f t := Nat.sub_le _ _

@[step]
theorem preferred_taxed_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.preferred_taxed y f t ⦃ r => r.val = US.preferredTaxed y' (filing f) (totals t) ⦄ := by
  unfold taxes.us.preferred_taxed
  step with preferred_spec t small as ⟨p, p_eq⟩
  step with taxable_income_spec y f t y' hy fs small as ⟨i, i_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, p_eq, i_eq]; rfl

@[step]
theorem differential_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.differential y f t ⦃ r => r = decide (US.differential y' (filing f) (totals t)) ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  have := us_taxableIncome_le y' (filing f) (totals t)
  have := us_agi_le (filing f) small
  have := us_preferredTaxed_le y' (filing f) (totals t)
  have := us_regularBase_le y' (filing f) (totals t)
  unfold taxes.us.differential
  step with regular_base_spec y f t y' hy fs small as ⟨b, b_eq⟩
  step as ⟨o, o_eq⟩
  split
  · rename_i hpos
    step as ⟨s, s_eq⟩
    step with preferred_taxed_spec y f t y' hy fs small as ⟨p, p_eq⟩
    subst o_eq s_eq
    step with stacked_spec _ _ b p b (ok.1 (filing f)).1 (ok.1 (filing f)).2.1 (by omega) (by omega) (by omega)
      as ⟨st, st_eq⟩
    step with taxable_income_spec y f t y' hy fs small as ⟨i, i_eq⟩
    have : 1000000 * i.val ≤ U128.max := by omega
    step with owed_all_spec _ i (ok.1 (filing f)).1 this as ⟨w, w_eq⟩
    have hb : 0 < b.val := by scalar_tac
    simp only [US.differential, hy, us_figures_ordinary, us_figures_capitalGains, ← b_eq, ← p_eq, ← i_eq, hb, true_and]
    rw [← st_eq, ← w_eq]
    simp
  · rename_i hpos
    have hb : ¬ 0 < b.val := by scalar_tac
    simp [US.differential, ← b_eq, hb]

@[step]
theorem preferred_total_spec (t : taxes.us.Totals) (small : usTotalsWithin big (totals t)) :
    taxes.us.preferred_total t ⦃ r => r.val = US.sumOf US.groupings fun g => (totals t).preferredIn g.1 g.2 ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := us_preferred_facts small
  unfold taxes.us.preferred_total
  step with us_all_sources_spec t.preferred.passive (by omega) as ⟨p, p_eq⟩
  step with us_all_sources_spec t.preferred.general (by omega) as ⟨g, g_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, p_eq, g_eq]
  simp [US.sumOf, US.groupings, totals, baskets, perCategory, amounts, perSource]
  omega

@[step]
theorem gain_part_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (c : taxes.us.Category)
    (s : taxes.Source) (y' : US.Rates) (hy : y'.toFigures = figures y) (fs : usFiguresSmall y)
    (small : usTotalsWithin big (totals t)) :
    taxes.us.gain_part y f t c s ⦃ r =>
      r.val = US.gainPart y' (filing f) (totals t) (totals t).preferredIn (category c) (source s) ⦄ := by
  have := us_big_eq
  have := us_taxableIncome_le y' (filing f) (totals t)
  have := us_agi_le (filing f) small
  have := us_preferredTaxed_le y' (filing f) (totals t)
  unfold taxes.us.gain_part
  step with preferred_taxed_spec y f t y' hy fs small as ⟨p, p_eq⟩
  step as ⟨b, b_eq⟩
  step with preferred_total_spec t small as ⟨w, w_eq⟩
  have hb : b.val ≤ big := by rw [b_eq]; exact us_baskets_le (us_preferred_facts small) _ _
  have : p.val * min b.val w.val ≤ U128.max :=
    us_fits (m := 4) (n := 1) (by omega) (le_trans (Nat.min_le_left _ _) (by omega)) (by decide)
  step with share_spec p b w this as ⟨r, r_eq⟩
  rw [r_eq, p_eq, b_eq, w_eq]; rfl

theorem us_gainPart_le (y : US.Rates) (f : US.Filing) (t : US.Totals) (pref : US.Category → Source → ℕ)
    (c : US.Category) (s : Source) : US.gainPart y f t pref c s ≤ US.preferredTaxed y f t := share_le _ _ _

@[step]
theorem foreign_preferred_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.foreign_preferred y f t ⦃ r => r.val = US.foreignPreferred y' (filing f) (totals t) (totals t).preferredIn ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  have := us_taxableIncome_le y' (filing f) (totals t)
  have := us_agi_le (filing f) small
  have := us_preferredTaxed_le y' (filing f) (totals t)
  have g := us_gainPart_le y' (filing f) (totals t) (totals t).preferredIn
  unfold taxes.us.foreign_preferred
  step with gain_part_spec y f t .Passive .Canada y' hy fs small as ⟨a, a_eq⟩
  step with gain_part_spec y f t .Passive .Resourced y' hy fs small as ⟨b, b_eq⟩
  have := g .passive .canada; have := g .passive .resourced
  have : a.val + b.val ≤ U128.max := by rw [a_eq, b_eq]; simp only [category, source]; omega
  step as ⟨x, x_eq⟩
  step with gain_part_spec y f t .General .Canada y' hy fs small as ⟨c, c_eq⟩
  have := g .general .canada; have := g .general .resourced
  have : x.val + c.val ≤ U128.max := by rw [x_eq, a_eq, b_eq, c_eq]; simp only [category, source]; omega
  step as ⟨z, z_eq⟩
  step with gain_part_spec y f t .General .Resourced y' hy fs small as ⟨d, d_eq⟩
  have : z.val + d.val ≤ U128.max := by
    rw [z_eq, x_eq, a_eq, b_eq, c_eq, d_eq]; simp only [category, source]; omega
  step as ⟨r, r_eq⟩
  rw [r_eq, z_eq, x_eq, a_eq, b_eq, c_eq, d_eq]
  simp [US.foreignPreferred, US.baskets, category, source, Nat.add_assoc]

@[step]
theorem counted_part_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (part : U128)
    (y' : US.Rates) (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y)
    (small : usTotalsWithin big (totals t)) :
    taxes.us.counted_part y f t part ⦃ r => r.val = US.countedPart y' (filing f) (totals t) part.val ⦄ := by
  have := us_taxableIncome_le y' (filing f) (totals t)
  have := us_agi_le (filing f) small
  have := us_preferredTaxed_le y' (filing f) (totals t)
  have := us_regularBase_le y' (filing f) (totals t)
  unfold taxes.us.counted_part
  step as ⟨o, o_eq⟩
  step as ⟨s, s_eq⟩
  step with regular_base_spec y f t y' hy fs small as ⟨b, b_eq⟩
  step with preferred_taxed_spec y f t y' hy fs small as ⟨p, p_eq⟩
  subst o_eq s_eq
  step with counted_spec _ _ b p part (ok.1 (filing f)).2.1 (ok.1 (filing f)).1.2 (by omega) (by omega) as ⟨r, r_eq⟩
  rw [r_eq, b_eq, p_eq]
  simp only [US.countedPart, hy, us_figures_ordinary, us_figures_capitalGains, schedule]

theorem us_highestGainRate : US.highestGainRate.millionths = 280000 := rfl

theorem us_pct26 (h : 26 ≤ 100) : (US.pct 26 h).millionths = 260000 := rfl

@[step]
theorem elects_out_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.elects_out y f t ⦃ r => r = decide (US.electsOut y' (filing f) (totals t) (totals t).preferredIn) ⦄ := by
  unfold taxes.us.elects_out taxes.us.highest_gain_rate
  step as ⟨o, o_eq⟩
  step as ⟨m, m_eq⟩
  step with taxable_excess_spec y f t y' hy ok fs small as ⟨x, x_eq⟩
  step with regular_base_spec y f t y' hy fs small as ⟨b, b_eq⟩
  step as ⟨b1, b1_eq⟩
  subst o_eq m_eq
  step with rate_at_spec _ _ (ok.1 (filing f)).1.1 (ok.1 (filing f)).1.2 0#usize b1 as ⟨r1, r1_eq⟩
  have hA : US.rateAt (y'.ordinary (filing f)).bands (y'.ordinary (filing f)).top
      (US.regularBase y' (filing f) (totals t) - 1) = r1.val := by
    rw [r1_eq, b1_eq, b_eq, hy, us_figures_ordinary]; simp [schedule]
  split
  · rename_i lA
    have lA' : r1.val ≤ 280000 := by scalar_tac
    step with foreign_preferred_spec y f t y' hy fs small as ⟨fp, fp_eq⟩
    split
    · rename_i lB
      have lB' : fp.val < 2000000 := by scalar_tac
      step with tentative_tax_spec y f t y' hy ok fs small as ⟨te, te_eq⟩
      step with regular_tax_spec y f t y' hy ok fs small as ⟨re, re_eq⟩
      split
      · rename_i lC
        have lC' : te.val ≤ re.val := by scalar_tac
        have : US.electsOut y' (filing f) (totals t) (totals t).preferredIn :=
          ⟨by rw [hA, us_highestGainRate]; exact lA', by rw [← fp_eq]; exact lB',
            Or.inl (by rw [← te_eq, ← re_eq]; exact lC')⟩
        simp [this]
      · rename_i lC
        have lC' : ¬ te.val ≤ re.val := by scalar_tac
        step with preferred_spec t small as ⟨p, p_eq⟩
        step as ⟨p8, p8_eq⟩
        step as ⟨p9, p9_eq⟩
        step as ⟨p10, p10_eq⟩
        step with rate_at_spec _ _ (ok.1 (filing f)).2.2.1 (ok.1 (filing f)).2.2.2 0#usize p10 as ⟨r2, r2_eq⟩
        have hD : US.rateAt (y'.minimum (filing f)).bands (y'.minimum (filing f)).top
            (US.taxableExcess y' (filing f) (totals t) - min (totals t).preferred (US.taxableExcess y' (filing f) (totals t)) - 1)
              = r2.val := by
          rw [r2_eq, p10_eq, p9_eq, p8_eq, p_eq, x_eq, hy, us_figures_minimum]; simp [schedule]
        have iff : US.electsOut y' (filing f) (totals t) (totals t).preferredIn ↔ r2.val ≤ 260000 := by
          simp only [US.electsOut, hA, us_highestGainRate, ← fp_eq, ← te_eq, ← re_eq, hD, us_pct26]
          simp [lA', lB', lC']
        simp only [iff]
        rw [decide_eq_decide]
        constructor <;> intro <;> scalar_tac
    · rename_i lB
      have lB' : ¬ fp.val < 2000000 := by scalar_tac
      have : ¬ US.electsOut y' (filing f) (totals t) (totals t).preferredIn := fun h => lB' (by rw [fp_eq]; exact h.2.1)
      simp [this]
  · rename_i lA
    have lA' : ¬ r1.val ≤ 280000 := by scalar_tac
    have : ¬ US.electsOut y' (filing f) (totals t) (totals t).preferredIn :=
      fun h => lA' (by have := h.1; rw [hA, us_highestGainRate] at this; exact this)
    simp [this]

@[step]
theorem adjusts_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.adjusts y f t ⦃ r => r = decide (US.adjusts y' (filing f) (totals t) (totals t).preferredIn) ⦄ := by
  unfold taxes.us.adjusts
  step with differential_spec y f t y' hy ok fs small as ⟨d, d_eq⟩
  split
  · rename_i hd
    step with elects_out_spec y f t y' hy ok fs small as ⟨e, e_eq⟩
    have : US.differential y' (filing f) (totals t) := by simpa [hd] using d_eq.symm
    subst e_eq
    simp [US.adjusts, this]
  · rename_i hd
    have : ¬ US.differential y' (filing f) (totals t) := by simpa [hd] using d_eq.symm
    simp [US.adjusts, this]

@[step]
theorem less_uncounted_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals)
    (shares : taxes.us.PerCategory (taxes.PerSource U128)) (c : taxes.us.Category) (s : taxes.Source) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.less_uncounted y f t shares c s ⦃ r => r.val = baskets shares (category c) (source s) -
      (US.gainPart y' (filing f) (totals t) (totals t).preferredIn (category c) (source s) -
        US.countedPart y' (filing f) (totals t)
          (US.gainPart y' (filing f) (totals t) (totals t).preferredIn (category c) (source s))) ⦄ := by
  unfold taxes.us.less_uncounted
  step with gain_part_spec y f t c s y' hy fs small as ⟨g, g_eq⟩
  step as ⟨b, b_eq⟩
  step with counted_part_spec y f t g y' hy ok fs small as ⟨k, k_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, d_eq, b_eq, k_eq, g_eq]

@[step]
theorem less_uncounted_sources_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals)
    (shares : taxes.us.PerCategory (taxes.PerSource U128)) (c : taxes.us.Category) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.less_uncounted_sources y f t shares c ⦃ r => ∀ s, amounts r s = baskets shares (category c) s -
      (US.gainPart y' (filing f) (totals t) (totals t).preferredIn (category c) s -
        US.countedPart y' (filing f) (totals t) (US.gainPart y' (filing f) (totals t) (totals t).preferredIn (category c) s)) ⦄ := by
  unfold taxes.us.less_uncounted_sources
  step with less_uncounted_spec y f t shares c .Us y' hy ok fs small as ⟨a, a_eq⟩
  step with less_uncounted_spec y f t shares c .Canada y' hy ok fs small as ⟨b, b_eq⟩
  step with less_uncounted_spec y f t shares c .Resourced y' hy ok fs small as ⟨d, d_eq⟩
  intro s
  cases s
  · exact a_eq
  · exact b_eq
  · exact d_eq

/-! ### A foreign capital loss -/

theorem us_lossSpread_le (f : US.Filing) (t : US.Totals) (whole : ℕ) : US.lossSpread f t whole ≤ t.foreignLoss :=
  (share_le _ _ _).trans (Nat.sub_le _ _)

theorem us_lossOffset_le (t : US.Totals) (pref : US.Category → Source → ℕ) : US.lossOffset t pref ≤ t.foreignLoss :=
  Nat.min_le_left _ _

theorem us_lossUncounted_le (t : US.Totals) (pref : US.Category → Source → ℕ) (top : Rate) (rates : Schedule)
    (below gain : ℕ) : US.lossUncounted t pref top rates below gain ≤ t.foreignLoss :=
  (Nat.sub_le _ _).trans (us_lossOffset_le t pref)

/-- **An adjusted loss leaves each basket at most what it bears and the loss.** -/
theorem us_withLoss_le (f : US.Filing) (t : US.Totals) (pref : US.Category → Source → ℕ) (whole gain uncounted back : ℕ)
    (hb : back ≤ t.foreignLoss) (c : US.Category) (s : Source) :
    US.withLoss f t pref whole gain uncounted back c s ≤ whole + t.foreignLoss := by
  have bear : ∀ c s, US.bears f t whole c s ≤ whole := fun _ _ => share_le _ _ _
  have := bear c s
  have := us_lossSpread_le f t whole
  have before : ∀ c s, US.beforeSpread f t pref whole gain uncounted c s ≤ whole + t.foreignLoss := fun c s => by
    have := bear c s
    have := share_le (US.lossSpread f t whole) (US.bears f t whole c s)
      (US.bears f t whole .passive .resourced + US.bears f t whole .general .canada +
        US.bears f t whole .general .resourced)
    unfold US.beforeSpread
    omega
  have := before c s
  cases c <;> cases s <;> simp only [US.withLoss] <;> omega

@[step]
theorem loss_applies_spec (t : taxes.us.Totals) :
    taxes.us.loss_applies t ⦃ r => r = decide (US.lossApplies (totals t)) ⦄ := by
  unfold taxes.us.loss_applies
  split
  · rename_i h
    have h' : 0 < t.foreign_loss.val := by scalar_tac
    step as ⟨n, n_eq⟩
    simp only [US.lossApplies, totals, ← n_eq, h', true_and]
    rw [decide_eq_decide]
    constructor <;> intro <;> scalar_tac
  · rename_i h
    have h' : ¬ 0 < t.foreign_loss.val := by scalar_tac
    simp [US.lossApplies, totals, h']

@[step]
theorem loss_offset_spec (t : taxes.us.Totals) (small : usTotalsWithin big (totals t)) :
    taxes.us.loss_offset t ⦃ r => r.val = US.lossOffset (totals t) (totals t).preferredIn ⦄ := by
  unfold taxes.us.loss_offset
  step with preferred_total_spec t small as ⟨a, a_eq⟩
  step with preferred_spec t small as ⟨b, b_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, d_eq, a_eq, b_eq]; rfl

@[step]
theorem basket_uncounted_spec (t : taxes.us.Totals) (gain uncounted cell : U128)
    (small : usTotalsWithin big (totals t)) (hg : gain.val ≤ big) (hc : cell.val ≤ big) :
    taxes.us.basket_uncounted t gain uncounted cell ⦃ r =>
      ∀ c s, cell.val = (totals t).preferredIn c s →
        r.val = US.basketUncounted (totals t) (totals t).preferredIn gain.val uncounted.val c s ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  have := (us_lossOffset_le (totals t) (totals t).preferredIn).trans small.foreignLoss
  unfold taxes.us.basket_uncounted
  step with loss_offset_spec t small as ⟨o, o_eq⟩
  step as ⟨g, g_eq⟩
  step with preferred_total_spec t small as ⟨w, w_eq⟩
  have : g.val * min cell.val w.val ≤ U128.max :=
    us_fits (m := 2) (n := 1) (by omega) (le_trans (Nat.min_le_left _ _) (by omega)) (by decide)
  step with share_spec g cell w this as ⟨part, part_eq⟩
  have := share_le g.val cell.val w.val
  have : part.val * min uncounted.val gain.val ≤ U128.max :=
    us_fits (m := 2) (n := 1) (by omega) (le_trans (Nat.min_le_right _ _) (by omega)) (by decide)
  step with share_spec part uncounted gain this as ⟨r, r_eq⟩
  rename_i c s h
  rw [r_eq, part_eq, g_eq, o_eq, w_eq, h]; rfl

/-- An amount at the average of a tax on `slice`, by its whole amounts per unit and the rest. -/
theorem us_average_split (offset tax slice : ℕ) :
    tax / slice * offset + share offset (tax - tax / slice * slice) slice = offset * tax / slice := by
  unfold share
  rcases Nat.eq_zero_or_pos slice with h | h
  · subst h; simp
  · have e : tax - tax / slice * slice = tax % slice := by
      have := Nat.div_add_mod tax slice; rw [Nat.mul_comm] at this; omega
    rw [e, Nat.min_eq_left (Nat.mod_lt _ h).le]
    conv_rhs => rw [← Nat.div_add_mod tax slice]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm offset slice, Nat.mul_assoc, Nat.mul_add_div h, Nat.mul_comm offset (tax % slice),
      Nat.mul_comm offset (tax / slice)]

@[step]
theorem loss_uncounted_spec (t : taxes.us.Totals) (top : U128) (rates : taxes.schedule.Schedule) (below gain : U128)
    (small : usTotalsWithin big (totals t)) (ok : scheduleOk rates) (top_ok : top.val ≤ 1000000)
    (hb : below.val ≤ 4 * big) (hg : gain.val ≤ big) :
    taxes.us.loss_uncounted t top rates below gain ⦃ r =>
      r.val = US.lossUncounted (totals t) (totals t).preferredIn (rate top) (schedule rates) below.val gain.val ∧
        r.val ≤ big ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  have ho := (us_lossOffset_le (totals t) (totals t).preferredIn).trans small.foreignLoss
  have hn : (capital t.capital).netGain ≤ big :=
    (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans small.gains))
  unfold taxes.us.loss_uncounted
  step with loss_offset_spec t small as ⟨o, o_eq⟩
  step as ⟨n, n_eq⟩
  step as ⟨h, h_eq⟩
  have : gain.val * min o.val h.val ≤ U128.max :=
    us_fits (m := 1) (n := 1) (by omega) (le_trans (Nat.min_le_left _ _) (by omega)) (by decide)
  step with share_spec gain o h this as ⟨slice, slice_eq⟩
  have hs : slice.val ≤ gain.val := by rw [slice_eq]; exact share_le _ _ _
  step as ⟨x, x_eq⟩
  have : 1000000 * x.val ≤ U128.max := by omega
  step with owed_all_spec rates x ok this as ⟨o1, o1_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨z, z_eq⟩
  have : 1000000 * z.val ≤ U128.max := by omega
  step with owed_all_spec rates z ok this as ⟨o2, o2_eq⟩
  step as ⟨tax, tax_eq⟩
  have raise := US.owed_raise_le (schedule rates).bands (schedule rates).top (fun b _ => b.rate.le_whole)
    (schedule rates).top.le_whole z.val slice.val
  have top_eq : z.val + slice.val = x.val := by omega
  rw [top_eq] at raise
  have htax : tax.val ≤ slice.val * 1000000 := by rw [tax_eq, o1_eq, o2_eq]; omega
  step as ⟨each, each_eq⟩
  have he : each.val ≤ 1000000 := by rw [each_eq]; exact Nat.div_le_of_le_mul (by omega)
  have hp : each.val * slice.val ≤ tax.val := by rw [each_eq]; exact Nat.div_mul_le_self _ _
  step as ⟨p, p_eq⟩
  step as ⟨rem, rem_eq⟩
  have : o.val * min rem.val slice.val ≤ U128.max :=
    us_fits (m := 1) (n := 1) (by omega) (le_trans (Nat.min_le_right _ _) (by omega)) (by decide)
  step with share_spec o rem slice this as ⟨rest, rest_eq⟩
  have := share_le o.val rem.val slice.val
  have hq : each.val * o.val ≤ 1000000 * big := Nat.mul_le_mul he (by omega)
  step as ⟨q, q_eq⟩
  step as ⟨sum, sum_eq⟩
  step as ⟨k, k_eq⟩
  step as ⟨r, r_eq⟩
  refine ⟨?_, by omega⟩
  have split := us_average_split o.val tax.val slice.val
  rw [r_eq, k_eq, sum_eq, q_eq, rest_eq, rem_eq, p_eq, each_eq, split, tax_eq, o1_eq, o2_eq, z_eq, d_eq, x_eq,
    slice_eq, h_eq, n_eq, o_eq]
  simp only [US.lossUncounted, rate_millionths top_ok]
  rfl

@[step]
theorem loss_spread_spec (f : taxes.us.Filing) (t : taxes.us.Totals) (whole : U128)
    (small : usTotalsWithin big (totals t)) (hw : whole.val ≤ 8 * big) :
    taxes.us.loss_spread f t whole ⦃ r => r.val = US.lossSpread (filing f) (totals t) whole.val ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  have l1 : t.foreign_loss.val ≤ big := small.foreignLoss
  have l2 : t.own_income.val ≤ big := small.ownIncome
  have l3 : t.own_gain.val ≤ big := small.ownGain
  unfold taxes.us.loss_spread
  step as ⟨o, o_eq⟩
  step as ⟨l, l_eq⟩
  step with us_gross_spec f t small as ⟨g, g_eq⟩
  have : l.val * min whole.val g.val ≤ U128.max :=
    us_fits (m := 1) (n := 8) (by omega) (le_trans (Nat.min_le_left _ _) hw) (by decide)
  step with share_spec l whole g this as ⟨r, r_eq⟩
  rw [r_eq, l_eq, o_eq, g_eq]; rfl

/-- **The Rust limits' incomes with a foreign capital loss are the specification's** (`US.withLoss`). -/
@[step]
theorem with_loss_spec (f : US.Filing) (t : taxes.us.Totals) (shares : taxes.us.PerCategory (taxes.PerSource U128))
    (spread gain uncounted back : U128) (whole : ℕ) (small : usTotalsWithin big (totals t))
    (sh : baskets shares = US.bears f (totals t) whole) (sp : spread.val = US.lossSpread f (totals t) whole)
    (hw : whole ≤ 8 * big) (hg : gain.val ≤ big) (hb : back.val ≤ big) :
    taxes.us.with_loss t shares spread gain uncounted back ⦃ r =>
      baskets r = US.withLoss f (totals t) (totals t).preferredIn whole gain.val uncounted.val back.val ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  have bear : ∀ c s, US.bears f (totals t) whole c s ≤ whole := fun _ _ => share_le _ _ _
  have hs : spread.val ≤ big := by rw [sp]; exact (us_lossSpread_le _ _ _).trans small.foreignLoss
  have ho := (us_lossOffset_le (totals t) (totals t).preferredIn).trans small.foreignLoss
  obtain ⟨⟨-, p2, p3⟩, ⟨-, g2, g3⟩⟩ := us_preferred_facts small
  have e1 : shares.passive.canada.val = US.bears f (totals t) whole .passive .canada := by rw [← sh]; rfl
  have e2 : shares.passive.resourced.val = US.bears f (totals t) whole .passive .resourced := by rw [← sh]; rfl
  have e3 : shares.general.canada.val = US.bears f (totals t) whole .general .canada := by rw [← sh]; rfl
  have e4 : shares.general.resourced.val = US.bears f (totals t) whole .general .resourced := by rw [← sh]; rfl
  have b1 := bear .passive .canada; have b2 := bear .passive .resourced
  have b3 := bear .general .canada; have b4 := bear .general .resourced
  have fits : ∀ a : U128, spread.val * min a.val (shares.passive.resourced.val + shares.general.canada.val +
      shares.general.resourced.val) ≤ U128.max := fun a =>
    us_fits (m := 1) (n := 24) (by omega) (le_trans (Nat.min_le_right _ _) (by omega)) (by decide)
  unfold taxes.us.with_loss
  step as ⟨have1, have1_eq⟩
  step with basket_uncounted_spec t gain uncounted _ small hg p2 as ⟨u1, u1_eq⟩
  have u1_eq := u1_eq .passive .canada rfl
  have unc : ∀ c s, US.basketUncounted (totals t) (totals t).preferredIn gain.val uncounted.val c s ≤ 2 * big :=
    fun c s => (share_le _ _ _).trans ((share_le _ _ _).trans (by omega))
  have := unc .passive .canada
  step as ⟨need, need_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨left, left_eq⟩
  step as ⟨x1, x1_eq⟩
  step as ⟨others, others_eq⟩
  have fitsO : ∀ a : U128, spread.val * min a.val others.val ≤ U128.max := by
    rw [others_eq, x1_eq]; exact fits
  have cut : ∀ a, share spread.val a others.val ≤ big := fun a => (share_le _ _ _).trans hs
  step with share_spec spread shares.passive.resourced others (fitsO _) as ⟨s1, s1_eq⟩
  have := cut shares.passive.resourced.val
  step as ⟨y1, y1_eq⟩
  step with basket_uncounted_spec t gain uncounted _ small hg p3 as ⟨v1, v1_eq⟩
  have v1_eq := v1_eq .passive .resourced rfl
  step as ⟨a, a_eq⟩
  step with share_spec spread shares.general.canada others (fitsO _) as ⟨s2, s2_eq⟩
  have := cut shares.general.canada.val
  step as ⟨y2, y2_eq⟩
  step with basket_uncounted_spec t gain uncounted _ small hg g2 as ⟨v2, v2_eq⟩
  have v2_eq := v2_eq .general .canada rfl
  step as ⟨b, b_eq⟩
  step with share_spec spread shares.general.resourced others (fitsO _) as ⟨s3, s3_eq⟩
  have := cut shares.general.resourced.val
  step as ⟨y3, y3_eq⟩
  step with basket_uncounted_spec t gain uncounted _ small hg g3 as ⟨v3, v3_eq⟩
  have v3_eq := v3_eq .general .resourced rfl
  step as ⟨c, c_eq⟩
  have la : a.val ≤ 9 * big := by omega
  have lb : b.val ≤ 9 * big := by omega
  have lc : c.val ≤ 9 * big := by omega
  step as ⟨ab, ab_eq⟩
  step as ⟨total, total_eq⟩
  have fitsL : ∀ a : U128, left.val * min a.val total.val ≤ U128.max := fun a =>
    us_fits (m := 1) (n := 27) (by omega) (le_trans (Nat.min_le_right _ _) (by omega)) (by decide)
  step as ⟨r1, r1_eq⟩
  step with share_spec left a total (fitsL _) as ⟨l1, l1_eq⟩
  step as ⟨r2, r2_eq⟩
  step with share_spec left b total (fitsL _) as ⟨l2, l2_eq⟩
  step as ⟨r3, r3_eq⟩
  step with share_spec left c total (fitsL _) as ⟨l3, l3_eq⟩
  step as ⟨r4, r4_eq⟩
  have ha : a.val = US.beforeSpread f (totals t) (totals t).preferredIn whole gain.val uncounted.val .passive .resourced := by
    rw [a_eq, y1_eq, s1_eq, v1_eq, others_eq, x1_eq, e2, e3, e4, sp]; rfl
  have hb : b.val = US.beforeSpread f (totals t) (totals t).preferredIn whole gain.val uncounted.val .general .canada := by
    rw [b_eq, y2_eq, s2_eq, v2_eq, others_eq, x1_eq, e2, e3, e4, sp]; rfl
  have hc : c.val = US.beforeSpread f (totals t) (totals t).preferredIn whole gain.val uncounted.val .general .resourced := by
    rw [c_eq, y3_eq, s3_eq, v3_eq, others_eq, x1_eq, e2, e3, e4, sp]; rfl
  have hl : left.val = US.adjustedSpread f (totals t) (totals t).preferredIn whole gain.val uncounted.val back.val := by
    rw [left_eq, d_eq, need_eq, have1_eq, u1_eq, e1, sp]; rfl
  funext k s
  cases k <;> cases s
  · exact congrFun (congrFun sh .passive) .us
  · show r1.val = _
    rw [r1_eq, need_eq, have1_eq, u1_eq, e1, sp]; rfl
  · show r2.val = _
    rw [r2_eq, l1_eq, total_eq, ab_eq, hl, ha, hb, hc]; rfl
  · exact congrFun (congrFun sh .general) .us
  · show r3.val = _
    rw [r3_eq, l2_eq, total_eq, ab_eq, hl, ha, hb, hc]; rfl
  · show r4.val = _
    rw [r4_eq, l3_eq, total_eq, ab_eq, hl, ha, hb, hc]; rfl

theorem us_limitIncome_le (y : US.Rates) (f : US.Filing) (t : US.Totals) (pref : US.Category → Source → ℕ)
    (c : US.Category) (s : Source) : US.limitIncome y f t pref c s ≤ US.taxableIncome y f t + t.foreignLoss := by
  have : US.bears f t (US.taxableIncome y f t) c s ≤ US.taxableIncome y f t := share_le _ _ _
  have := us_withLoss_le f t pref (US.taxableIncome y f t) (US.preferredTaxed y f t)
    (US.preferredTaxed y f t - US.countedPart y f t (US.preferredTaxed y f t)) _
    (us_lossUncounted_le t pref (y.ordinary f).top (y.capitalGains f) (US.regularBase y f t)
      (US.preferredTaxed y f t)) c s
  unfold US.limitIncome; split_ifs <;> omega

/-- **The Rust limit is the specification's**: its whole and each basket's income. -/
@[step]
theorem limit_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.limit y f t ⦃ l => l.whole.val = US.limitWhole y' (filing f) (totals t) (totals t).preferredIn ∧
      baskets l.income = US.limitIncome y' (filing f) (totals t) (totals t).preferredIn ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  have := us_taxableIncome_le y' (filing f) (totals t)
  have := us_agi_le (filing f) small
  have := us_preferredTaxed_le y' (filing f) (totals t)
  have := us_regularBase_le y' (filing f) (totals t)
  unfold taxes.us.limit
  step with taxable_income_spec y f t y' hy fs small as ⟨i, i_eq⟩
  step with bears_all_spec f t i small (by rw [i_eq]; omega) as ⟨sh, sh_eq⟩
  step with adjusts_spec y f t y' hy ok fs small as ⟨a, a_eq⟩
  split
  · rename_i ha
    have hadj : US.adjusts y' (filing f) (totals t) (totals t).preferredIn := by simpa [ha] using a_eq.symm
    step with preferred_taxed_spec y f t y' hy fs small as ⟨p, p_eq⟩
    step with counted_part_spec y f t p y' hy ok fs small as ⟨k, k_eq⟩
    step with regular_base_spec y f t y' hy fs small as ⟨b, b_eq⟩
    have := us_counted_le (y'.ordinary (filing f)).top (y'.capitalGains (filing f))
      (US.regularBase y' (filing f) (totals t)) (US.preferredTaxed y' (filing f) (totals t)) p.val
    have : b.val + k.val ≤ U128.max := by
      rw [b_eq, k_eq]; simp only [US.countedPart] at *; omega
    step as ⟨w, w_eq⟩
    step with loss_applies_spec t as ⟨la, la_eq⟩
    have hwhole : w.val = US.limitWhole y' (filing f) (totals t) (totals t).preferredIn := by
      simp only [US.limitWhole, hadj, ↓reduceIte]; rw [w_eq, b_eq, k_eq, p_eq]
    split
    · rename_i hl
      have hloss : US.lossApplies (totals t) := by simpa [hl] using la_eq.symm
      have gainSmall : p.val ≤ big := by
        rw [p_eq]; exact (Nat.min_le_left _ _).trans ((us_preferred_le _).trans small.preferred)
      step with loss_spread_spec f t i small (by omega) as ⟨sp, sp_eq⟩
      step as ⟨o, o_eq⟩
      step as ⟨cg, cg_eq⟩
      step with regular_base_spec y f t y' hy fs small as ⟨b', b'_eq⟩
      subst o_eq cg_eq
      step with loss_uncounted_spec t _ _ b' p small (ok.1 (filing f)).2.1 (ok.1 (filing f)).1.2 (by omega) gainSmall
        as ⟨bk, bk_eq, bk_le⟩
      step as ⟨u, u_eq⟩
      step with with_loss_spec (filing f) t sh sp p u bk i.val small sh_eq sp_eq (by omega) gainSmall bk_le as ⟨r, r_eq⟩
      refine ⟨hwhole, ?_⟩
      funext c s
      simp only [US.limitIncome, hadj, hloss, and_self, ↓reduceIte]
      rw [r_eq, bk_eq, u_eq, k_eq, b'_eq, p_eq, i_eq]
      simp only [hy, us_figures_ordinary, us_figures_capitalGains, schedule]
    · rename_i hl
      have hloss : ¬ US.lossApplies (totals t) := by simpa [hl] using la_eq.symm
      step with less_uncounted_sources_spec y f t sh .Passive y' hy ok fs small as ⟨ps, ps_eq⟩
      step with less_uncounted_sources_spec y f t sh .General y' hy ok fs small as ⟨gs, gs_eq⟩
      refine ⟨hwhole, ?_⟩
      funext c s
      simp only [US.limitIncome, hadj, hloss, and_false, ↓reduceIte]
      cases c
      · have := ps_eq s; rw [sh_eq, i_eq] at this; exact this
      · have := gs_eq s; rw [sh_eq, i_eq] at this; exact this
  · rename_i ha
    have hadj : ¬ US.adjusts y' (filing f) (totals t) (totals t).preferredIn := by simpa [ha] using a_eq.symm
    simp only [WP.spec_ok]
    refine ⟨?_, ?_⟩
    · simp only [US.limitWhole, hadj, ↓reduceIte]; exact i_eq
    · funext c s
      simp only [US.limitIncome, hadj, false_and, ↓reduceIte]
      rw [sh_eq, i_eq]

@[step]
theorem regular_credit_spec (regular : U128) (l : taxes.us.Limit) (paid : taxes.us.PerCategory (taxes.PerSource U128))
    (fits : ∀ c s, regular.val * min (baskets l.income c s) l.whole.val ≤ U128.max) (paidSmall : usBasketsWithin big paid) :
    taxes.us.regular_credit regular l paid ⦃ r =>
      r.val = min regular.val (US.creditOn regular.val l.whole.val (baskets l.income) (baskets paid)) ⦄ := by
  unfold taxes.us.regular_credit
  step with credit_on_fits_spec regular l.whole l.income paid fits paidSmall as ⟨c, c_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, c_eq]

/-- **The Rust regular credit is the specification's**, on the Rust limit. -/
theorem us_regular_credit_of (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (regular : U128) (l : taxes.us.Limit) (paid : taxes.us.PerCategory (taxes.PerSource U128))
    (regular_eq : regular.val = US.regularTax y' (filing f) (totals t))
    (lw : l.whole.val = US.limitWhole y' (filing f) (totals t) (totals t).preferredIn)
    (li : baskets l.income = US.limitIncome y' (filing f) (totals t) (totals t).preferredIn)
    (small : usTotalsWithin big (totals t)) (paidSmall : usBasketsWithin big paid) :
    taxes.us.regular_credit regular l paid ⦃ r =>
      r.val = US.regularCredit y' (filing f) (totals t) (totals t).preferredIn (baskets paid) ⦄ := by
  have := us_taxableIncome_le y' (filing f) (totals t)
  have := us_agi_le (filing f) small
  have := us_regularTax_le y' (filing f) (totals t)
  have fits : ∀ c s, regular.val * min (baskets l.income c s) l.whole.val ≤ U128.max := fun c s => by
    have := us_limitIncome_le y' (filing f) (totals t) (totals t).preferredIn c s
    have := small.foreignLoss
    exact us_fits (m := 4) (n := 5) (by omega) (le_trans (Nat.min_le_left _ _) (by rw [li]; omega)) (by decide)
  step with regular_credit_spec regular l paid fits paidSmall as ⟨r, r_eq⟩
  rw [r_eq, US.regularCredit, regular_eq, lw, li]

/-! ## The minimum tax's credit's limit -/

theorem us_amtGain_le (y : US.Rates) (f : US.Filing) (t : US.Totals) :
    US.amtGain y f t ≤ US.taxableExcess y f t := Nat.min_le_right _ _

theorem us_amtGain_le_big (y : US.Rates) (f : US.Filing) (t : US.Totals) (small : usTotalsWithin big t) :
    US.amtGain y f t ≤ big :=
  le_trans (Nat.min_le_left _ _) (le_trans (us_preferred_le t) small.preferred)

@[step]
theorem amt_gain_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.amt_gain y f t ⦃ r => r.val = US.amtGain y' (filing f) (totals t) ⦄ := by
  unfold taxes.us.amt_gain
  step with preferred_spec t small as ⟨p, p_eq⟩
  step with taxable_excess_spec y f t y' hy ok fs small as ⟨x, x_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, p_eq, x_eq]; rfl

@[step]
theorem amt_gain_part_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (c : taxes.us.Category)
    (s : taxes.Source) (y' : US.Rates) (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y)
    (small : usTotalsWithin big (totals t)) :
    taxes.us.amt_gain_part y f t c s ⦃ r =>
      r.val = US.amtGainPart y' (filing f) (totals t) (totals t).preferredIn (category c) (source s) ⦄ := by
  have := us_big_eq
  have := us_amtGain_le_big y' (filing f) (totals t) small
  unfold taxes.us.amt_gain_part
  step with amt_gain_spec y f t y' hy ok fs small as ⟨p, p_eq⟩
  step as ⟨b, b_eq⟩
  step with preferred_total_spec t small as ⟨w, w_eq⟩
  have hb : b.val ≤ big := by rw [b_eq]; exact us_baskets_le (us_preferred_facts small) _ _
  have : p.val * min b.val w.val ≤ U128.max :=
    us_fits (m := 1) (n := 1) (by omega) (le_trans (Nat.min_le_left _ _) (by omega)) (by decide)
  step with share_spec p b w this as ⟨r, r_eq⟩
  rw [r_eq, p_eq, b_eq, w_eq]; rfl

theorem us_amtGainPart_le (y : US.Rates) (f : US.Filing) (t : US.Totals) (pref : US.Category → Source → ℕ)
    (c : US.Category) (s : Source) : US.amtGainPart y f t pref c s ≤ US.amtGain y f t := share_le _ _ _

@[step]
theorem amt_foreign_preferred_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.amt_foreign_preferred y f t ⦃ r =>
      r.val = US.amtForeignPreferred y' (filing f) (totals t) (totals t).preferredIn ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  have := us_amtGain_le_big y' (filing f) (totals t) small
  have g := us_amtGainPart_le y' (filing f) (totals t) (totals t).preferredIn
  unfold taxes.us.amt_foreign_preferred
  step with amt_gain_part_spec y f t .Passive .Canada y' hy ok fs small as ⟨a, a_eq⟩
  step with amt_gain_part_spec y f t .Passive .Resourced y' hy ok fs small as ⟨b, b_eq⟩
  have := g .passive .canada; have := g .passive .resourced
  have : a.val + b.val ≤ U128.max := by rw [a_eq, b_eq]; simp only [category, source]; omega
  step as ⟨x, x_eq⟩
  step with amt_gain_part_spec y f t .General .Canada y' hy ok fs small as ⟨c, c_eq⟩
  have := g .general .canada; have := g .general .resourced
  have : x.val + c.val ≤ U128.max := by rw [x_eq, a_eq, b_eq, c_eq]; simp only [category, source]; omega
  step as ⟨z, z_eq⟩
  step with amt_gain_part_spec y f t .General .Resourced y' hy ok fs small as ⟨d, d_eq⟩
  have : z.val + d.val ≤ U128.max := by
    rw [z_eq, x_eq, a_eq, b_eq, c_eq, d_eq]; simp only [category, source]; omega
  step as ⟨r, r_eq⟩
  rw [r_eq, z_eq, x_eq, a_eq, b_eq, c_eq, d_eq]
  simp [US.amtForeignPreferred, US.baskets, category, source, Nat.add_assoc]

@[step]
theorem amt_counted_part_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (part : U128)
    (y' : US.Rates) (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y)
    (small : usTotalsWithin big (totals t)) :
    taxes.us.amt_counted_part y f t part ⦃ r => r.val = US.amtCountedPart y' (filing f) (totals t) part.val ⦄ := by
  have := us_taxableIncome_le y' (filing f) (totals t)
  have := us_agi_le (filing f) small
  have := us_regularBase_le y' (filing f) (totals t)
  have := us_amtGain_le_big y' (filing f) (totals t) small
  unfold taxes.us.amt_counted_part
  step as ⟨m, m_eq⟩
  step as ⟨s, s_eq⟩
  step with regular_base_spec y f t y' hy fs small as ⟨b, b_eq⟩
  step with amt_gain_spec y f t y' hy ok fs small as ⟨g, g_eq⟩
  subst m_eq s_eq
  step with counted_spec _ _ b g part (ok.1 (filing f)).2.1 (ok.1 (filing f)).2.2.2 (by omega) (by omega)
    as ⟨r, r_eq⟩
  rw [r_eq, b_eq, g_eq]
  simp only [US.amtCountedPart, hy, us_figures_minimum, us_figures_capitalGains, schedule]

@[step]
theorem amt_elects_out_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.amt_elects_out y f t ⦃ r => r = decide (US.amtElectsOut y' (filing f) (totals t) (totals t).preferredIn) ⦄ := by
  unfold taxes.us.amt_elects_out taxes.us.highest_gain_rate
  step as ⟨o, o_eq⟩
  step as ⟨m, m_eq⟩
  step with regular_base_spec y f t y' hy fs small as ⟨b, b_eq⟩
  step as ⟨b1, b1_eq⟩
  subst o_eq m_eq
  step with rate_at_spec _ _ (ok.1 (filing f)).1.1 (ok.1 (filing f)).1.2 0#usize b1 as ⟨r1, r1_eq⟩
  have hA : US.rateAt (y'.ordinary (filing f)).bands (y'.ordinary (filing f)).top
      (US.regularBase y' (filing f) (totals t) - 1) = r1.val := by
    rw [r1_eq, b1_eq, b_eq, hy, us_figures_ordinary]; simp [schedule]
  split
  · rename_i lA
    have lA' : r1.val ≤ 280000 := by scalar_tac
    step with amt_foreign_preferred_spec y f t y' hy ok fs small as ⟨fp, fp_eq⟩
    split
    · rename_i lB
      have lB' : fp.val < 2000000 := by scalar_tac
      step with taxable_excess_spec y f t y' hy ok fs small as ⟨x, x_eq⟩
      step with amt_gain_spec y f t y' hy ok fs small as ⟨g, g_eq⟩
      step as ⟨p7, p7_eq⟩
      step as ⟨p8, p8_eq⟩
      step with rate_at_spec _ _ (ok.1 (filing f)).2.2.1 (ok.1 (filing f)).2.2.2 0#usize p8 as ⟨r2, r2_eq⟩
      have hD : US.rateAt (y'.minimum (filing f)).bands (y'.minimum (filing f)).top
          (US.taxableExcess y' (filing f) (totals t) - US.amtGain y' (filing f) (totals t) - 1) = r2.val := by
        rw [r2_eq, p8_eq, p7_eq, g_eq, x_eq, hy, us_figures_minimum]; simp [schedule]
      have iff : US.amtElectsOut y' (filing f) (totals t) (totals t).preferredIn ↔ r2.val ≤ 260000 := by
        simp only [US.amtElectsOut, hA, us_highestGainRate, ← fp_eq, hD, us_pct26]
        simp [lA', lB']
      simp only [iff]
      rw [decide_eq_decide]
      constructor <;> intro <;> scalar_tac
    · rename_i lB
      have lB' : ¬ fp.val < 2000000 := by scalar_tac
      have : ¬ US.amtElectsOut y' (filing f) (totals t) (totals t).preferredIn :=
        fun h => lB' (by rw [fp_eq]; exact h.2.1)
      simp [this]
  · rename_i lA
    have lA' : ¬ r1.val ≤ 280000 := by scalar_tac
    have : ¬ US.amtElectsOut y' (filing f) (totals t) (totals t).preferredIn :=
      fun h => lA' (by have := h.1; rw [hA, us_highestGainRate] at this; exact this)
    simp [this]

@[step]
theorem amt_differential_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.amt_differential y f t ⦃ r => r = decide (US.amtDifferential y' (filing f) (totals t)) ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  have := us_taxableIncome_le y' (filing f) (totals t)
  have := us_agi_le (filing f) small
  have := us_regularBase_le y' (filing f) (totals t)
  have := us_amti_le_big y' (filing f) (totals t) small (by rw [hy, us_figures_exemption]; exact fs.amount _)
  have := us_taxableExcess_le y' (filing f) (totals t)
  have := us_amtGain_le y' (filing f) (totals t)
  unfold taxes.us.amt_differential
  step with taxable_excess_spec y f t y' hy ok fs small as ⟨x, x_eq⟩
  step with amt_gain_spec y f t y' hy ok fs small as ⟨g, g_eq⟩
  step as ⟨m, m_eq⟩
  step as ⟨i, i_eq⟩
  split
  · rename_i hpos
    step as ⟨c, c_eq⟩
    step with regular_base_spec y f t y' hy fs small as ⟨b, b_eq⟩
    subst m_eq c_eq
    step with stacked_spec _ _ i g b (ok.1 (filing f)).2.2 (ok.1 (filing f)).2.1 (by omega) (by omega) (by omega)
      as ⟨st, st_eq⟩
    have : 1000000 * x.val ≤ U128.max := by omega
    step with owed_all_spec _ x (ok.1 (filing f)).2.2 this as ⟨w, w_eq⟩
    have hi : 0 < i.val := by scalar_tac
    simp only [US.amtDifferential, hy, us_figures_minimum, us_figures_capitalGains, ← b_eq, ← g_eq, ← x_eq,
      ← i_eq, hi, true_and]
    rw [← st_eq, ← w_eq]
    simp
  · rename_i hpos
    have hi : ¬ 0 < i.val := by scalar_tac
    simp [US.amtDifferential, ← x_eq, ← g_eq, ← i_eq, hi]

@[step]
theorem amt_adjusts_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.amt_adjusts y f t ⦃ r => r = decide (US.amtAdjusts y' (filing f) (totals t) (totals t).preferredIn) ⦄ := by
  unfold taxes.us.amt_adjusts
  step with amt_differential_spec y f t y' hy ok fs small as ⟨d, d_eq⟩
  split
  · rename_i hd
    step with amt_elects_out_spec y f t y' hy ok fs small as ⟨e, e_eq⟩
    have : US.amtDifferential y' (filing f) (totals t) := by simpa [hd] using d_eq.symm
    subst e_eq
    simp [US.amtAdjusts, this]
  · rename_i hd
    have : ¬ US.amtDifferential y' (filing f) (totals t) := by simpa [hd] using d_eq.symm
    simp [US.amtAdjusts, this]

@[step]
theorem amt_less_uncounted_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals)
    (shares : taxes.us.PerCategory (taxes.PerSource U128)) (c : taxes.us.Category) (s : taxes.Source) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.amt_less_uncounted y f t shares c s ⦃ r => r.val = baskets shares (category c) (source s) -
      (US.amtGainPart y' (filing f) (totals t) (totals t).preferredIn (category c) (source s) -
        US.amtCountedPart y' (filing f) (totals t)
          (US.amtGainPart y' (filing f) (totals t) (totals t).preferredIn (category c) (source s))) ⦄ := by
  unfold taxes.us.amt_less_uncounted
  step with amt_gain_part_spec y f t c s y' hy ok fs small as ⟨g, g_eq⟩
  step as ⟨b, b_eq⟩
  step with amt_counted_part_spec y f t g y' hy ok fs small as ⟨k, k_eq⟩
  step as ⟨d, d_eq⟩
  step as ⟨r, r_eq⟩
  rw [r_eq, d_eq, b_eq, k_eq, g_eq]

@[step]
theorem amt_less_uncounted_sources_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals)
    (shares : taxes.us.PerCategory (taxes.PerSource U128)) (c : taxes.us.Category) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.amt_less_uncounted_sources y f t shares c ⦃ r => ∀ s, amounts r s = baskets shares (category c) s -
      (US.amtGainPart y' (filing f) (totals t) (totals t).preferredIn (category c) s -
        US.amtCountedPart y' (filing f) (totals t)
          (US.amtGainPart y' (filing f) (totals t) (totals t).preferredIn (category c) s)) ⦄ := by
  unfold taxes.us.amt_less_uncounted_sources
  step with amt_less_uncounted_spec y f t shares c .Us y' hy ok fs small as ⟨a, a_eq⟩
  step with amt_less_uncounted_spec y f t shares c .Canada y' hy ok fs small as ⟨b, b_eq⟩
  step with amt_less_uncounted_spec y f t shares c .Resourced y' hy ok fs small as ⟨d, d_eq⟩
  intro s
  cases s
  · exact a_eq
  · exact b_eq
  · exact d_eq

theorem us_amtLimitIncome_le (y : US.Rates) (f : US.Filing) (t : US.Totals) (pref : US.Category → Source → ℕ)
    (c : US.Category) (s : Source) : US.amtLimitIncome y f t pref c s ≤ US.amti y f t + t.foreignLoss := by
  have : US.bears f t (US.amti y f t) c s ≤ US.amti y f t := share_le _ _ _
  have := us_withLoss_le f t pref (US.amti y f t) (US.amtGain y f t)
    (US.amtGain y f t - US.amtCountedPart y f t (US.amtGain y f t)) _
    (us_lossUncounted_le t pref (y.minimum f).top (y.capitalGains f) (US.regularBase y f t)
      (US.amtGain y f t)) c s
  unfold US.amtLimitIncome; split_ifs <;> omega

/-- **The Rust limit of the minimum tax's credit is the specification's**. -/
@[step]
theorem amt_limit_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t)) :
    taxes.us.amt_limit y f t ⦃ l => l.whole.val = US.amtLimitWhole y' (filing f) (totals t) (totals t).preferredIn ∧
      baskets l.income = US.amtLimitIncome y' (filing f) (totals t) (totals t).preferredIn ⦄ := by
  have := us_big_eq
  have := U128.max_eq
  have := us_amti_le_big y' (filing f) (totals t) small (by rw [hy, us_figures_exemption]; exact fs.amount _)
  unfold taxes.us.amt_limit
  step with amti_spec y f t y' hy ok fs small as ⟨a, a_eq⟩
  step with bears_all_spec f t a small (by rw [a_eq]; omega) as ⟨sh, sh_eq⟩
  step with amt_adjusts_spec y f t y' hy ok fs small as ⟨b, b_eq⟩
  split
  · rename_i hb
    have hadj : US.amtAdjusts y' (filing f) (totals t) (totals t).preferredIn := by simpa [hb] using b_eq.symm
    step with amt_gain_spec y f t y' hy ok fs small as ⟨g, g_eq⟩
    step with amt_counted_part_spec y f t g y' hy ok fs small as ⟨k, k_eq⟩
    step as ⟨d, d_eq⟩
    step as ⟨w, w_eq⟩
    step with loss_applies_spec t as ⟨la, la_eq⟩
    have hwhole : w.val = US.amtLimitWhole y' (filing f) (totals t) (totals t).preferredIn := by
      simp only [US.amtLimitWhole, hadj, ↓reduceIte]; rw [w_eq, d_eq, a_eq, k_eq, g_eq]
    split
    · rename_i hl
      have hloss : US.lossApplies (totals t) := by simpa [hl] using la_eq.symm
      have gainSmall : g.val ≤ big := by rw [g_eq]; exact us_amtGain_le_big y' (filing f) (totals t) small
      step with loss_spread_spec f t a small (by omega) as ⟨sp, sp_eq⟩
      step as ⟨o, o_eq⟩
      step as ⟨cg, cg_eq⟩
      step with regular_base_spec y f t y' hy fs small as ⟨b', b'_eq⟩
      subst o_eq cg_eq
      have := us_taxableIncome_le y' (filing f) (totals t)
      have := us_agi_le (filing f) small
      have := us_regularBase_le y' (filing f) (totals t)
      step with loss_uncounted_spec t _ _ b' g small (ok.1 (filing f)).2.1 (ok.1 (filing f)).2.2.2 (by omega) gainSmall
        as ⟨bk, bk_eq, bk_le⟩
      step with with_loss_spec (filing f) t sh sp g d bk a.val small sh_eq sp_eq (by omega) gainSmall bk_le as ⟨r, r_eq⟩
      refine ⟨hwhole, ?_⟩
      funext c s
      simp only [US.amtLimitIncome, hadj, hloss, and_self, ↓reduceIte]
      rw [r_eq, bk_eq, d_eq, k_eq, b'_eq, g_eq, a_eq]
      simp only [hy, us_figures_minimum, us_figures_capitalGains, schedule]
    · rename_i hl
      have hloss : ¬ US.lossApplies (totals t) := by simpa [hl] using la_eq.symm
      step with amt_less_uncounted_sources_spec y f t sh .Passive y' hy ok fs small as ⟨ps, ps_eq⟩
      step with amt_less_uncounted_sources_spec y f t sh .General y' hy ok fs small as ⟨gs, gs_eq⟩
      refine ⟨hwhole, ?_⟩
      funext c s
      simp only [US.amtLimitIncome, hadj, hloss, and_false, ↓reduceIte]
      cases c
      · have := ps_eq s; rw [sh_eq, a_eq] at this; exact this
      · have := gs_eq s; rw [sh_eq, a_eq] at this; exact this
  · rename_i hb
    have hadj : ¬ US.amtAdjusts y' (filing f) (totals t) (totals t).preferredIn := by simpa [hb] using b_eq.symm
    simp only [WP.spec_ok]
    refine ⟨?_, ?_⟩
    · simp only [US.amtLimitWhole, hadj, ↓reduceIte]; exact a_eq
    · funext c s
      simp only [US.amtLimitIncome, hadj, false_and, ↓reduceIte]
      rw [sh_eq, a_eq]

/-- **The Rust minimum tax's credit is the specification's**, on the Rust limit. -/
theorem us_amt_credit_of (f : taxes.us.Filing) (t : taxes.us.Totals) (y' : US.Rates)
    (tentative : U128) (l : taxes.us.Limit) (paid : taxes.us.PerCategory (taxes.PerSource U128))
    (tentative_eq : tentative.val = US.tentativeTax y' (filing f) (totals t))
    (lw : l.whole.val = US.amtLimitWhole y' (filing f) (totals t) (totals t).preferredIn)
    (li : baskets l.income = US.amtLimitIncome y' (filing f) (totals t) (totals t).preferredIn)
    (amount : (y'.exemption (filing f)).amount ≤ big)
    (small : usTotalsWithin big (totals t)) (paidSmall : usBasketsWithin big paid) :
    taxes.us.amt_credit tentative l paid ⦃ r =>
      r.val = US.amtCredit y' (filing f) (totals t) (totals t).preferredIn (baskets paid) ⦄ := by
  have := us_amti_le_big y' (filing f) (totals t) small amount
  have := us_tentativeTax_le y' (filing f) (totals t)
  have := us_taxableExcess_le y' (filing f) (totals t)
  have fits : ∀ c s, tentative.val * min (baskets l.income c s) l.whole.val ≤ U128.max := fun c s => by
    have := us_amtLimitIncome_le y' (filing f) (totals t) (totals t).preferredIn c s
    have := small.foreignLoss
    exact us_fits (m := 8) (n := 9) (by omega) (le_trans (Nat.min_le_left _ _) (by rw [li]; omega)) (by decide)
  unfold taxes.us.amt_credit
  step with regular_credit_spec tentative l paid fits paidSmall as ⟨r, r_eq⟩
  rw [r_eq, US.amtCredit, tentative_eq, lw, li]

/-! ## The tax -/

theorem us_creditOn_le_paid (tax whole : ℕ) (foreign paid : taxes.us.PerCategory (taxes.PerSource U128))
    (paidSmall : usBasketsWithin big paid) : US.creditOn tax whole (baskets foreign) (baskets paid) ≤ 6 * big := by
  obtain ⟨⟨p1, p2, p3⟩, ⟨g1, g2, g3⟩⟩ := paidSmall
  rw [us_creditOn_eq]
  have := us_credit_le tax whole foreign.passive.canada.val (paid.passive.canada.val + paid.passive.us.val)
  have := us_credit_le tax whole foreign.passive.resourced.val paid.passive.resourced.val
  have := us_credit_le tax whole foreign.general.canada.val (paid.general.canada.val + paid.general.us.val)
  have := us_credit_le tax whole foreign.general.resourced.val paid.general.resourced.val
  omega

/-- **The Rust return's tax is the specification's**, for any members whose
years add up to the totals it is given. -/
@[step]
theorem us_owed_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals)
    (paid : taxes.us.PerCategory (taxes.PerSource U128)) (treaty : U128) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (members : List US.Received) (hm : US.totals (figures y).limits members = totals t)
    (ok : figuresOk y) (fs : usFiguresSmall y) (small : usTotalsWithin big (totals t))
    (paidSmall : usBasketsWithin big paid) :
    taxes.us.owed y f t paid treaty ⦃ r => owed r = US.owed y' (filing f) members (baskets paid) treaty.val ⦄ := by
  have hbig := us_big_eq
  have hm' : US.totals y'.limits members = totals t := by rw [hy]; exact hm
  have hamount : (y'.exemption (filing f)).amount ≤ big := by rw [hy, us_figures_exemption]; exact fs.amount _
  have ha := us_amti_le_big y' (filing f) (totals t) small hamount
  have hti := us_taxableIncome_le y' (filing f) (totals t)
  have hagi := us_agi_le (filing f) small
  have hrt := us_regularTax_le y' (filing f) (totals t)
  have htt := us_tentativeTax_le y' (filing f) (totals t)
  have hte := us_taxableExcess_le y' (filing f) (totals t)
  unfold taxes.us.owed
  step with regular_tax_spec y f t y' hy ok fs small as ⟨regular, regular_eq⟩
  step with limit_spec y f t y' hy ok fs small as ⟨l, lw, li⟩
  step with us_regular_credit_of f t y' regular l paid regular_eq lw li small paidSmall as ⟨foreign, foreign_eq⟩
  have := US.regularCredit_le y' (filing f) (totals t) (totals t).preferredIn (baskets paid)
  step as ⟨i, i_eq⟩
  step as ⟨i1, i1_eq⟩
  step as ⟨credit, credit_eq⟩
  step with tentative_tax_spec y f t y' hy ok fs small as ⟨tentative, tentative_eq⟩
  step with amt_limit_spec y f t y' hy ok fs small as ⟨al, alw, ali⟩
  step with us_amt_credit_of f t y' tentative al paid tentative_eq alw ali hamount small paidSmall as ⟨amt, amt_eq⟩
  step as ⟨i2, i2_eq⟩
  step as ⟨i3, i3_eq⟩
  step as ⟨i4, i4_eq⟩
  step with niit_on_spec f t small as ⟨i5, i5_eq⟩
  step with us_additional_spec t small as ⟨i6, i6_eq⟩
  simp only [owed, US.owed, US.owedOn, hm', US.Owed.mk.injEq]
  refine ⟨regular_eq, ?_, ?_, i5_eq, i6_eq⟩
  · rw [credit_eq, i1_eq, i_eq, foreign_eq, regular_eq]
  · rw [i4_eq, i2_eq, i3_eq, amt_eq, tentative_eq, credit_eq, i1_eq, i_eq, foreign_eq, regular_eq]

/-- **Each part of a return's tax is at most a few times `big`**, when what
its members' years add up to is at most `big`. -/
theorem us_owed_on_within (y : US.Rates) (f : US.Filing) (t : US.Totals) (paid : US.Category → Source → ℕ)
    (treaty : ℕ) (small : usTotalsWithin big t) (amount : (y.exemption f).amount ≤ big) :
    (US.owedOn y f t paid treaty).regular ≤ 4 * big ∧ (US.owedOn y f t paid treaty).credit ≤ 4 * big ∧
      (US.owedOn y f t paid treaty).minimum ≤ 5 * big ∧ (US.owedOn y f t paid treaty).niit ≤ big ∧
      (US.owedOn y f t paid treaty).additional ≤ big := by
  have := US.creditOn_le_regular y f t paid treaty
  have := us_amti_le_big y f _ small amount
  have := us_taxableIncome_le y f t
  have := us_agi_le f small
  have := us_regularTax_le y f t
  have := us_tentativeTax_le y f t
  have := us_taxableExcess_le y f t
  have := small.investment
  have := small.early
  simp only [US.owedOn] at *
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · simp only [US.niitOn, US.niit, Rate.of_eq, US.niitRate]
    have := Nat.min_le_left (t.investment - t.capital.absorbed -
      t.capital.allowed f) (US.agi f t - US.threshold f)
    omega
  · simp only [US.additional, Rate.of_eq, US.earlyRate, US.pct]
    omega

theorem us_owed_within (y : US.Rates) (f : US.Filing) (members : List US.Received) (paid : US.Category → Source → ℕ)
    (treaty : ℕ) (small : usTotalsWithin big (US.totals y.limits members)) (amount : (y.exemption f).amount ≤ big) :
    (US.owed y f members paid treaty).regular ≤ 4 * big ∧ (US.owed y f members paid treaty).credit ≤ 4 * big ∧
      (US.owed y f members paid treaty).minimum ≤ 5 * big ∧ (US.owed y f members paid treaty).niit ≤ big ∧
      (US.owed y f members paid treaty).additional ≤ big :=
  us_owed_on_within y f (US.totals y.limits members) paid treaty small amount

@[step]
theorem owed_total_spec (o : taxes.us.Owed) (regular : o.regular.val ≤ 16 * big) (minimum : o.minimum.val ≤ 16 * big)
    (niit : o.niit.val ≤ 16 * big) (additional : o.additional.val ≤ 16 * big) :
    taxes.us.owed_total o ⦃ r => r.val = (owed o).total ⦄ := by
  have hbig := us_big_eq
  unfold taxes.us.owed_total
  step as ⟨a, a_eq⟩
  step as ⟨b, b_eq⟩ by scalar_tac
  step as ⟨c, c_eq⟩ by scalar_tac
  step as ⟨r, r_eq⟩ by scalar_tac
  rw [r_eq, c_eq, b_eq, a_eq]; rfl

end Merrillfront.Law.RustTaxes
