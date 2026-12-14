module

public import Merrillfront.Law.Engine.Proof.US
public import Merrillfront.Law.US.CreditLimit
public import Merrillfront.Law.US.Elections

/-!
# US election assessments before foreign credits

The bounded Rust election assessment uses the US return's schedules, adjusted
gross income, deductions, minimum tax and NIIT. These theorems identify the
additional steps with the corresponding definitions in `US/Elections.lean`.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

theorem excluded_2026_spec (earnings days : U128) (within : days.val < 366) :
    taxes.us_elections.excluded_2026 earnings days ⦃ r =>
      r.val = US.excluded2026 earnings.val ⟨days.val, within⟩ ⦄ := by
  unfold taxes.us_elections.excluded_2026
  step as ⟨numerator, numerator_eq⟩
  step as ⟨amount, amount_eq⟩
  step as ⟨excluded, excluded_eq⟩
  rw [excluded_eq, amount_eq, numerator_eq]
  rfl

def electionDeductions : taxes.us_elections.Deductions → US.Deductions
  | .Standard => .standard
  | .Itemized regular minimum => .itemized regular.val minimum.val

theorem election_bases_spec (y : taxes.us.Figures) (f : taxes.us.Filing) (t : taxes.us.Totals)
    (d : taxes.us_elections.Deductions) (excluded : U128) (y' : US.Rates)
    (hy : y'.toFigures = figures y) (ok : figuresOk y) (fs : usFiguresSmall y)
    (small : usTotalsWithin big (totals t)) :
    taxes.us_elections.bases y f t d excluded ⦃ a =>
      a.1.val = US.Election.taxable y' (filing f) (totals t) (electionDeductions d) excluded.val ∧
      a.2.val = US.Election.excess y' (filing f) (totals t) (electionDeductions d) excluded.val ⦄ := by
  unfold taxes.us_elections.bases
  have agiBound := us_agi_le (filing f) small
  have exemptBound : (y'.exemption (filing f)).amount ≤ big := by
    rw [hy, us_figures_exemption]
    exact fs.amount _
  step with us_agi_spec f t small as ⟨agi, agi_eq⟩
  step as ⟨income, income_eq⟩
  step with us_senior_spec y f t y' hy fs small as ⟨senior, senior_eq⟩
  cases d
  · simp only
    have fits : (600000#u128).val * income.val ≤ U128.max :=
      us_fits_rate (by simp) (by omega)
    step with gift_cap_spec f as ⟨cap, cap_eq⟩
    step with rate_of_spec _ _ fits as ⟨portion, portion_eq⟩
    step as ⟨within, within_eq⟩
    step as ⟨gift, gift_eq⟩
    step with us_standard_spec y f t y' hy fs small as ⟨standard, standard_eq⟩
    step as ⟨std, std_eq⟩
    step as ⟨afterSenior, afterSenior_eq⟩
    step as ⟨taxable, taxable_eq⟩
    step as ⟨base, base_eq⟩
    step with increase_spec y f base y' hy ok fs (by omega) as ⟨increase, increase_eq⟩
    have incBound := us_increase_le y' (filing f) base.val
    have : base.val + increase.val ≤ 5 * big := by omega
    have := us_big_eq
    step as ⟨amount, amount_eq⟩
    step as ⟨e, e_eq⟩
    subst e_eq
    step with allowed_spec _ y.phase_out amount ok.2 (by omega) as ⟨allowed, allowed_eq⟩
    step as ⟨excess, excess_eq⟩
    simp [taxable_eq, afterSenior_eq, std_eq, gift_eq, within_eq, cap_eq, portion_eq, income_eq,
      agi_eq, standard_eq, senior_eq, excess_eq, amount_eq, base_eq, increase_eq, allowed_eq,
      US.Election.taxable, US.Election.excess, electionDeductions, hy, us_figures_exemption,
      Rate.of_eq, US.pct, totals]
    rfl
  · rename_i regular minimum
    simp only
    step as ⟨itemized, itemized_eq⟩
    step as ⟨taxable, taxable_eq⟩
    step as ⟨base, base_eq⟩
    step with increase_spec y f base y' hy ok fs (by omega) as ⟨increase, increase_eq⟩
    have incBound := us_increase_le y' (filing f) base.val
    have : base.val + increase.val ≤ 5 * big := by omega
    have := us_big_eq
    step as ⟨amount, amount_eq⟩
    step as ⟨e, e_eq⟩
    subst e_eq
    step with allowed_spec _ y.phase_out amount ok.2 (by omega) as ⟨allowed, allowed_eq⟩
    step as ⟨excess, excess_eq⟩
    simp [taxable_eq, itemized_eq, income_eq, agi_eq, senior_eq, excess_eq, amount_eq, base_eq,
      increase_eq, allowed_eq, US.Election.taxable, US.Election.excess, electionDeductions, hy,
      us_figures_exemption]
    rfl

theorem election_stacked_taxes_spec (y : taxes.us.Figures) (f : taxes.us.Filing)
    (preferred taxable excess excluded : U128) (y' : US.Rates) (t : US.Totals) (d : US.Deductions)
    (hy : y'.toFigures = figures y) (ok : figuresOk y)
    (pref : preferred.val = t.preferred)
    (tax : taxable.val = US.Election.taxable y' (filing f) t d excluded.val)
    (exc : excess.val = US.Election.excess y' (filing f) t d excluded.val)
    (taxSmall : taxable.val ≤ 4 * big) (excSmall : excess.val ≤ 5 * big) (exSmall : excluded.val ≤ big) :
    taxes.us_elections.stacked_taxes y f preferred taxable excess excluded ⦃ a =>
      a.1.val = US.Election.regular y' (filing f) t d excluded.val ∧
      a.2.val = US.Election.minimum y' (filing f) t d excluded.val ⦄ := by
  unfold taxes.us_elections.stacked_taxes
  have rates := ok.1 (filing f)
  have := us_big_eq
  step as ⟨ordinary, ordinary_eq⟩
  step as ⟨capital, capital_eq⟩
  step as ⟨minimum, minimum_eq⟩
  subst ordinary_eq capital_eq minimum_eq
  step as ⟨total, total_eq⟩
  step as ⟨gain, gain_eq⟩
  step with gains_tax_spec _ _ total gain rates.1 rates.2.1 (by omega) as ⟨full, full_eq⟩
  step with gains_tax_spec _ _ excluded 0#u128 rates.1 rates.2.1 (by omega) as ⟨without, without_eq⟩
  step as ⟨regular, regular_eq⟩
  step as ⟨amt, amt_eq⟩
  step as ⟨amtGain, amtGain_eq⟩
  step as ⟨amtOrdinary, amtOrdinary_eq⟩
  step as ⟨amtStack, amtStack_eq⟩
  step with us_tentative_spec _ _ amt amtGain amtStack rates.2.2 rates.2.1 (by omega) (by omega) as ⟨all, all_eq⟩
  step with us_tentative_spec _ _ excluded 0#u128 0#u128 rates.2.2 rates.2.1 (by omega) (by simp)
    as ⟨less, less_eq⟩
  step as ⟨tentative, tentative_eq⟩
  simp [regular_eq, full_eq, without_eq, total_eq, gain_eq, tentative_eq, all_eq, less_eq, amt_eq,
    amtGain_eq, amtStack_eq, amtOrdinary_eq, tax, exc, pref, US.Election.regular, US.Election.minimum,
    hy, us_figures_ordinary, us_figures_capitalGains, us_figures_minimum]

theorem high_tax_group_spec (top ordinary preferred paid : U128)
    (topOk : top.val ≤ 1000000) (oSmall : ordinary.val ≤ big) (prefSmall : preferred.val ≤ big)
    (paidSmall : paid.val ≤ big) (category : US.Category) (source : Source) :
    taxes.us_elections.high_tax_group top ordinary preferred paid ⦃ high =>
      let group : US.CreditGroup := ⟨category, source, ordinary.val, preferred.val, paid.val⟩
      ((if category = .passive ∧ high then .general else category), source) = group.basket (rate top) ⦄ := by
  have := us_big_eq
  unfold taxes.us_elections.high_tax_group
  step as ⟨p, p_eq⟩
  step as ⟨g, g_eq⟩
  have fits : g.val * top.val ≤ U128.max := by
    rw [g_eq, Nat.mul_comm]
    exact us_fits_rate topOk (by omega)
  step as ⟨l, l_eq⟩
  simp [p_eq, l_eq, g_eq, US.CreditGroup.basket, rate_millionths topOk]

theorem gain_differential_spec (ordinary capital : taxes.schedule.Schedule) (below gain : U128)
    (electOut : Bool) (ordinaryOk : scheduleOk ordinary) (capitalOk : scheduleOk capital)
    (belowSmall : below.val ≤ big) (gainSmall : gain.val ≤ big)
    (y : US.Rates) (f : US.Filing) (t : US.Totals)
    (ordinaryEq : schedule ordinary = y.ordinary f) (capitalEq : schedule capital = y.capitalGains f)
    (belowEq : below.val = US.CreditLimit.below y f t) (gainEq : gain.val = US.CreditLimit.gain y f t) :
    taxes.us_elections.apply_differential ordinary capital below gain electOut ⦃ adjust =>
      adjust = decide (electOut = false ∧ US.CreditLimit.differential y f t) ⦄ := by
  have := us_big_eq
  have splitTaxable : below.val + gain.val = US.taxableIncome y f t := by
    have := Nat.min_le_right t.preferred (US.taxableIncome y f t)
    simp only [belowEq, gainEq, US.CreditLimit.below, US.CreditLimit.gain]
    omega
  unfold taxes.us_elections.apply_differential
  cases electOut
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i positive
      have pos : 0 < below.val := by scalar_tac
      step with stacked_spec ordinary capital below gain below ordinaryOk capitalOk (by omega)
        (by omega) (by omega) as ⟨stacked, stacked_eq⟩
      step as ⟨whole, whole_eq⟩
      have fits : 1000000 * whole.val ≤ U128.max := by scalar_tac
      step with owed_all_spec ordinary whole ordinaryOk fits as ⟨regular, regular_eq⟩
      simp [stacked_eq, regular_eq, whole_eq, splitTaxable, ordinaryEq, capitalEq, ← belowEq, ← gainEq,
        US.CreditLimit.differential, pos]
    · rename_i zero
      have noBase : ¬ 0 < below.val := by scalar_tac
      simp [US.CreditLimit.differential, ← belowEq, noBase]
  · simp

theorem counted_gain_spec (top : U128) (capital : taxes.schedule.Schedule) (below gain part : U128)
    (topOk : top.val ≤ 1000000) (capitalOk : scheduleOk capital)
    (belowSmall : below.val ≤ 2 ^ 50) (gainSmall : gain.val ≤ 2 ^ 50) :
    taxes.us_elections.counted_gain top capital below gain part ⦃ amount =>
      amount.val = US.counted (rate top) (schedule capital) below.val gain.val part.val ⦄ := by
  unfold taxes.us_elections.counted_gain
  step as ⟨all, all_eq⟩
  have fitsAll : 1000000 * all.val ≤ U128.max := by scalar_tac
  have fitsBelow : 1000000 * below.val ≤ U128.max := by scalar_tac
  step with owed_all_spec capital all capitalOk fitsAll as ⟨full, full_eq⟩
  step with owed_all_spec capital below capitalOk fitsBelow as ⟨base, base_eq⟩
  step as ⟨levy, levy_eq⟩
  have fullLe := owed_le (schedule capital).bands (schedule capital).top all.val
  have levyLe : levy.val ≤ 2000000 * 2 ^ 50 := by omega
  have fitsShare : levy.val * min part.val gain.val ≤ U128.max :=
    le_trans (Nat.mul_le_mul levyLe (le_trans (Nat.min_le_right _ _) gainSmall)) (by norm_num [U128.max_eq])
  step with share_spec levy part gain fitsShare as ⟨allocated, allocated_eq⟩
  step as ⟨r, r_eq⟩
  simp [r_eq, allocated_eq, levy_eq, full_eq, base_eq, all_eq, US.counted, rate_millionths topOk]

end Merrillfront.Law.RustTaxes
