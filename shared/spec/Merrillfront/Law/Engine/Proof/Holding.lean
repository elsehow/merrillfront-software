module

public import Merrillfront.Law.Engine.Proof.Reading
public import Merrillfront.Law.US.HoldingPeriod

/-!
# What the Rust holding period computes

`taxes/src/holding.rs` is what `Law/US/HoldingPeriod.lean` says, on every date
that is a day: the anniversary of a date (`holding_anniversary`), a sale after
it (`long_term`) and the coordinate of an inherited lot
(`inherited_holding_start`). None of them fails. The anniversary of a date in
the last year `u128` holds is not the specification's, which needs a year after
it.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-- A Rust date has the year, month and day of `d`. -/
def Reads (r : taxes.Date) (d : Date) : Prop :=
  r.year.val = d.year ∧ r.month.val = d.month ∧ r.day.val = d.day

@[step]
theorem holding_is_leap_spec (year : U128) :
    taxes.holding.is_leap year ⦃ r => r = leap year.val ⦄ := by
  unfold taxes.holding.is_leap
  step as ⟨a, a_eq⟩
  split
  · step as ⟨b, b_eq⟩
    split
    · simp_all [leap]
    · step as ⟨c, c_eq⟩
      have same : (c = 0#u128) ↔ year.val % 400 = 0 := by scalar_tac
      simp_all [leap]
      rw [Bool.eq_iff_iff]
      simp
  · simp_all [leap]

@[step]
theorem holding_days_in_spec (year month : U128) :
    taxes.holding.days_in year month ⦃ r => r.val = daysIn year.val month.val ⦄ := by
  unfold taxes.holding.days_in
  split
  · step as ⟨b, b_eq⟩
    split <;> simp_all [daysIn]
  · split <;> (try split) <;> (try split) <;> (try split) <;> simp_all [daysIn]

theorem holding_before_spec (a b : taxes.Date) (aOk : dateValid a) (bOk : dateValid b) :
    taxes.holding.before a b ⦃ r => (r = true ↔ (date a).days < (date b).days) ⦄ := by
  unfold taxes.holding.before
  rw [Date.days_lt_iff]
  simp only [date, aOk, bOk, _root_.dite_true]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

/-- A Rust date that reads as a date is a day, and is read as it. -/
theorem reads_date {r : taxes.Date} {d : Date} (h : Reads r d) : dateValid r ∧ date r = d := by
  obtain ⟨year, month, day⟩ := h
  have valid : dateValid r := by
    unfold dateValid
    rw [year, month, day]
    exact ⟨d.month_valid.1, d.month_valid.2, d.day_valid.1, d.day_valid.2⟩
  refine ⟨valid, ?_⟩
  unfold date
  rw [dite_eq_left_of_eq_true (eq_true valid)]
  cases d
  simp only [Date.mk.injEq]
  exact ⟨year, month, day⟩

theorem holding_anniversary_spec (start : taxes.Date) (ok : dateValid start)
    (room : start.year.val < U128.max) :
    taxes.holding.holding_anniversary start ⦃ r => Reads r (Law.US.holdingAnniversary (date start)) ⦄ := by
  unfold taxes.holding.holding_anniversary
  have notMax : ¬ start.year = core.num.U128.MAX := by
    intro h
    rw [h] at room
    simp only [core.num.U128.MAX, U128.rMax] at room
    scalar_tac
  rw [ite_eq_right notMax]
  step as ⟨year, year_eq⟩
  step as ⟨days, days_eq⟩
  step as ⟨day, day_eq⟩
  simp only [Reads, Law.US.holdingAnniversary, Date.withYear, date, ok, _root_.dite_true]
  refine ⟨year_eq, ?_⟩
  simp [day_eq, days_eq, year_eq]

theorem holding_long_term_spec (start sold : taxes.Date) (startOk : dateValid start)
    (soldOk : dateValid sold) (room : start.year.val < U128.max) :
    taxes.holding.long_term start sold ⦃ r =>
      (r = true ↔ Law.US.classifyHoldingPeriod (date start) (date sold) = .longTerm) ⦄ := by
  unfold taxes.holding.long_term
  step with holding_anniversary_spec start startOk room as ⟨a, a_eq⟩
  obtain ⟨aOk, aDate⟩ := reads_date a_eq
  have := holding_before_spec a sold aOk soldOk
  refine WP.spec_mono this fun r h => ?_
  rw [h, aDate, Law.US.longTerm_iff]

private theorem holding_previous_spec (d : taxes.Date) (ok : dateValid d) :
    taxes.holding.previous d ⦃ r => Reads r (date d).previous ⦄ := by
  unfold taxes.holding.previous
  have fields : (date d).year = d.year.val ∧ (date d).month = d.month.val ∧ (date d).day = d.day.val := by
    simp [date, ok]
  obtain ⟨y, m, dd⟩ := fields
  by_cases first : 1 < d.day.val
  · rw [ite_eq_left (by scalar_tac)]
    step as ⟨i, i_eq⟩
    unfold Date.previous
    rw [dite_eq_left (by omega)]
    simp [Reads, y, m, dd, i_eq]
  · rw [ite_eq_right (by scalar_tac)]
    by_cases second : 1 < d.month.val
    · rw [ite_eq_left (by scalar_tac)]
      step as ⟨i, i_eq⟩
      step as ⟨i1, i1_eq⟩
      unfold Date.previous
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      simp [Reads, y, m, i_eq, i1_eq]
    · rw [ite_eq_right (by scalar_tac)]
      by_cases third : 0 < d.year.val
      · rw [ite_eq_left (by scalar_tac)]
        step as ⟨i, i_eq⟩
        unfold Date.previous
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        simp [Reads, y, i_eq]
      · rw [ite_eq_right (by scalar_tac)]
        simp only [WP.spec_ok]
        unfold Date.previous
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        simp [Reads, y, m, dd]

private theorem days_eq_zero (p : Date) : p.days = 0 ↔ p.year = 0 ∧ p.month = 1 ∧ p.day = 1 := by
  constructor
  · intro h
    have same : p = Date.epoch := Date.days_injective (h.trans rfl)
    rw [same]
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨year, month, day⟩
    have same : p = Date.epoch := by
      cases p
      simp_all [Date.epoch]
    rw [same]
    rfl

theorem holding_inherited_spec (death : taxes.Date) (ok : dateValid death) :
    taxes.holding.inherited_holding_start death ⦃ r =>
      match r, Law.US.inheritedHoldingStart (date death) with
      | none, none => True
      | some s, some d => Reads s d
      | _, _ => False ⦄ := by
  unfold taxes.holding.inherited_holding_start
  have fields : (date death).year = death.year.val ∧ (date death).month = death.month.val ∧
      (date death).day = death.day.val := by
    simp [date, ok]
  obtain ⟨y, m, dd⟩ := fields
  by_cases zero : death.year.val = 0
  · rw [ite_eq_left (by scalar_tac)]
    simp only [WP.spec_ok]
    unfold Law.US.inheritedHoldingStart
    rw [ite_eq_right (by omega)]
    trivial
  · rw [ite_eq_right (by scalar_tac)]
    step as ⟨year, year_eq⟩
    step as ⟨days, days_eq⟩
    step as ⟨day, day_eq⟩
    let prior := (date death).withYear ((date death).year - 1)
    have priorYear : prior.year = year.val := by simp [prior, Date.withYear, y, year_eq]
    have priorMonth : prior.month = death.month.val := by simp [prior, Date.withYear, m]
    have priorDay : prior.day = day.val := by
      simp [prior, Date.withYear, dd, y, m, day_eq, days_eq, year_eq]
    by_cases atEpoch : year.val = 0 ∧ death.month.val = 1 ∧ day.val = 1
    · have zero : ¬ 0 < prior.days := by
        rw [Nat.not_lt, Nat.le_zero, days_eq_zero]
        exact ⟨by omega, by omega, by omega⟩
      have none : Law.US.inheritedHoldingStart (date death) = none := by
        unfold Law.US.inheritedHoldingStart
        exact ite_eq_right (not_and_of_not_right _ zero)
      rw [none, ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac)]
      simp only [WP.spec_ok]
    · have positive : 0 < prior.days := by
        rw [Nat.pos_iff_ne_zero, Ne, days_eq_zero]
        intro ⟨a, b, c⟩
        exact atEpoch ⟨by omega, by omega, by omega⟩
      have some : Law.US.inheritedHoldingStart (date death) = some prior.previous := by
        unfold Law.US.inheritedHoldingStart
        exact ite_eq_left ⟨by omega, positive⟩
      rw [some]
      have valid : dateValid { death with year, day } := by
        have := one_le_daysIn year.val death.month.val
        have := ok.2.2.1
        refine ⟨ok.1, ok.2.1, ?_, ?_⟩
        · simp only [day_eq, days_eq]
          omega
        · simp only [day_eq, days_eq]
          omega
      have extensional : ∀ a b : Date, a.year = b.year → a.month = b.month → a.day = b.day → a = b := by
        intro a b h1 h2 h3
        cases a
        cases b
        simp_all
      have same : date { death with year, day } = prior := by
        unfold date
        rw [dite_eq_left valid]
        exact extensional _ _ priorYear.symm priorMonth.symm priorDay.symm
      have key := holding_previous_spec { death with year, day } valid
      rw [same] at key
      split
      · split
        · split
          · exfalso
            apply atEpoch
            refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
          · step with key as ⟨p, p_eq⟩
            exact p_eq
        · step with key as ⟨p, p_eq⟩
          exact p_eq
      · step with key as ⟨p, p_eq⟩
        exact p_eq

end Merrillfront.Law.RustTaxes
