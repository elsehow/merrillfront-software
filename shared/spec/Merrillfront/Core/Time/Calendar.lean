module

public import Merrillfront.Core.Time.Spec

/-! Calendar arithmetic for anniversary dates and moving backward by days. -/

@[expose] public section

namespace Merrillfront.Date

/-- Day counts are ordered by year, month and day. -/
theorem days_lt_iff (d e : Date) :
    d.days < e.days ↔ d.year < e.year ∨
      (d.year = e.year ∧ (d.month < e.month ∨ (d.month = e.month ∧ d.day < e.day))) := by
  have byYear (a b : Date) (earlier : a.year < b.year) : a.days < b.days :=
    lt_of_lt_of_le a.days_in_year.2
      (le_trans (yearStart_mono (Nat.succ_le_of_lt earlier)) b.days_in_year.1)
  have byMonth (a b : Date) (year : a.year = b.year) (earlier : a.month < b.month) :
      a.days < b.days := by
    have aBounds := a.days_in_month
    have bBounds := b.days_in_month
    have months := monthsDays_mono b.year (show a.month ≤ b.month - 1 by omega)
    rw [year] at aBounds
    have aYear := a.days_in_year.1
    have bYear := b.days_in_year.1
    rw [year] at aYear
    omega
  have byDay (a b : Date) (year : a.year = b.year) (month : a.month = b.month) :
      a.days < b.days ↔ a.day < b.day := by
    have aDay := a.day_valid.1
    have bDay := b.day_valid.1
    unfold days
    rw [year, month]
    omega
  rcases lt_trichotomy d.year e.year with earlier | same | later
  · simp [earlier, byYear _ _ earlier]
  · rcases lt_trichotomy d.month e.month with earlier | month | later
    · simp [same, earlier, byMonth _ _ same earlier]
    · simp [same, month, byDay _ _ same month]
    · simp [same, Nat.not_lt_of_ge later.le, Nat.ne_of_gt later,
        Nat.not_lt_of_ge (byMonth _ _ same.symm later).le]
  · simp [Nat.not_lt_of_ge later.le, Nat.ne_of_gt later, Nat.not_lt_of_ge (byYear _ _ later).le]

/-- The same month and day in `year`, capped at the month's last day. -/
def withYear (d : Date) (year : ℕ) : Date :=
  ⟨year, d.month, min d.day (daysIn year d.month), d.month_valid,
    ⟨le_min d.day_valid.1 (one_le_daysIn _ _), min_le_right _ _⟩⟩

/-- The only date changed by the month-end clamp is February 29 in a
non-leap target year. -/
theorem withYear_day (d : Date) (year : ℕ) :
    (d.withYear year).day = if d.month = 2 ∧ d.day = 29 ∧ leap year = false then 28 else d.day := by
  have bound := d.day_valid.2
  by_cases feb : d.month = 2
  · cases source : leap d.year <;> cases target : leap year <;>
      simp [withYear, daysIn, feb, source, target] at bound ⊢
    · have h : d.day ≠ 29 := by omega
      simp [h, min_eq_left bound]
    · omega
    · by_cases day : d.day = 29
      · simp [day]
      · simp [day, min_eq_left (show d.day ≤ 28 by omega)]
    · exact bound
  · simpa [withYear, daysIn, feb] using
      (show min d.day (daysIn d.year d.month) = d.day from min_eq_left bound)

/-- The previous day, or the epoch if already there. -/
def previous (d : Date) : Date :=
  if day : 1 < d.day then
    { d with day := d.day - 1, day_valid := ⟨by omega, le_trans (Nat.sub_le ..) d.day_valid.2⟩ }
  else if month : 1 < d.month then
    ⟨d.year, d.month - 1, daysIn d.year (d.month - 1),
      ⟨by omega, le_trans (Nat.sub_le ..) d.month_valid.2⟩, ⟨one_le_daysIn _ _, le_rfl⟩⟩
  else if year : 0 < d.year then
    ⟨d.year - 1, 12, 31, by decide, ⟨by decide, by simp [daysIn]⟩⟩
  else d

theorem days_previous (d : Date) : d.previous.days = d.days - 1 := by
  have day := d.day_valid.1
  have month := d.month_valid
  unfold previous
  split_ifs with laterDay laterMonth laterYear
  · simp only [days]
    omega
  · have first : d.day = 1 := by omega
    have step : d.month - 1 = (d.month - 1 - 1) + 1 := by omega
    simp only [days, first, Nat.sub_self, Nat.add_zero]
    conv_rhs => rw [step, monthsDays]
    have := one_le_daysIn d.year (d.month - 1)
    rw [← step]
    omega
  · have first : d.day = 1 := by omega
    have january : d.month = 1 := by omega
    have step : d.year = (d.year - 1) + 1 := by omega
    have december : monthsDays (d.year - 1) 11 + 31 = daysInYear (d.year - 1) := by
      rw [← monthsDays_twelve]
      simp [monthsDays, daysIn]
    simp only [days, first, january, Nat.sub_self, monthsDays, Nat.add_zero]
    change yearStart (d.year - 1) + monthsDays (d.year - 1) 11 + 30 = yearStart d.year - 1
    conv_rhs => rw [step, yearStart_succ]
    omega
  · have first : d.day = 1 := by omega
    have january : d.month = 1 := by omega
    have year : d.year = 0 := by omega
    simp [days, first, january, year, monthsDays, yearStart]

/-- The date `n` days before `d`, where the epoch is the earliest date. -/
def subDays (d : Date) (n : ℕ) : Date := previous^[n] d

theorem days_subDays (d : Date) (n : ℕ) : (d.subDays n).days = d.days - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [subDays, Function.iterate_succ_apply'] at *
    rw [days_previous, ih]
    omega

end Merrillfront.Date
