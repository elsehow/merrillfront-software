module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Dates

A calendar date, and the number of days to it from the start of the calendar.
The law speaks in both: a sale on December 31 is in that year's return, and a
holding period is more than a year.

* `Date`: a year, a month from 1 to 12 and a day from 1 to the days in that
  month, in the Gregorian calendar, leap years included, run back to year 0.
  February 29 of a year that is not a leap year cannot be written down, nor
  can April 31, month 13 or day 0.
* `Date.days`: the days from 1 January of year 0 to the date.
-/

@[expose] public section

namespace Merrillfront

/-- Whether `year` is a leap year in the Gregorian calendar: divisible by 4,
and not by 100 unless by 400. 2028 and 2000 are; 2026 and 2100 are not. -/
def leap (year : ℕ) : Bool := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

/-- The days in a year: 366 in a leap year, 365 otherwise. -/
def daysInYear (year : ℕ) : ℕ := if leap year then 366 else 365

/-- The days in month `month` of `year`, January being 1 and December 12. -/
def daysIn (year month : ℕ) : ℕ :=
  if month = 2 then (if leap year then 29 else 28)
  else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30
  else 31

theorem one_le_daysIn (year month : ℕ) : 1 ≤ daysIn year month := by
  unfold daysIn
  split_ifs <;> omega

/-- A calendar date. The month is from 1 to 12, and the day from 1 to the days
in that month of that year, so a date that does not exist cannot be written
down. `Date.mk 2026 12 31` is December 31, 2026. -/
structure Date where
  year : ℕ
  month : ℕ
  day : ℕ
  month_valid : 1 ≤ month ∧ month ≤ 12 := by decide
  day_valid : 1 ≤ day ∧ day ≤ daysIn year month := by decide
deriving DecidableEq, Repr

/-- The days in the years before `year`, from 1 January of year 0: 365 for each,
and one more for each leap year before it. Year 0 is a leap year. The number of
leap years before `year` is written in closed form, so a date's day count is
quick to work out; `yearStart_succ` says it is what it should be. -/
def yearStart (year : ℕ) : ℕ :=
  365 * year + (year + 3) / 4 - (year + 99) / 100 + (year + 399) / 400

/-- The days in the first `months` months of `year`. -/
def monthsDays (year : ℕ) : ℕ → ℕ
  | 0 => 0
  | months + 1 => monthsDays year months + daysIn year (months + 1)

/-- Each year starts where the year before it ended. -/
theorem yearStart_succ (year : ℕ) : yearStart (year + 1) = yearStart year + daysInYear year := by
  -- Each count of leap years goes up by one exactly when `year` is its multiple.
  have fours : (year + 1 + 3) / 4 = (year + 3) / 4 + if year % 4 = 0 then 1 else 0 := by
    split_ifs <;> omega
  have hundreds : (year + 1 + 99) / 100 = (year + 99) / 100 + if year % 100 = 0 then 1 else 0 := by
    split_ifs <;> omega
  have four_hundreds : (year + 1 + 399) / 400 = (year + 399) / 400 + if year % 400 = 0 then 1 else 0 := by
    split_ifs <;> omega
  have fewer : (year + 99) / 100 ≤ (year + 3) / 4 := by omega
  have : year % 100 = 0 → year % 4 = 0 := by omega
  have : year % 400 = 0 → year % 100 = 0 := by omega
  unfold yearStart daysInYear leap
  rw [fours, hundreds, four_hundreds]
  generalize (year + 3) / 4 = a at *
  generalize (year + 99) / 100 = b at *
  generalize (year + 399) / 400 = c at *
  by_cases p : year % 4 = 0 <;> by_cases q : year % 100 = 0 <;> by_cases r : year % 400 = 0 <;>
    simp [p, q, r] <;> omega

theorem yearStart_mono {a b : ℕ} (le : a ≤ b) : yearStart a ≤ yearStart b := by
  induction b, le using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [yearStart_succ]; omega

/-- The twelve months make the year. -/
theorem monthsDays_twelve (year : ℕ) : monthsDays year 12 = daysInYear year := by
  cases h : leap year <;> simp [monthsDays, daysIn, daysInYear, h]

theorem monthsDays_mono (year : ℕ) {a b : ℕ} (le : a ≤ b) : monthsDays year a ≤ monthsDays year b := by
  induction b, le using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => simp only [monthsDays]; omega

namespace Date

/-- The days from 1 January of year 0 to the date. -/
def days (d : Date) : ℕ := yearStart d.year + monthsDays d.year (d.month - 1) + (d.day - 1)

/-- The date's day count is in its year, after the days of the months before
its month and within that month's days. -/
theorem days_in_month (d : Date) :
    d.days - yearStart d.year < monthsDays d.year d.month ∧
      monthsDays d.year (d.month - 1) ≤ d.days - yearStart d.year := by
  have month := d.month_valid
  have day := d.day_valid
  obtain ⟨m, hm⟩ : ∃ m, d.month = m + 1 := ⟨d.month - 1, by omega⟩
  simp only [days, hm, Nat.add_sub_cancel, monthsDays] at *
  omega

theorem days_in_year (d : Date) : yearStart d.year ≤ d.days ∧ d.days < yearStart (d.year + 1) := by
  have := d.days_in_month
  have := monthsDays_mono d.year d.month_valid.2
  rw [monthsDays_twelve] at this
  rw [yearStart_succ]
  unfold days at *
  omega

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

/-- The previous day, or 1 January of year 0 if already there. -/
def previous (d : Date) : Date :=
  if day : 1 < d.day then
    { d with day := d.day - 1, day_valid := ⟨by omega, le_trans (Nat.sub_le ..) d.day_valid.2⟩ }
  else if month : 1 < d.month then
    ⟨d.year, d.month - 1, daysIn d.year (d.month - 1),
      ⟨by omega, le_trans (Nat.sub_le ..) d.month_valid.2⟩, ⟨one_le_daysIn _ _, le_rfl⟩⟩
  else if year : 0 < d.year then
    ⟨d.year - 1, 12, 31, by decide, ⟨by decide, by simp [daysIn]⟩⟩
  else d

end Date

end Merrillfront
