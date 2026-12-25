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
* `Date.days`: the days from 1 January of year 0 to the date. No two dates have
  the same (`days_injective`).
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

/-- If `x` is on the `a`-th stair of a rising staircase `f`, and also on its
`b`-th, then `a = b`. A date's year is the one whose days hold its day count,
and its month likewise. -/
theorem stair_unique {f : ℕ → ℕ} (mono : ∀ {a b}, a ≤ b → f a ≤ f b) {a b x : ℕ}
    (a_le : f a ≤ x) (lt_a : x < f (a + 1)) (b_le : f b ≤ x) (lt_b : x < f (b + 1)) : a = b := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have := @mono (a + 1) b (by omega); omega
  · have := @mono (b + 1) a (by omega); omega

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

/-- No two dates have the same day count. -/
theorem days_injective : Function.Injective days := by
  intro d e same
  have year : d.year = e.year :=
    stair_unique yearStart_mono d.days_in_year.1 d.days_in_year.2
      (same ▸ e.days_in_year.1) (same ▸ e.days_in_year.2)
  have dm := d.days_in_month
  have em := e.days_in_month
  rw [← same, ← year] at em
  have dm1 : d.month - 1 + 1 = d.month := by have := d.month_valid; omega
  have em1 : e.month - 1 + 1 = e.month := by have := e.month_valid; omega
  have month : d.month - 1 = e.month - 1 :=
    stair_unique (monthsDays_mono d.year) dm.2 (dm1 ▸ dm.1) em.2 (em1 ▸ em.1)
  have month' : d.month = e.month := by omega
  have day : d.day = e.day := by
    have := d.day_valid; have := e.day_valid
    unfold days at same
    rw [year, month'] at same
    omega
  obtain ⟨_, _, _, _, _⟩ := d
  obtain ⟨_, _, _, _, _⟩ := e
  simp_all

/-- 1 January of year 0, from which days are counted. -/
def epoch : Date := ⟨0, 1, 1, by decide, by decide⟩

end Date

end Merrillfront
