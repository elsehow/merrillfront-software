module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Dates and months

A calendar date, and the number of days to it from the start of the calendar,
with a proof that the two say the same thing. The law speaks in calendar
dates and in days: a sale on December 31 is in that year's return, a window
runs from 30 days before a sale to 30 days after it, and a holding period is
more than a year. So a date is a calendar date, well formed by construction,
and its day count is what days are added to and windows measured in.

* `Date`: a year, a month from 1 to 12 and a day from 1 to the days in that
  month, in the Gregorian calendar, leap years included, run back to year 0.
  February 29 of a year that is not a leap year cannot be written down, nor
  can April 31, month 13 or day 0.
* `Date.days`: the days from 1 January of year 0 to the date.
* `Date.next`, `Date.addDays`: the next day, and `n` days later, worked out on
  the calendar: the end of a month goes to the first of the next, and the end
  of a year to 1 January of the next.
* `Date.within n d a`: the date `a` falls in the period from `n` days before `d`
  to `n` days after it, both included.
* `Month`: a calendar month, counted from January of year 0, its first day,
  and the month a date falls in.

What is proved, for every date:

1. **The calendar and the day count correspond.** The next day is one day
   later (`days_next`), so `n` days later is `n` later (`days_addDays`), and
   every day count is exactly one date (`days_bijective`). So dates are
   ordered by their day counts, and that is the calendar's order.
2. **Adding days is monotone**, in the date and in the number of days
   (`addDays_mono`).
3. **A window is symmetric**: `a` is within `n` days of `d` exactly when `d` is
   within `n` days of `a` (`within_comm`). It is the dates no more than `n` days
   from `d`, before or after (`within_iff`), and holds `2n + 1` of them
   (`card_within`): 61 for 30 days.
4. **A later date is never in an earlier year** (`year_mono`), and a date's
   month is in the date's year (`year_toMonth`).

Nothing here happens at a date. The books' histories have no dates; when an
operation needs one, the history carries it beside the operation.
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

/-- The next day: the next day of the month, or else the first of the next
month, or else 1 January of the next year. -/
def next (d : Date) : Date :=
  if within : d.day < daysIn d.year d.month then
    { d with day := d.day + 1, day_valid := ⟨by omega, by omega⟩ }
  else if before : d.month < 12 then
    ⟨d.year, d.month + 1, 1, ⟨by omega, by omega⟩, ⟨le_rfl, one_le_daysIn _ _⟩⟩
  else
    ⟨d.year + 1, 1, 1, ⟨le_rfl, by omega⟩, ⟨le_rfl, one_le_daysIn _ _⟩⟩

/-- `n` days after the date. -/
def addDays (d : Date) (n : ℕ) : Date := next^[n] d

/-- Dates in the order of their day counts. With `days_bijective`, that is the
calendar's order. -/
instance : LE Date := ⟨fun d e => d.days ≤ e.days⟩
instance (d e : Date) : Decidable (d ≤ e) := inferInstanceAs (Decidable (d.days ≤ e.days))

/-- **The next day is one day later.** -/
theorem days_next (d : Date) : d.next.days = d.days + 1 := by
  have month := d.month_valid
  have day := d.day_valid
  unfold next
  split_ifs with within before
  · simp only [days]; omega
  · have full : d.day = daysIn d.year d.month := by omega
    obtain ⟨m, hm⟩ : ∃ m, d.month = m + 1 := ⟨d.month - 1, by omega⟩
    simp only [days, hm, full, Nat.add_sub_cancel, monthsDays] at *
    have := one_le_daysIn d.year (m + 1)
    omega
  · have december : d.month = 12 := by omega
    have full : d.day = 31 := by simp [daysIn, december] at day within; omega
    simp only [days, december, full, yearStart_succ, ← monthsDays_twelve]
    simp [monthsDays, daysIn]
    omega

/-- **`n` days later is `n` later in the day count.** -/
theorem days_addDays (d : Date) (n : ℕ) : (d.addDays n).days = d.days + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [addDays, Function.iterate_succ_apply'] at *
    rw [days_next, ih]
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

/-- **The calendar and the day count correspond.** Every day count is exactly
one date: the date that many days after 1 January of year 0. -/
theorem days_bijective : Function.Bijective days :=
  ⟨days_injective, fun n => ⟨epoch.addDays n, by
    rw [days_addDays]
    have : epoch.days = 0 := rfl
    omega⟩⟩

/-- **Adding days is monotone**: in the date, and in the number of days. -/
theorem addDays_mono {d e : Date} {m n : ℕ} (le : d ≤ e) (fewer : m ≤ n) :
    d.addDays m ≤ e.addDays n := by
  change (d.addDays m).days ≤ (e.addDays n).days
  rw [days_addDays, days_addDays]
  change d.days ≤ e.days at le
  omega

/-- **A later date is never in an earlier year.** -/
theorem year_mono {d e : Date} (le : d ≤ e) : d.year ≤ e.year := by
  change d.days ≤ e.days at le
  by_contra later
  have := @yearStart_mono (e.year + 1) d.year (by omega)
  have := d.days_in_year.1
  have := e.days_in_year.2
  omega

/-! ## Windows -/

/-- `a` falls in the period from `n` days before `d` to `n` days after it, both
included: it is no later than `n` days after `d`, and `d` is no later than `n`
days after it. The law's 30 days before and after a sale is `within 30`. -/
def within (d : Date) (n : ℕ) (a : Date) : Prop := a ≤ d.addDays n ∧ d ≤ a.addDays n

instance (d : Date) (n : ℕ) (a : Date) : Decidable (d.within n a) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A date is within `n` days of `d` exactly when its day count is no more than
`n` from `d`'s, before or after. -/
theorem within_iff (d : Date) (n : ℕ) (a : Date) :
    d.within n a ↔ (a.days : ℤ) - d.days ≤ n ∧ (d.days : ℤ) - a.days ≤ n := by
  change (a.days ≤ (d.addDays n).days ∧ d.days ≤ (a.addDays n).days) ↔ _
  rw [days_addDays, days_addDays]
  omega

/-- **A window is symmetric.** A date is within `n` days of another exactly when
the other is within `n` days of it. -/
theorem within_comm (d : Date) (n : ℕ) (a : Date) : d.within n a ↔ a.within n d :=
  And.comm

/-- **A window of `n` days before and after holds `2n + 1` dates**, the day
itself among them: 61 for 30 days. Dates in the first `n` days of year 0 are
left out, as there are not `n` days before them. -/
theorem card_within (d : Date) (n : ℕ) (far : n ≤ d.days) :
    Nat.card {a : Date // d.within n a} = 2 * n + 1 := by
  let byDays : {a : Date // d.within n a} ≃ Finset.Icc (d.days - n) (d.days + n) :=
    (Equiv.ofBijective days days_bijective).subtypeEquiv fun a => by
      rw [within_iff, Finset.mem_Icc]
      simp only [Equiv.ofBijective_apply]
      omega
  rw [Nat.card_congr byDays, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]
  omega

end Date

/-! ## Months -/

/-- A calendar month, by the number of months from January of year 0 to it:
twelve times its year, plus 0 for January up to 11 for December. Every number
is a month, so a month that does not exist cannot be written down, and `t`
months after a month is a month. -/
structure Month where
  index : ℕ
deriving DecidableEq, Repr

namespace Month

/-- The year a month is in. -/
def year (m : Month) : ℕ := m.index / 12

/-- `t` months after `m`. -/
instance : HAdd Month ℕ Month := ⟨fun m t => ⟨m.index + t⟩⟩

/-- The first day of a month. -/
def first (m : Month) : Date :=
  ⟨m.year, m.index % 12 + 1, 1, by omega, ⟨le_rfl, one_le_daysIn _ _⟩⟩

end Month

/-- The month a date falls in. -/
def Date.toMonth (d : Date) : Month := ⟨12 * d.year + (d.month - 1)⟩

/-- **A date's month is in the date's year.** -/
theorem Date.year_toMonth (d : Date) : d.toMonth.year = d.year := by
  have := d.month_valid
  simp only [toMonth, Month.year]
  omega

end Merrillfront
