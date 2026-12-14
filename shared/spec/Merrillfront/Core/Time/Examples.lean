module

public import Merrillfront.Core.Time.Spec

/-!
# Worked examples

Invented dates, used the way unit tests are used: each `example` is a small
claim that Lean checks when the file builds.
-/

@[expose] public section

namespace Merrillfront.TimeExamples

open Merrillfront

/-! ## Leap years, and dates that do not exist -/

/-- A year divisible by 4 is a leap year, unless it is a century; a century
divisible by 400 is one again. -/
example : leap 2028 = true ∧ leap 2026 = false ∧ leap 2100 = false ∧ leap 2000 = true := by decide

/-- February 29, 2028 can be written down. -/
example : (Date.mk 2028 2 29).day = 29 := rfl

/-- February 29, 2027, April 31, month 13 and day 0 cannot. -/
example : ¬ ∃ d : Date, d.year = 2027 ∧ d.month = 2 ∧ d.day = 29 := by
  rintro ⟨⟨year, month, day, _, valid⟩, rfl, rfl, rfl⟩
  simp [daysIn, leap] at valid

example : ¬ ∃ d : Date, d.month = 4 ∧ d.day = 31 := by
  rintro ⟨⟨year, month, day, _, valid⟩, rfl, rfl⟩
  simp [daysIn] at valid

example : ¬ ∃ d : Date, d.month = 13 := by
  rintro ⟨⟨year, month, day, valid, _⟩, rfl⟩
  simp at valid

example : ¬ ∃ d : Date, d.day = 0 := by
  rintro ⟨⟨year, month, day, _, valid⟩, rfl⟩
  simp at valid

/-! ## The next day, at the end of a month and of a year -/

example : (Date.mk 2026 4 30).next = Date.mk 2026 5 1 := by decide
example : (Date.mk 2026 12 31).next = Date.mk 2027 1 1 := by decide

/-- February 28 is followed by February 29 in a leap year, and by March 1
otherwise; 2100 is not a leap year, and 2000 was. -/
example : (Date.mk 2028 2 28).next = Date.mk 2028 2 29 := by decide
example : (Date.mk 2028 2 29).next = Date.mk 2028 3 1 := by decide
example : (Date.mk 2027 2 28).next = Date.mk 2027 3 1 := by decide
example : (Date.mk 2100 2 28).next = Date.mk 2100 3 1 := by decide
example : (Date.mk 2000 2 28).next = Date.mk 2000 2 29 := by decide

/-! ## Adding days -/

/-- 30 days after December 15, 2026 is January 14, 2027, in the next year. -/
example : (Date.mk 2026 12 15).addDays 30 = Date.mk 2027 1 14 := by decide

/-- 30 days after January 31 is March 2 in 2026, and March 1 in 2028, a leap
year. -/
example : (Date.mk 2026 1 31).addDays 30 = Date.mk 2026 3 2 := by decide
example : (Date.mk 2028 1 31).addDays 30 = Date.mk 2028 3 1 := by decide

/-- Claiming it is March 2 in 2028 too fails. -/
example : (Date.mk 2028 1 31).addDays 30 ≠ Date.mk 2028 3 2 := by decide

/-- Claiming 30 days is a month fails: 30 days after January 15 is February 14. -/
example : (Date.mk 2026 1 15).addDays 30 ≠ Date.mk 2026 2 15 := by decide
example : (Date.mk 2026 1 15).addDays 30 = Date.mk 2026 2 14 := by decide

/-- A year is 365 days, or 366 in a leap year. -/
example : (Date.mk 2027 1 1).days - (Date.mk 2026 1 1).days = 365 := by decide
example : (Date.mk 2029 1 1).days - (Date.mk 2028 1 1).days = 366 := by decide

/-- The day count against a reckoning of its own. January 1, 1970, where Unix
time starts, is day 719,528, and January 1, 2026 is 20,454 days after it, as
Unix time counts. -/
example : (Date.mk 1970 1 1).days = 719528 := by decide
example : (Date.mk 2026 1 1).days - (Date.mk 1970 1 1).days = 20454 := by decide

/-! ## Windows -/

/-- A sale on January 31, 2026: a purchase on March 2 is inside its 30 days,
and one on March 3 is not. In 2028, a leap year, March 1 is the last day
inside. -/
example : (Date.mk 2026 1 31).within 30 (Date.mk 2026 3 2) := by decide
example : ¬ (Date.mk 2026 1 31).within 30 (Date.mk 2026 3 3) := by decide
example : (Date.mk 2028 1 31).within 30 (Date.mk 2028 3 1) := by decide

/-- Claiming March 2 is inside in 2028 too fails. -/
example : ¬ (Date.mk 2028 1 31).within 30 (Date.mk 2028 3 2) := by decide

/-- A sale on January 15, 2027: a purchase on December 16, 2026, 30 days
before, is inside its window, and one on December 15 is not. The window runs
into the year before. -/
example : (Date.mk 2027 1 15).within 30 (Date.mk 2026 12 16) := by decide
example : ¬ (Date.mk 2027 1 15).within 30 (Date.mk 2026 12 15) := by decide

/-- The window is symmetric: the sale is within 30 days of the purchase too. -/
example : (Date.mk 2026 12 16).within 30 (Date.mk 2027 1 15) := by decide

/-- A sale's window holds 61 dates: the 30 before it, its own, and the 30
after. -/
example : Nat.card {a : Date // (Date.mk 2026 12 20).within 30 a} = 61 :=
  Date.card_within _ 30 (by decide)

/-! ## Months -/

/-- The month after December 2026 is January 2027, in the next year. -/
example : (Date.mk 2026 12 1).toMonth + 1 = (Date.mk 2027 1 31).toMonth := by decide
example : ((Date.mk 2026 12 1).toMonth + 1).year = 2027 := by decide

/-- Its first day is January 1, 2027. -/
example : ((Date.mk 2026 12 31).toMonth + 1).first = Date.mk 2027 1 1 := by decide

end Merrillfront.TimeExamples
