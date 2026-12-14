module

public import Merrillfront.Core.Time.Spec
public import Merrillfront.Law.Treatment

/-!
# The tax year of a date

An event takes the law of the tax year it falls in: a treatment is one tax
year's law (`TaxTreatment year …`), and this module says which year a date is
in. A member's tax year is the calendar year, so a date's tax year is its year.
Every date in a month is in the same tax year, so the simulator, which steps a
month at a time, runs each step under one year's law
(`Simulator/Run/Spec.lean`).

A trade's date is its trade date, not the date it settles: a sale on December
31 belongs to that year's return though it settles in January.

Pinned by official examples; the provisions that say what a taxable year is
(IRC §441, ITA s. 249) were not supplied:

* IRS Pub. 550 (2025), ch. 4, "Holding Period", under "Securities traded on an
  established market": a "cash method, calendar year taxpayer" sells stock on
  December 31, 2025, the sale settles in January 2026, and the gain or loss is
  reported "on your 2025 return".
* Treas. Reg. §1.1091-1(h), Examples 1 to 3, are of a taxpayer "whose taxable
  year is the calendar year". In Example 1 the purchase of December 15, 1954
  falls in the 61-day period of the sale of January 3, 1955: a window can run
  across two tax years.

**Open.** A taxpayer whose year is not the calendar year, such as an estate
(roadmap item 15), needs its tax year to be its own. Canada's taxation year of
an individual is taken to be the calendar year; s. 249 was not supplied, and
no CRA text supplied says so outright.

What is proved:

1. **A month lies in one tax year.** Every date in a month is in the month's
   tax year (`Date.taxYear_toMonth`).
2. **Time never moves the law back a year.** A later date is never in an
   earlier tax year (`Date.taxYear_mono`).
-/

@[expose] public section

namespace Merrillfront

/-- The tax year a date falls in: its calendar year. -/
def Date.taxYear (d : Date) : TaxYear := ⟨d.year⟩

/-- The tax year a month falls in: its calendar year. -/
def Month.taxYear (m : Month) : TaxYear := ⟨m.year⟩

/-- **A month lies in one tax year.** Every date in a month is in the month's
tax year, so a step that covers a month runs under that year's law, and every
event in it takes the law of the year it falls in. -/
theorem Date.taxYear_toMonth (d : Date) : d.toMonth.taxYear = d.taxYear := by
  simp only [Month.taxYear, Date.taxYear, Date.year_toMonth]

/-- **Time never moves the law back a year.** A later date is never in an
earlier tax year. -/
theorem Date.taxYear_mono {d e : Date} (le : d ≤ e) : d.taxYear.year ≤ e.taxYear.year :=
  Date.year_mono le

/-! ## Examples -/

/-- Pub. 550: a sale on December 31, 2025 is in the 2025 tax year, though it
settles in January 2026. -/
example : (Date.mk 2025 12 31).taxYear = 2025 := rfl

/-- Claiming it is in the year it settles fails. -/
example : (Date.mk 2025 12 31).taxYear ≠ 2026 := by decide

/-- Treas. Reg. §1.1091-1(h), Example 1: the purchase of December 15, 1954 is
within 30 days of the sale of January 3, 1955, and in the tax year before it. -/
example : (Date.mk 1955 1 3).within 30 (Date.mk 1954 12 15) ∧
    (Date.mk 1954 12 15).taxYear = 1954 ∧ (Date.mk 1955 1 3).taxYear = 1955 := by decide

/-- Example 2: the purchases of December 21 and 27, 1954 are within the 61-day
period of the sale of January 3, 1955, and that of September 21, 1954 is not. -/
example : (Date.mk 1955 1 3).within 30 (Date.mk 1954 12 21) ∧
    (Date.mk 1955 1 3).within 30 (Date.mk 1954 12 27) ∧
    ¬ (Date.mk 1955 1 3).within 30 (Date.mk 1954 9 21) := by decide

/-- Example 3: the purchases of February 15 to 18, 1956 are within it of the sale
of February 1, 1956. -/
example : (Date.mk 1956 2 1).within 30 (Date.mk 1956 2 15) ∧
    (Date.mk 1956 2 1).within 30 (Date.mk 1956 2 18) := by decide

/-- An invented household's December. All of December 2026 is in the 2026 tax
year, and the month after it in 2027. -/
example : (Date.mk 2026 12 1).toMonth.taxYear = 2026 ∧
    ((Date.mk 2026 12 1).toMonth + 1).taxYear = 2027 := by decide

end Merrillfront
