module

public import Merrillfront.Core.Time.Spec
public import Merrillfront.Law.Treatment

/-!
# The tax year of a date

An event takes the law of the tax year it falls in: a treatment is one tax
year's law (`TaxTreatment year …`), and this module says which year a date is
in. A member's tax year is the calendar year, so a date's tax year is its year.

A trade's date is its trade date, not the date it settles: a sale on December
31 belongs to that year's return though it settles in January.

Pinned by official examples; the provisions that say what a taxable year is
(IRC §441, ITA s. 249) were not supplied:

* IRS Pub. 550 (2025), ch. 4, "Holding Period", under "Securities traded on an
  established market": a "cash method, calendar year taxpayer" sells stock on
  December 31, 2025, the sale settles in January 2026, and the gain or loss is
  reported "on your 2025 return".

**Open.** A taxpayer whose year is not the calendar year, such as an estate,
needs its tax year to be its own. Canada's taxation year of
an individual is taken to be the calendar year; s. 249 was not supplied, and
no CRA text supplied says so outright.
-/

@[expose] public section

namespace Merrillfront

/-- The tax year a date falls in: its calendar year. -/
def Date.taxYear (d : Date) : TaxYear := ⟨d.year⟩

/-! ## Examples -/

/-- Pub. 550: a sale on December 31, 2025 is in the 2025 tax year, though it
settles in January 2026. -/
example : (Date.mk 2025 12 31).taxYear = 2025 := rfl

/-- Claiming it is in the year it settles fails. -/
example : (Date.mk 2025 12 31).taxYear ≠ 2026 := by decide

end Merrillfront
