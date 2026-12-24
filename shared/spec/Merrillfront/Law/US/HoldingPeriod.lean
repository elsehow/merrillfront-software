module

public import Merrillfront.Core.Time.Calendar
public import Merrillfront.Law.Taxed
public import Merrillfront.Law.US.WashSale

/-!
# Character of US securities sales

IRC §1222(1)–(4) distinguishes periods of one year or less from periods of
more than one year, for both gains and losses. IRS Publication 550,
"Holding Period", counts from the day after acquisition through disposition
and uses trade dates for securities traded on an established market.
`holdingAnniversary` implements the production calendar convention. For a
February 29 acquisition, February 28 of the next year completes one year.

IRC §1223(9) deems an eligible §1014 disposition within one year of death
long-term. `inheritedHoldingStart` gives the production coordinate for that
treatment.

Each operation takes eligibility as given. The coordinate arithmetic is over
the Core calendar, which starts in year 0. Production uses a bounded calendar.
-/

@[expose] public section

namespace Merrillfront.Law.US

inductive GainCharacter where
  | shortTerm
  | longTerm
deriving DecidableEq, Repr

/-- The last day of a one-year holding period. -/
def holdingAnniversary (start : Date) : Date := start.withYear (start.year + 1)

/-- IRC §1222(1)–(4): a sale after the anniversary is long-term. -/
def classifyHoldingPeriod (start sold : Date) : GainCharacter :=
  if (holdingAnniversary start).days < sold.days then .longTerm else .shortTerm

theorem longTerm_iff (start sold : Date) :
    classifyHoldingPeriod start sold = .longTerm ↔ (holdingAnniversary start).days < sold.days := by
  simp [classifyHoldingPeriod]

/-- The day before the corresponding date in the previous year. Available
when both the previous year and the additional day exist in the calendar. -/
def inheritedHoldingStart (death : Date) : Option Date :=
  let prior := death.withYear (death.year - 1)
  if 0 < death.year ∧ 0 < prior.days then some prior.previous else none

/-! ## Official examples and calendar boundaries -/

/-- Publication 550 (2025), "Holding Period". -/
example : classifyHoldingPeriod (Date.mk 2024 1 31) (Date.mk 2025 1 29) = .shortTerm ∧
    classifyHoldingPeriod (Date.mk 2024 1 31) (Date.mk 2025 2 6) = .longTerm := by decide

example : holdingAnniversary (Date.mk 2096 2 29) = Date.mk 2097 2 28 ∧
    classifyHoldingPeriod (Date.mk 2099 3 1) (Date.mk 2100 3 1) = .shortTerm ∧
    classifyHoldingPeriod (Date.mk 2099 3 1) (Date.mk 2100 3 2) = .longTerm := by decide

end Merrillfront.Law.US
