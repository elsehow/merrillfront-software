import Merrillfront.Jurisdiction
import Merrillfront.Account

/-!
# Worked examples

An invented household, used the way unit tests are used: each `example` is a
small claim that Lean checks when the file builds. If a claim were false the
build would fail.

Put the cursor inside any `by` block in an editor to see what remains to prove.
-/

namespace Merrillfront.Examples

open Merrillfront

/-- The people in the invented household. -/
inductive Person where
  | ada
  | bo
  | cy
deriving DecidableEq, Repr

/-- An account whose ids are plain text. -/
abbrev ExampleAccount := Account String Person String

/-! ## Jurisdictions -/

/-- Computing an answer: `rfl` asks Lean to evaluate both sides. -/
example : (Jurisdiction.usState .CA).federal = .usFederal := rfl

example : (Jurisdiction.caProvince .BC).country = .canada := rfl

/-- California and British Columbia are in different countries. `decide`
evaluates the claim and checks that the answer is "true". -/
example : (Jurisdiction.usState .CA).country ≠ (Jurisdiction.caProvince .BC).country := by
  decide

/-! ## Account types -/

example : (AccountType.taxable : AccountType Person).IsUnrestrictedFunding := by decide

example : ¬ (AccountType.plan529 Person.cy).IsUnrestrictedFunding := by decide

/-- The model has no dividend treatment for a TFSA yet. -/
example : (AccountType.tfsa : AccountType Person).dividendTax = none := rfl

/-! ## Accounts -/

/-- A US brokerage account held jointly. -/
def jointBrokerage : ExampleAccount where
  id := "joint-brokerage"
  legalOwners := [.ada, .bo]
  taxAttribution := .jointAndSeveral [.ada, .bo]
  accountType := .taxable
  brokerage := some "Invented Brokerage"
  openedAt := 100
  closedAt := none
  currency := .usd

theorem jointBrokerage_wellFormed : jointBrokerage.WellFormed where
  has_owner := by decide
  owners_distinct := by decide
  attribution := by simp [jointBrokerage, TaxAttribution.WellFormed]
  closed_after_opened := by simp [jointBrokerage]

/-- A Canadian account where Ada contributed three fifths and Bo two fifths.
The Rust test `split_sums_to_one_accepted` uses the same split. -/
def splitAccount : ExampleAccount where
  id := "ca-non-registered"
  legalOwners := [.ada, .bo]
  taxAttribution := .splitByContribution [(.ada, 3/5), (.bo, 2/5)]
  accountType := .caNonRegistered
  brokerage := none
  openedAt := 250
  closedAt := none
  currency := .cad

/-- Shares of three fifths and two fifths add up to the whole. -/
theorem splitAccount_attribution : splitAccount.taxAttribution.WellFormed := by
  -- No member twice, each share a fraction, and the shares total 1.
  refine ⟨by decide, ?_, ?_⟩
  · simp; grind
  · grind

/-- Shares of three fifths and one half do not: the Rust test
`split_not_summing_rejected` uses the same split. -/
example : ¬ (TaxAttribution.splitByContribution
    [(Person.ada, 3/5), (Person.bo, 1/2)]).WellFormed := by
  intro ⟨_, _, sums_to_one⟩
  grind

/-- Closing the joint account on day 400 is fine. -/
example : (jointBrokerage.close 400).WellFormed :=
  (jointBrokerage.close_wellFormed_iff 400 jointBrokerage_wellFormed).mpr (by decide)

/-- Closing it on day 50, before it opened on day 100, is not. -/
example : ¬ (jointBrokerage.close 50).WellFormed := by
  rw [jointBrokerage.close_wellFormed_iff 50 jointBrokerage_wellFormed]
  decide

end Merrillfront.Examples
