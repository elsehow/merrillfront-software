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

/-! ## Accounts

No proofs are written below, yet every account is checked: the rules are
fields with default tactics, and Lean runs them as each value is built. -/

/-- A US brokerage account held jointly. -/
def jointBrokerage : ExampleAccount where
  id := "joint-brokerage"
  legalOwners := { members := [.ada, .bo] }
  taxAttribution := .jointAndSeveral [.ada, .bo]
  accountType := .taxable
  brokerage := some "Invented Brokerage"
  openedAt := 100
  closedAt := none
  currency := .usd

/-- A Canadian account where Ada contributed three fifths and Bo two fifths.
Building it proves that the shares add up to the whole. -/
def splitAccount : ExampleAccount where
  id := "ca-non-registered"
  legalOwners := { members := [.ada, .bo] }
  taxAttribution := .splitByContribution [(.ada, { value := 3/5 }), (.bo, { value := 2/5 })]
  accountType := .caNonRegistered
  brokerage := none
  openedAt := 250
  closedAt := none
  currency := .cad

/-- Three fifths and one half cannot be a split: the proof that
`splitByContribution` asks for does not exist. Writing that split directly is
a build error, so the claim here is about the obligation itself. -/
example : ¬ (([(Person.ada, ({ value := 3/5 } : ContributionShare)),
    (Person.bo, { value := 1/2 })].map (·.2.value)).sum = 1) := by
  grind

/-- Closing the joint account on day 400 is accepted. -/
example : (jointBrokerage.close 400).isSome := by
  rw [Account.close_isSome_iff]
  decide

/-- Closing it on day 50, before it opened on day 100, is refused. -/
example : jointBrokerage.close 50 = none := by decide

/-- No account at all opens on day 100 and closes on day 50. -/
example : ¬ ∃ a : ExampleAccount, a.openedAt = 100 ∧ a.closedAt = some 50 := by
  intro ⟨a, opened, closed⟩
  have not_before := a.closed_after_opened 50 closed
  simp [opened] at not_before

/-- When Bo dies the joint account passes to Ada alone. Still the same account. -/
example :
    (jointBrokerage.retitle { members := [.ada] } (.soleOwner .ada)).accountType
      = jointBrokerage.accountType := rfl

end Merrillfront.Examples
