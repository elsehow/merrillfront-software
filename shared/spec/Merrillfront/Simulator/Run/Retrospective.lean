module

public import Merrillfront.Simulator.Tax.Examples

/-!
# Retrospective law: announcement time and affected tax year

`Outside.enact` changes the law a policy may read only after the month that
announces it. Its `Enactment.year` independently chooses the tax year whose
returns use the changed treatment; it need not be the announcement's year or
a future year. Thus an enactment announced in January 2027 may change the
computation of 2026 returns from February's knowledge onward, without giving
January's policy knowledge of it.

The example freezes the worked year's actual return inputs (including the
opening carry), and recomputes them through `Returns.of`. It does not move a
payment or gain into 2027, revise an earlier action, or assert that the step
automatically reopens a cached assessment, files an amended return or settles
its cash difference. Those administrative steps are separate from the law's
affected year and the policy's information boundary. Treaty credits can also
change the other country's return for that year, and carryovers can affect
later years: the noninterference theorem below concerns treatments, not
those downstream tax amounts.

The nominal Rust runner uses this information boundary for explicitly
announced corrections to tax-table indices. It replays the saved affected
year and propagates carry, then settles the difference under its ordinary
nominal payment rules. The example below changes an ordinary rate schedule
in the Lean law directly.
-/

@[expose] public section

namespace Merrillfront.Retrospective

open Merrillfront Merrillfront.Law Merrillfront.HouseholdExamples Merrillfront.StepExamples Merrillfront.Cast

set_option maxRecDepth 8000

/-- An invented amendment to 2026: only the US ordinary schedule changes to
30 percent, with all other 2026 rules retained. This is a timing example,
not a claim that such legislation was enacted. -/
def amended2026 : TaxTreatment 2026 Person Wrapper Status US.Rates :=
  { US.y2026 with rates := { US.rates2026 with ordinary := fun _ => ⟨[], US.pct 30⟩ } }

/-- Its affected year is 2026, regardless of when it is announced. -/
def amendment : Enactment Country Person Wrapper Status Rates := ⟨.us, 2026, amended2026⟩

/-- The worked scenario, with the amendment announced during January 2027
(month 2 of the November opening), after that month's policy has acted. -/
def announced : Scenario Out := fun t =>
  if t = 2 then { TaxExamples.outside t with enactments := [amendment] }
  else TaxExamples.outside t

abbrev knowledge (policy : StepExamples.Plan) (scenario : Scenario Out) (t : ℕ) :=
  Run.soFar (step plans identical engine) Outside.enact law policy november TaxExamples.opening scenario t

/-- Every policy has the same January-start information in the unchanged
and retrospective scenarios: the January announcement cannot be anticipated. -/
theorem unknown_in_announcement_month (policy : StepExamples.Plan) :
    knowledge policy announced 2 = knowledge policy TaxExamples.outside 2 := by
  apply Run.soFar_agree
  intro i before
  simp [announced, Nat.ne_of_lt before]

/-- In particular, no policy can change January's action because of the
announcement that will arrive during January. -/
theorem action_before_announcement (policy : StepExamples.Plan) :
    policy (knowledge policy announced 2) = policy (knowledge policy TaxExamples.outside 2) :=
  congrArg policy (unknown_in_announcement_month policy)

/-- At the next policy decision, the announced law is available for its
specified past year. The boundary follows the existing run/enact machinery. -/
theorem known_next_month (policy : StepExamples.Plan) :
    (knowledge policy announced 3).law 2026 .us = amended2026 := by
  change (Outside.enact (announced 2) (knowledge policy announced 2).law) 2026 .us = amended2026
  simp [announced, Outside.enact, amendment, Enactment.amend]

/-- The same announcement changes neither Canada's 2026 law nor US 2027 law. -/
theorem other_treatments_unchanged (policy : StepExamples.Plan) :
    (knowledge policy announced 3).law 2026 .canada = (knowledge policy announced 2).law 2026 .canada ∧
    (knowledge policy announced 3).law 2027 .us = (knowledge policy announced 2).law 2027 .us := by
  constructor
  · change (Outside.enact (announced 2) (knowledge policy announced 2).law) 2026 .canada = _
    simp [announced, Outside.enact, amendment, Enactment.amend]
  · change (Outside.enact (announced 2) (knowledge policy announced 2).law) 2027 .us = _
    have different : (2026 : TaxYear) ≠ 2027 := by decide
    simp [announced, Outside.enact, amendment, Enactment.amend, different]

/-- Recompute the same frozen 2026 return inputs, using what is known of
2026's law at `t`. Opening carry is held fixed, as in the worked return. -/
def recomputed (t : ℕ) : Returns Person Acct :=
  let known := (knowledge TaxExamples.follow announced t).law
  Returns.of ((TaxExamples.now 3).given born fun _ => true) (known 2026 .us) (known 2026 .canada)
    (TaxExamples.now 3).paid ((TaxExamples.now 3).register.realized .us)
    ((TaxExamples.now 3).register.realized .canada) fun _ => .none

/-- January still computes the old return; February computes the changed
2026 return. Wages and gains remain dated in 2026. Ordinary taxable income
is $67,800: the old $7,640 becomes $20,340 under the invented flat 30% rate.
This compares regular tax, before treaty credits, on actual returns. -/
example : (recomputed 2).us.map (fun r => r.owed.regular) = [7_640_00] ∧
    (recomputed 3).us.map (fun r => r.owed.regular) = [20_340_00] := by
  decide

/-- The affected return year precedes the announcement month, while policy
knowledge changes only at the following month's start. -/
example : amendment.year.year < (november + 2).year ∧
    (knowledge TaxExamples.follow announced 2).month = (Date.mk 2027 1 1).toMonth ∧
    (knowledge TaxExamples.follow announced 3).month = (Date.mk 2027 2 1).toMonth := by
  decide

end Merrillfront.Retrospective
