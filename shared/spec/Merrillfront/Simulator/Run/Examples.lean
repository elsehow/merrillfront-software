module

public import Merrillfront.Simulator.Run.Spec
public import Merrillfront.Law.US

/-!
# Worked examples

An invented household with one account, run a month at a time from November
2026. Its household is just the account's cash, in cents. Each month what comes from outside is
its pay, and at the start of each month its policy chooses what to spend: what
last month paid. The step pays what it can of the spending out of cash, then
takes in the pay. It reports what it could not pay, and whether the law it ran
under is enacted or assumed: the US's 2026 law as enacted, and each later
year's assumed to keep 2026's rules.
-/

@[expose] public section

namespace Merrillfront.RunExamples

open Merrillfront

/-- The US's law for a tax year. -/
abbrev USLaw (year : TaxYear) := TaxTreatment year Unit Law.Wrapper Law.Status Law.US.Rates

/-- The law at the opening: 2026's as enacted, and any other year's assumed to
keep its rules. No month here enacts law, so it stays in force
(`unchanged`). -/
def usLaw (year : TaxYear) : USLaw year :=
  if same : year = 2026 then same ▸ Law.US.y2026 else Law.US.y2026.assume year "2026 rules continue"

/-- No month enacts law: a month's pay changes none. -/
def unchanged : Enact USLaw ℕ := fun _ law => law

/-- What the step reports: the spending it could not pay, and whether the law
it ran under is enacted or assumed. -/
structure Said where
  unpaid : ℕ
  standing : Standing

/-- Spend what was chosen, as far as the cash goes, then take in the pay. -/
def step : Step USLaw ℕ ℕ ℕ Said := fun _ law _ cash spend pay =>
  (cash - spend + pay, ⟨spend - cash, law.standing⟩)

/-- Spend what last month paid; $1,000 in the plan's first month. -/
def spendLastPay : Policy USLaw ℕ ℕ ℕ Said := fun soFar =>
  match soFar.past.getLast? with
  | some last => last.outside
  | none => 100000

/-- November 2026. -/
def november : Month := (Date.mk 2026 11 1).toMonth

/-- $3,000 a month in November and December, and $3,500 from January. -/
def pay : Scenario ℕ := fun t => if t < 2 then 300000 else 350000

/-- The same, but a raise to $5,000 in January. -/
def raise : Scenario ℕ := fun t => if t < 2 then 300000 else 500000

/-- The run from $2,000 of cash. -/
abbrev run (scenario : Scenario ℕ) (t : ℕ) := Run.soFar step unchanged usLaw spendLastPay november 200000 scenario t

/-! ## A run -/

/-- It spends $1,000, then $3,000 twice, and ends January with $4,500. -/
example : (run pay 3).past.map (·.actions) = [100000, 300000, 300000] := by decide
example : (run pay 3).household = 450000 := by decide
example : (run pay 3).past.map (·.report.unpaid) = [0, 0, 0] := by decide

/-- November and December ran under 2026's law, as enacted, and January under
2027's, assumed. -/
example : (run pay 3).past.map (·.report.standing)
    = [.enacted, .enacted, .assumed "2026 rules continue"] := rfl

/-- At the start of January it knows it is January 2027. -/
example : (run pay 2).month = (Date.mk 2027 1 1).toMonth := by decide

/-! ## Only the past -/

/-- With the raise, January goes differently: it ends with $6,000. -/
example : (run raise 3).household = 600000 := by decide

/-- But at the start of January the two scenarios have agreed so far, so the
household knows the same and spends the same, $3,000. -/
example : run pay 2 = run raise 2 :=
  Run.soFar_agree step unchanged usLaw spendLastPay november 200000 pay raise 2 fun i before => by
    simp [pay, raise, before]

example : spendLastPay (run pay 2) = 300000 ∧ spendLastPay (run raise 2) = 300000 := by decide

/-- In February it spends what January paid, so the two differ then. -/
example : spendLastPay (run pay 3) = 350000 ∧ spendLastPay (run raise 3) = 500000 := by decide

/-- Spending in January what January will pay looks ahead: the two scenarios agree
before January, and it spends differently in it. It is no policy, and claiming
it does not look ahead fails. -/
example : ¬ NonAnticipating fun (scenario : Scenario ℕ) t => scenario t := by
  intro looks_back
  have := looks_back pay raise 2 fun i before => by simp [pay, raise, before]
  simp [pay, raise] at this

end Merrillfront.RunExamples
