module

public import Merrillfront.Law.TaxYear

/-!
# A run: a policy over a scenario, a month at a time

The simulator steps a month at a time. A scenario is what comes from outside in
each month of a plan, generated outside the spec: returns, prices, rates,
deaths. A path is the household's life over a scenario: its state, actions and
reports month by month, alongside what came from outside. A Monte Carlo
simulation runs a policy over many scenarios and gets one path from each.
At the start of each month a policy chooses the household's actions from what
it could know then. The step, which is trusted, takes the month, the law of
the month's tax year, the state at the month's start, the actions and what the
month brought, and gives the state at its end and what it reports. A run
alternates the two from an opening state.

* `Lived`: a month as it went: the state at its start, the actions, what came
  from outside, the report. A path is one of these for every month.
* `SoFar`: everything that has happened so far, at the start of a month:
  which month it is, the law in force for every tax year, the state it is in,
  and every month before it as it went.
* The law in force: the opening's, for every tax year, amended by what came
  from outside in each month before (`enact`): a month's outside events may
  carry enactments, which take effect from the next month. So the law a month
  runs under was announced before it began.
* `Policy`: the actions chosen from what has happened so far. It is given
  nothing else, so a policy that reads what comes from outside in a month
  before acting in it cannot be written down.
* `Step`: the step, for a month, under the law of that month's tax year, and
  told the law of the year before, under which that year's tax is assessed.
  Its type takes those two years' law and no other's.
* `Run.soFar`: everything that has happened so far, at the start of each month of a run.
* `Run.path`: the path a run gives: each month as it went.

The step is never refused: an action it cannot carry out is for it to report,
as funding reports what it cannot pay. What comes from outside in a month,
what the actions are and what the step reports are parameters here; the step
on the books and the household is `Simulator/Step/Spec.lean`.

What is proved, for every step, way of enacting law, opening law, policy,
opening state and scenario:

1. **A policy sees only the past.** Two scenarios that agree before month `t`
   give the same knowledge at the start of month `t`, so every policy takes
   the same actions in month `t` and in every month before it, and every month
   before it went the same way (`soFar_agree`, `nonAnticipating`).
2. **It sees all of the past.** At the start of month `t` it knows which month
   it is (`soFar_month`) and what came from outside in every month before, in
   order (`soFar_outside`).
3. **What has happened so far is the path so far.** At the start of month `t`
   the household has seen exactly the path's first `t` months (`soFar_past`).
4. **Each month of a run is a step** from the household the run is in at its
   start (`path_step`), so what every step does, a run does month by month.
5. **Paired runs are fair** (`Paired.path_fair`): candidates compared on the
   same seeds run from one opening over one scenario per seed, and each
   candidate's path depends only on its own policy.
6. **The law in force is announced before the month it applies to, and is
   the same whatever the policy** (`soFar_law`): at the start of month `t` it
   is the opening's law amended by the outside events of the months before
   `t`, in order. Each month's step runs under it (`path_step`), so no step
   reads a change announced in its own month or later, and paired runs share
   one law path on each seed.

The second gives the first its meaning: a policy told nothing would see no
future either. And by the type of `Step`, each month runs under the law of its
own tax year, the year every date in it falls in (`Date.taxYear_toMonth`), as
in force at the month's start.
-/

@[expose] public section

namespace Merrillfront

universe u

/-- A month as it went: the state at its start, the actions taken then, what
came from outside during it, and what the step reported at its end. -/
structure Lived (Household Outside Action Report : Type) where
  household : Household
  actions : Action
  outside : Outside
  report : Report

/-- Everything that has happened so far, as of the start of a month: which
month it is, the law in force for every tax year, the state the household is
in, and every month before it as it went, oldest first. It is all a policy may
read. In a run, nothing in it comes from what comes from outside this month,
which arrives after the month's actions, or in a later one
(`Run.soFar_agree`). -/
structure SoFar (Law : TaxYear → Type u) (Household Outside Action Report : Type) where
  month : Month
  law : (year : TaxYear) → Law year
  household : Household
  past : List (Lived Household Outside Action Report)

/-- A policy: the actions a household takes at the start of a month, chosen
from everything that has happened so far, the law in force among it. -/
abbrev Policy (Law : TaxYear → Type u) (Household Outside Action Report : Type) :=
  SoFar Law Household Outside Action Report → Action

/-- The step, which is trusted. Given a month, the law of the month's tax year
and of the year before, the state at the month's start, the actions taken then
and what came from outside during the month, it gives the state at the
month's end and what it reports. `Law year` is the law for the tax year
`year`: for a household, each jurisdiction's `TaxTreatment year`. The year
before's is the law a year's tax is assessed under once the year is over. -/
abbrev Step (Law : TaxYear → Type u) (Household Outside Action Report : Type) :=
  (month : Month) → Law month.taxYear → Law month.taxYear.before → Household → Action → Outside → Household × Report

/-- A scenario: one possible future of what comes from outside, month by month,
month 0 first: in each month the market's returns, inflation, who dies, and
whatever else the household does not choose. It holds nothing the household
does; running a policy over it gives that, as a path. -/
abbrev Scenario (Outside : Type) := ℕ → Outside

/-- A path: a household's life over a scenario, month by month: the state at
each month's start, the actions taken, what came from outside and what was
reported. A run of a policy over a scenario gives one (`Run.path`). -/
abbrev Path (Household Outside Action Report : Type) := ℕ → Lived Household Outside Action Report

/-- A way of choosing each month's actions from a whole scenario does not look
ahead if two scenarios that agree before month `t` make it choose the same
actions in month `t`. -/
def NonAnticipating {Outside Action : Type} (choose : Scenario Outside → ℕ → Action) : Prop :=
  ∀ p q t, (∀ i < t, p i = q i) → choose p t = choose q t

/-- How what comes from outside in a month amends the law in force from the
next month on: the enactments it carries. -/
abbrev Enact (Law : TaxYear → Type u) (Outside : Type) :=
  Outside → ((year : TaxYear) → Law year) → (year : TaxYear) → Law year

namespace Run

variable {Law : TaxYear → Type u} {Household Outside Action Report : Type}

/-- What the household knows at the start of month `t` of a run of `policy`
over `scenario`, from the plan's first month `start`, the law in force then
for every tax year, `law`, and the `opening` state. In each month the policy
chooses its actions from what has happened by the month's start; then the step
takes them and what came from outside, under the law in force for the month's
tax year; then the month's enactments amend the law (`enact`). -/
def soFar (step : Step Law Household Outside Action Report) (enact : Enact Law Outside)
    (law : (year : TaxYear) → Law year) (policy : Policy Law Household Outside Action Report) (start : Month)
    (opening : Household) (scenario : Scenario Outside) : ℕ → SoFar Law Household Outside Action Report
  | 0 => ⟨start, law, opening, []⟩
  | t + 1 =>
    let now := soFar step enact law policy start opening scenario t
    let actions := policy now
    let month := start + t
    let ended := step month (now.law month.taxYear) (now.law month.taxYear.before) now.household actions (scenario t)
    ⟨start + (t + 1), enact (scenario t) now.law, ended.1, now.past ++ [⟨now.household, actions, scenario t, ended.2⟩]⟩

/-- The path a run of `policy` over `scenario` gives: month `t` as it went, from
the state at its start to what the step reported at its end. -/
def path (step : Step Law Household Outside Action Report) (enact : Enact Law Outside)
    (law : (year : TaxYear) → Law year) (policy : Policy Law Household Outside Action Report) (start : Month)
    (opening : Household) (scenario : Scenario Outside) : Path Household Outside Action Report := fun t =>
  let now := soFar step enact law policy start opening scenario t
  let actions := policy now
  let month := start + t
  ⟨now.household, actions, scenario t,
    (step month (now.law month.taxYear) (now.law month.taxYear.before) now.household actions (scenario t)).2⟩

variable (step : Step Law Household Outside Action Report) (enact : Enact Law Outside)
  (law : (year : TaxYear) → Law year) (policy : Policy Law Household Outside Action Report) (start : Month)
  (opening : Household)

/-- At the start of month `t` the household knows it is month `t` of the plan. -/
theorem soFar_month (scenario : Scenario Outside) (t : ℕ) :
    (soFar step enact law policy start opening scenario t).month = start + t := by
  cases t <;> rfl

/-- **It sees all of the past.** At the start of month `t` the household knows
what came from outside in every month before `t`, in order, and nothing else from outside. -/
theorem soFar_outside (scenario : Scenario Outside) (t : ℕ) :
    (soFar step enact law policy start opening scenario t).past.map (·.outside) = (List.range t).map scenario := by
  induction t with
  | zero => rfl
  | succ t ih => simp [soFar, ih, List.range_succ]

/-- **A policy sees only the past.** Two scenarios that agree before month `t` give
the same knowledge at the start of month `t`: the same state, and every month
before it went the same way, with the same actions, outside events and report. -/
theorem soFar_agree (p q : Scenario Outside) (t : ℕ) (agree : ∀ i < t, p i = q i) :
    soFar step enact law policy start opening p t = soFar step enact law policy start opening q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have before := ih fun i lt => agree i (Nat.lt_succ_of_lt lt)
    have now := agree t (Nat.lt_succ_self t)
    simp only [soFar, before, now]

/-- **Look-ahead cannot be written down.** Whatever the policy, the actions it
takes in a run do not look ahead. -/
theorem nonAnticipating :
    NonAnticipating fun scenario t => policy (soFar step enact law policy start opening scenario t) :=
  fun p q t agree => congrArg policy (soFar_agree step enact law policy start opening p q t agree)

/-- **What has happened so far is the path so far.** At the start of month `t`
the household has seen exactly the first `t` months of the path, in order. -/
theorem soFar_past (scenario : Scenario Outside) (t : ℕ) :
    (soFar step enact law policy start opening scenario t).past
      = (List.range t).map (path step enact law policy start opening scenario) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [soFar, path, ih, List.range_succ]

/-- **Each month of a run is a step.** Month `t` starts in the state the run
is in at its start; the state at the start of the next month, and what month
`t` reported, are what the step gives from it, under the law in force for the
month's tax year, with the actions taken and what came from outside. So
whatever every step does, a run does month by month. -/
theorem path_step (scenario : Scenario Outside) (t : ℕ) :
    let lived := path step enact law policy start opening scenario t
    let now := soFar step enact law policy start opening scenario t
    let ended := step (start + t) (now.law (start + t).taxYear) (now.law (start + t).taxYear.before) lived.household
      lived.actions lived.outside
    lived.household = now.household ∧
      (soFar step enact law policy start opening scenario (t + 1)).household = ended.1 ∧ lived.report = ended.2 :=
  ⟨rfl, rfl, rfl⟩

/-- **The law in force is announced before the month it applies to, whatever
the policy.** At the start of month `t` it is the opening's law, amended by
what came from outside in each month before `t`, in order. -/
theorem soFar_law (scenario : Scenario Outside) (t : ℕ) :
    (soFar step enact law policy start opening scenario t).law
      = (List.range t).foldl (fun law i => enact (scenario i) law) law := by
  induction t with
  | zero => rfl
  | succ t ih => simp [soFar, ih, List.range_succ]

end Run

/-- **Paired runs**: candidate policies compared on the same footing. The step,
how outside events enact law, the law in force at the opening for every tax
year, the plan's first month, the opening household and a scenario for each
seed are fixed once, so every candidate runs on each seed's scenario from the
same opening, under the same law path. -/
structure Paired (Law : TaxYear → Type u) (Household Outside Action Report Seed : Type) where
  step : Step Law Household Outside Action Report
  enact : Enact Law Outside
  law : (year : TaxYear) → Law year
  start : Month
  opening : Household
  scenarios : Seed → Scenario Outside

/-- The path candidate `c`, among candidates choosing by `policies`, gives on
`seed`. -/
def Paired.path {Law : TaxYear → Type u} {Household Outside Action Report Seed Candidate : Type}
    (e : Paired Law Household Outside Action Report Seed) (policies : Candidate → Policy Law Household Outside Action Report)
    (c : Candidate) (seed : Seed) : Path Household Outside Action Report :=
  Run.path e.step e.enact e.law (policies c) e.start e.opening (e.scenarios seed)

/-- **Each candidate's path depends only on its own policy, and the shared
opening and scenario.** Two candidates, among any candidates, that choose by
the same policy give the same path on every seed: no candidate's path reads
another's policy, and every candidate runs over each seed's one scenario. -/
theorem Paired.path_fair {Law : TaxYear → Type u} {Household Outside Action Report Seed Candidate Candidate' : Type}
    (e : Paired Law Household Outside Action Report Seed) (policies : Candidate → Policy Law Household Outside Action Report)
    (policies' : Candidate' → Policy Law Household Outside Action Report) (c : Candidate) (c' : Candidate')
    (same : policies c = policies' c') (seed : Seed) : e.path policies c seed = e.path policies' c' seed := by
  simp [Paired.path, same]

end Merrillfront
