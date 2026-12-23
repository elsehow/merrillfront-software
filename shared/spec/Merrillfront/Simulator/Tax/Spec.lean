module

public import Merrillfront.Simulator.Step.Spec
public import Merrillfront.Law.Engine.Spec
public import Merrillfront.Law.Withholding

/-!
# The year's tax on the household

The tax engine the step pays by (`Assess`), for a household the US and Canada
both tax: at the end of each tax year, the year's returns (`Law.Returns.of`)
read from what the household keeps, every payment to or from each person and
each country's record of each person's gains, with each person's facts as the
year ends and what each carries in, and what the household chooses of each
person's gifts in Canada in the action of the month that assesses the year
(`Canada.GiftClaim`); the tax due is what the returns owe, and each person
carries out what they say. Each person's date of birth and the household's
election to file jointly, for each year, are given once for the run, as which
securities are identical is.

What is proved, for any policy and any scenario:

1. **The year's returns are read from what was reported in the year alone**
   (`Run.returns`): at the start of any month, the returns of any year read
   the opening's records and every month's reports, and of those only what
   is dated in the year.

The step pays what the engine assesses, by what was withheld at source,
instalments and a balance on the days each country's law says, or reports
it unpaid and carried (`step_tax`, `step_balance`, `step_owed`), and paying it changes no record,
whatever the household elects (`step_records`). The engine also gives each
country's base for the next year's instalments, from the year's returns and
what was withheld.
-/

@[expose] public section

namespace Merrillfront

open Law

variable {Jurisdiction Person Account Security : Type} {Rates : Jurisdiction → Type} [DecidableEq Person]
  [DecidableEq Account] [DecidableEq Security] [Fintype Account] [FinEnum Person]

namespace Household

/-- What the household gives a year's returns as it ends the year: each
person's facts and each account's wrapper, with each person's date of birth
and the household's election to file jointly, given for the run, and what it
chooses of each person's gifts in Canada. -/
def given (h : Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account))
    (born : Person → Date) (joint : TaxYear → Bool) (claims : Person → Canada.GiftClaim Person := fun _ => {}) :
    Given Person Account :=
  { facts := h.facts, born, wrapper := h.books.holdings.wrapper, joint, claims }

/-- **The household's returns for a year**, under the year's US law `us` and
Canadian law `ca`, from what it keeps: every payment, and the records kept by
the US (`usJ`) and by Canada (`caJ`). -/
def returns (usJ caJ : Jurisdiction) (born : Person → Date) (joint : TaxYear → Bool)
    (claims : Person → Canada.GiftClaim Person) {year : TaxYear}
    (us : TaxTreatment year Person Wrapper Status US.Rates) (ca : TaxTreatment year Person Wrapper Status Canada.Rates)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account)) :
    Returns Person Account :=
  Returns.of (h.given born joint claims) us ca h.paid (h.register.realized usJ) (h.register.realized caJ)
    (fun _ => []) h.carried

/-- **What was withheld from each person toward Canada's tax for a year**, of
the withholdings `withheld`. -/
def withheldToward [DecidableEq Jurisdiction] (caJ : Jurisdiction) (year : TaxYear)
    (withheld : List (Withheld Jurisdiction Person)) (p : Person) : ℕ :=
  Withheld.toward (withheld.filter (·.person = p)) caJ year

/-- **The US and Canadian tax engine**: for a tax year, the year's law of each
country (`us`, `ca`), the household's returns as the year ends; what each
country's returns owe is its tax for the year, the US's tax of the year before
that the year's unused foreign tax carries back to is refunded
(`Returns.refund`), and each person carries out what they say, with their net
tax owing to Canada (`Engine.carriedOut`). The base of the next year's
instalments (`Assessment.base`) is, for the US, each return's tax, at 110
percent above the adjusted gross income §6654(d)(1)(C) sets
(`Engine.usBase`); for Canada, each person's net tax owing, what was withheld
from them toward Canada in the year taken off (`Engine.canadaOwing`), or
nothing if it and the year before's, which they carry, were each at most the
threshold (s. 156.1(2)(b); `Engine.canadaBase`). It is the tax engine of
`Law/Engine/Spec.lean` (`Engine.Input.assess`), applied to what the household
keeps. -/
def assess [DecidableEq Jurisdiction] (usJ caJ : Jurisdiction)
    (us : (year : TaxYear) → Laws Jurisdiction Person Wrapper Status Rates year →
      TaxTreatment year Person Wrapper Status US.Rates)
    (ca : (year : TaxYear) → Laws Jurisdiction Person Wrapper Status Rates year →
      TaxTreatment year Person Wrapper Status Canada.Rates)
    (born : Person → Date) (joint : TaxYear → Bool) :
    Assess Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account)
      (Person → Canada.GiftClaim Person) Rates :=
  fun year law h claims =>
    let r := h.returns usJ caJ born joint claims (us year law) (ca year law)
    let withheld := withheldToward caJ year h.withheld
    ⟨fun j => ⟨(if j = usJ then (r.us.map USReturn.due).sum else 0) + (if j = caJ then (r.canada.map CanadaReturn.due).sum else 0),
      if j = usJ then r.refund else 0,
      (if j = usJ then Engine.usBase r else 0) +
        if j = caJ then Engine.canadaBase (ca year law).rates r withheld h.carried else 0⟩,
      Engine.carriedOut r withheld⟩

end Household

/-- **The household's plans under the US's and Canada's withholding**: the
wrappers `plan` says are plans, and what each country requires withheld from
a withdrawal from one (`Law.US.minimumWithheld`, toward `usJ`;
`Law.Canada.minimumWithheld`, toward `caJ`, its payee residing in
`residence`); no other wrapper pays out (`Plans.payout`). -/
def Plans.usCanada [DecidableEq Jurisdiction] (usJ caJ : Jurisdiction) (plan : Wrapper → Bool)
    (residence : Canada.Residence) : Plans Jurisdiction Wrapper :=
  { plan, minimum := fun w amount j =>
      if j = usJ then US.minimumWithheld w amount else if j = caJ then Canada.minimumWithheld residence w amount else 0 }

namespace Run

variable [DecidableEq Jurisdiction] [FinEnum Jurisdiction] [FinEnum Account]
  (plans : Plans Jurisdiction Wrapper) (identical : Jurisdiction → Security → Security → Bool)
  (assess : Assess Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account)
    (Person → Canada.GiftClaim Person) Rates)
  (law : (year : TaxYear) → Laws Jurisdiction Person Wrapper Status Rates year)
  (policy : Policy (Laws Jurisdiction Person Wrapper Status Rates)
    (Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account))
    (Outside Jurisdiction Person Account Security Wrapper Status Rates Item)
    (Action Jurisdiction Account Security (Person → Canada.GiftClaim Person)) (Reported Jurisdiction Person Account Item))
  (start : Month) (opening : Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account))
  (scenario : Scenario (Outside Jurisdiction Person Account Security Wrapper Status Rates Item))

/-- **The year's returns are read from what was reported in the year alone.**
For any policy and any scenario, the household's returns of any year, at the
start of any month, read the opening's payments and records and every month's
reported payments and gains, and of those only what is dated in the year;
with each person's facts and what each carries as they then stand. -/
theorem returns (usJ caJ : Jurisdiction) (born : Person → Date) (joint : TaxYear → Bool)
    (claims : Person → Canada.GiftClaim Person) (t : ℕ) {year : TaxYear}
    (us : TaxTreatment year Person Wrapper Status US.Rates) (ca : TaxTreatment year Person Wrapper Status Canada.Rates) :
    let now := (soFar (step plans identical assess) Outside.enact law policy start opening scenario t).household
    let reported := fun i => (path (step plans identical assess) Outside.enact law policy start opening scenario i).report
    let inYear := fun d : Date => decide (d.taxYear = year)
    now.returns usJ caJ born joint claims us ca =
      Returns.of (now.given born joint claims) us ca
        ((opening.paid ++ (List.range t).flatMap fun i => (reported i).paid).filter (inYear ·.date))
        (fun p => (opening.register.realized usJ p ++ (List.range t).flatMap fun i => (reported i).realized usJ p).filter
          (inYear ·.date))
        (fun p => (opening.register.realized caJ p ++ (List.range t).flatMap fun i => (reported i).realized caJ p).filter
          (inYear ·.date))
        (fun _ => []) now.carried := by
  intro now reported inYear
  have usRecords : now.register.realized usJ = fun p => opening.register.realized usJ p ++
      (List.range t).flatMap fun i => (reported i).realized usJ p :=
    funext fun p => recorded plans identical assess law policy start opening scenario t usJ p
  have caRecords : now.register.realized caJ = fun p => opening.register.realized caJ p ++
      (List.range t).flatMap fun i => (reported i).realized caJ p :=
    funext fun p => recorded plans identical assess law policy start opening scenario t caJ p
  rw [Household.returns, paid plans identical assess law policy start opening scenario t, usRecords, caRecords]
  exact Returns.returns_year (now.given born joint claims) us ca _ _ _ _ _

end Run

end Merrillfront
