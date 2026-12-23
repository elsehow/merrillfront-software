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

/-- `member`'s short-term sales in the US's record (`usJ`): each of their parts
of a sale whose shares were not held long-term (§1222), with its date, its
account and its US gain. -/
def shortTerm (usJ : Jurisdiction) (h : Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account))
    (member : Person) : List (Realized Account) :=
  (h.register.sold member).filterMap fun s => if s.long then none else some ⟨s.date, s.account, s.gain usJ⟩

/-- What the household gives a year's returns as it ends the year: each
person's facts and each account's wrapper, with each person's date of birth
and the household's election to file jointly, given for the run, what it
chooses of each person's gifts in Canada, and each person's short-term net in
the US: what the year's US law `us` taxes of their short-term sales
(`shortTerm`, `TaxTreatment.taxed`). -/
def given (usJ : Jurisdiction) {year : TaxYear} (us : TaxTreatment year Person Wrapper Status US.Rates)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account))
    (born : Person → Date) (joint : TaxYear → Bool) (claims : Person → Canada.GiftClaim Person := fun _ => {}) :
    Given Person Account :=
  { facts := h.facts, born, wrapper := h.books.holdings.wrapper, joint, claims,
    usShort := fun _ p => us.taxed h.books.holdings.wrapper (h.shortTerm usJ p) }

/-- The US's long-term record of `member`: every gain the US's record realized
for them, less their short-term sales (`shortTerm`). -/
def longTerm (usJ : Jurisdiction) (h : Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account))
    (member : Person) : List (Realized Account) :=
  h.register.realized usJ member ++ (h.shortTerm usJ member).map fun r => ⟨r.date, r.account, -r.gain⟩

/-- **`member`'s sales as the year's returns pair them**: each of their parts
of a sale, with the gain the year's US law `us` and Canadian law `ca` each
tax of it (`TaxTreatment.taxed`: none outside the year or in an account the
country shelters), the US gain long-term when the shares were held long-term.
A part of which neither taxes any gain pairs nothing; every other is one
disposition, as the assembler's sale rows are (`StockSales.residual`). -/
def paired (usJ caJ : Jurisdiction) {year : TaxYear} (us : TaxTreatment year Person Wrapper Status US.Rates)
    (ca : TaxTreatment year Person Wrapper Status Canada.Rates)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account))
    (member : Person) : List StockSales.Disposition :=
  (h.register.sold member).flatMap fun s =>
    let usGain := us.taxed h.books.holdings.wrapper [⟨s.date, s.account, s.gain usJ⟩]
    StockSales.residual usGain (ca.taxed h.books.holdings.wrapper [⟨s.date, s.account, s.gain caJ⟩])
      (if s.long then usGain else 0)

/-- **The household's returns for a year**, under the year's US law `us` and
Canadian law `ca`, from what it keeps: every payment, the records kept by the
US (`usJ`) and by Canada (`caJ`), the US's split into its short-term net
(`given`) and its long-term record (`longTerm`), and each person's sales,
each paired with what both countries realized on it (`paired`), so that each
is sourced on its own. -/
def returns (usJ caJ : Jurisdiction) (born : Person → Date) (joint : TaxYear → Bool)
    (claims : Person → Canada.GiftClaim Person) {year : TaxYear}
    (us : TaxTreatment year Person Wrapper Status US.Rates) (ca : TaxTreatment year Person Wrapper Status Canada.Rates)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account)) :
    Returns Person Account :=
  Returns.of (h.given usJ us born joint claims) us ca h.paid (h.longTerm usJ) (h.register.realized caJ)
    (h.paired usJ caJ us ca) h.carried

/-- The household with only what it reported dated in the tax year `year`:
of its payments, its records' gains and its sales. -/
def ofYear (year : TaxYear) (h : Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account)) :
    Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account) :=
  { h with
    paid := h.paid.filter fun x => x.date.taxYear = year
    register := { h.register with
      realized := fun j p => (h.register.realized j p).filter fun r => r.date.taxYear = year
      sold := fun p => (h.register.sold p).filter fun s => s.date.taxYear = year } }

omit [FinEnum Person] in
theorem shortTerm_ofYear (usJ : Jurisdiction) (year : TaxYear)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account)) (p : Person) :
    (h.ofYear year).shortTerm usJ p = (h.shortTerm usJ p).filter fun r => r.date.taxYear = year := by
  unfold shortTerm ofYear
  dsimp only
  induction h.register.sold p with
  | nil => rfl
  | cons s rest ih =>
    by_cases inYear : s.date.taxYear = year <;> cases long : s.long <;> simp [inYear, long, ih]

/-- **The year's returns read only what is dated in the year**: the
household's returns of a year are those of the household with only its
payments, gains and sales of the year (`ofYear`). -/
theorem returns_ofYear (usJ caJ : Jurisdiction) (born : Person → Date) (joint : TaxYear → Bool)
    (claims : Person → Canada.GiftClaim Person) {year : TaxYear}
    (us : TaxTreatment year Person Wrapper Status US.Rates) (ca : TaxTreatment year Person Wrapper Status Canada.Rates)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item (Person → Carry Account)) :
    h.returns usJ caJ born joint claims us ca = (h.ofYear year).returns usJ caJ born joint claims us ca := by
  have short : ∀ p, us.taxed h.books.holdings.wrapper ((h.ofYear year).shortTerm usJ p)
      = us.taxed h.books.holdings.wrapper (h.shortTerm usJ p) := fun p => by
    rw [shortTerm_ofYear, TaxTreatment.taxed_filter]
  have long : ∀ p, us.taxed h.books.holdings.wrapper ((h.ofYear year).longTerm usJ p)
      = us.taxed h.books.holdings.wrapper (h.longTerm usJ p) := fun p => by
    rw [← TaxTreatment.taxed_filter _ _ (h.longTerm usJ p)]
    unfold longTerm
    rw [shortTerm_ofYear, List.filter_append, List.filter_map]
    rfl
  have sales : (h.ofYear year).paired usJ caJ us ca = h.paired usJ caJ us ca := funext fun p => by
    unfold paired ofYear
    dsimp only
    induction h.register.sold p with
    | nil => rfl
    | cons s rest ih =>
      by_cases inYear : s.date.taxYear = year
      · simp [inYear, ih]
      · rw [List.filter_cons_of_neg (by simpa using inYear), ih, List.flatMap_cons]
        simp [inYear, TaxTreatment.taxed, StockSales.residual]
  have record : ∀ j p, (h.ofYear year).register.realized j p = (h.register.realized j p).filter fun r => r.date.taxYear = year :=
    fun _ _ => rfl
  have books : (h.ofYear year).books = h.books := rfl
  have facts : (h.ofYear year).facts = h.facts := rfl
  have carried : (h.ofYear year).carried = h.carried := rfl
  have paid : (h.ofYear year).paid = h.paid.filter fun x => x.date.taxYear = year := rfl
  have paidTo : Returns.paidTo year (h.paid.filter fun x => x.date.taxYear = year) = Returns.paidTo year h.paid :=
    funext fun p => Returns.paidTo_filter _ p
  simp only [returns, given, Returns.of, books, facts, carried, paid, short, long, sales, record,
    TaxTreatment.taxed_filter, paidTo]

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
start of any month, read the opening's payments, records and sales and every
month's reported payments, gains and sales, and of those only what is dated in
the year (`Household.ofYear`); with each person's facts and what each carries
as they then stand. -/
theorem returns (usJ caJ : Jurisdiction) (born : Person → Date) (joint : TaxYear → Bool)
    (claims : Person → Canada.GiftClaim Person) (t : ℕ) {year : TaxYear}
    (us : TaxTreatment year Person Wrapper Status US.Rates) (ca : TaxTreatment year Person Wrapper Status Canada.Rates) :
    let now := (soFar (step plans identical assess) Outside.enact law policy start opening scenario t).household
    let reported := fun i => (path (step plans identical assess) Outside.enact law policy start opening scenario i).report
    now.returns usJ caJ born joint claims us ca =
      ({ now with
          paid := opening.paid ++ (List.range t).flatMap fun i => (reported i).paid
          register := { now.register with
            realized := fun j p => opening.register.realized j p ++ (List.range t).flatMap fun i => (reported i).realized j p
            sold := fun p => opening.register.sold p ++ (List.range t).flatMap fun i => (reported i).sold p } }.ofYear
        year).returns usJ caJ born joint claims us ca := by
  intro now reported
  have records : now.register.realized = fun j p => opening.register.realized j p ++
      (List.range t).flatMap fun i => (reported i).realized j p :=
    funext fun j => funext fun p => recorded plans identical assess law policy start opening scenario t j p
  have sales : now.register.sold = fun p => opening.register.sold p ++
      (List.range t).flatMap fun i => (reported i).sold p :=
    funext fun p => soldSoFar plans identical assess law policy start opening scenario t p
  rw [← records, ← sales, ← paid plans identical assess law policy start opening scenario t]
  exact Household.returns_ofYear usJ caJ born joint claims us ca now

end Run

end Merrillfront
