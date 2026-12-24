module

public import Merrillfront.Law.Treaty.CanadaUS
public import Merrillfront.Law.US.StockSales
public import Merrillfront.Law.US.Return
public import Merrillfront.Law.US.Carryover
public import Merrillfront.Law.Canada.IncomeTax
public import Merrillfront.Law.Canada.Carryover
public import Merrillfront.Law.Taxed
public import Merrillfront.Law.Facts
public import Merrillfront.Law.Life
public import Mathlib.Data.FinEnum

/-!
# A year's returns

The one tax engine for a household the US and Canada both tax: a year's
returns in both countries, read from what was reported and nothing else, each
country's return from the existing pieces (`US.owed`, `Canada.Return`), the
two countries' credits in the treaty's order (`CanadaUS`), and the US's unused
foreign tax carried per person (`US.Carried`).

**What a return reads.** For each person, the payments to and from them dated
in the year (`Payment`), each as the treaty describes it (`Payment.read`):
income from outside, wherever it was deposited; what an account the country
does not shelter earned, as it reads a gain; and a withdrawal from a pension,
which includes a payment from a US IRA or a Canadian RRSP (treaty Art.
XVIII(3)(a); Treasury's Technical Explanation of the 2007 Protocol, Article
13; `Wrapper.pension`), the plan's facts saying what pays it; and of wages,
what was deferred out of them before tax into a 401(k), 403(b) or
governmental §457(b) plan (`Payment.deferred`). And what each
country's records realized for them that year, in the accounts it does not
shelter (`TaxTreatment.taxed`). Beside them the household gives each
person's facts as the year ends, their date of birth, each account's wrapper,
and its election to file jointly (`Given`); and each person carries the US's
unused foreign tax and their investment in each contract (`Carry`).

**Returns.** A country files for each person it taxes (`TaxTreatment.view`)
who is a member as the year ends or had anything reported in it (`filers`).
Canada: one return each. The US: spouses whose returns would each name the
other file one joint return if the household so elects for the year, and
otherwise each a separate one; an unmarried person files their own
(§6013(a); `usGroups`). A return holds no state: what carries from year to
year is each person's.

**In the treaty's order** (Art. XXIV(4) to (6)), for each person and each kind
of their income arising in the US: the US tax it bears, its share of the
regular tax of their return by its income, of their return's gross income
with its gains net of the capital losses that absorb them (`usTax`); what
the US would tax a non-citizen on it (`CanadaUS.nonCitizenTax`); Canada's
s. 20(11) deduction of the tax over 15% of income from property, and the
non-business-income tax it credits, up to the non-citizen tax
(`Canada.nonBusinessIncomeTax`, XXIV(4)(a), (5)(b)); Canada's return, and its
tax before and after its credit; Canada's tax on each kind and source of
income, by Canada's taxable income (Treas. Reg. §1.861-20, `US.taxOn`); the
US's treaty credit (`CanadaUS.usCredit`), and what is left of Canada's tax
for §904 (`CanadaUS.leftover`); then where each person's gain arises, by
Canada's tax on it (§865(g)(2)); then the US return, with §904's credit on
Canada's tax and what each member carries in, and the treaty's credit.

**The US tax an item bears** (`usTax`). Canada credits "such part of any
non-business-income tax paid by the taxpayer for the year to the government
of a country other than Canada" (ITA s. 126(1)(a)), which leaves out the tax
"that would not have been payable had the taxpayer not been a citizen of that
country and that cannot reasonably be regarded as attributable to income from
a source outside Canada" (s. 126(7), "non-business-income tax", (d)): the US
tax is split by the income it is attributable to. The section measures a
country's income net of losses: its limit reads "the amount, if any, by which
the total of the taxpayer's qualifying incomes exceeds the total of the
taxpayer's qualifying losses ... from sources in that country" (s.
126(1)(b)(i); "qualifying incomes", "qualifying losses", s. 126(7), (9)), and
the Folio nets each source's income and loss (S5-F2-C1 ¶1.83: "amounts of net
income or net loss from each applicable source in that country are added
together or netted") and takes capital losses off the gains "to the extent
that such losses are deductible" (¶1.89). So an item bears the return's
regular tax in the proportion its income is of the return's gross income with
the gains net of the capital losses that absorb them, those carried in among
them (§1211(b), "only to the extent of the gains"; §1212(b)(1)): a gain the
losses absorb bears none. The loss allowed beyond the gains against other
income arises nowhere, and is apportioned as the standard deduction is, by
gross income. That the split is in proportion is **our reading**: neither text
gives a formula.

What is proved, for every pair of treatments, household and report:

1. **The year's returns are read from what was reported in the year alone**
   (`returns_year`): the payments dated in it and the gains each country's
   records realized in it.
2. **Each return's tax is the sum of its parts, and no credit exceeds the tax
   it is taken against** (`due_parts`): the US regular tax less its credits,
   with the minimum tax, the NIIT and §72(t)'s tax; Canada's federal and BC
   tax, the OAS recovery tax and the contributions on wages, with its two
   foreign tax credits together no more than the tax it credits.
3. **Carried tax is never used twice** (`carried_conserves`): for each member
   of each US return and each separate limitation, what they carry in and the
   year's unused tax are what the year absorbs, carries back, lets expire and
   carries on (`US.Carried.year_conserves`, `US.Carried.couple_conserves`).
4. **No return excludes more of a member's deferrals than they deferred, or
   than the year's limit** (`deferrals_within`): at their age and at the
   wages their 401(k)'s sponsor paid them the year before, which they carry
   (`US.Received.excluded_le`).
5. **A carried capital loss is never used twice, and the year's deduction
   never exceeds its limit** (`losses_conserve`): in the US, per return, as
   one taxpayer's on a joint return, its members carrying out their parts by
   their own losses (§§1211(b), 1212(b)); in Canada, per person (s.
   111(1)(b)).
6. **A gift is never claimed twice, and its credit or deduction never exceeds
   its limits** (`gifts_within`): in Canada, each person's gifts claimed on
   their own return or, as the household chooses, their spouse's, the total
   gifts at most 75% of income, the rest carried five years (s. 118.1);
   in the US, §170(p)'s deduction, at most $1,000 ($2,000 joint), the cash
   given and 60% of adjusted gross income.

**Open**, beside the open points of each piece: a joint return after the
year of a spouse's death (§2(a), a surviving spouse) is not stated, and a
spouse who died in the year with nothing reported is not counted as married;
each withdrawal is a distribution of its own, and a traditional IRA's is
figured on the account's value after it, where §408(d)(2) reads all of a
member's IRAs at the year's close; a person's tax home is read as being
abroad exactly when they are resident in Canada (§911(d)(3) was not
supplied); Canada's one credit is divided among the kinds of US income by
the creditable tax on each; a gain's source is figured on the person's net
gain, a loss arising nowhere; and the US's unused tax carried back to the
year before
(`US.Moved.back`) is reported, not refunded.
-/

@[expose] public section

namespace Merrillfront.Law

/-! ## What a payment is, to each country -/

/-- **A payment from outside as the treaty describes it.** A benefit under the
Social Security Act is a US one, and one under the Canada Pension Plan or the
Old Age Security Act a Canadian one (Art. XVIII(5)). -/
def Item.treaty : Item → CanadaUS.Item
  | .wages inUS brief => .wages inUS brief
  -- Assume Canadian-source general income for the US credit projection.
  -- EI is other income under Art. XXII, outside Art. XVIII(5).
  | .parentalEi | .qualifyingTopUp => .wages false false
  | .interest usPayer => .interest usPayer
  | .dividends usPayer _ _ => .dividends usPayer
  | .benefits program => .benefits (if program = .socialSecurity then .us else .canadian)

/-- **Which wrappers hold a pension**, and whether its plan is in the US: an
RRSP, a Canadian plan, and an IRA, a 401(k) or 403(b) and a governmental
§457(b) plan, US ones. A pension includes "any payment under a
superannuation, pension or other retirement arrangement" (Art. XVIII(3)(a)),
which includes "payments from individual retirement accounts (IRAs) in the
United States and from registered retirement savings plans (RRSPs) and
registered retirement income funds (RRIFs) in Canada" (TE (2007), Article
13). Both countries tax what is withdrawn from one: the US under §§402(a),
408(d), 457(a)(1)(A) and Rev. Proc. 2014-55, Canada under ITA s. 146(8) and
56(1)(a)(i), with (C.1) for an IRA. A TFSA's withdrawal is no income in
Canada, and the US taxes a TFSA as it earns; a 529 plan's and an HSA's are
not stated. A Roth IRA is a pension (Art. XVIII(3)(b)), a US one: a qualified
distribution from it is not includible in gross income (§408A(d)(1)) and so is
exempt in Canada (Art. XVIII(1)), and neither reads it. A nonqualified one is
read as a US pension's, which **overstates Canada's tax and is not the law**:
Canada includes all of it as the arrangement's income (`caIncome`), where
Art. XVIII(1) exempts in Canada what the US would exclude for its own resident,
its contributions not yet recovered (§408A(d)(4)(B)(i)); that exemption is not
encoded (`Law/README.md`, "What is left out"). The US excludes up to the
investment carried in its contract (`US.Plan.roth`, `Carry.investment`): what
the household gives, less what is recovered; a contribution made in the run
does not add to it, so a later nonqualified payout of that contribution
overstates the US tax too. -/
def Wrapper.pension : Wrapper → Option Bool
  | .rrsp => some false
  | .ira | .elective | .governmental => some true
  /- Nonqualified: overstates both countries' tax where the investment carried is short, and
  Canada's always (Art. XVIII(1) not encoded); see above. -/
  | .rothIra _ _ false => some true
  | _ => none

/-- **What pays a withdrawal from a pension**, for §72, from the account's
wrapper, its value `worth` just before and the amount withdrawn: an IRA's,
valued after it (§408(d)(2)); a 401(k)'s or 403(b)'s, before its annuity
starting date, recovering the investment ratably on the balance after it
(§402(a); §72(e)(8)); a governmental §457(b) plan's (§457(a)(1)(A)); a
nonqualified one from a Roth IRA (§408A(d)); and an RRSP's under Rev. Proc.
2014-55, valued before it. -/
def Wrapper.plan : Wrapper → (worth amount : ℕ) → US.Plan
  | .ira, worth, amount => .ira (worth - amount)
  | .rothIra _ _ qualified, _, _ => .roth qualified
  | .elective, worth, amount => .employer (.ratably (worth - amount))
  | .governmental, _, _ => .governmental
  | _, worth, _ => .canadian worth

/-- **Which kind of plan a member defers wages into before tax**, if the
wrapper is one: a 401(k)'s or 403(b)'s elective deferrals, or a governmental
§457(b) plan's (`US.Deferring`). -/
def Wrapper.deferring : Wrapper → Option US.Deferring
  | .elective => some .elective
  | .governmental => some .governmental
  | _ => none

end Merrillfront.Law

namespace Merrillfront.Payment

open Merrillfront.Law

variable {Person Account : Type}

/-- **What a country whose law shelters `shelters` reads of a payment**, as
the treaty describes it: income from outside, wherever it was deposited; what
an account the country does not shelter earned (`TaxTreatment.taxed` reads a
gain so); and a withdrawal from a pension. Nothing else. -/
def read (wrapper : Account → Wrapper) (shelters : Wrapper → Bool) (x : Payment Person Account Item) :
    Option CanadaUS.Item :=
  match x.flow with
  | .income i _ => some i.treaty
  | .earned i => if shelters (wrapper x.account) then none else some i.treaty
  | .withdrawn _ => (wrapper x.account).pension.map fun usPlan => .pensions usPlan false
  | .contributed | .given _ => none

/-- What a payment from outside or from a security is. -/
def item? (x : Payment Person Account Item) : Option Item :=
  match x.flow with
  | .income i _ => some i
  | .earned i => some i
  | .withdrawn _ | .contributed | .given _ => none

/-- **What a payment from outside defers before tax**, and into which kind of
plan: its deferral, into an account whose wrapper is such a plan
(`Wrapper.deferring`), never more than it pays. -/
def deferred (wrapper : Account → Wrapper) (x : Payment Person Account Item) : Option (US.Deferring × ℕ) :=
  match x.flow with
  | .income _ (some d) => (wrapper d.plan).deferring.map fun k => (k, min d.amount x.amount)
  | _ => none

theorem deferred_le (wrapper : Account → Wrapper) (x : Payment Person Account Item) (k : US.Deferring) (a : ℕ)
    (is : x.deferred wrapper = some (k, a)) : a ≤ x.amount := by
  unfold deferred at is
  split at is
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at is
    obtain ⟨_, -, -, rfl⟩ := is
    exact Nat.min_le_right _ _
  · cases is

end Merrillfront.Payment

namespace Merrillfront.Law

/-! ## What the household gives, and what each person carries -/

/-- **What the household gives a year's returns** beside what was reported:
each person's facts as the year ends; their date of birth; each account's
wrapper; the household's election, for each year, to file a joint US
return where it can (§6013(a)); and what it chooses of each person's gifts
in Canada for the year (`Canada.GiftClaim`): by default each claims their
own, all they may. -/
structure Given (Person Account : Type) where
  facts : Person → Facts Person Status
  born : Person → Date
  wrapper : Account → Wrapper
  joint : TaxYear → Bool
  claims : Person → Canada.GiftClaim Person := fun _ => {}
  /-- Net ordinary currency result after §988 recognition, in US cents,
  when given separately from the payment stream. -/
  usCurrency : TaxYear → Person → ℤ := fun _ _ => 0

  /-- Signed short-term net from the US record. The dated gain list
  supplies its long-term counterpart. -/
  usShort : TaxYear → Person → ℤ := fun _ _ => 0

namespace Given

variable {Person Account : Type} (g : Given Person Account)

/-- `p`'s age at the close of `year`: the years since the year of their
birth (§63(f)(1), §402(g)(1)(C), §219(b)(5)(B); ITA s. 118(2)). -/
def age (p : Person) (year : TaxYear) : ℕ := year.year - (g.born p).year

/-- Whether `p` has attained age 59½ on `date` (§72(t)(2)(A)(i)): 714 months
after the month of their birth, on the day of the month they were born on or
later. -/
def past59 (p : Person) (date : Date) : Bool :=
  let months := 12 * date.year + date.month - (12 * (g.born p).year + (g.born p).month)
  714 < months || (months == 714 && (g.born p).day ≤ date.day)

/-- Whether `p`'s tax home is in a foreign country, for §865(g)(2): **our
reading**, exactly when they are resident in Canada (§911(d)(3) was not
supplied). -/
def abroad (p : Person) : Bool := (g.facts p).status.residentInCanada

end Given

/-- **What one person carries from a year's returns to the next**: the US's
unused foreign tax in each separate limitation (§904(c), `US.Carried`), their
investment in the contract of each account not yet recovered (§72),
Canada's minimum tax carried forward seven years (s. 120.2, `Forward`),
their RRSP deduction limit, and their capital losses carried in each country
(§1212(b), `US.Losses`; s. 111(1)(b)). -/
structure Carry (Account : Type) where
  foreign : US.Category → Source → US.Carried
  investment : Account → ℕ
  minimum : Forward 7
  /-- The RRSP deduction limit for the year (s. 146(1); T4040, Chart 3): the
  room left, with what the year before's earned income adds. -/
  rrspRoom : ℕ := 0
  /-- The wages the employer sponsoring their 401(k) or 403(b) paid them the
  year before (§414(v)(7)(A)). -/
  sponsorWages : ℕ := 0
  /-- Their net tax owing to Canada for the year before (s. 156.1(1)), which
  the next year's instalments read (s. 156.1(2)(b)). Read with what was
  withheld, which the tax engine knows and the returns do not. -/
  owing : ℕ := 0
  /-- Their capital losses carried into the year in the US, short-term and
  long-term (§1212(b)(1)). -/
  usLosses : US.Losses := .none
  /-- Their net capital losses of earlier years not yet deducted in Canada (s.
  111(1)(b)). -/
  canadaLosses : ℕ := 0
  /-- Their gifts of the 5 preceding years not yet claimed in Canada (s.
  118.1(1), "total charitable gifts"). -/
  gifts : Forward 5 := .none 5

/-- Nothing carried. -/
def Carry.none {Account : Type} : Carry Account :=
  ⟨fun _ _ => .none, fun _ => 0, .none 7, 0, 0, 0, .none, 0, .none 5⟩

/-! ## A year's returns, in parts -/

/-- **A US return of the year**: its members, how it is filed, each member's
year as it reads it, its tax in parts, its adjusted gross income (§62), what
each member carries out of it, with what the year did with it, in each
separate limitation, and the capital losses each member carries out of it
(§1212(b)). -/
structure USReturn (Person : Type) where
  members : List Person
  filing : US.Filing
  years : List (Person × US.Received)
  owed : US.Owed
  agi : ℕ
  carried : List (Person × (US.Category → Source → US.Carried × US.Moved))
  losses : List (Person × US.Losses)

/-- What a US return owes for the year. -/
def USReturn.due {Person : Type} (r : USReturn Person) : ℕ := r.owed.total

/-- **A Canadian return of the year**: whose it is, the return as filed, its
tax in parts (federal, BC, the OAS recovery tax, and the contributions on
wages, `Canada/Payroll.lean`), and the minimum tax carried out of it. -/
structure CanadaReturn (Person : Type) where
  person : Person
  filed : Canada.Return
  federal : ℕ
  provincial : ℕ
  recovery : ℕ
  contributions : ℕ
  /-- The minimum tax the person carries out of the year (s. 120.2), with what
  the year did with it. -/
  carried : Forward 7 × Forward.Moved
  /-- The gifts the person carries out of the year (s. 118.1), with what the
  year did with them. -/
  gifts : Forward 5 × Forward.Moved

/-- What a Canadian return owes for the year. -/
def CanadaReturn.due {Person : Type} (r : CanadaReturn Person) : ℕ :=
  r.federal + r.provincial + r.recovery + r.contributions

/-- **A year's returns**: the US's and Canada's, what each person carries
into the next year, and what each person's dispositions came to. -/
structure Returns (Person Account : Type) where
  us : List (USReturn Person)
  canada : List (CanadaReturn Person)
  carried : Person → Carry Account
  sources : Person → StockSales.Sourced

/-- What the year's returns owe, all of them. -/
def Returns.due {Person Account : Type} (r : Returns Person Account) : ℕ :=
  (r.us.map USReturn.due).sum + (r.canada.map CanadaReturn.due).sum


/-- The sum of `f` over a list. -/
def total {α : Type} (l : List α) (f : α → ℕ) : ℕ := (l.map f).sum

theorem total_add {α : Type} (l : List α) (f g : α → ℕ) : total l f + total l g = total l fun x => f x + g x := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem total_le {α : Type} (l : List α) (f g : α → ℕ) (le : ∀ x ∈ l, f x ≤ g x) : total l f ≤ total l g := by
  induction l with
  | nil => simp [total]
  | cons x rest ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    have := le x List.mem_cons_self
    have := ih fun y mem => le y (List.mem_cons_of_mem _ mem)
    omega

/-- **What the year refunds of the year before's US tax**: each member's
unused foreign tax of the year carried back to it (§904(c), `US.Moved.back`),
in each separate limitation, which the year before credits and so refunds. -/
def Returns.refund {Person Account : Type} (r : Returns Person Account) : ℕ :=
  total r.us fun u => total u.carried fun x =>
    total [(US.Category.passive, Source.canada), (.passive, .resourced), (.general, .canada), (.general, .resourced)]
      fun b => (x.2 b.1 b.2).2.back

namespace Returns

variable {Person Account : Type} [DecidableEq Person] [DecidableEq Account] [FinEnum Person]
  (g : Given Person Account) {year : TaxYear}

/-! ### What each person was paid, and where it arises -/

/-- The payments to and from `p` dated in `year`. -/
def paidTo (year : TaxYear) (paid : List (Payment Person Account Item)) (p : Person) :
    List (Payment Person Account Item) :=
  paid.filter fun x => x.person = p ∧ x.date.taxYear = year

/-- What a country whose law shelters `shelters` reads of payments `xs`, each
with the treaty's description of it. -/
def items (shelters : Wrapper → Bool) (xs : List (Payment Person Account Item)) :
    List (Payment Person Account Item × CanadaUS.Item) :=
  xs.filterMap fun x => (x.read g.wrapper shelters).map (x, ·)

/-- **Where an item of `p`'s arises** (Art. XXIV(3); `CanadaUS.source`), its
gross being what they were paid that year of items like it, as XV(2)(a) reads
a year's wages. -/
def source (p : Person) (xs : List (Payment Person Account Item × CanadaUS.Item)) (item : CanadaUS.Item) : Source :=
  CanadaUS.source (g.abroad p) (total (xs.filter (·.2 = item)) (·.1.amount)) item

/-- What `xs` pays of the items `pick` picks. -/
def amount (xs : List (Payment Person Account Item × CanadaUS.Item))
    (pick : Payment Person Account Item × CanadaUS.Item → Bool) : ℕ :=
  total xs fun e => if pick e then e.1.amount else 0

/-! ### The US return's reading of a person -/

/-- `p`'s income of kind `k` from source `s`, of the kinds a US return reads as
income: wages, interest and dividends. -/
def usIncome (p : Person) (xs : List (Payment Person Account Item × CanadaUS.Item)) (k : Kind) (s : Source) : ℕ :=
  amount xs fun e => e.2.kind = k ∧ (k = .wages ∨ k = .interest ∨ k = .dividends) ∧ source g p xs e.2 = s

/-- Of `p`'s dividends from source `s`, the qualified ones (§1(h)(11)). -/
def usQualified (p : Person) (xs : List (Payment Person Account Item × CanadaUS.Item)) (s : Source) : ℕ :=
  amount xs fun e => (e.1.item?.any fun | .dividends _ _ qualified => qualified | _ => false) ∧
    e.2.kind = .dividends ∧ source g p xs e.2 = s

omit [DecidableEq Person] [DecidableEq Account] [FinEnum Person] in
theorem usQualified_le (p : Person) (xs : List (Payment Person Account Item × CanadaUS.Item)) (s : Source) :
    usQualified g p xs s ≤ usIncome g p xs .dividends s := by
  refine total_le _ _ _ fun e _ => ?_
  split <;> split <;> simp_all

/-- **A person's retirement distributions in the year**, with the investment
in each account's contract left after them: each withdrawal from a pension,
whose plan its account's wrapper says (`Wrapper.plan`): an IRA (§408(d)), a
401(k) or 403(b) (§402(a)), a governmental §457(b) plan (§457(a)(1)(A)) or an
RRSP (Rev. Proc. 2014-55, `US.Plan.canadian`), its
§72(t) exception if they have attained 59½ on its date (`past59`); and each
Canadian benefit the US includes as an annuity, as it does for a resident of
Canada (`resident`; `CanadaUS.benefit`). Each is passive category income
(`US.category`), arising where the treaty says for a person whose tax home is
abroad or not (`abroad`). -/
def distributions (wrapper : Account → Wrapper) (past59 : Date → Bool) (abroad resident : Bool) :
    (Account → ℕ) → List (Payment Person Account Item × CanadaUS.Item) → List US.Distribution × (Account → ℕ)
  | investment, [] => ([], investment)
  | investment, (x, item) :: rest =>
    match item, x.flow with
    | .pensions usPlan periodic, .withdrawn worth =>
      let d : US.Distribution :=
        { plan := (wrapper x.account).plan worth x.amount
          amount := x.amount
          investment := investment x.account
          exception := if past59 x.date then some .aged else none
          category := US.category .pensions
          source := CanadaUS.source abroad x.amount (.pensions usPlan periodic) }
      let later := distributions wrapper past59 abroad resident
        (Function.update investment x.account (investment x.account - d.excluded)) rest
      (d :: later.1, later.2)
    | .benefits b, _ =>
      if CanadaUS.benefit resident b = .annuity then
        let later := distributions wrapper past59 abroad resident investment rest
        (⟨.benefit, x.amount, 0, none, US.category .benefits, CanadaUS.source abroad x.amount (.benefits b)⟩ ::
          later.1, later.2)
      else distributions wrapper past59 abroad resident investment rest
    | _, _ => distributions wrapper past59 abroad resident investment rest

/-- `p`'s distributions in the year. -/
def distributionsOf (p : Person) : (Account → ℕ) → List (Payment Person Account Item × CanadaUS.Item) →
    List US.Distribution × (Account → ℕ) :=
  distributions g.wrapper (g.past59 p) (g.abroad p) (g.facts p).status.residentInCanada

/-- What was contributed in the year, by the payments `xs`, to accounts of
wrapper `w`, as the run made the contributions. -/
def contributedTo (wrapper : Account → Wrapper) (xs : List (Payment Person Account Item)) (w : Wrapper) : ℕ :=
  total xs fun x => match x.flow with
    | .contributed => if wrapper x.account = w then x.amount else 0
    | _ => 0

/-- **What was given in the year**, by the payments `xs`, at its fair market
value: in cash only, or all of it. -/
def givenOf (xs : List (Payment Person Account Item)) (cashOnly : Bool) : ℕ :=
  total xs fun x => match x.flow with
    | .given gift => if !cashOnly || gift == .cash then x.amount else 0
    | _ => 0

/-- **Canada's capital gains, or losses, on the securities given in the
year**, by the payments `xs` (s. 69(1)(b)). -/
def donated (xs : List (Payment Person Account Item)) (loss : Bool) : ℕ :=
  total xs fun x => match x.flow with
    | .given (.securities gain) => if loss then (-gain).toNat else gain.toNat
    | _ => 0

/-! ### Whose return claims each person's gifts in Canada -/

/-- **Whether `p` and `s` may claim each other's gifts** (s. 118.1(1), "total
charitable gifts", (A), "the individual's spouse or common-law partner"):
each is the other's spouse for Canada, Canada taxes both, and both are
members of the household, so both file (`filers`). -/
def giftSpouses {R : Type} (t : TaxTreatment year Person Wrapper Status R) (p s : Person) : Bool :=
  (t.view (g.facts p)).spouse == some s && (t.view (g.facts s)).spouse == some p &&
    (t.view (g.facts p)).taxes && (t.view (g.facts s)).taxes && (g.facts p).member && (g.facts s).member

/-- **Whose return claims `q`'s gifts**: the spouse the household names
(`Canada.GiftClaim.claimedBy`), if they may claim each other's; otherwise `q`'s
own. -/
def claimant {R : Type} (t : TaxTreatment year Person Wrapper Status R) (q : Person) : Person :=
  match (g.claims q).claimedBy with
  | some s => if giftSpouses g t q s then s else q
  | none => q

/-- **The spouse whose gifts `c`'s return claims**, if any. -/
def partnerOf {R : Type} (t : TaxTreatment year Person Wrapper Status R) (c : Person) : Option Person :=
  (t.view (g.facts c)).spouse.filter fun s => s != c && claimant g t s == c

/-- **The gifts of `q` a return may claim**: what they carry in and what they
gave in the year. -/
def giftsOf (carried : Person → Carry Account) (paid : Person → List (Payment Person Account Item))
    (q : Person) : Forward 5 × ℕ :=
  ((carried q).gifts, givenOf (paid q) false)

/-- **The gifts `c`'s return may claim of its own person**: theirs, if it
claims them, and none otherwise. -/
def ownGifts {R : Type} (t : TaxTreatment year Person Wrapper Status R) (carried : Person → Carry Account)
    (paid : Person → List (Payment Person Account Item)) (c : Person) : Forward 5 × ℕ :=
  if claimant g t c = c then giftsOf carried paid c else (.none 5, 0)

/-- **The gifts `c`'s return may claim of its spouse**: theirs, if it claims
them, and none otherwise. -/
def partnerGifts {R : Type} (t : TaxTreatment year Person Wrapper Status R) (carried : Person → Carry Account)
    (paid : Person → List (Payment Person Account Item)) (c : Person) : Forward 5 × ℕ :=
  (partnerOf g t c).elim (.none 5, 0) (giftsOf carried paid)

/-- **The gifts `c`'s return claims** (s. 118.1(1), "total charitable gifts";
(3)): of those it may claim, its own person's and its spouse's, all, or what
the household names (`Canada.GiftClaim.upTo`). -/
def claimedGifts {R : Type} (t : TaxTreatment year Person Wrapper Status R) (carried : Person → Carry Account)
    (paid : Person → List (Payment Person Account Item)) (c : Person) : ℕ :=
  Canada.claimedOf (g.claims c).upTo
    ((ownGifts g t carried paid c).1.left.sum + (ownGifts g t carried paid c).2 +
      ((partnerGifts g t carried paid c).1.left.sum + (partnerGifts g t carried paid c).2))

/-- **What `q` carries out of their gifts, and what the year did with them**:
the total gifts of their claimant's return use its own person's and its
spouse's (`Forward.both`), and `q`'s are the one or the other. -/
def giftsOut {R : Type} (t : TaxTreatment year Person Wrapper Status R) (carried : Person → Carry Account)
    (paid : Person → List (Payment Person Account Item)) (totalGifts : Person → ℕ) (q : Person) :
    Forward 5 × Forward.Moved :=
  let c := claimant g t q
  let both := (ownGifts g t carried paid c).1.both (partnerGifts g t carried paid c).1 (totalGifts c)
    (ownGifts g t carried paid c).2 (partnerGifts g t carried paid c).2
  if q = c then both.1 else both.2

/-- **What `p` deferred before tax in the year into plans of kind `k`, out of
wages arising at `s`**: each payment of wages from outside's deferral into
such a plan (`Payment.deferred`), as the run made it. -/
def deferredInto (p : Person) (xs : List (Payment Person Account Item × CanadaUS.Item)) (k : US.Deferring) (s : Source) :
    ℕ :=
  total xs fun e => if e.2.kind = .wages ∧ source g p xs e.2 = s then
    ((e.1.deferred g.wrapper).filter (·.1 = k)).elim 0 (·.2) else 0

omit [DecidableEq Person] [DecidableEq Account] [FinEnum Person] in
/-- **No one defers more than their wages**: out of wages from each source,
their deferrals into both kinds of plan are at most those wages. -/
theorem deferredInto_le (p : Person) (xs : List (Payment Person Account Item × CanadaUS.Item)) (s : Source) :
    deferredInto g p xs .elective s + deferredInto g p xs .governmental s ≤ usIncome g p xs .wages s := by
  unfold deferredInto usIncome amount
  rw [total_add]
  refine total_le _ _ _ fun e _ => ?_
  by_cases picked : e.2.kind = .wages ∧ source g p xs e.2 = s
  · simp only [picked, and_self, ↓reduceIte, true_or, decide_true]
    cases is : e.1.deferred g.wrapper with
    | none => simp
    | some ka =>
      obtain ⟨k, a⟩ := ka
      have := Payment.deferred_le _ _ _ _ is
      cases k <;> simp [Option.filter] <;> omega
  · simp only [picked, ↓reduceIte, Nat.add_zero]
    exact Nat.zero_le _

/-- **`p`'s year as a US return reads it** (`US.Received`): wages, interest and
dividends where each arises, the qualified dividends among them, the year's
net gain in the accounts the US does not shelter, arising at `gainAt`; the
distributions; the US social security benefits §86 reads (XVIII(5)); and
their age; what they contributed to an IRA, which the return deducts within
the year's limits (§219(b), `US.Limits.iraAt`); and what they deferred out of
their wages into each kind of plan, with the wages the employer sponsoring
their 401(k) or 403(b) paid them the year before, which they carry
(`sponsorWages`), which the return excludes within the year's limits
(§402(g), §414(v), §457(b); `US.Limits.deferralAt`); and the year's net gain
if it is one, a net loss if it is less than nothing, and the capital losses
they carry in (§1212(b)), which the return nets. -/
def usReceived (p : Person) (xs : List (Payment Person Account Item × CanadaUS.Item)) (gain : ℤ) (gainAt : Source)
    (investment : Account → ℕ) (contributed sponsorWages : ℕ) (carried : US.Losses) (cash : ℕ) : US.Received where
  income := ⟨fun k s => if k = .gains then (if s = gainAt then gain.toNat else 0) else usIncome g p xs k s⟩
  qualified := usQualified g p xs
  qualified_le s := by simpa using usQualified_le g p xs s
  deferred := deferredInto g p xs
  deferred_le s := by simpa using deferredInto_le g p xs s
  sponsorWages := sponsorWages
  distributions := (distributionsOf g p investment xs).1
  benefits := amount xs fun e =>
    match e.2 with
    | .benefits b => CanadaUS.benefit (g.facts p).status.residentInCanada b = .socialSecurity
    | _ => false
  exemptInterest := 0
  contribution := contributed
  age := g.age p year
  loss := (-gain).toNat
  carried := carried
  cash := cash
  currencyLoss := (-g.usCurrency year p).toNat
  currencyGain := (g.usCurrency year p).toNat
  currencyAbroad := g.abroad p
  shortGain := (g.usShort year p).toNat
  shortLoss := (-g.usShort year p).toNat
  gainAt := gainAt

/-- What a US return counts of `m`'s income of kind `k` arising in the US:
wages and dividends, and the part of a distribution included. -/
def usFromUS (m : US.Received) (k : Kind) : ℕ :=
  m.income.amount k .us + if k = .pensions then total (m.distributions.filter (·.source = .us)) US.Distribution.taxable
    else 0

/-- **The wages the employer sponsoring a person's 401(k) or 403(b) paid
them**, by the payments `xs`: all of each payment of wages from outside out of
which they deferred into such a plan, deferring nothing or something
(§414(v)(7)(A): "wages ... from the employer sponsoring the plan"). -/
def sponsoredWages (xs : List (Payment Person Account Item)) : ℕ :=
  total xs fun x => match x.flow with
    | .income (.wages _ _) (some d) => if g.wrapper d.plan = .elective then x.amount else 0
    | _ => 0

/-! ### Canada's return's reading of a person -/

/-- What an item is worth in Canada's taxable income: a Canadian company's
dividend grossed up (s. 82(1)(b)); 85% of US social security (Art.
XVIII(5)(a)); and anything else at its amount. -/
def canadaAmount (e : Payment Person Account Item × CanadaUS.Item) : ℕ :=
  match e.1.item? with
  | some (.dividends false eligible _) =>
    e.1.amount + if eligible then Canada.Income.grossUpEligible.of e.1.amount else Canada.Income.grossUpOther.of e.1.amount
  | some (.benefits .socialSecurity) => e.1.amount - Canada.fifteen.of e.1.amount
  | _ => e.1.amount

/-- **`p`'s income as Canada reads it** (`Canada.Income`): wages, whole, what
they deferred into a US plan among them; an RRSP's withdrawals (s. 146(8));
an IRA's, a foreign retirement arrangement's ((C.1)), and a US employer
plan's, a superannuation or pension benefit (s. 56(1)(a)(i)) but no life
annuity, so neither is pension income (s. 118(7)), both among the
arrangement's; CPP, OAS and US social security; interest, with a US company's
dividends, not grossed up, less the US tax deducted under s. 20(11)
(`deducted`); a Canadian company's dividends, eligible or not; and the year's
net gain or loss in the accounts Canada does not shelter. -/
def caIncome (xs : List (Payment Person Account Item × CanadaUS.Item)) (gain : ℤ) (deducted : ℕ) : Canada.Income where
  employment := amount xs fun e => e.1.item? ≠ some .parentalEi ∧ e.2.kind = .wages
  parentalEi := amount xs fun e => e.1.item? = some .parentalEi
  topUp := amount xs fun e => e.1.item? = some .qualifyingTopUp
  arrangement := amount xs fun e => e.2 = .pensions true false
  rrsp := amount xs fun e => e.2 = .pensions false false
  cpp := amount xs fun e => e.1.item? = some (.benefits .cpp)
  oas := amount xs fun e => e.1.item? = some (.benefits .oas)
  socialSecurity := amount xs fun e => e.1.item? = some (.benefits .socialSecurity)
  interest := amount xs (fun e => e.2.kind = .interest ∨ e.2 = .dividends true) - deducted
  eligible := amount xs fun e => e.1.item?.any fun | .dividends false true _ => true | _ => false
  other := amount xs fun e => e.1.item?.any fun | .dividends false false _ => true | _ => false
  gains := gain.toNat
  losses := (-gain).toNat

/-- The part of the Canadian capital gain that still bears regular tax
after inclusion (s. 38(a)) and the loss deduction (s. 111(1)(b)). -/
def netCapital (x : Canada.Return) : ℕ := x.income.capital - x.lossDeduction

/-- A fully offset gain receives no share of tax, even when other income
leaves tax to pay. -/
theorem sheltered_gain (x : Canada.Return) (covered : x.income.capital ≤ x.netCapitalLosses)
    (tax income : ℕ) : share tax (netCapital x) income = 0 := by
  simp [netCapital, Canada.Return.lossDeduction, Nat.min_eq_right covered, share]

/-- Canadian taxable income by kind and source. Deduct s. 20(11) from US
dividends and assign the remaining capital inclusion to its source
(Treas. Reg. §1.861-20(d)–(f)). -/
def caBaseAt (p : Person) (xs inUSD : List (Payment Person Account Item × CanadaUS.Item)) (netGain : ℕ) (gainAt : Source)
    (deducted : ℕ) : Income :=
  ⟨fun k s =>
    if k = .gains then (if s = gainAt then netGain else 0)
    else total xs (fun e => if e.2.kind = k ∧ source g p inUSD e.2 = s then canadaAmount e else 0) -
      if k = .dividends ∧ s = .us then deducted else 0⟩

/-- The common-unit specialization of `caBaseAt`. Treaty wage thresholds
are stated in US dollars. With two currencies the income is in CAD but
`inUSD` supplies the US-dollar gross for the source test. -/
def caBase (p : Person) (xs : List (Payment Person Account Item × CanadaUS.Item)) (netGain : ℕ) (gainAt : Source)
    (deducted : ℕ) : Income := caBaseAt g p xs xs netGain gainAt deducted

/-! ### Who files, and how -/

/-- **Whom a country files for in `year`**: each person it taxes who had a
payment or a gain reported in it, and each married member, who may join their
spouse's return. -/
def filers {R : Type} (t : TaxTreatment year Person Wrapper Status R) (paid : Person → List (Payment Person Account Item))
    (gain : Person → ℤ) (us : Bool := false) : List Person :=
  (FinEnum.toList Person).filter fun p =>
    (t.view (g.facts p)).taxes && (!(paid p).isEmpty || gain p != 0 ||
      (g.facts p).member && (t.view (g.facts p)).spouse.isSome || us && (g.usCurrency year p != 0 || g.usShort year p != 0))

/-- **The US's returns for `year`** (§6013(a)), of `filers`: two spouses whose
spouse for the US is each other, both filing, on one joint return if the
household elects it for the year, named in the order of `filers`; a married
person otherwise on a separate return; and an unmarried person on their
own. -/
def usGroups (us : TaxTreatment year Person Wrapper Status US.Rates) (filers : List Person) :
    List (List Person × US.Filing) :=
  let partner := fun q => (us.view (g.facts q)).spouse.filter (· ∈ filers)
  filers.filterMap fun p =>
    match partner p with
    | none => some ([p], .other)
    | some q =>
      if g.joint year && partner q == some p && q != p then
        if filers.idxOf p < filers.idxOf q then some ([p, q], .joint) else none
      else some ([p], .separate)

/-! ### The year -/

/-- The kinds of income that can arise in the US for a resident of Canada:
wages, dividends and pensions (`CanadaUS.usMayTax`). -/
def fromUS : List Kind := [.wages, .dividends, .pensions]

/-- What the year does with each member's carried tax on a US return with
members `members`, whose limit on each separate limitation is `limit c s`
(none on income arising in the US) and each member's foreign-source taxable
income in it `income m c s` and tax on it `paid m c s`: one member's alone
(`US.Carried.year`), or two spouses' on a joint return, each part of the
limit by their income (`US.limitShares`; `US.Carried.couple`), sharing last
year's room if last year's return was joint too. -/
def carriedOn (carried : Person → Carry Account) (members : List Person) (jointBefore : Bool)
    (limit : US.Category → Source → ℕ) (income paid : Person → US.Category → Source → ℕ) :
    List (Person × (US.Category → Source → US.Carried × US.Moved)) :=
  match members with
  | [a] => [(a, fun c s => ((carried a).foreign c s).year ⟨limit c s, paid a c s, .credit⟩)]
  | [a, b] =>
    let both := fun c s =>
      let shares := US.limitShares (limit c s) (income a c s) (income b c s)
      US.Carried.couple ((carried a).foreign c s) ((carried b).foreign c s) ⟨shares.1, paid a c s, .credit⟩
        ⟨shares.2, paid b c s, .credit⟩ true jointBefore
    [(a, fun c s => ((both c s).1.1, (both c s).2.1)), (b, fun c s => ((both c s).1.2, (both c s).2.2))]
  | _ => []

/-- **What each member of a US return with members `members` carries out of
it**, of the capital losses `out` the return carries out (§1212(b)): one
member all of it; two spouses on a joint return each their part, by their own
losses, `capital` (`US.Losses.split`). -/
def lossesOn (members : List Person) (out : US.Losses) (capital : Person → US.Capital) : List (Person × US.Losses) :=
  match members with
  | [a] => [(a, out)]
  | [a, b] => [(a, (out.split (capital a) (capital b)).1), (b, (out.split (capital a) (capital b)).2)]
  | _ => []

/-- The US treaty credit and §904 remainder for one kind of US-source income:
Canada's tax shared to it by its income, and its credit shared by what Canada
credits. -/
def usTreatyCredit (usTax atSource before after income totalIncome creditable totalCreditable : ℕ) :
    ℕ × ℕ :=
  let canadaOn := share before income totalIncome
  let credited := share (before - after) creditable totalCreditable
  (CanadaUS.usCredit usTax atSource canadaOn credited, CanadaUS.leftover usTax atSource canadaOn credited)

/-- The income `i` with its capital gains placed as `gains` says. -/
def _root_.Merrillfront.Law.Income.withGains (i : Income) (gains : Source → ℕ) : Income :=
  ⟨fun k s => if k = .gains then gains s else i.amount k s⟩

/-! ### A year's returns, stage by stage

Each stage of the year's returns, in the treaty's order (Art. XXIV(4) to
(6)), for what each person was paid in the year (`paid`), the gain each
country's records realized for them in it (`usGain`, `caGain`), each
person's dispositions in it (`sales`), and what each person carries in, under
the year's US and Canadian law. One unit for payments and taxes. -/

namespace Stage

variable (us : TaxTreatment year Person Wrapper Status US.Rates) (ca : TaxTreatment year Person Wrapper Status Canada.Rates)
  (paid : Person → List (Payment Person Account Item)) (usGain caGain : Person → ℤ)
  (sales : Person → List StockSales.Disposition) (carried : Person → Carry Account)

/-- What each country reads of a person's payments. -/
def xsUS (p : Person) := items g us.shelters (paid p)
def xsCA (p : Person) := items g ca.shelters (paid p)

/-- The US returns: who files, and with whom. -/
def groups := usGroups g us (filers g us paid usGain true)

/-- **The US tax each person's income arising in the US bears**, by kind, at
their return's regular tax: its share by gross income, the gains net of the
capital losses that absorb them (s. 126(1)(b)(i), (7)). -/
def first (p : Person) := usReceived g (year := year) p (xsUS g us paid p) (usGain p) .canada (carried p).investment
  (contributedTo g.wrapper (paid p) .ira) (carried p).sponsorWages (carried p).usLosses (givenOf (paid p) true)
def usTax (p : Person) (k : Kind) := ((groups g us paid usGain).find? (p ∈ ·.1)).elim 0 fun grp =>
  let t := US.totals us.rates.limits (grp.1.map (first g us paid usGain carried))
  share (US.regularTax us.rates grp.2 t) (usFromUS (first g us paid usGain carried p) k) (US.gross grp.2 t - t.capital.absorbed)

/-- What the US would tax a non-citizen on each kind arising in the US. -/
def atSource (p : Person) (k : Kind) := CanadaUS.nonCitizenTax us.rates (us.view (g.facts p)).spouse.isSome
  (((xsUS g us paid p).filter fun e => e.2.kind = k ∧ source g p (xsUS g us paid p) e.2 = .us).map fun e => (e.1.amount, e.2))

/-- Canada's income of each kind arising in the US; its s. 20(11) deduction
of the tax over 15% of income from property; and the non-business-income tax
it credits, up to the non-citizen tax. -/
def caFromUS (p : Person) (k : Kind) := (caBaseAt g p (xsCA g ca paid p) (xsCA g ca paid p) 0 .canada 0).amount k .us
def deducted (p : Person) := total fromUS fun k => Canada.overFifteen k (caFromUS g ca paid p k) (usTax g us paid usGain carried p k)
def creditable (p : Person) (k : Kind) :=
  min (Canada.nonBusinessIncomeTax k (caFromUS g ca paid p k) (usTax g us paid usGain carried p k) 0) (atSource g us paid p k)

/-- **Canada's return** of each person. -/
def filed (p : Person) : Canada.Return :=
  { income := caIncome (xsCA g ca paid p) (caGain p) (deducted g us ca paid usGain carried p), aged := 65 ≤ g.age p year,
    deathYear := !(g.facts p).member, carried := (carried p).minimum.left.sum, netCapitalLosses := (carried p).canadaLosses,
    gifts := claimedGifts g ca carried paid p, donated := donated (paid p) false,
    rrspDeduction := Canada.deduction (contributedTo g.wrapper (paid p) .rrsp)
      (contributedTo g.wrapper (paid p) .rrsp) (carried p).rrspRoom,
    foreign := total fromUS (caFromUS g ca paid p) - deducted g us ca paid usGain carried p,
    foreignTax := total fromUS (creditable g us ca paid usGain carried p) }

/-- Canada's tax before and after its credit, and its net capital inclusion. -/
def before (p : Person) := Canada.Return.tax ca.rates { filed g us ca paid usGain caGain carried p with foreignTax := 0 }
def after (p : Person) := Canada.Return.tax ca.rates (filed g us ca paid usGain caGain carried p)
def netGain (p : Person) := netCapital (filed g us ca paid usGain caGain carried p)

/-- Whether Canada taxes a person. -/
def taxes (p : Person) := (ca.view (g.facts p)).taxes

/-- **The estimate of Canada's tax on a person's gains** (§865(g)(2) tests
the tax paid on each sale): its tax on their net capital inclusion, by their
Canadian income. A person Canada does not tax pays it none. -/
def pool (p : Person) :=
  if taxes g ca p then
    share (before g us ca paid usGain caGain carried p) (netGain g us ca paid usGain caGain carried p)
      (caBaseAt g p (xsCA g ca paid p) (xsCA g ca paid p) (netGain g us ca paid usGain caGain carried p) .canada
        (deducted g us ca paid usGain carried p)).total
  else 0

/-- **A person's dispositions**, with the annual record's gains no
disposition accounts for as one more (`StockSales.residual`). -/
def dispositions (p : Person) :=
  sales p ++ StockSales.residual (g.usShort year p + usGain p - ((sales p).map (·.us)).sum)
    (caGain p - ((sales p).map (·.canada)).sum) (usGain p - ((sales p).map (·.long)).sum)
def positive (p : Person) := ((dispositions (year := year) g usGain caGain sales p).map (·.canada.toNat)).sum

/-- **Each disposition sourced before any netting**, the estimate shared
among the gains by their positive Canadian gain (`StockSales.classify`), with
the person's carried capital losses among the candidate losses. -/
def classified (p : Person) :=
  StockSales.classifyAll (g.abroad p) (pool g us ca paid usGain caGain carried p)
    (positive (year := year) g usGain caGain sales p) (dispositions (year := year) g usGain caGain sales p)
def sourced (p : Person) :=
  (classified g us ca paid usGain caGain sales carried p).withCarried (g.abroad p)
    ((carried p).usLosses.short + (carried p).usLosses.long)

/-- **Canada's income**, its net inclusion split between the ordinary and the
re-sourced passive categories as the positive Canadian gain of the gains each
sources. -/
def base (p : Person) :=
  let ordinary := share (netGain g us ca paid usGain caGain carried p)
    (classified g us ca paid usGain caGain sales carried p).canadianWeight (positive (year := year) g usGain caGain sales p)
  (caBaseAt g p (xsCA g ca paid p) (xsCA g ca paid p) (netGain g us ca paid usGain caGain carried p) .canada
    (deducted g us ca paid usGain carried p)).withGains fun
      | .us => 0
      | .canada => ordinary
      | .resourced => netGain g us ca paid usGain caGain carried p - ordinary

/-- **The treaty's credits** on each kind arising in the US (XXIV(4), (5);
§1.861-20(f)), none for a person Canada does not tax, and what is left of
Canada's tax for §904. -/
def usCredit (p : Person) (k : Kind) :=
  usTreatyCredit (usTax g us paid usGain carried p k) (atSource g us paid p k)
    (before g us ca paid usGain caGain carried p) (after g us ca paid usGain caGain carried p)
    ((base g us ca paid usGain caGain sales carried p).amount k .us) (base g us ca paid usGain caGain sales carried p).total
    (creditable g us ca paid usGain carried p k) (total fromUS (creditable g us ca paid usGain carried p))
def treaty (p : Person) (k : Kind) := if taxes g ca p then (usCredit g us ca paid usGain caGain sales carried p k).1 else 0

/-- **Each member's Canadian tax on each category's income from each
source**, for §904; none for a person Canada does not tax. -/
def canadaPaid (p : Person) (c : US.Category) (s : Source) :=
  if taxes g ca p then
    if s = .us then total (fromUS.filter (US.category · = c)) fun k => (usCredit g us ca paid usGain caGain sales carried p k).2
    else US.taxOn (before g us ca paid usGain caGain carried p) (base g us ca paid usGain caGain sales carried p) c s
  else 0

/-- **The US return's reading of a member's year.** It places no gain: the
sales source them. -/
def received (p : Person) := usReceived g (year := year) p (xsUS g us paid p) (usGain p) .us (carried p).investment
  (contributedTo g.wrapper (paid p) .ira) (carried p).sponsorWages (carried p).usLosses (givenOf (paid p) true)

/-- **Each member's credit basis**: their receipt's foreign income with the
year's gains replaced by the gains their sales source. -/
def opening (p : Person) (c : US.Category) (s : Source) :=
  ((received g us paid usGain carried p).totals us.rates.limits).foreign c s -
      (if c = .passive ∧ s = .us then (usGain p).toNat + (g.usShort year p).toNat else 0) +
    if c = .passive then (sourced g us ca paid usGain caGain sales carried p).gainAt s else 0

/-- **Each return's sales' losses applied to its members' bases**
(`StockSales.allocate`), in the household's order. -/
def weights := (groups g us paid usGain).foldl
  (fun b grp => StockSales.allocate (FinEnum.toList Person) grp.1 grp.2 (sourced g us ca paid usGain caGain sales carried) b)
  (opening g us ca paid usGain caGain sales carried)

/-- **The gross income §1(h) taxes**: each member's qualified dividends and
the long-term part of the gains their sales source. -/
def preferred (p : Person) (c : US.Category) (s : Source) :=
  if c = .passive then (received g us paid usGain carried p).qualified s +
    (sourced g us ca paid usGain caGain sales carried p).longAt s else 0

/-- What a return reads of a member: their year, with their credit basis,
the gross income §1(h) taxes, and their sales' foreign capital losses and
gains sourced in Canada. -/
def memberTotals (p : Person) : US.Totals :=
  { (received g us paid usGain carried p).totals us.rates.limits with
    foreign := weights g us ca paid usGain caGain sales carried p,
    preferredIn := preferred g us ca paid usGain caGain sales carried p,
    foreignLoss := (sourced g us ca paid usGain caGain sales carried p).foreignLoss,
    ownGain := (sourced g us ca paid usGain caGain sales carried p).canadianGain }

/-- **One US return**, with §904's credit on Canada's tax and what each
member carries in, and the treaty's credit. -/
def usReturn (grp : List Person × US.Filing) : USReturn Person :=
  let t := (grp.1.map (memberTotals g us ca paid usGain caGain sales carried)).foldr US.Totals.add US.Totals.zero
  let limit := US.basketLimit us.rates grp.2 t
  let paidOn := fun m c s => if s = .us then 0 else
    canadaPaid g us ca paid usGain caGain sales carried m c s + if s = .canada then canadaPaid g us ca paid usGain caGain sales carried m c .us else 0
  let moved := carriedOn carried grp.1 (g.joint ⟨year.year - 1⟩) limit
    (fun m => (memberTotals g us ca paid usGain caGain sales carried m).foreign) paidOn
  let foreignPaid := fun c s => total grp.1 (canadaPaid g us ca paid usGain caGain sales carried · c s) +
    total moved fun x => (x.2 c s).2.absorbed
  ⟨grp.1, grp.2, grp.1.map fun m => (m, received g us paid usGain carried m),
    US.owedOn us.rates grp.2 t foreignPaid (total grp.1 fun m => total fromUS (treaty g us ca paid usGain caGain sales carried m)),
    US.agi grp.2 t, moved,
    lossesOn grp.1 (US.lossesOut us.rates grp.2 t) fun m => (memberTotals g us ca paid usGain caGain sales carried m).capital⟩

def usReturns := (groups g us paid usGain).map (usReturn g us ca paid usGain caGain sales carried)

/-- **One Canadian return**, with the minimum tax and the gifts it carries. -/
def caReturn (p : Person) : CanadaReturn Person :=
  let f := filed g us ca paid usGain caGain carried p
  ⟨p, f, Canada.Return.federal ca.rates f, Canada.Return.provincial ca.rates f, Canada.Return.recovery ca.rates f,
    let w := f.income.employment
    ca.rates.payroll.baseCpp.tax w + ca.rates.payroll.enhanced.tax w + ca.rates.payroll.premium.tax (w - f.income.topUp),
    (carried p).minimum.year (f.carryRoom ca.rates) (f.additionalTax ca.rates),
    giftsOut g ca carried paid (fun c => (filed g us ca paid usGain caGain carried c).totalGifts ca.rates) p⟩

def caReturns := (filers g ca paid caGain).map (caReturn g us ca paid usGain caGain carried)

/-- **What each person carries out of the year.** -/
def carriedOut (p : Person) : Carry Account :=
  let usReturns := usReturns g us ca paid usGain caGain sales carried
  let caReturns := caReturns g us ca paid usGain caGain carried
  ⟨((usReturns.flatMap (·.carried)).find? (·.1 = p)).elim (carried p).foreign fun x c s => (x.2 c s).1,
    (distributionsOf g p (carried p).investment (xsUS g us paid p)).2,
    ((caReturns.find? (·.person = p)).map (·.carried.1)).getD (carried p).minimum,
    ((caReturns.find? (·.person = p)).map fun r => (carried p).rrspRoom - r.filed.rrspDeduction +
      Canada.newRoom ca.rates.rrspLimit r.filed.income.employment 0).getD (carried p).rrspRoom,
    sponsoredWages g (paid p), 0,
    ((usReturns.flatMap (·.losses)).find? (·.1 = p)).elim (carried p).usLosses (·.2),
    ((caReturns.find? (·.person = p)).map (·.filed.lossesOut)).getD (carried p).canadaLosses,
    ((caReturns.find? (·.person = p)).map (·.gifts.1)).getD (carried p).gifts⟩

end Stage

/-- **A year's returns, each disposition sourced on its own**, from what each
person was paid in the year (`paid`), the gain each country's records
realized for them in it (`usGain`, `caGain`), and each person's dispositions
in it (`sales`), under the year's US and Canadian law, with what each person
carries in, stage by stage (`Stage`). One unit for payments and taxes.

In the treaty's order (Art. XXIV(4) to (6)): the US tax each person's income
arising in the US bears, Canada's returns with their credit for it, and
Canada's tax before and after its credit. Then, for each person Canada taxes,
Canada's tax on their net capital inclusion, by their Canadian income, is the
estimate of the tax it levies on their gains (`Stage.pool`); a person Canada
does not tax pays it none, and has no treaty credit. The annual record's
gains no disposition accounts for are one more disposition
(`StockSales.residual`). Each disposition is sourced before any netting, the
estimate shared among the gains by their positive Canadian gain (§865(g)(2);
`StockSales.classify`), and the person's carried capital losses join the
candidate losses (`StockSales.Classification.withCarried`). Canada's net
inclusion is then split between the ordinary and the re-sourced passive
categories as the positive Canadian gain of the gains each sources
(`Stage.base`). Each member's US credit basis is their receipt's foreign
income with the year's gains replaced by the gains their sales source
(`Stage.opening`); each return's sales' losses are applied to its members'
bases (`StockSales.allocate`), in the household's order (`FinEnum.toList`);
and the gross income §1(h) taxes is each member's qualified dividends and the
long-term part of the gains their sales source (`Stage.preferred`). The
receipt places no gain: its place is the US's. -/
def assemble (us : TaxTreatment year Person Wrapper Status US.Rates) (ca : TaxTreatment year Person Wrapper Status Canada.Rates)
    (paid : Person → List (Payment Person Account Item)) (usGain caGain : Person → ℤ)
    (sales : Person → List StockSales.Disposition) (carried : Person → Carry Account) :
    Returns Person Account :=
  ⟨Stage.usReturns g us ca paid usGain caGain sales carried, Stage.caReturns g us ca paid usGain caGain carried,
    Stage.carriedOut g us ca paid usGain caGain sales carried, Stage.sourced g us ca paid usGain caGain sales carried⟩

/-- **A year's returns**, read from what was reported: the payments `paid`,
those dated in the year to and from each person, and each country's record of
each person's gains, `usGains` and `caGains`, what it taxes of them in the
year (`TaxTreatment.taxed`). Canada counts a loss on securities given with
the person's other capital losses (s. 38(b)), and a gain on them for nothing
(s. 38(a.1)). Each person's dispositions in the year are `sales`. -/
def of (us : TaxTreatment year Person Wrapper Status US.Rates) (ca : TaxTreatment year Person Wrapper Status Canada.Rates)
    (paid : List (Payment Person Account Item)) (usGains caGains : Person → List (Realized Account))
    (sales : Person → List StockSales.Disposition) (carried : Person → Carry Account) : Returns Person Account :=
  assemble g us ca (paidTo year paid) (fun p => us.taxed g.wrapper (usGains p))
    (fun p => ca.taxed g.wrapper (caGains p) - donated (paidTo year paid p) true) sales carried

/-! ### What is proved -/

variable (us : TaxTreatment year Person Wrapper Status US.Rates) (ca : TaxTreatment year Person Wrapper Status Canada.Rates)
  (paid : List (Payment Person Account Item)) (usGains caGains : Person → List (Realized Account))
  (sales : Person → List StockSales.Disposition) (carried : Person → Carry Account)

omit [DecidableEq Account] [FinEnum Person] in
theorem paidTo_filter (p : Person) :
    paidTo year (paid.filter fun x => x.date.taxYear = year) p = paidTo year paid p := by
  unfold paidTo
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases inYear : x.date.taxYear = year <;> simp [inYear]

/-- **The year's returns are read from what was reported in the year
alone**: the payments dated in it, and the gains each country's records
realized in it. What was reported of any other year changes nothing. -/
theorem returns_year :
    of g us ca paid usGains caGains sales carried =
      of g us ca (paid.filter fun x => x.date.taxYear = year) (fun p => (usGains p).filter fun r => r.date.taxYear = year)
        (fun p => (caGains p).filter fun r => r.date.taxYear = year) sales carried := by
  have h : paidTo year (paid.filter fun x => x.date.taxYear = year) = paidTo year paid :=
    funext fun p => paidTo_filter paid p
  simp only [of, TaxTreatment.taxed_filter, h]

omit [DecidableEq Person] [DecidableEq Account] [FinEnum Person] in
/-- What a US return's members carry out of it, as `carriedOn` figures it,
conserves what they carried in: each separate limitation's carried tax and
the year's unused tax are what the year absorbs, carries back (refunded,
`Returns.refund`), lets expire
and carries on. -/
theorem carriedOn_conserves (carried : Person → Carry Account) (members : List Person) (jointBefore : Bool)
    (limit : US.Category → Source → ℕ) (income paid : Person → US.Category → Source → ℕ) :
    ∀ x ∈ carriedOn carried members jointBefore limit income paid, ∀ c s,
      ((carried x.1).foreign c s).left.sum + (x.2 c s).2.unused =
        (x.2 c s).2.absorbed + (x.2 c s).2.back + (x.2 c s).2.expired + (x.2 c s).1.left.sum := by
  intro x mem c s
  unfold carriedOn at mem
  split at mem
  · rename_i a
    simp only [List.mem_singleton] at mem
    subst mem
    exact US.Carried.year_conserves _ _
  · rename_i a b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (US.Carried.couple_conserves _ _ _ _ _ _).1
    · exact (US.Carried.couple_conserves _ _ _ _ _ _).2
  · simp at mem

/-- **Carried tax is never used twice.** For each member of each US return of
the year and each separate limitation, what they carried in and the year's
unused tax are what the year absorbs, carries back, lets expire and carries
on (§904(c)), as one taxpayer's or as two spouses' on a joint return. -/
theorem carried_conserves :
    ∀ r ∈ (of g us ca paid usGains caGains sales carried).us, ∀ x ∈ r.carried, ∀ c s,
      ((carried x.1).foreign c s).left.sum + (x.2 c s).2.unused =
        (x.2 c s).2.absorbed + (x.2 c s).2.back + (x.2 c s).2.expired + (x.2 c s).1.left.sum := by
  intro r mem
  simp only [of, assemble, Stage.usReturns, Stage.caReturns, List.mem_map] at mem
  obtain ⟨grp, -, rfl⟩ := mem
  exact carriedOn_conserves carried _ _ _ _ _

/-- **Canada's minimum tax carried forward is never deducted twice**: for each
Canadian return of the year, what its person carried in and the year's
additional tax are what the year deducts, lets expire and carries on, and the
return deducts exactly what the year does (s. 120.2). -/
theorem minimum_conserves :
    ∀ r ∈ (of g us ca paid usGains caGains sales carried).canada,
      (carried r.person).minimum.left.sum + r.carried.2.added =
        r.carried.2.used + r.carried.2.expired + r.carried.1.left.sum ∧
      r.carried.2.used = r.filed.carryover ca.rates := by
  intro r mem
  simp only [of, assemble, Stage.usReturns, Stage.caReturns, List.mem_map] at mem
  obtain ⟨p, -, rfl⟩ := mem
  exact ⟨Forward.year_conserves _ _ _, Canada.Return.carryover_used _ _ _ rfl⟩

omit [DecidableEq Account] [FinEnum Person] in
/-- A US return has one member, or two. -/
theorem usGroups_length (us : TaxTreatment year Person Wrapper Status US.Rates) (filers : List Person) :
    ∀ grp ∈ usGroups g us filers, grp.1.length = 1 ∨ grp.1.length = 2 := by
  intro grp mem
  simp only [usGroups, List.mem_filterMap] at mem
  obtain ⟨p, -, h⟩ := mem
  split at h
  · cases h; simp
  · split at h
    · split at h
      · cases h; simp
      · cases h
    · cases h; simp

omit [DecidableEq Person] [DecidableEq Account] [FinEnum Person] in
/-- **The members' parts are the return's**, of each character. -/
theorem lossesOn_total (members : List Person) (out : US.Losses) (capital : Person → US.Capital)
    (size : members.length = 1 ∨ members.length = 2) :
    total (lossesOn members out capital) (·.2.total) = out.total := by
  match members, size with
  | [a], _ => simp [lossesOn, total]
  | [a, b], _ =>
    have := out.split_short (capital a) (capital b)
    have := out.split_long (capital a) (capital b)
    simp only [lossesOn, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, US.Losses.total] at *
    omega

omit [DecidableEq Person] [DecidableEq Account] [FinEnum Person] in
/-- A return's totals with each member's credit basis, preferred income and
sales' foreign losses and gains replaced are the members' totals with those
replaced by their sums. -/
theorem totals_with (l : US.Limits) (members : List Person) (r : Person → US.Received)
    (w q : Person → US.Category → Source → ℕ) (f h : Person → ℕ) :
    (members.map fun m =>
      { (r m).totals l with foreign := w m, preferredIn := q m, foreignLoss := f m, ownGain := h m }).foldr
        US.Totals.add US.Totals.zero =
      let t := US.totals l (members.map r)
      { t with foreign := fun c s => (members.map fun m => w m c s).sum
               preferredIn := fun c s => (members.map fun m => q m c s).sum
               foreignLoss := (members.map f).sum
               ownGain := (members.map h).sum } := by
  induction members with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.map_cons, List.foldr_cons, ih, US.totals, US.Totals.add, List.sum_cons]

/-- A US return's totals are its members' years', with their credit bases, the
gross income §1(h) taxes and their sales' foreign losses and gains replaced. -/
theorem Stage.usTotals (members : List Person) (paid : Person → List (Payment Person Account Item))
    (usGain caGain : Person → ℤ) (sales : Person → List StockSales.Disposition) (carried : Person → Carry Account) :
    (members.map (Stage.memberTotals g us ca paid usGain caGain sales carried)).foldr US.Totals.add US.Totals.zero =
      let t := US.totals us.rates.limits (members.map (Stage.received g us paid usGain carried))
      let rows := Stage.sourced g us ca paid usGain caGain sales carried
      { t with foreign := fun c s => (members.map fun m => Stage.weights g us ca paid usGain caGain sales carried m c s).sum
               preferredIn := fun c s => (members.map fun m => Stage.preferred g us ca paid usGain caGain sales carried m c s).sum
               foreignLoss := (members.map fun m => (rows m).foreignLoss).sum
               ownGain := (members.map fun m => (rows m).canadianGain).sum } :=
  totals_with _ _ _ _ _ _ _

/-- **A carried capital loss is never used twice, and the year's deduction
never exceeds its limit.** For each US return, what its members carry in and
lose in the year is what the year's gains absorb, what §1212(b)(2)(A) counts
as deducted, and what its members carry out, in their parts; it allows
against other income at most $3,000, $1,500 separately (§1211(b)). For each
Canadian return, what its person carried in and the year's net capital loss
are what the year deducts and what they carry out, and the year deducts at
most its taxable capital gains net of allowable capital losses (s.
111(1)(b)). -/
theorem losses_conserve :
    (∀ r ∈ (of g us ca paid usGains caGains sales carried).us,
      (US.totals us.rates.limits (r.years.map (·.2))).capital.short +
          (US.totals us.rates.limits (r.years.map (·.2))).capital.long =
        (US.totals us.rates.limits (r.years.map (·.2))).capital.absorbed +
          US.deemed us.rates r.filing (US.totals us.rates.limits (r.years.map (·.2))) + total r.losses (·.2.total) ∧
      (US.totals us.rates.limits (r.years.map (·.2))).capital.allowed r.filing ≤ US.lossLimit r.filing) ∧
    ∀ r ∈ (of g us ca paid usGains caGains sales carried).canada,
      (carried r.person).canadaLosses + r.filed.netCapitalLoss = r.filed.lossDeduction + r.filed.lossesOut ∧
        r.filed.lossDeduction ≤ r.filed.income.capital := by
  refine ⟨fun r mem => ?_, fun r mem => ?_⟩
  · simp only [of, assemble, Stage.usReturns, Stage.caReturns, List.mem_map] at mem
    obtain ⟨grp, inGroups, rfl⟩ := mem
    simp only [Stage.usReturn, List.map_map, Function.comp_def]
    rw [lossesOn_total _ _ _ (usGroups_length g us _ grp inGroups), Stage.usTotals]
    exact ⟨(US.losses_conserve us.rates _ _).1, (US.losses_conserve us.rates _ _).2.2⟩
  · simp only [of, assemble, Stage.usReturns, Stage.caReturns, List.mem_map] at mem
    obtain ⟨p, -, rfl⟩ := mem
    exact ⟨(Canada.Return.losses_conserve (Canada.Return.mk _ _ _ _ _ _ (carried p).canadaLosses _ _ none _)).1,
      (Canada.Return.losses_conserve _).2.2⟩

omit [DecidableEq Account] [FinEnum Person] in
/-- **The spouse whose gifts a return claims is the one who chose it**: if
`q`'s gifts are claimed on another's return, that return's spouse whose gifts
it claims is `q`. -/
theorem partnerOf_claimant {R : Type} (t : TaxTreatment year Person Wrapper Status R) (q : Person)
    (other : claimant g t q ≠ q) : partnerOf g t (claimant g t q) = some q := by
  rcases h : (g.claims q).claimedBy with _ | s
  · simp [claimant, h] at other
  · by_cases sp : giftSpouses g t q s = true
    · have hc : claimant g t q = s := by simp [claimant, h, sp]
      rw [hc] at other ⊢
      simp only [giftSpouses, Bool.and_eq_true, beq_iff_eq] at sp
      obtain ⟨⟨⟨⟨⟨-, hB⟩, -⟩, -⟩, -⟩, -⟩ := sp
      simp [partnerOf, hB, Option.filter_some, hc, Ne.symm other]
    · simp [claimant, h, sp] at other

omit [DecidableEq Account] [FinEnum Person] in
/-- **No one's gift is claimed twice**: what `q` carries in, with what they
gave in the year, is what the year claims of it on whichever return claims
it, lets expire and carries on. -/
theorem giftsOut_conserves {R : Type} (t : TaxTreatment year Person Wrapper Status R) (carried : Person → Carry Account)
    (paid : Person → List (Payment Person Account Item)) (totalGifts : Person → ℕ) (q : Person) :
    (carried q).gifts.left.sum + (giftsOut g t carried paid totalGifts q).2.added =
      (giftsOut g t carried paid totalGifts q).2.used + (giftsOut g t carried paid totalGifts q).2.expired +
        (giftsOut g t carried paid totalGifts q).1.left.sum := by
  by_cases same : q = claimant g t q
  · have own : ownGifts g t carried paid (claimant g t q) = giftsOf carried paid q := by
      simp only [ownGifts, ← same, ↓reduceIte]
    simp only [giftsOut, ← same, ↓reduceIte]
    rw [← same] at own
    have := (Forward.both_conserves (ownGifts g t carried paid q).1 (partnerGifts g t carried paid q).1
      (totalGifts q) (ownGifts g t carried paid q).2 (partnerGifts g t carried paid q).2).1
    rw [own] at this ⊢
    exact this
  · have other : partnerGifts g t carried paid (claimant g t q) = giftsOf carried paid q := by
      simp only [partnerGifts, partnerOf_claimant g t q (Ne.symm same), Option.elim_some]
    simp only [giftsOut, same, ↓reduceIte]
    have := (Forward.both_conserves (ownGifts g t carried paid (claimant g t q)).1
      (partnerGifts g t carried paid (claimant g t q)).1 (totalGifts (claimant g t q))
      (ownGifts g t carried paid (claimant g t q)).2 (partnerGifts g t carried paid (claimant g t q)).2).2.1
    rw [other] at this ⊢
    exact this

/-- **A gift is never claimed twice, and its credit or deduction never exceeds
its limits.** For each Canadian return, what its person carried in and gave in
the year is what the year claims of it, on whichever return claims it, lets
expire and carries on; the year uses of the gifts the return claims, its
person's and its spouse's, exactly its total gifts, at most the gifts it
claims and 75% of its income (s. 118.1(1), (2.1)), and each part's credit is
at most them.
For each US return, §170(p)'s deduction is at most $1,000 ($2,000 joint), the
cash its members gave and 60% of adjusted gross income. -/
theorem gifts_within :
    (∀ r ∈ (of g us ca paid usGains caGains sales carried).canada,
      (carried r.person).gifts.left.sum + r.gifts.2.added = r.gifts.2.used + r.gifts.2.expired + r.gifts.1.left.sum ∧
      (let own := ownGifts g ca carried (paidTo year paid) r.person
       let other := partnerGifts g ca carried (paidTo year paid) r.person
       (own.1.both other.1 (r.filed.totalGifts ca.rates) own.2 other.2).1.2.used +
         (own.1.both other.1 (r.filed.totalGifts ca.rates) own.2 other.2).2.2.used = r.filed.totalGifts ca.rates) ∧
      r.filed.totalGifts ca.rates ≤ Canada.Return.threeQuarters.of (r.filed.net ca.rates) ∧
      ∀ part, r.filed.giftCredit ca.rates part ≤ 1000000 * r.filed.totalGifts ca.rates) ∧
    ∀ r ∈ (of g us ca paid usGains caGains sales carried).us,
      US.charitable r.filing (US.totals us.rates.limits (r.years.map (·.2))) ≤ US.giftCap r.filing ∧
      US.charitable r.filing (US.totals us.rates.limits (r.years.map (·.2))) ≤
        (US.totals us.rates.limits (r.years.map (·.2))).cash := by
  refine ⟨fun r mem => ?_, fun r mem => ?_⟩
  · simp only [of, assemble, Stage.usReturns, Stage.caReturns, List.mem_map] at mem
    obtain ⟨p, -, rfl⟩ := mem
    refine ⟨giftsOut_conserves g ca carried _ _ p, Canada.Return.gifts_claimed _ _ _ _ _ _ ?_,
      (Canada.Return.totalGifts_le _ _).2, fun part => Canada.Return.giftCredit_le _ _ part⟩
    exact Canada.claimedOf_le _ _
  · exact ⟨(US.charitable_le _ _).1, (US.charitable_le _ _).2.1⟩

/-- **The RRSP claim is read from what the run did, within the limit.** Each
Canadian return deducts what its person contributed to an RRSP in the year,
up to their RRSP deduction limit (s. 146(5)), and the room left carries. -/
theorem rrsp_within :
    ∀ r ∈ (of g us ca paid usGains caGains sales carried).canada,
      r.filed.rrspDeduction ≤ contributedTo g.wrapper (paidTo year paid r.person) .rrsp ∧
        r.filed.rrspDeduction + ((carried r.person).rrspRoom - r.filed.rrspDeduction) = (carried r.person).rrspRoom := by
  intro r mem
  simp only [of, assemble, Stage.usReturns, Stage.caReturns, List.mem_map] at mem
  obtain ⟨p, -, rfl⟩ := mem
  have := Canada.deduction_le (contributedTo g.wrapper (paidTo year paid p) .rrsp)
    (contributedTo g.wrapper (paidTo year paid p) .rrsp) (carried p).rrspRoom
  exact ⟨this.2.1, this.2.2⟩

/-- **Each return's tax is the sum of its parts, and no credit exceeds the
tax it is taken against.** A US return owes its regular tax less its credits,
§904's and the treaty's, which never exceed it, plus the minimum tax, the NIIT
and §72(t)'s tax (`US.creditOn_le_regular`). A Canadian return owes its federal
tax, BC's, the OAS recovery tax and the contributions on wages, each the
Canadian return's own (`Canada.Return`), and its two foreign tax credits
together never exceed the US tax it credits (`Canada.Return.credits_le`). -/
theorem due_parts :
    (∀ r ∈ (of g us ca paid usGains caGains sales carried).us,
      r.owed.credit ≤ r.owed.regular ∧
        r.due = r.owed.regular - r.owed.credit + r.owed.minimum + r.owed.niit + r.owed.additional) ∧
    ∀ r ∈ (of g us ca paid usGains caGains sales carried).canada,
      r.due = r.federal + r.provincial + r.recovery + r.contributions ∧
        r.federal = Canada.Return.federal ca.rates r.filed ∧ r.provincial = Canada.Return.provincial ca.rates r.filed ∧
        r.recovery = Canada.Return.recovery ca.rates r.filed ∧
        Canada.Return.federalCredit ca.rates r.filed + Canada.Return.provincialCredit ca.rates r.filed ≤
          r.filed.foreignTax := by
  refine ⟨fun r mem => ⟨?_, rfl⟩, fun r mem => ?_⟩
  · simp only [of, assemble, Stage.usReturns, Stage.caReturns, List.mem_map] at mem
    obtain ⟨grp, -, rfl⟩ := mem
    exact US.creditOn_le_regular _ _ _ _ _
  · simp only [of, assemble, Stage.usReturns, Stage.caReturns, List.mem_map] at mem
    obtain ⟨p, -, rfl⟩ := mem
    exact ⟨rfl, rfl, rfl, rfl, Canada.Return.credits_le _ _⟩

/-- **No return excludes more of a member's deferrals than they deferred, or
than the year's limit.** Each member's year, as their US return reads it,
excludes of their deferrals into each kind of plan, out of wages from each
source, at most what the run deferred there (`deferredInto`), and in all at
most the year's limit for that kind of plan at their age and at the wages
the employer sponsoring their 401(k) or 403(b) paid them the year before,
which they carry (§402(g)(1), §414(v)(2), (7), §457(b)(2), (c);
`US.Received.excluded_le`). -/
theorem deferrals_within :
    ∀ r ∈ (of g us ca paid usGains caGains sales carried).us, ∀ x ∈ r.years, ∀ k,
      US.sumOf Source.all (x.2.excludedAt us.rates.limits k) ≤
          us.rates.limits.deferralAt k (g.age x.1 year) (carried x.1).sponsorWages ∧
        ∀ s, x.2.excludedAt us.rates.limits k s ≤ deferredInto g x.1 (items g us.shelters (paidTo year paid x.1)) k s := by
  intro r mem x member k
  simp only [of, assemble, Stage.usReturns, Stage.caReturns, List.mem_map] at mem
  obtain ⟨grp, -, rfl⟩ := mem
  simp only [Stage.usReturn, List.mem_map] at member
  obtain ⟨m, -, rfl⟩ := member
  exact US.Received.excluded_le _ _ k

/-- **The election to file jointly changes only the computation.** Whatever
the household elects, the returns read the same payments and gains, and each
person carries the same investment in each contract out of the year: the
election groups the members into returns and nothing else (and on a joint
return its members' years are added, `US.totals_append`). -/
theorem investment_election (joint : TaxYear → Bool) (p : Person) :
    ((of { g with joint } us ca paid usGains caGains sales carried).carried p).investment =
      ((of g us ca paid usGains caGains sales carried).carried p).investment := by
  show (distributionsOf { g with joint } p (carried p).investment
      (items { g with joint } us.shelters (paidTo year paid p))).2 =
    (distributionsOf g p (carried p).investment (items g us.shelters (paidTo year paid p))).2
  rfl

/-- **The returns do not read the order of a person's dispositions**: they read them only through
their sum (`Stage.positive`, the residual) and their classification (`Stage.classified`, each
disposition sourced on its own, `StockSales.classifyAll_perm`). So the year's sales may be told in any
order: the ledger's rows, in the order of its sales, and the specification's pairs of them, in the order
of its books, give the same returns. -/
theorem of_perm {sales' : Person → List StockSales.Disposition} (h : ∀ p, (sales p).Perm (sales' p)) :
    of g us ca paid usGains caGains sales carried = of g us ca paid usGains caGains sales' carried := by
  unfold of
  generalize paidTo year paid = pd
  generalize (fun p => us.taxed g.wrapper (usGains p)) = uG
  generalize (fun p => ca.taxed g.wrapper (caGains p) - donated (pd p) true) = cG
  have sums : ∀ p (f : StockSales.Disposition → ℤ), ((sales p).map f).sum = ((sales' p).map f).sum :=
    fun p f => ((h p).map f).sum_eq
  have hd : ∀ p, (Stage.dispositions (year := year) g uG cG sales p).Perm
      (Stage.dispositions (year := year) g uG cG sales' p) := fun p => by
    unfold Stage.dispositions
    rw [sums p (·.us), sums p (·.canada), sums p (·.long)]
    exact (h p).append_right _
  have hpos : Stage.positive (year := year) g uG cG sales = Stage.positive (year := year) g uG cG sales' :=
    funext fun p => ((hd p).map _).sum_eq
  have hcls : Stage.classified g us ca pd uG cG sales carried = Stage.classified g us ca pd uG cG sales' carried :=
    funext fun p => by
      unfold Stage.classified
      rw [hpos]
      exact StockSales.classifyAll_perm _ _ _ (hd p) _
  have hs : Stage.sourced g us ca pd uG cG sales carried = Stage.sourced g us ca pd uG cG sales' carried :=
    funext fun p => by simp only [Stage.sourced, hcls]
  have hb : Stage.base g us ca pd uG cG sales carried = Stage.base g us ca pd uG cG sales' carried :=
    funext fun p => by simp only [Stage.base, hcls, hpos]
  have hu : Stage.usCredit g us ca pd uG cG sales carried = Stage.usCredit g us ca pd uG cG sales' carried :=
    funext fun p => funext fun k => by simp only [Stage.usCredit, hb]
  have ht : Stage.treaty g us ca pd uG cG sales carried = Stage.treaty g us ca pd uG cG sales' carried :=
    funext fun p => funext fun k => by simp only [Stage.treaty, hu]
  have hc : Stage.canadaPaid g us ca pd uG cG sales carried = Stage.canadaPaid g us ca pd uG cG sales' carried :=
    funext fun p => funext fun c => funext fun s => by simp only [Stage.canadaPaid, hu, hb]
  have ho : Stage.opening g us ca pd uG cG sales carried = Stage.opening g us ca pd uG cG sales' carried :=
    funext fun p => funext fun c => funext fun s => by simp only [Stage.opening, hs]
  have hw : Stage.weights g us ca pd uG cG sales carried = Stage.weights g us ca pd uG cG sales' carried := by
    simp only [Stage.weights, hs, ho]
  have hp : Stage.preferred g us ca pd uG cG sales carried = Stage.preferred g us ca pd uG cG sales' carried :=
    funext fun p => funext fun c => funext fun s => by simp only [Stage.preferred, hs]
  have hm : Stage.memberTotals g us ca pd uG cG sales carried =
      Stage.memberTotals g us ca pd uG cG sales' carried :=
    funext fun p => by simp only [Stage.memberTotals, hw, hp, hs]
  have hur : Stage.usReturn g us ca pd uG cG sales carried = Stage.usReturn g us ca pd uG cG sales' carried :=
    funext fun grp => by simp only [Stage.usReturn, hm, hc, ht]
  have hr : Stage.usReturns g us ca pd uG cG sales carried = Stage.usReturns g us ca pd uG cG sales' carried := by
    simp only [Stage.usReturns, hur]
  have hco : Stage.carriedOut g us ca pd uG cG sales carried = Stage.carriedOut g us ca pd uG cG sales' carried :=
    funext fun p => by simp only [Stage.carriedOut, hr]
  simp only [assemble, hr, hco, hs]

end Returns

end Merrillfront.Law
