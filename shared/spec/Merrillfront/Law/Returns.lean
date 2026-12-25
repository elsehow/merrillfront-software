module

public import Merrillfront.Law.Treaty.Year
public import Merrillfront.Law.Taxed
public import Merrillfront.Law.Facts
public import Mathlib.Data.FinEnum

/-!
# A year's returns

The one tax engine for a household the US and Canada both tax: from what was
reported of each person in the year, and nothing else, what each country
reads of them (`Returns.american`, `Returns.canadian`), and who files with
whom (`Returns.usGroups`). The returns are the treaty's (`CanadaUS.year`), which
asks each country for its own (`US.assess`, `Canada.assess`).

**What a return reads.** For each person, the payments to and from them dated
in the year (`Payment`), each as the treaty describes it (`Payment.read`):
income from outside, wherever it was deposited; what an account the country
does not shelter earned, as it reads a gain; and a withdrawal from a pension,
which includes a payment from a US IRA or a Canadian RRSP (treaty Art.
XVIII(3)(a); Treasury's Technical Explanation of the 2007 Protocol, Article
13; `Wrapper.pension`), the plan's facts saying what pays it. And what each
country's records realized for them that year, in the accounts it does not
shelter (`TaxTreatment.taxed`). Beside them the household gives each
person's facts as the year ends, their date of birth, each account's wrapper,
and its election to file jointly (`Given`); and each person carries the US's
unused foreign tax (`Carry`), and each account the investment in its contract.

**Returns.** A country files for each person it taxes (`TaxTreatment.view`),
whether or not anything was reported of them (`filers`).
Canada: one return each. The US: spouses whose returns would each name the
other file one joint return if the household so elects, and
otherwise each a separate one; an unmarried person files their own
(§6013(a); `usGroups`). A return holds no state: what carries from year to
year is each person's.

What is proved, for every pair of treatments, household and report:
**carried tax is never used twice** (`US.Carried.year_conserves`,
`US.Carried.couple_conserves`). For each member of each US return and each
separate limitation, what they carry in and the year's unused tax are what the
year absorbs, carries back, lets expire and carries on.

**Open**, beside the open points of each piece: a joint return after the
year of a spouse's death (§2(a), a surviving spouse) is not stated; each withdrawal is a distribution of its own, and a traditional IRA's is
figured on the account's value after it, where §408(d)(2) reads all of a
member's IRAs at the year's close; a person's tax home is read as being
abroad exactly when they are resident in Canada (§911(d)(3) was not
supplied); Canada's one credit is divided among the kinds of US income by
the creditable tax on each; and the US's unused tax carried back to the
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
  | .usPension => .pensions true true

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
read as any US pension's: the US excludes what is left of the investment in
its contract (`US.Plan.roth`), and Canada the same (`Returns.included`). -/
def Wrapper.pension : Wrapper → Option Bool
  | .rrsp => some false
  | .ira | .elective | .governmental => some true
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
  | .elective, worth, amount => .employer (worth - amount)
  | .governmental, _, _ => .governmental
  | _, worth, _ => .canadian worth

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
  | .income i => some i.treaty
  | .earned i => if shelters (wrapper x.account) then none else some i.treaty
  | .withdrawn _ => (wrapper x.account).pension.map fun usPlan => .pensions usPlan false
  | .contributed | .given _ => none

/-- What a payment from outside or from a security is. -/
def item? (x : Payment Person Account Item) : Option Item :=
  match x.flow with
  | .income i => some i
  | .earned i => some i
  | .withdrawn _ | .contributed | .given _ => none

end Merrillfront.Payment

namespace Merrillfront.Law

/-! ## What the household gives, and what each person carries -/

/-- **What the household gives a year's returns** beside what was reported:
each person's facts as the year ends; their date of birth; each account's
wrapper; and the household's election, once for all years, to file
a joint US return where it can (§6013(a)). -/
structure Given (Person Account : Type) where
  facts : Person → Facts Person Status
  born : Person → Date
  wrapper : Account → Wrapper
  joint : Bool
  /-- Net ordinary currency result after §988 recognition, in US cents,
  when given separately from the payment stream. -/
  usCurrency : TaxYear → Person → ℤ := fun _ _ => 0

  /-- What was withheld from each toward Canada in the year (s. 153). -/
  withheld : Person → ℕ := fun _ => 0

namespace Given

variable {Person Account : Type} (g : Given Person Account)

/-- `p`'s age at the close of `year`: the years since the year of their
birth (§63(f)(1); ITA s. 118(2)). -/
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

/-- **What one person carries from a year's returns to the next**, in each country. -/
structure Carry where
  us : US.Carry
  canada : Canada.Carry

/-- Nothing carried. -/
def Carry.none : Carry := ⟨.none, .none⟩

/-! ## A year's returns, in parts -/

/-- **A year's returns**: the US's and each person's Canadian one, what each person carries
into the next year, and the investment in each account's contract not yet
recovered (§72), which stays with the account when someone dies. -/
structure Returns (Person Account : Type) where
  us : List (US.Assessed Person)
  canada : Person → Option Canada.Assessed
  carried : Person → Carry
  investment : Account → ℕ

/-- The sum of `f` over a list. -/
def total {α : Type} (l : List α) (f : α → ℕ) : ℕ := (l.map f).sum

theorem total_le {α : Type} (l : List α) (f g : α → ℕ) (le : ∀ x ∈ l, f x ≤ g x) : total l f ≤ total l g := by
  induction l with
  | nil => simp [total]
  | cons x rest ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    have := le x List.mem_cons_self
    have := ih fun y mem => le y (List.mem_cons_of_mem _ mem)
    omega

/-- **What the year refunds of the year before's US tax** (`US.Assessed.refund`). -/
def Returns.refund {Person Account : Type} (r : Returns Person Account) : ℕ := total r.us (·.refund)

namespace Returns

variable {Person Account : Type} [DecidableEq Person] [DecidableEq Account] [FinEnum Person]
  (g : Given Person Account) {year : TaxYear}

/-! ### What each person was paid, and where it arises -/

/-- What a country whose law shelters `shelters` reads of payments `xs`, each
with the treaty's description of it. -/
def items (shelters : Wrapper → Bool) (xs : List (Payment Person Account Item)) :
    List (Payment Person Account Item × CanadaUS.Item) :=
  xs.filterMap fun x => (x.read g.wrapper shelters).map (x, ·)

/-- **Where an item arises** (Art. XXIV(3); `CanadaUS.source`), its gross being
what its person was paid that year of items like it, as XV(2)(a) reads a
year's wages. -/
def source (xs : List (Payment Person Account Item × CanadaUS.Item)) (item : CanadaUS.Item) : Source :=
  CanadaUS.source (total (xs.filter (·.2 = item)) (·.1.amount)) item

/-- What `xs` pays of the items `pick` picks. -/
def amount (xs : List (Payment Person Account Item × CanadaUS.Item))
    (pick : Payment Person Account Item × CanadaUS.Item → Bool) : ℕ :=
  total xs fun e => if pick e then e.1.amount else 0

/-! ### The US return's reading of a person -/

/-- Income of kind `k` from source `s`, of the kinds a US return reads as
income: wages, interest and dividends. -/
def usIncome (xs : List (Payment Person Account Item × CanadaUS.Item)) (k : Kind) (s : Source) : ℕ :=
  amount xs fun e => e.2.kind = k ∧ (k = .wages ∨ k = .interest ∨ k = .dividends) ∧ source xs e.2 = s

/-- Of the dividends from source `s`, the qualified ones (§1(h)(11)). -/
def usQualified (xs : List (Payment Person Account Item × CanadaUS.Item)) (s : Source) : ℕ :=
  amount xs fun e => (e.1.item?.any fun | .dividends _ _ qualified => qualified | _ => false) ∧
    e.2.kind = .dividends ∧ source xs e.2 = s

omit [DecidableEq Person] [DecidableEq Account] [FinEnum Person] in
theorem usQualified_le (xs : List (Payment Person Account Item × CanadaUS.Item)) (s : Source) :
    usQualified xs s ≤ usIncome xs .dividends s := by
  refine total_le _ _ _ fun e _ => ?_
  split <;> split <;> simp_all

/-- Whether the US includes an item as an annuity: a pension paid for life,
and a Canadian benefit of a resident of Canada (`CanadaUS.benefit`). -/
def annuity (residentInCanada : Bool) : CanadaUS.Item → Bool
  | .pensions .. => true
  | .benefits b => CanadaUS.benefit residentInCanada b = .annuity
  | _ => false

/-- **The retirement distribution a payment is**, if it is one, with
`investment` in the contract of its account: a withdrawal from a pension,
whose plan its account's wrapper says (`Wrapper.plan`), and whether its person
has attained 59½ on its date (`past59`); and what the US includes as an annuity
(`annuity`). Each is passive category income (`US.category`), arising where the
treaty says. -/
def distribution (investment : ℕ) (x : Payment Person Account Item) : Option US.Distribution :=
  let plan := g.wrapper x.account
  let p := x.person
  match x.flow, x.item?.map Item.treaty with
  | .withdrawn worth, _ => plan.pension.map fun usPlan => ⟨plan.plan worth x.amount, x.amount, investment, g.past59 p x.date,
      US.category .pensions, CanadaUS.source x.amount (.pensions usPlan false)⟩
  | _, some i => if annuity (g.abroad p) i then
      some ⟨.benefit, x.amount, 0, false, US.category .pensions, CanadaUS.source x.amount i⟩ else none
  | _, _ => none

/-- What a payment pays into an RRSP. -/
def premium (x : Payment Person Account Item) : ℕ :=
  if x.flow = .contributed ∧ g.wrapper x.account = .rrsp then x.amount else 0

/-- **Everyone's payments in order, each with the retirement distribution it
is**, if it is one, and the investment in each account's contract left
after them. The US deducts nothing paid into an RRSP, so it is an investment
there from that day (§72(e)(6)). -/
def distributions : (Account → ℕ) → List (Payment Person Account Item) →
    List (Payment Person Account Item × Option US.Distribution) × (Account → ℕ)
  | investment, [] => ([], investment)
  | investment, x :: rest =>
    let d := distribution g (investment x.account) x
    let later := distributions (Function.update investment x.account
      (investment x.account + premium g x - d.elim 0 (·.excluded))) rest
    ((x, d) :: later.1, later.2)

/-- **What Canada includes of a payment**: of what a US plan pays, what the US
would of its own resident's (Art. XVIII(1)), so not the part that is their
investment coming back; and all of any other. -/
def included : Payment Person Account Item × Option US.Distribution → Payment Person Account Item
  | (x, d) => if (g.wrapper x.account).pension = some true then { x with amount := d.elim x.amount (·.taxable) } else x

/-- **What was given in the year**, by the payments `xs`: in cash only, or all
of it. -/
def givenOf (xs : List (Payment Person Account Item)) (cashOnly : Bool) : ℕ :=
  total xs fun x => match x.flow with
    | .given cash => if !cashOnly || cash then x.amount else 0
    | _ => 0

/-- **`p`'s year as a US return reads it** (`US.Received`): wages, interest and
dividends where each arises, the qualified dividends among them; the
distributions; the US social security benefits §86 reads (XVIII(5)); their
age; the year's gains `long` and `short` in the accounts the US does not
shelter, and apart from them its losses; and the capital losses they carry in
(§1212(b)). The return nets them. -/
def usReceived (p : Person) (xs : List (Payment Person Account Item × CanadaUS.Item)) (long short : List ℤ)
    (distributions : List US.Distribution) (carried : US.Losses) (cash : ℕ) : US.Received :=
  let up := fun l : List ℤ => (l.map Int.toNat).sum
  let down := fun l : List ℤ => (l.map fun gain => (-gain).toNat).sum
  { income := ⟨fun k s => if k = .gains then (if s = .us then up long else 0) else usIncome xs k s⟩
    qualified := usQualified xs
    qualified_le s := by simpa using usQualified_le xs s
    distributions
    benefits := amount xs fun e =>
      match e.2 with
      | .benefits b => CanadaUS.benefit (g.facts p).status.residentInCanada b = .socialSecurity
      | _ => false
    age := g.age p year
    loss := down long, shortGain := up short, shortLoss := down short, carried, cash
    currencyLoss := (-g.usCurrency year p).toNat
    currencyGain := (g.usCurrency year p).toNat
    abroad := g.abroad p }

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

/-- **`p`'s income as Canada reads it** (`Canada.Income`): wages; an RRSP's withdrawals (s. 146(8));
an IRA's, a foreign retirement arrangement's ((C.1)), and a US employer
plan's, a superannuation or pension benefit (s. 56(1)(a)(i)) but no life
annuity, so neither is pension income (s. 118(7)), both among the
arrangement's, as far as Canada includes them (`included`); a pension that a
US employer's plan pays for life, which is pension income; CPP, OAS and US social security; interest, with a US company's
dividends, not grossed up; a Canadian company's dividends, eligible or not; and the year's
net gain or loss in the accounts Canada does not shelter. -/
def caIncome (xs : List (Payment Person Account Item × CanadaUS.Item)) (gain : ℤ) : Canada.Income where
  employment := amount xs fun e => e.1.item? ≠ some .parentalEi ∧ e.2.kind = .wages
  parentalEi := amount xs fun e => e.1.item? = some .parentalEi
  topUp := amount xs fun e => e.1.item? = some .qualifyingTopUp
  pension := amount xs fun e => e.2 = .pensions true true
  arrangement := amount xs fun e => e.2 = .pensions true false
  rrsp := amount xs fun e => e.2 = .pensions false false
  cpp := amount xs fun e => e.1.item? = some (.benefits .cpp)
  oas := amount xs fun e => e.1.item? = some (.benefits .oas)
  socialSecurity := amount xs fun e => e.1.item? = some (.benefits .socialSecurity)
  interest := amount xs fun e => e.2.kind = .interest ∨ e.2 = .dividends true
  eligible := amount xs fun e => e.1.item?.any fun | .dividends false true _ => true | _ => false
  other := amount xs fun e => e.1.item?.any fun | .dividends false false _ => true | _ => false
  gains := gain.toNat
  losses := (-gain).toNat

/-- **What Canada taxes of a person's year**, by kind and by where it arises, but for gains. -/
def caArising (xs inUSD : List (Payment Person Account Item × CanadaUS.Item)) : Income :=
  ⟨fun k s => if k = .gains then 0 else total xs fun e => if e.2.kind = k ∧ source inUSD e.2 = s then canadaAmount e else 0⟩

/-! ### Who files, and how -/

/-- **Whom a country files for**: everyone it taxes, every year. A year with nothing in it is a year too: what a person carries into it
is a year older when they leave it (§904(c); ss. 118.1(1), 120.2(1)(a)). So spouses may join for the year one of them died, whatever was
reported of them (§6013(a)(2), (3)). -/
def filers {R : Type} (t : TaxTreatment year Person Wrapper Status R) : List Person :=
  (FinEnum.toList Person).filter fun p => (t.view (g.facts p)).taxes

/-- **The US's returns for `year`** (§6013(a)), of `filers`: two spouses whose
spouse for the US is each other, both filing, on one joint return if the
household elects it, named in the order of `filers`; a married
person otherwise on a separate return; and an unmarried person on their
own. -/
def usGroups (us : TaxTreatment year Person Wrapper Status US.Rates) (filers : List Person) :
    List (List Person × US.Filing) :=
  let partner := fun q => (us.view (g.facts q)).spouse.filter (· ∈ filers)
  filers.filterMap fun p =>
    match partner p with
    | none => some ([p], .other)
    | some q =>
      if g.joint && partner q == some p && q != p then
        if filers.idxOf p < filers.idxOf q then some ([p, q], .joint) else none
      else some ([p], .separate)

/-! ### The year -/

section
variable (us : TaxTreatment year Person Wrapper Status US.Rates) (ca : TaxTreatment year Person Wrapper Status Canada.Rates)
  (paid : List (Payment Person Account Item × Option US.Distribution)) (carried : Carry) (p : Person)

/-- **`p`'s year as the US reads it**, of what they were `paid`, their gains and losses `long` and `short`, and what they carry in. -/
def american (long short : List ℤ) : US.Member :=
  let xs := paid.map (·.1)
  ⟨usReceived g (year := year) p (items g us.shelters xs) long short (paid.filterMap (·.2)) carried.us.losses (givenOf xs true), carried.us.foreign⟩

/-- **`p`'s year as Canada reads it**, whose gains less losses are `gain`: it places what it includes of each payment by the whole of it. -/
def canadian (gain : ℤ) : Canada.Member :=
  let xs := paid.map (·.1)
  let counted := items g ca.shelters (paid.map (included g))
  { income := caIncome counted gain, arising := caArising counted (items g ca.shelters xs)
    aged := 65 ≤ g.age p year, deathYear := !(g.facts p).member, given := givenOf xs false
    premiums := total xs (premium g), withheld := g.withheld p, carried := carried.canada }

/-- **What the treaty reads of `p`.** -/
def resident (long short : List ℤ) (gain : ℤ) : CanadaUS.Resident :=
  let xs := items g us.shelters (paid.map (·.1))
  { american := american g us paid carried p long short
    canadian := if (ca.view (g.facts p)).taxes then some (canadian g ca paid carried p gain) else none
    arising := (xs.filter fun e => source xs e.2 = .us).map fun e => (e.1.amount, e.2)
    married := (us.view (g.facts p)).spouse.isSome }

end

/-- **A year's returns**, read from what was reported: the payments `paid`,
those dated in the year, and each country's record of each person's gains, the
US's `long` and `short` and Canada's, what it taxes of them in the year
(`TaxTreatment.taxed`); with what each person carries in and the `investment`
in each account's contract. One unit for payments and taxes. -/
def of (us : TaxTreatment year Person Wrapper Status US.Rates) (ca : TaxTreatment year Person Wrapper Status Canada.Rates)
    (paid : List (Payment Person Account Item)) (long short canadaGains : Person → List (Realized Account)) (carried : Person → Carry)
    (investment : Account → ℕ) : Returns Person Account :=
  let read := distributions g investment (paid.filter (·.date.taxYear = year))
  let both := CanadaUS.year us.rates ca.rates (usGroups g us (filers g us)) fun p =>
    resident g us ca (read.1.filter (·.1.person = p)) (carried p) p (us.taxed g.wrapper (long p)) (us.taxed g.wrapper (short p))
      (ca.taxed g.wrapper (canadaGains p)).sum
  { us := both.us, canada := both.canada, investment := read.2
    carried := fun p => ⟨US.carries both.us p (carried p).us, (both.canada p).elim { (carried p).canada with owing := 0 } (·.carries)⟩ }

end Returns

end Merrillfront.Law
