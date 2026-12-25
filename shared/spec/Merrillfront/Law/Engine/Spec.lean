module

public import Merrillfront.Law.Returns
public import Merrillfront.Law.US.Paying
public import Merrillfront.Law.Canada.Paying

/-!
# The tax engine, as one function of a year

The tax engine is one pure function of a year: given what the household
reported in it and what it gives and carries, it returns the year's returns in
both countries (`Returns.of`), what they refund of the year before, the base
of the next year's instalments, and what each person carries into the next
year (`Input.assess`). This is what the Rust in `taxes` computes
(`RustTaxes.Returned.assess_`).

**What the engine is given** (`Input`): the year; the people, numbered from 0,
each with their facts as the year ends, their date of birth, and what each
country reads of them (`Legal`: whether it taxes them, and their spouse for
its purposes); each account's wrapper, by its number; the household's election
to file jointly; each country's figures for
the year and the wrappers it shelters; the payments dated in the year; each
country's record of each person's realized gains; each person's dispositions,
their US and Canadian gains paired; what each person carries in
(`Carry`); and what was withheld from each toward Canada in the year.

**What it says about a household** (`Input.Describes`): the household gives
the facts, dates of birth, wrappers, elections and tax withheld the input names, and each
country's treatment of the year has the input's figures and shelters and reads
each person as the input says. `Returns.of` reads nothing else of a
treatment, so the claim is made for every treatment that agrees.

**What it returns** (`Assessed`, `Input.assess`): the year's returns; the US
tax of the year before refunded by carrying back (`Returns.refund`); the base
of the next year's US instalments, each return's tax, at 110 percent above
the adjusted gross income §6654(d)(1)(C) sets (`usBase`); the base of
Canada's, each person's net tax owing, or nothing if it and the year before's
were each at most the threshold (`canadaBase`).
-/

@[expose] public section

namespace Merrillfront.Law.Engine

/-! ## What a year's returns set for the next year's payments -/

variable {Person Account : Type}

/-- **The base of the next year's US instalments**: each return's tax, at 110
percent if its adjusted gross income was over §6654(d)(1)(C)'s threshold
(`US.priorYear`). -/
def usBase (r : Returns Person Account) : ℕ :=
  total r.us fun u => US.priorYear u.due u.agi (decide (u.filing = .separate))

/-- **The base of the next year's Canadian instalments**: each person's net tax
owing (`Canada.Carry.owing`), or nothing if it and the year before's, which
they carried in, were each at most the threshold of the year's amounts
`rates` (s. 156.1(2)(b); `Canada.exempt`). -/
def canadaBase [FinEnum Person] (rates : Canada.Rates) (r : Returns Person Account) (carried : Person → Carry) : ℕ :=
  total (FinEnum.toList Person) fun p => (r.canada p).elim 0 fun c =>
    if Canada.exempt rates c.carries.owing (carried p).canada.owing then 0 else c.carries.owing

/-- **What the engine returns for a year**: the returns, what they refund of
the year before's US tax, and the bases of the next year's instalments. -/
structure Assessed (Person : Type) where
  returns : Returns Person ℕ
  refund : ℕ
  usBase : ℕ
  canadaBase : ℕ

/-! ## What the engine is given -/

/-- **What the engine is given for a year**, with the people numbered from 0
and each account named by a number. -/
structure Input where
  year : TaxYear
  people : ℕ
  facts : Fin people → Facts (Fin people) Status
  born : Fin people → Date
  wrapper : ℕ → Wrapper
  /-- The household's election to file a joint US return (§6013(a)). -/
  joint : Bool
  usView : Fin people → Legal (Fin people)
  canadaView : Fin people → Legal (Fin people)
  usShelters : Wrapper → Bool
  canadaShelters : Wrapper → Bool
  usFigures : US.Rates
  canadaRates : Canada.Rates
  paid : List (Payment (Fin people) ℕ Item)
  usGains : Fin people → List (Realized ℕ)
  usCurrencyLoss : Fin people → ℕ
  usCurrencyGain : Fin people → ℕ
  usShortGain : Fin people → ℕ
  usShortLoss : Fin people → ℕ
  canadaGains : Fin people → List (Realized ℕ)
  /-- Each person's dispositions in the year, in the units of the two books. -/
  sales : Fin people → List StockSales.Disposition
  carried : Fin people → Carry
  /-- The investment in each account's contract as the year begins. -/
  investment : ℕ → ℕ
  /-- What was withheld from each person toward Canada in the year. -/
  withheld : Fin people → ℕ

namespace Input

variable (e : Input)

/-- **The input describes a household and the year's law**: the household
gives the facts, dates of birth, wrappers and elections the input names; the
US's treatment of the year has its figures and shelters, and Canada's its
rates and shelters; and each reads each person as the input says. -/
structure Describes (g : Given (Fin e.people) ℕ) (us : TaxTreatment e.year (Fin e.people) Wrapper Status US.Rates)
    (ca : TaxTreatment e.year (Fin e.people) Wrapper Status Canada.Rates) : Prop where
  facts : g.facts = e.facts
  born : g.born = e.born
  wrapper : g.wrapper = e.wrapper
  joint : g.joint = e.joint
  withheld : g.withheld = e.withheld
  currencyLoss : ∀ p, (-g.usCurrency e.year p).toNat = e.usCurrencyLoss p
  currencyGain : ∀ p, (g.usCurrency e.year p).toNat = e.usCurrencyGain p
  shortGain : ∀ p, (g.usShort e.year p).toNat = e.usShortGain p
  shortLoss : ∀ p, (-g.usShort e.year p).toNat = e.usShortLoss p
  usFigures : us.rates = e.usFigures
  canadaRates : ca.rates = e.canadaRates
  usShelters : ∀ a, us.shelters (g.wrapper a) = e.usShelters (g.wrapper a)
  canadaShelters : ∀ a, ca.shelters (g.wrapper a) = e.canadaShelters (g.wrapper a)
  usView : ∀ p, us.view (e.facts p) = e.usView p
  canadaView : ∀ p, ca.view (e.facts p) = e.canadaView p

/-- Once the returns are assembled, their refund and instalment bases
depend only on the returns, rates and prior carry. -/
def settle (rates : Canada.Rates) (r : Returns (Fin e.people) ℕ) : Assessed (Fin e.people) :=
  ⟨r, r.refund, usBase r, canadaBase rates r e.carried⟩

/-- **The year, assessed**: the returns the specification gives for the
household and law the input describes, and what follows from them. -/
def assess (g : Given (Fin e.people) ℕ) (us : TaxTreatment e.year (Fin e.people) Wrapper Status US.Rates)
    (ca : TaxTreatment e.year (Fin e.people) Wrapper Status Canada.Rates) : Assessed (Fin e.people) :=
  e.settle ca.rates (Returns.of g us ca e.paid e.usGains e.canadaGains e.sales e.carried e.investment)

end Input

end Merrillfront.Law.Engine
