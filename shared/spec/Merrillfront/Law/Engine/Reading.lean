module

public import Merrillfront.Law.Engine.Spec
public import Merrillfront.Law.Extracted.Taxes

/-!
# What the Rust tax engine's values mean

Each Rust type of `Extracted/Taxes.lean` read as the specification's, field
for field: amounts as their values, lists as lists, a value per kind, source,
category or filing as a function of it, and people and accounts as their
numbers. Where the specification's type carries a proof (a rate at most 100%,
a fraction over more than nothing, a valid date, a carryover ten or seven
years long, qualified dividends among the dividends), the reading clamps the
Rust value into it. The engine itself checks the rates.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-! ## Reading Rust values -/

/-- A Rust rate, read as at most 100%. -/
def rate (r : U128) : Rate := ⟨min r.val 1000000, Nat.min_le_right _ _⟩

/-- A Rust band. -/
def band (b : taxes.schedule.Band) : Band := ⟨b.width.val, rate b.rate⟩

/-- A Rust schedule. -/
def schedule (s : taxes.schedule.Schedule) : Schedule := ⟨s.bands.val.map band, rate s.top⟩

/-- Every rate of a Rust schedule is at most 100%. -/
def scheduleOk (s : taxes.schedule.Schedule) : Prop := (∀ b ∈ s.bands.val, b.rate.val ≤ 1000000) ∧ s.top.val ≤ 1000000

/-- A Rust list of amounts. -/
def nums (v : alloc.vec.Vec U128) : List ℕ := v.val.map (·.val)

@[simp] theorem length_nums (v : alloc.vec.Vec U128) : (nums v).length = v.length := by simp [nums]

/-- A flat rate, in millionths. -/
theorem Rate.of_eq (r : Rate) (amount : ℕ) : r.of amount = r.millionths * amount / 1000000 := by
  simp [Rate.of, Schedule.tax, Schedule.owed]

@[simp] theorem pct_whole (n : ℕ) (h) : (pct (no_index (OfNat.ofNat n)) h).millionths = (OfNat.ofNat n : ℕ) * 10000 := rfl
grind_pattern pct_whole => (pct (OfNat.ofNat n) h).millionths

@[simp, grind =] theorem pct_decimal (n k : ℕ) (h) :
    (pct (OfScientific.ofScientific n true k) h).millionths = if k ≤ 4 then n * 10 ^ (4 - k) else 1000001 := by
  simp [pct, OfScientific.ofScientific]

/-! ## Kinds, sources and wrappers -/

/-- A Rust kind. -/
def kind : taxes.Kind → Kind
  | .Wages => .wages
  | .Interest => .interest
  | .Dividends => .dividends
  | .Gains => .gains
  | .Pensions => .pensions
  | .Benefits => .benefits

/-- A Rust source. -/
def source : taxes.Source → Source
  | .Us => .us
  | .Canada => .canada
  | .Resourced => .resourced

/-- A Rust wrapper. -/
def wrapper : taxes.Wrapper → Wrapper
  | .Ordinary => .ordinary
  | .Rrsp => .rrsp
  | .Tfsa => .tfsa
  | .Ira => .ira
  | .Plan529 => .plan529
  | .Hsa => .hsa
  | .Elective => .elective
  | .Governmental => .governmental
  | .Roth => .rothIra true false true

/-! ## By source, kind, category and filing -/

/-- A Rust value per source, as a function of the source. -/
def perSource {α β : Type} (f : α → β) (x : taxes.PerSource α) : Source → β
  | .us => f x.us
  | .canada => f x.canada
  | .resourced => f x.resourced

/-- A Rust value per kind of income, as a function of the kind. -/
def perKind {α β : Type} (f : α → β) (x : taxes.PerKind α) : Kind → β
  | .wages => f x.wages
  | .interest => f x.interest
  | .dividends => f x.dividends
  | .gains => f x.gains
  | .pensions => f x.pensions
  | .benefits => f x.benefits

/-- Amounts per source. -/
def amounts (x : taxes.PerSource U128) : Source → ℕ := perSource (·.val) x

/-- A Rust income by kind and source. -/
def income (i : taxes.Income) : Income :=
  ⟨fun
    | .wages => amounts i.wages
    | .interest => amounts i.interest
    | .dividends => amounts i.dividends
    | .gains => amounts i.gains
    | .pensions => amounts i.pensions
    | .benefits => amounts i.benefits⟩

/-- A Rust category. -/
def category : taxes.us.foreign_tax_credit.Category → US.Category
  | .Passive => .passive
  | .General => .general

/-- A Rust value per category, as a function of the category. -/
def perCategory {α β : Type} (f : α → β) (x : taxes.us.foreign_tax_credit.PerCategory α) : US.Category → β
  | .passive => f x.passive
  | .general => f x.general

/-- Amounts per category and source. -/
def baskets (x : taxes.us.foreign_tax_credit.PerCategory (taxes.PerSource U128)) : US.Category → Source → ℕ :=
  perCategory amounts x

/-- A Rust filing. -/
def filing : taxes.us.rates.Filing → US.Filing
  | .Joint => .joint
  | .Separate => .separate
  | .Other => .other

/-- A Rust value per filing, as a function of the filing. -/
def perFiling {α β : Type} (f : α → β) (x : taxes.us.rates.PerFiling α) : US.Filing → β
  | .joint => f x.joint
  | .separate => f x.separate
  | .other => f x.other

/-! ## The US -/

def exemption (e : taxes.us.rates.Exemption) : US.Exemption := ⟨e.amount.val, e.phase_out_from.val⟩

/-- The US's figures. -/
def figures (y : taxes.us.rates.Figures) : US.Rates where
  ordinary := perFiling schedule y.ordinary
  capitalGains := perFiling schedule y.capital_gains
  basicDeduction := perFiling (·.val) y.basic_deduction
  agedDeduction := perFiling (·.val) y.aged_deduction
  senior := y.senior.val
  exemption := perFiling exemption y.exemption
  phaseOut := rate y.phase_out
  minimum := perFiling schedule y.minimum

def plan : taxes.us.retirement.Plan → US.Plan
  | .Employer after => .employer after.val
  | .Governmental => .governmental
  | .Ira after => .ira after.val
  | .Roth qualified => .roth qualified
  | .Canadian value => .canadian value.val
  | .Benefit => .benefit

def distribution (d : taxes.us.retirement.Distribution) : US.Distribution :=
  ⟨plan d.plan, d.amount.val, d.investment.val, d.aged, category d.category, source d.source⟩

/-- Capital losses carried. -/
def losses (l : taxes.us.capital_loss.Losses) : US.Losses := ⟨l.short.val, l.long.val⟩

/-- A return's capital gains and losses. -/
def capital (c : taxes.us.capital_loss.Capital) : US.Capital := ⟨c.long_gain.val, c.short_gain.val, c.short.val, c.long.val⟩

/-- A member's year. Qualified dividends are read as at most the dividends. -/
def received (m : taxes.us.tax_return.Received) : US.Received where
  income := income m.income
  qualified s := min (amounts m.qualified s) ((income m.income).amount .dividends s)
  qualified_le _ := Nat.min_le_right _ _
  distributions := m.distributions.val.map distribution
  benefits := m.benefits.val
  age := m.age.val
  loss := m.loss.val
  carried := losses m.carried
  cash := m.cash.val
  currencyLoss := m.currency_loss.val
  currencyGain := m.currency_gain.val
  abroad := m.abroad
  shortGain := m.short_gain.val
  shortLoss := m.short_loss.val

/-- A member's year needs no clamping. -/
def receivedValid (m : taxes.us.tax_return.Received) : Prop :=
  ∀ s, amounts m.qualified s ≤ amounts m.income.dividends s

def totals (t : taxes.us.tax_return.Totals) : US.Totals :=
  ⟨t.wages.val, t.ordinary.val, t.qualified.val, capital t.capital, t.benefits.val,
    t.investment.val, t.early.val, t.aged.val, baskets t.foreign, baskets t.preferred, t.cash.val,
    t.currency_loss.val, t.foreign_loss.val, t.own_income.val, t.own_gain.val⟩

def owed (o : taxes.us.tax_return.Owed) : US.Owed :=
  ⟨o.regular.val, o.credit.val, o.minimum.val, o.niit.val, o.additional.val⟩

/-- A list read as ten years long: cut to ten, or filled with nothing. -/
def years (n : ℕ) (l : List ℕ) : List ℕ := (l ++ List.replicate n 0).take n

theorem length_years (n : ℕ) (l : List ℕ) : (years n l).length = n := by
  simp [years]

theorem years_eq {n : ℕ} {l : List ℕ} (long : l.length = n) : years n l = l := by
  simp [years, ← long]

/-- Unused foreign tax carried, ten years of it. -/
def carried (c : taxes.us.carryover.Carried) : US.Carried := ⟨years 10 (nums c.left), length_years _ _, c.room.val⟩

def year (y : taxes.us.carryover.Year) : US.Year := ⟨y.limit.val, y.paid.val⟩

def moved (m : taxes.us.carryover.Moved) : US.Moved := ⟨m.unused.val, m.absorbed.val, m.back.val, m.expired.val⟩

/-! ## Canada -/

/-- A fraction, over at least one. -/
def fraction (f : taxes.canada.income_tax.Fraction) : Canada.Fraction := ⟨f.num.val, max f.den.val 1, by omega⟩

def tapered (t : taxes.canada.income_tax.Tapered) : Canada.Tapered := ⟨t.amount.val, t.start.val, rate t.rate⟩

def part (p : taxes.canada.income_tax.Part) : Canada.Part :=
  ⟨schedule p.schedule, p.basic.val, p.basic_cut.val, p.basic_from.val, p.basic_width.val, tapered p.age,
    p.pension.val, p.employment.val, tapered p.reduction, fraction p.other_credit, fraction p.eligible_credit,
    rate p.gift_rate, p.gift_first.val⟩

def payroll (p : taxes.canada.payroll.Payroll) : Canada.Payroll :=
  ⟨p.exemption.val, p.contributory.val, p.additional.val, p.insurable.val, rate p.base, rate p.first, rate p.second,
    rate p.ei⟩

def canadaRates (r : taxes.canada.income_tax.Rates) : Canada.Rates :=
  ⟨r.rrsp_limit.val, part r.federal, part r.province, payroll r.payroll, r.oas_threshold.val, r.minimum_exemption.val,
    r.instalment_threshold.val⟩

def canadaIncome (i : taxes.canada.income_tax.Income) : Canada.Income :=
  ⟨i.employment.val, i.pension.val, i.arrangement.val, i.cpp.val, i.oas.val, i.exempt.val, i.rrsp.val,
    i.rrif.val, i.interest.val, i.eligible.val, i.other.val, i.gains.val, i.losses.val, i.parental_ei.val, i.top_up.val⟩

def canadaReturn (x : taxes.canada.income_tax.Return) : Canada.Return :=
  ⟨canadaIncome x.income, x.aged, x.rrsp_deduction.val, x.foreign.val, x.foreign_tax.val, x.carried.val,
    x.net_capital_losses.val, x.gifts.val, x.death_year⟩

/-- Amounts carried forward `n` years. -/
def forward (n : ℕ) (l : alloc.vec.Vec U128) : Forward n := ⟨years n (nums l), length_years _ _⟩

def forwardMoved (m : taxes.schedule.Moved) : Forward.Moved := ⟨m.used.val, m.expired.val, m.added.val⟩

/-- Every rate of a part is at most 100%, and every fraction over more than
nothing. -/
def partOk (p : taxes.canada.income_tax.Part) : Prop :=
  scheduleOk p.schedule ∧ p.age.rate.val ≤ 1000000 ∧ p.reduction.rate.val ≤ 1000000 ∧ 0 < p.other_credit.den.val ∧
    0 < p.eligible_credit.den.val ∧ p.gift_rate.val ≤ 1000000

def canadaRatesOk (r : taxes.canada.income_tax.Rates) : Prop :=
  partOk r.federal ∧ partOk r.province ∧ r.payroll.base.val ≤ 1000000 ∧ r.payroll.first.val ≤ 1000000 ∧
    r.payroll.second.val ≤ 1000000 ∧ r.payroll.ei.val ≤ 1000000

def figuresOk (y : taxes.us.rates.Figures) : Prop :=
  (∀ f, scheduleOk (perFiling id y.ordinary f) ∧ scheduleOk (perFiling id y.capital_gains f) ∧
    scheduleOk (perFiling id y.minimum f)) ∧ y.phase_out.val ≤ 1000000

/-! ## The treaty -/

def benefit : taxes.treaty.Benefit → CanadaUS.Benefit
  | .Us => .us
  | .Canadian => .canadian

def treatyItem : taxes.treaty.Item → CanadaUS.Item
  | .Wages inUS brief => .wages inUS brief
  | .Interest usPayer => .interest usPayer
  | .Dividends usPayer => .dividends usPayer
  | .Pensions usPlan periodic => .pensions usPlan periodic
  | .Benefits b => .benefits (benefit b)

def included : taxes.treaty.Included → CanadaUS.Included
  | .Exempt => .exempt
  | .SocialSecurity => .socialSecurity
  | .Annuity => .annuity

/-! ## What is reported and given -/

/-- Whether a Rust date is a day. -/
def dateValid (d : taxes.Date) : Prop := 1 ≤ d.month.val ∧ d.month.val ≤ 12 ∧ 1 ≤ d.day.val ∧
  d.day.val ≤ daysIn d.year.val d.month.val

instance (d : taxes.Date) : Decidable (dateValid d) := by unfold dateValid; infer_instance

/-- A Rust date, or the first day of its year if it is no day. -/
def date (d : taxes.Date) : Date :=
  if h : dateValid d then ⟨d.year.val, d.month.val, d.day.val, ⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
  else ⟨d.year.val, 1, 1, by decide, ⟨le_rfl, one_le_daysIn _ _⟩⟩

def program : taxes.Program → Program
  | .SocialSecurity => .socialSecurity
  | .Cpp => .cpp
  | .Oas => .oas

def item : taxes.Item → Item
  | .Wages inUS brief => .wages inUS brief
  | .Interest usPayer => .interest usPayer
  | .Dividends usPayer eligible qualified => .dividends usPayer eligible qualified
  | .Benefits p => .benefits (program p)
  | .UsPension => .usPension
  | .ParentalEi => .parentalEi
  | .QualifyingTopUp => .qualifyingTopUp

def flow : taxes.Flow → Flow Item
  | .Income i => .income (item i)
  | .Earned i => .earned (item i)
  | .Withdrawn worth => .withdrawn worth.val
  | .Contributed => .contributed
  | .Given cash => .given cash

/-- A person among `n`, if there are that many. -/
def person (n : ℕ) (p : Usize) : Option (Fin n) := if h : p.val < n then some ⟨p.val, h⟩ else none

/-- A payment to one of `n` people. -/
def payment (n : ℕ) (x : taxes.Payment) : Option (Payment (Fin n) ℕ Item) :=
  (person n x.person).map fun p => ⟨p, date x.date, x.account.val, x.amount.val, flow x.flow⟩

def realized (r : taxes.Realized) : Realized ℕ := ⟨date r.date, r.account.val, r.gain.val⟩

def status (s : taxes.Status) : Status :=
  ⟨s.us_citizen, s.resident_in_canada⟩

def facts (n : ℕ) (f : taxes.Facts) : Facts (Fin n) Status :=
  ⟨f.member, f.spouse.bind (person n), status f.status⟩

def legal (n : ℕ) (l : taxes.Legal) : Legal (Fin n) := ⟨l.taxes, l.spouse.bind (person n)⟩

/-- The engine's table of what a country shelters, read by wrapper. The engine has one
kind of Roth IRA (`wrapper`), so no other is read here. -/
def shelters (s : taxes.Shelters) : Wrapper → Bool
  | .ordinary => s.ordinary
  | .rrsp => s.rrsp
  | .tfsa => s.tfsa
  | .ira => s.ira
  | .plan529 => s.plan529
  | .hsa => s.hsa
  | .elective => s.elective
  | .governmental => s.governmental
  | .rothIra true false true => s.roth
  | .rothIra _ _ _ => false

/-- An account's wrapper, ordinary past the end. -/
def wrappers (w : alloc.vec.Vec taxes.Wrapper) (a : ℕ) : Wrapper := (w.val.map wrapper).getD a .ordinary

def usCarry (c : taxes.us.year.Carry) : US.Carry := ⟨perCategory (perSource carried) c.foreign, losses c.losses⟩

def canadaCarry (c : taxes.canada.year.Carry) : Canada.Carry :=
  ⟨forward 7 c.minimum, c.rrsp_room.val, c.losses.val, forward 5 c.gifts, c.owing.val⟩

/-- What a person carries. -/
def carry (c : taxes.returns.Carry) : Carry := ⟨usCarry c.us, canadaCarry c.canada⟩

/-- The investment in each account's contract. -/
def invested (v : alloc.vec.Vec U128) (a : ℕ) : ℕ := (nums v).getD a 0

/-! ## The input -/

/-- The Rust input, read: `n` people, the number of its list. -/
def input (x : taxes.returns.Input) : Engine.Input where
  year := ⟨x.year.val⟩
  people := x.people.length
  facts p := facts x.people.length (x.people.val[p.val]'(by simp)).facts
  born p := date (x.people.val[p.val]'(by simp)).born
  wrapper := wrappers x.wrappers
  joint := x.joint
  usView p := legal x.people.length (x.people.val[p.val]'(by simp)).us_view
  canadaView p := legal x.people.length (x.people.val[p.val]'(by simp)).canada_view
  usShelters := shelters x.us_shelters
  canadaShelters := shelters x.canada_shelters
  usFigures := figures x.us_figures
  canadaRates := canadaRates x.canada_rates
  paid := x.paid.val.filterMap (payment x.people.length)
  usCurrencyLoss p := (x.people.val[p.val]'(by simp)).us_currency_loss.val
  usCurrencyGain p := (x.people.val[p.val]'(by simp)).us_currency_gain.val
  usGains p := (x.people.val[p.val]'(by simp)).us_gains.val.map realized
  usShort p := (x.people.val[p.val]'(by simp)).us_short.val.map realized
  canadaGains p := (x.people.val[p.val]'(by simp)).canada_gains.val.map realized
  carried p := carry (x.people.val[p.val]'(by simp)).carried
  investment := invested x.investment
  withheld p := (x.people.val[p.val]'(by simp)).withheld.val

/-! ## The result -/

/-! ### The US's -/

def usMember (x : taxes.us.year.Member) : US.Member := ⟨received x.received, perCategory (perSource carried) x.foreign⟩

/-- Tax paid abroad. -/
def usForeign (x : taxes.Income) : US.Foreign := (income x).amount

def sourced (r : taxes.us.stock_sales.Sourced) : StockSales.Sourced := ⟨amounts r.gain, amounts r.long, r.foreign_loss.val, r.domestic_loss.val⟩

/-- A US return, its people among `n`. -/
def usAssessed (n : ℕ) (r : taxes.us.year.Assessed) : US.Assessed (Fin n) :=
  ⟨r.members.val.filterMap (person n), filing r.filing, owed r.owed, r.agi.val,
    r.carried.val.filterMap fun m => (person n m.1).map (·, perCategory (perSource fun x => (carried x.1, moved x.2)) m.2),
    r.losses.val.filterMap fun m => (person n m.1).map (·, losses m.2)⟩

/-! ### Canada's -/

def canadaMember (x : taxes.canada.year.Member) : Canada.Member :=
  ⟨canadaIncome x.income, income x.arising, x.aged, x.death_year, x.given.val, x.premiums.val, x.withheld.val, canadaCarry x.carried⟩

def canadaForeign (f : taxes.canada.year.Foreign) : Canada.Foreign := ⟨perKind (·.val) f.paid, perKind (·.val) f.most⟩

def canadaAssessed (a : taxes.canada.year.Assessed) : Canada.Assessed :=
  ⟨canadaReturn a.filed, a.federal.val, a.provincial.val, a.recovery.val, a.contributions.val, a.before.val, income a.base,
    perKind (·.val) a.credited, forwardMoved a.minimum, forwardMoved a.gifts, canadaCarry a.carries⟩

/-! ### The year -/

/-- What each of `n` people carries out, by their place in the list; nothing
past its end. -/
def carriedOut (n : ℕ) (cs : alloc.vec.Vec taxes.returns.Carry) (p : Fin n) : Carry :=
  (cs.val.map carry).getD p.val Carry.none

def returns (n : ℕ) (r : taxes.returns.Returns) : Returns (Fin n) ℕ :=
  ⟨r.us.val.map (usAssessed n), fun p => (r.canada.val.map (Option.map canadaAssessed)).getD p.val none, carriedOut n r.carried, invested r.investment⟩

def assessed (n : ℕ) (a : taxes.returns.Assessed) : Engine.Assessed (Fin n) :=
  ⟨returns n a.year, a.refund.val, a.us_base.val, a.canada_base.val⟩

end Merrillfront.Law.RustTaxes
