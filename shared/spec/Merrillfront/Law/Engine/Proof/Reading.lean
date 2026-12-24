module

public import Merrillfront.Law.Engine.Proof.Basic

/-!
# What the Rust tax engine's values mean

Each Rust type of `Extracted/Taxes.lean` read as the specification's, field
for field: amounts as their values, lists as lists, a value per kind, source,
category or filing as a function of it, and people and accounts as their
numbers. Where the specification's type carries a proof (a rate at most 100%,
a fraction over more than nothing, a valid date, a carryover ten or seven
years long, qualified dividends among the dividends), the reading clamps the
Rust value into it; `Valid` says when it need not, and on valid values the
reading loses nothing. The contract's `input` is the reading of a valid input
and `output` the reading of a valid result (`Proof.lean`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

/-- **The bound each piece's lemmas assume of the amounts it is given**: 2⁵⁶
cents. A small input (`Engine.Input.Small`) gives no amount over 2⁵⁰, and
sums of a few dozen of them stay under this; products of two stay under
2¹¹², and a rate in millionths times one under 2⁷⁶, all inside 128 bits. -/
def big : ℕ := 2 ^ 56

/-! ## By source, kind, category and filing -/

/-- A Rust value per source, as a function of the source. -/
def perSource {α β : Type} (f : α → β) (x : taxes.PerSource α) : Source → β
  | .us => f x.us
  | .canada => f x.canada
  | .resourced => f x.resourced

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
def category : taxes.us.Category → US.Category
  | .Passive => .passive
  | .General => .general

/-- A Rust value per category, as a function of the category. -/
def perCategory {α β : Type} (f : α → β) (x : taxes.us.PerCategory α) : US.Category → β
  | .passive => f x.passive
  | .general => f x.general

/-- Amounts per category and source. -/
def baskets (x : taxes.us.PerCategory (taxes.PerSource U128)) : US.Category → Source → ℕ :=
  perCategory amounts x

/-- A Rust filing. -/
def filing : taxes.us.Filing → US.Filing
  | .Joint => .joint
  | .Separate => .separate
  | .Other => .other

/-- A Rust value per filing, as a function of the filing. -/
def perFiling {α β : Type} (f : α → β) (x : taxes.us.PerFiling α) : US.Filing → β
  | .joint => f x.joint
  | .separate => f x.separate
  | .other => f x.other

/-! ## The US -/

def exemption (e : taxes.us.Exemption) : US.Exemption := ⟨e.amount.val, e.phase_out_from.val⟩

def limits (l : taxes.us.Limits) : US.Limits :=
  ⟨l.deferral.val, l.catch_up.val, l.catch_up_at60.val, l.roth_catch_up.val, l.ira.val, l.ira_catch_up.val⟩

/-- The US's figures. -/
def figures (y : taxes.us.Figures) : US.Figures where
  ordinary := perFiling schedule y.ordinary
  capitalGains := perFiling schedule y.capital_gains
  basicDeduction := perFiling (·.val) y.basic_deduction
  agedDeduction := perFiling (·.val) y.aged_deduction
  senior := y.senior.val
  exemption := perFiling exemption y.exemption
  phaseOut := rate y.phase_out
  minimum := perFiling schedule y.minimum
  limits := limits y.limits

def recovery : taxes.us.Recovery → US.Recovery
  | .Ratably after => .ratably after.val
  | .Monthly cost anticipated months => .monthly cost.val anticipated.val months.val

def plan : taxes.us.Plan → US.Plan
  | .Employer r => .employer (recovery r)
  | .Governmental => .governmental
  | .Ira after => .ira after.val
  | .Roth qualified => .roth qualified
  | .Canadian value => .canadian value.val
  | .Benefit => .benefit

def exception : taxes.us.Exception → US.Exception
  | .Aged => .aged
  | .AfterDeath => .afterDeath
  | .SeparatedAt55 => .separatedAt55
  | .Converted => .converted

def distribution (d : taxes.us.Distribution) : US.Distribution :=
  ⟨plan d.plan, d.amount.val, d.investment.val, d.exception.map exception, category d.category, source d.source⟩

def deferring : taxes.us.Deferring → US.Deferring
  | .Elective => .elective
  | .Governmental => .governmental

/-- Capital losses carried. -/
def losses (l : taxes.us.Losses) : US.Losses := ⟨l.short.val, l.long.val⟩

/-- A return's capital gains and losses. -/
def capital (c : taxes.us.Capital) : US.Capital := ⟨c.long_gain.val, c.short_gain.val, c.short.val, c.long.val⟩

/-- A member's year. Qualified dividends are read as at most the dividends, and
the deferrals out of wages from a source as at most those wages, elective
ones first. -/
def received (m : taxes.us.Received) : US.Received where
  income := income m.income
  qualified s := min (amounts m.qualified s) ((income m.income).amount .dividends s)
  qualified_le _ := Nat.min_le_right _ _
  deferred
    | .elective, s => min (amounts m.deferred_elective s) ((income m.income).amount .wages s)
    | .governmental, s => min (amounts m.deferred_governmental s)
        ((income m.income).amount .wages s - min (amounts m.deferred_elective s) ((income m.income).amount .wages s))
  deferred_le s := by
    show min _ _ + min _ _ ≤ _
    have := Nat.min_le_right (amounts m.deferred_elective s) ((income m.income).amount .wages s)
    have := Nat.min_le_right (amounts m.deferred_governmental s)
      ((income m.income).amount .wages s - min (amounts m.deferred_elective s) ((income m.income).amount .wages s))
    omega
  sponsorWages := m.sponsor_wages.val
  distributions := m.distributions.val.map distribution
  benefits := m.benefits.val
  exemptInterest := m.exempt_interest.val
  contribution := m.contribution.val
  age := m.age.val
  loss := m.loss.val
  carried := losses m.carried
  cash := m.cash.val
  currencyLoss := m.currency_loss.val
  currencyGain := m.currency_gain.val
  currencyAbroad := m.currency_abroad
  shortGain := m.short_gain.val
  shortLoss := m.short_loss.val
  gainAt := source m.gain_at

/-- A member's year needs no clamping. -/
def receivedValid (m : taxes.us.Received) : Prop :=
  ∀ s, amounts m.qualified s ≤ amounts m.income.dividends s ∧
    amounts m.deferred_elective s + amounts m.deferred_governmental s ≤ amounts m.income.wages s

def totals (t : taxes.us.Totals) : US.Totals :=
  ⟨t.wages.val, t.ordinary.val, t.qualified.val, capital t.capital, t.benefits.val, t.exempt.val,
    t.contributions.val, t.investment.val, t.early.val, t.aged.val, baskets t.foreign, baskets t.preferred, t.cash.val,
    t.currency_loss.val, t.foreign_loss.val, t.own_income.val, t.own_gain.val⟩

def owed (o : taxes.us.Owed) : US.Owed :=
  ⟨o.regular.val, o.credit.val, o.minimum.val, o.niit.val, o.additional.val⟩

def relief : taxes.us.Relief → US.Relief
  | .Credit => .credit
  | .Deduction => .deduction

/-- A list read as ten years long: cut to ten, or filled with nothing. -/
def years (n : ℕ) (l : List ℕ) : List ℕ := (l ++ List.replicate n 0).take n

theorem length_years (n : ℕ) (l : List ℕ) : (years n l).length = n := by
  simp [years]

theorem years_eq {n : ℕ} {l : List ℕ} (long : l.length = n) : years n l = l := by
  simp [years, ← long]

/-- Unused foreign tax carried, ten years of it. -/
def carried (c : taxes.us.Carried) : US.Carried := ⟨years 10 (nums c.left), length_years _ _, c.room.val⟩

def year (y : taxes.us.Year) : US.Year := ⟨y.limit.val, y.paid.val, relief y.relief⟩

def moved (m : taxes.us.Moved) : US.Moved := ⟨m.unused.val, m.absorbed.val, m.back.val, m.expired.val⟩

/-! ## Canada -/

/-- A fraction, over at least one. -/
def fraction (f : taxes.canada.Fraction) : Canada.Fraction := ⟨f.num.val, max f.den.val 1, by omega⟩

def tapered (t : taxes.canada.Tapered) : Canada.Tapered := ⟨t.amount.val, t.start.val, rate t.rate⟩

def part (p : taxes.canada.Part) : Canada.Part :=
  ⟨schedule p.schedule, p.basic.val, p.basic_cut.val, p.basic_from.val, p.basic_width.val, tapered p.age,
    p.pension.val, p.employment.val, tapered p.reduction, fraction p.other_credit, fraction p.eligible_credit,
    rate p.gift_rate, p.gift_first.val⟩

def payroll (p : taxes.canada.Payroll) : Canada.Payroll :=
  ⟨p.exemption.val, p.contributory.val, p.additional.val, p.insurable.val, rate p.base, rate p.first, rate p.second,
    rate p.ei⟩

def canadaRates (r : taxes.canada.Rates) : Canada.Rates :=
  ⟨r.rrsp_limit.val, part r.federal, part r.province, payroll r.payroll, r.oas_threshold.val, r.minimum_exemption.val,
    r.instalment_threshold.val⟩

def canadaIncome (i : taxes.canada.Income) : Canada.Income :=
  ⟨i.employment.val, i.pension.val, i.arrangement.val, i.cpp.val, i.oas.val, i.social_security.val, i.rrsp.val,
    i.rrif.val, i.interest.val, i.eligible.val, i.other.val, i.gains.val, i.losses.val, i.parental_ei.val, i.top_up.val⟩

/-- A Canadian return, never of a year of departure. -/
def canadaReturn (x : taxes.canada.Return) : Canada.Return :=
  ⟨canadaIncome x.income, x.aged, x.rrsp_deduction.val, x.foreign.val, x.foreign_tax.val, x.carried.val,
    x.net_capital_losses.val, x.gifts.val, x.donated.val, none, x.death_year⟩

/-- Amounts carried forward `n` years. -/
def forward (n : ℕ) (l : alloc.vec.Vec U128) : Forward n := ⟨years n (nums l), length_years _ _⟩

def forwardMoved (m : taxes.schedule.Moved) : Forward.Moved := ⟨m.used.val, m.expired.val, m.added.val⟩

/-- Every rate of a part is at most 100%, and every fraction over more than
nothing. -/
def partOk (p : taxes.canada.Part) : Prop :=
  scheduleOk p.schedule ∧ p.age.rate.val ≤ 1000000 ∧ p.reduction.rate.val ≤ 1000000 ∧ 0 < p.other_credit.den.val ∧
    0 < p.eligible_credit.den.val ∧ p.gift_rate.val ≤ 1000000

def canadaRatesOk (r : taxes.canada.Rates) : Prop :=
  partOk r.federal ∧ partOk r.province ∧ r.payroll.base.val ≤ 1000000 ∧ r.payroll.first.val ≤ 1000000 ∧
    r.payroll.second.val ≤ 1000000 ∧ r.payroll.ei.val ≤ 1000000

def figuresOk (y : taxes.us.Figures) : Prop :=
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
  | .Gains canadaTax => .gains canadaTax.val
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
  | .ParentalEi => .parentalEi
  | .QualifyingTopUp => .qualifyingTopUp

def deferral (d : taxes.Deferral) : Deferral ℕ := ⟨d.plan.val, d.amount.val⟩

def gift : taxes.Gift → Gift
  | .Cash => .cash
  | .Securities gain => .securities gain.val

def flow : taxes.Flow → Flow ℕ Item
  | .Income i d => .income (item i) (d.map deferral)
  | .Earned i => .earned (item i)
  | .Withdrawn worth => .withdrawn worth.val
  | .Contributed => .contributed
  | .Given g => .given (gift g)

/-- A person among `n`, if there are that many. -/
def person (n : ℕ) (p : Usize) : Option (Fin n) := if h : p.val < n then some ⟨p.val, h⟩ else none

/-- A payment to one of `n` people. -/
def payment (n : ℕ) (x : taxes.Payment) : Option (Payment (Fin n) ℕ Item) :=
  (person n x.person).map fun p => ⟨p, date x.date, x.account.val, x.amount.val, flow x.flow⟩

def realized (r : taxes.Realized) : Realized ℕ := ⟨date r.date, r.account.val, r.gain.val⟩

def status (s : taxes.Status) : Status :=
  ⟨s.us_citizen, s.resident_in_canada, s.elects_out_of_rollover, s.elects_us_residence, s.common_law⟩

def facts (n : ℕ) (f : taxes.Facts) : Facts (Fin n) Status :=
  ⟨f.member, f.spouse.bind (person n), status f.status⟩

def legal (n : ℕ) (l : taxes.Legal) : Legal (Fin n) := ⟨l.taxes, l.spouse.bind (person n)⟩

/-- The engine's table of what a country shelters, read by wrapper. The engine has no Roth IRA: every
account it reads is of one of its own wrappers (`wrapper`), so a Roth IRA is never read here. -/
def shelters (s : taxes.Shelters) : Wrapper → Bool
  | .ordinary => s.ordinary
  | .rrsp => s.rrsp
  | .tfsa => s.tfsa
  | .ira => s.ira
  | .plan529 => s.plan529
  | .hsa => s.hsa
  | .elective => s.elective
  | .governmental => s.governmental
  | .rothIra _ _ _ => false

/-- An account's wrapper, ordinary past the end. -/
def wrappers (w : alloc.vec.Vec taxes.Wrapper) (a : ℕ) : Wrapper := (w.val.map wrapper).getD a .ordinary

/-- What a person carries. -/
def carry (c : taxes.returns.Carry) : Carry ℕ where
  foreign := perCategory (perSource carried) c.foreign
  investment a := (nums c.investment).getD a 0
  minimum := forward 7 c.minimum
  rrspRoom := c.rrsp_room.val
  sponsorWages := c.sponsor_wages.val
  owing := c.owing.val
  usLosses := losses c.us_losses
  canadaLosses := c.canada_losses.val
  gifts := forward 5 c.gifts

/-- What a person carries needs no clamping. -/
def carryValid (c : taxes.returns.Carry) : Prop :=
  (∀ k s, (perSource id (perCategory id c.foreign k) s).left.length = 10) ∧ c.minimum.length = 7 ∧
    c.gifts.length = 5

/-- What the household chooses of a person's gifts in Canada. -/
def giftClaim (n : ℕ) (c : taxes.returns.GiftClaim) : Canada.GiftClaim (Fin n) :=
  ⟨c.claimed_by.bind (person n), c.up_to.map (·.val)⟩

/-! ## The input -/

/-- A disposition, as the specification reads it. -/
def disposition (s : taxes.returns.sales.Sale) : StockSales.Disposition where
  us := s.us.val
  canada := s.canada.val
  long := s.long.val
  paidUS := s.paid_us.map (·.val)
  taxableAbroad := s.loss_rule.taxable_abroad
  highestRate := s.loss_rule.highest_rate_ppm.val

/-- What a person's dispositions came to, as the specification reads it. -/
def sourced (r : taxes.returns.sales.Sources) : StockSales.Sourced :=
  ⟨r.canadian_gain.val, r.treaty_gain.val, r.domestic_gain.val,
    r.foreign_loss.val, r.domestic_loss.val, r.estimated.val,
    r.canadian_long.val, r.treaty_long.val, r.domestic_long.val⟩

/-- Nothing sourced. -/
def noneSourced : StockSales.Sourced := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The Rust input, read: `n` people, the number of its list. -/
def input (x : taxes.returns.Input) : Engine.Input where
  year := ⟨x.year.val⟩
  people := x.people.length
  facts p := facts x.people.length (x.people.val[p.val]'(by simp)).facts
  born p := date (x.people.val[p.val]'(by simp)).born
  wrapper := wrappers x.wrappers
  joint := x.joint
  jointBefore := x.joint_before
  claims p := giftClaim x.people.length (x.people.val[p.val]'(by simp)).claim
  usView p := legal x.people.length (x.people.val[p.val]'(by simp)).us_view
  canadaView p := legal x.people.length (x.people.val[p.val]'(by simp)).canada_view
  usShelters := shelters x.us_shelters
  canadaShelters := shelters x.canada_shelters
  usFigures := figures x.us_figures
  canadaRates := canadaRates x.canada_rates
  paid := x.paid.val.filterMap (payment x.people.length)
  usShortGain p := (x.people.val[p.val]'(by simp)).us_short_gain.val
  usShortLoss p := (x.people.val[p.val]'(by simp)).us_short_loss.val
  usCurrencyLoss p := (x.people.val[p.val]'(by simp)).us_currency_loss.val
  usCurrencyGain p := (x.people.val[p.val]'(by simp)).us_currency_gain.val
  usGains p := (x.people.val[p.val]'(by simp)).us_gains.val.map realized
  canadaGains p := (x.people.val[p.val]'(by simp)).canada_gains.val.map realized
  sales p := ((x.sales.val[p.val]?).map fun v => v.val.map disposition).getD []
  carried p := carry (x.people.val[p.val]'(by simp)).carried
  withheld p := (x.people.val[p.val]'(by simp)).withheld.val

/-- **A Rust input that means something**: every rate at most 100% and every
fraction over more than nothing; every date a day; every person a payment or
a spouse or a gift claim names among the people; each carryover ten years long, the
minimum tax's seven and the gifts' five; and every gain more than `i128`'s
least. -/
structure InputValid (x : taxes.returns.Input) : Prop where
  figures : figuresOk x.us_figures
  canada : canadaRatesOk x.canada_rates
  year : True
  born : ∀ p ∈ x.people.val, dateValid p.born
  dates : ∀ y ∈ x.paid.val, dateValid y.date
  payers : ∀ y ∈ x.paid.val, y.person.val < x.people.length
  spouses : ∀ p ∈ x.people.val, (∀ q, p.facts.spouse = some q → q.val < x.people.length) ∧
    (∀ q, p.us_view.spouse = some q → q.val < x.people.length) ∧
    (∀ q, p.canada_view.spouse = some q → q.val < x.people.length)
  gains : ∀ p ∈ x.people.val, ∀ r ∈ p.us_gains.val ++ p.canada_gains.val, dateValid r.date ∧ I128.min < r.gain.val
  carried : ∀ p ∈ x.people.val, carryValid p.carried
  claims : ∀ p ∈ x.people.val, ∀ q, p.claim.claimed_by = some q → q.val < x.people.length

/-! ## The result -/

/-- A US return, its people among `n`. -/
def usReturn (n : ℕ) (r : taxes.returns.UsReturn) : USReturn (Fin n) :=
  ⟨r.members.val.filterMap (person n), filing r.filing,
    r.years.val.filterMap (fun m => (person n m.1).map (·, received m.2)), owed r.owed, r.agi.val,
    r.carried.val.filterMap fun m => (person n m.1).map (·, perCategory (perSource fun x => (carried x.1, moved x.2)) m.2),
    r.losses.val.filterMap fun m => (person n m.1).map (·, losses m.2)⟩

def canadaReturnOf (n : ℕ) (r : taxes.returns.CanadaReturn) : Option (CanadaReturn (Fin n)) :=
  (person n r.person).map fun p =>
    ⟨p, canadaReturn r.filed, r.federal.val, r.provincial.val, r.recovery.val, r.contributions.val,
      (forward 7 r.carried, forwardMoved r.moved), (forward 5 r.gifts, forwardMoved r.gifts_moved)⟩

/-- What each of `n` people carries out, by their place in the list; nothing
past its end. -/
def carriedOut (n : ℕ) (cs : alloc.vec.Vec taxes.returns.Carry) (p : Fin n) : Carry ℕ :=
  (cs.val.map carry).getD p.val Carry.none

def returns (n : ℕ) (r : taxes.returns.Returns) : Returns (Fin n) ℕ :=
  ⟨r.us.val.map (usReturn n), r.canada.val.filterMap (canadaReturnOf n), carriedOut n r.carried,
    fun p => ((r.sources.val[p.val]?).map sourced).getD noneSourced⟩

def assessed (n : ℕ) (a : taxes.returns.Assessed) : Engine.Assessed (Fin n) :=
  ⟨returns n a.year, a.refund.val, a.us_base.val, a.canada_base.val, carriedOut n a.carried⟩

end Merrillfront.Law.RustTaxes
