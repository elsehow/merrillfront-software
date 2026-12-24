module

public import Merrillfront.Program.Domain
public import Merrillfront.Law.Engine.Spec
public import Merrillfront.Law.Canada.Deductions
public import Merrillfront.Law.Canada.AtRate
public import Merrillfront.Law.US.HoldingPeriod
public import Merrillfront.Law.US
public import Merrillfront.Law.Canada

/-! # The law of the US and Canada, plugged in

The statutes are in the repository's `Law`. They take each person's payments and gains of a year and give the year's returns
(`Returns.of`). This file reads those payments and gains from the household's history, and says what is due so far. -/

@[expose] public section

namespace Domain.Tax
open Merrillfront (TaxYear TaxTreatment Payment Realized)
open Merrillfront.Law (Returns Wrapper Status Carry)

/-! ## The words the law reads -/

structure Person where id : ℕ deriving DecidableEq
inductive Country | us | canada deriving DecidableEq

inductive Word
  /-- Pay, a dividend, a pension: an item of income, in the statutes' own words. -/
  | received (item : Merrillfront.Law.Item) (who : Person)
  /-- Tax held back from a payment. -/
  | withheld (country : Country) (year : ℕ) (who : Person)
  | tax (country : Country) (year : ℕ)
  | buy
  /-- A sale, and which purchase it sells: its place in the history. -/
  | sell (purchase : ℕ)
  /-- Between accounts. -/
  | move
  | died (who : Person)
  /-- Whatever else the household does, which the law does not read. -/
  | other (what : ℕ)
  deriving DecidableEq

/-! ## What the law is told besides the history -/

/-- A year's rates in each country. The statutes count in US cents. -/
structure Figures where
  us : Merrillfront.Law.US.Rates
  canada : Merrillfront.Law.Canada.Rates

structure Facts where
  people : List Person
  born : Person → Merrillfront.Date
  status : Person → Status
  spouse : Person → Option Person
  joint : Bool
  /-- Who first owned each account. A spouse inherits. -/
  opener : Account → Person
  wrapper : Account → Wrapper
  /-- The Canadian dollar. -/
  loonie : Asset
  /-- The first tax year of the history, and what each person carries into it. -/
  first : ℕ
  before : Person → Carry Account
  /-- Each year's, given what a Canadian dollar is worth in it. -/
  figures : ℕ → ℚ → Figures

/-! ## Reading the history -/

/-- The first day of a month, counted from the year 0. -/
def day (month : ℕ) : Merrillfront.Date :=
  ⟨month / 12, month % 12 + 1, 1, by omega, le_rfl, by unfold Merrillfront.daysIn; split <;> [split <;> omega; (split <;> omega)]⟩

abbrev Event := Domain.Event Word
abbrev Household := Domain.Household Word

def came (e : Event) : Option Change := e.changes.find? (0 < ·.amount)
def went (e : Event) : Option Change := e.changes.find? (·.amount < 0)

/-- What a change was worth on its day, in whole US cents. -/
def cents (e : Event) (c : Option Change) : ℤ := match c with
  | some c => (|(c.amount : ℚ)| * e.market.sell c.asset).floor
  | none => 0

namespace Facts
variable (f : Facts)

/-- Whose an account is, after some events. -/
def owner (events : List Event) (a : Account) : Person :=
  events.foldl (fun who e => if e.word = .died who then (f.spouse who).getD who else who) (f.opener a)

/-- The payment an event is. Pay that goes straight into an employer's plan is deferred. Money moved out of a plan is withdrawn, and
money moved into one is contributed. -/
def payment (before : List Event) (e : Event) : Option (Payment Person Account Merrillfront.Law.Item) :=
  match e.word, went e, came e with
  | .received item who, _, some c =>
    let n := (cents e c).toNat
    some ⟨who, day e.month, c.account, n, match item with
      | .interest _ | .dividends .. => .earned item
      | _ => .income item ((f.wrapper c.account).deferring.map fun _ => ⟨c.account, n⟩)⟩
  | .move, some p, some c =>
    let n := (cents e p).toNat
    if (f.wrapper p.account).pension.isSome then some ⟨f.owner before p.account, day e.month, p.account, n, .withdrawn n⟩
    else if f.wrapper c.account = .ordinary then none
    else some ⟨f.owner before c.account, day e.month, c.account, n, .contributed⟩
  | _, _, _ => none

/-- US cents in whole Canadian ones, that day. -/
def canadian (e : Event) (n : ℤ) : ℤ := (n / e.market.sell f.loonie).floor

/-- Canada knows no lots: all of a person's shares of a security in ordinary accounts have one cost, in Canadian dollars, and each share
costs the average (s. 47(1)). These are everyone's shares and their cost after some events. A spouse inherits both (s. 70(6)). -/
def pools (x : Asset) (events : List Event) : Person → ℤ × ℤ :=
  (events.foldl (fun ((before, pool) : List Event × (Person → ℤ × ℤ)) e =>
    let pool : Person → ℤ × ℤ := match e.word with
      | .died who => let heir := (f.spouse who).getD who
        fun p => if p = heir ∧ heir ≠ who then pool heir + pool who else if p = who then 0 else pool p
      | _ => e.changes.foldl (fun (pool : Person → ℤ × ℤ) (c : Change) =>
          if c.asset = x ∧ f.wrapper c.account = .ordinary then
            let who := f.owner before c.account
            let (shares, cost) : ℤ × ℤ := pool who
            Function.update pool who
              (shares + c.amount, cost + if 0 < c.amount then f.canadian e (cents e (went e)) else cost * c.amount / shares)
          else pool) pool
    (before ++ [e], pool)) ([], fun _ => 0)).2

/-- A sale: whose it was, when, in which account, whether the US calls the gain long-term, and the gain in each country's cents. -/
structure Sale where
  who : Person
  month : ℕ
  account : Account
  long : Bool
  us : ℤ
  canada : ℤ

/-- What a purchase cost, for the US, and when: what it was worth when its owner died, if they have (§ 1014), and then it has been held
long enough (§ 1223(9)). -/
def basis (h : Household) (purchase place : ℕ) (bought : Event) (lot : Change) : ℤ × Bool :=
  let deaths := (h.history.take place).zipIdx.filter fun (e, i) => purchase < i ∧ e.word = .died (f.owner (h.history.take i) lot.account)
  match deaths.getLast? with
  | some (e, _) => (cents e (some lot), true)
  | none => (cents bought (went bought), false)

/-- The US takes the shares' part of what their purchase cost, and Canada their part of the pool. -/
def sale (h : Household) (place : ℕ) (e : Event) : Option Sale := do
  let .sell purchase := e.word | none
  let bought ← h.history[purchase]?
  let sold ← went e
  let lot ← came bought
  let before := h.history.take place
  let who := f.owner before sold.account
  let (cost, inherited) := f.basis h purchase place bought lot
  let (shares, pooled) := f.pools sold.asset before who
  some { who, month := e.month, account := sold.account
         long := inherited ∨ Merrillfront.Law.US.classifyHoldingPeriod (day bought.month) (day e.month) = Merrillfront.Law.US.GainCharacter.longTerm
         us := cents e (came e) + sold.amount * cost / lot.amount
         canada := f.canadian e (cents e (came e)) + pooled * sold.amount / shares }

/-! ## A year -/

/-- What a Canadian dollar is worth in a year: what it fetched when something last happened in it. -/
def dollar (h : Household) (year : ℕ) : ℚ :=
  ((h.history.filter (·.month / 12 = year)).getLast?.elim h.market (·.market)).sell f.loonie

def usLaw {P : Type} [DecidableEq P] (h : Household) (year : ℕ) : TaxTreatment ⟨year⟩ P Wrapper Status Merrillfront.Law.US.Rates :=
  { Merrillfront.Law.US.y2026.assume ⟨year⟩ "" with rates := (f.figures year (f.dollar h year)).us }

def canadaLaw {P : Type} [DecidableEq P] (h : Household) (year : ℕ) : TaxTreatment ⟨year⟩ P Wrapper Status Merrillfront.Law.Canada.Rates :=
  { Merrillfront.Law.Canada.y2026.assume ⟨year⟩ "" with rates := (f.figures year (f.dollar h year)).canada }

/-- One of the household. The statutes want a list of everyone they may read of. -/
abbrev Member := { who : Person // who ∈ f.people }
instance : FinEnum f.Member := .ofList f.people.attach (List.mem_attach _)
def member? (who : Person) : Option f.Member := if m : who ∈ f.people then some ⟨who, m⟩ else none

/-- **The year's returns**, from what each person carries into the year. -/
def returns (h : Household) (year : ℕ) (carried : f.Member → Carry Account) : Returns f.Member Account :=
  let us : TaxTreatment ⟨year⟩ f.Member _ _ _ := f.usLaw h year
  let canada : TaxTreatment ⟨year⟩ f.Member _ _ _ := f.canadaLaw h year
  let within := fun (e : Event) => e.month / 12 = year
  let died := fun (who : Person) => h.history.any fun e => e.word = .died who ∧ e.month / 12 < year
  let sales := (h.history.zipIdx.filter (within ·.1)).filterMap fun (e, i) => f.sale h i e
  let paid := (h.history.zipIdx.filter (within ·.1)).filterMap fun (e, i) =>
    (f.payment (h.history.take i) e).bind fun x => (f.member? x.person).map ({ x with person := · })
  let gain := fun (s : Sale) => (f.dollar h year * s.canada).floor
  let realized := fun (amount : Sale → ℤ) (long : Sale → Bool) (who : f.Member) =>
    (sales.filter fun s => s.who = who.1 ∧ long s).map fun s => (⟨day s.month, s.account, amount s⟩ : Realized Account)
  Returns.of
    { facts := fun p => { member := !died p, spouse := ((f.spouse p).filter (!died ·)).bind f.member?, status := f.status p }
      born := fun p => f.born p, wrapper := f.wrapper, joint := fun _ => f.joint
      usShort := fun _ p => us.taxed f.wrapper (realized (·.us) (!·.long) p) }
    us canada paid (realized (·.us) (·.long)) (realized gain fun _ => true)
    (fun p => (sales.filter (·.who = p.1)).flatMap fun s =>
      let usGain := us.taxed f.wrapper [⟨day s.month, s.account, s.us⟩]
      Merrillfront.Law.StockSales.residual usGain (canada.taxed f.wrapper [⟨day s.month, s.account, gain s⟩])
        (if s.long then usGain else 0))
    carried

/-- What was held back from a person toward a country in a year, in US cents. -/
def held (h : Household) (country : Country) (year : ℕ) (who : Person) : ℕ :=
  ((h.history.filter (·.word = .withheld country year who)).map fun e => (cents e (went e)).toNat).sum

/-- What each person carries into a year, after the returns of every year since the first. -/
def carried (h : Household) : ℕ → f.Member → Carry Account
  | 0 => fun p => f.before p
  | year + 1 =>
    if year < f.first then fun p => f.before p
    else Merrillfront.Law.Engine.carriedOut (f.returns h year (carried h year)) (held h .canada year ·)

def returnsOf (h : Household) (year : ℕ) : Returns f.Member Account := f.returns h year (f.carried h year)

/-! ## What is due so far -/

/-- A year's tax, in US cents. Unused US foreign tax is carried back a year, and lowers what is due. -/
def ofYear (h : Household) (year : ℕ) : Country → ℤ
  | .us => ((f.returnsOf h year).us.map (·.due)).sum - (f.returnsOf h year).refund
  | .canada => ((f.returnsOf h year).canada.map (·.due)).sum

/-- What a country's instalments for a year are figured on: the year before's returns. -/
def base (h : Household) (year : ℕ) : Country → ℕ
  | .us => Merrillfront.Law.Engine.usBase (f.returnsOf h (year - 1))
  | .canada => Merrillfront.Law.Engine.canadaBase (f.figures (year - 1) (f.dollar h (year - 1))).canada (f.returnsOf h (year - 1))
      (held h .canada (year - 1) ·) (f.carried h (year - 1))

def paying : Country → Merrillfront.Paying
  | .us => Merrillfront.Law.US.paying
  | .canada => Merrillfront.Law.Canada.paying

def index (d : Merrillfront.Date) : ℕ := 12 * d.year + (d.month - 1)

/-- **What is due so far toward a year's tax**, besides what is held back from pay. Once the year's returns are due, that is all of it,
and may be below nothing. On an instalment's day it is the instalments so far: their share of the base, or of the tax so far if that is
less. The US counts what is held back toward them. On any other day nothing more is due. -/
def due (h : Household) (country : Country) (year : ℕ) : Bill Word :=
  let unit := if country = .us then Asset.dollar else f.loonie
  let worth := if country = .us then 1 else f.dollar h year
  let held : ℤ := (f.people.map fun p => (held h country year p : ℤ)).sum
  let whole := f.ofYear h year country - held
  let days := (paying country).instalments.map fun (d, r) => (index (d.on ⟨year⟩), r.of (f.base h year country))
  let share : ℤ := ((days.filter (·.1 ≤ h.month)).map (·.2)).sum - if country = .us then held else 0
  let paid := h.paid (.tax country year) unit
  ⟨.tax country year, unit,
    if index ((paying country).due.on ⟨year⟩) ≤ h.month then (whole / worth).floor
    else if days.any (·.1 = h.month) then max paid (min share (max 0 whole) / worth).floor
    else paid⟩

/-- **The law of the US and Canada**: every year's bill, from the first year to this one. -/
def law : Law Word := fun h =>
  (List.range' f.first (h.month / 12 + 1 - f.first)).flatMap fun year => [f.due h .us year, f.due h .canada year]

end Facts
end Domain.Tax
