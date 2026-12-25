module

public import Merrillfront.Program.Domain
public import Merrillfront.Law.Engine.Spec
public import Merrillfront.Law.Canada.AtRate
public import Merrillfront.Law.US.HoldingPeriod
public import Merrillfront.Law.US
public import Merrillfront.Law.Canada
public import Merrillfront.Law.US.Death
public import Merrillfront.Law.US.Paying
public import Merrillfront.Law.Canada.IdenticalProperties
public import Merrillfront.Law.Canada.Paying

/-! # The law of the US and Canada, plugged in

The statutes are in the repository's `Law`. They take each person's payments and gains of a year and give the year's returns
(`Returns.of`). This file reads those payments and gains from the household's history, and says what is due so far. -/

@[expose] public section

namespace Domain.Tax
open Merrillfront (TaxYear TaxTreatment Payment Realized)
open Merrillfront.Law (Returns Wrapper Status Carry)

/-! ## The words the law reads -/

abbrev Person := ℕ
inductive Country | us | canada deriving DecidableEq

inductive Word
  /-- Pay, a dividend, a pension: an item of income, in the statutes' own words. -/
  | received (item : Merrillfront.Law.Item) (who : Person)
  /-- Income tax held back from a payment, -/
  | withheld (country : Country) (year : ℕ) (who : Person)
  /-- and what is held back for the Canada Pension Plan and Employment Insurance. -/
  | premiums (year : ℕ) (who : Person)
  | tax (country : Country) (year : ℕ)
  | buy
  /-- Bought before the history begins, in the month it was bought: what it cost, in each country's cents. -/
  | had (us canada : ℕ)
  /-- A sale, and which purchase it sells: its place in the history. -/
  | sell (purchase : ℕ)
  /-- Money, between accounts. -/
  | move
  /-- To a charity, in cash. -/
  | gave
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
  /-- How many there are: they are 0, 1 and so on. -/
  people : ℕ
  born : Person → Merrillfront.Date
  status : Person → Status
  spouse : Person → Option Person
  joint : Bool
  /-- Who first owned each account. -/
  opener : Account → Person
  wrapper : Account → Wrapper
  /-- The Canadian dollar. -/
  loonie : Asset
  /-- The first tax year of the history, what each person carries into it, the investment in each account's contract then, in US cents,
  and what its instalments are figured on. -/
  first : ℕ
  before : Person → Carry
  investment : Account → ℕ
  lastYear : Country → ℕ
  /-- Each year's, given each year's prices: what a Canadian dollar is worth, and what things cost (`indexed`). -/
  figures : ℕ → (ℕ → Market) → Figures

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

/-- Who inherits: a living spouse. With none, what someone had stays in their name. -/
def heir (before : List Event) (who : Person) : Person :=
  ((f.spouse who).filter fun s => before.all (·.word ≠ .died s)).getD who

/-- Whose an account is, after some events. -/
def owner (events : List Event) (a : Account) : Person :=
  events.zipIdx.foldl (fun who (e, i) => if e.word = .died who then f.heir (events.take i) who else who) (f.opener a)

/-- What an account was worth just before an event, in whole US cents. -/
def worth (before : List Event) (e : Event) (a : Account) : ℕ :=
  (((before.flatMap (·.changes)).filter (·.account = a)).map fun c => c.amount * e.market.sell c.asset).sum.floor.toNat

/-- The payments an event is. Pay that goes straight into an RRSP is income first, and then contributed. Money moved out of a plan is
withdrawn, and money moved into one is contributed. The program refuses three things that this would tax wrongly: pay that goes straight
into any other plan; money moved into an IRA, which the US may let its owner deduct (§ 219); and a move from one plan straight into
another, which is not withdrawn (§§ 402(c), 408(d)(3)). -/
def payments (before : List Event) (e : Event) : List (Payment Person Account Merrillfront.Law.Item) :=
  match e.word, went e, came e with
  | .received item who, _, some c =>
    let all := e.changes.filter (0 < ·.amount)
    let paid := fun (a : Account) (n : ℕ) (flow : Merrillfront.Flow Merrillfront.Law.Item) =>
      (⟨who, day e.month, a, n, flow⟩ : Payment Person Account Merrillfront.Law.Item)
    let whole := (all.map fun (c : Change) => (cents e c).toNat).sum
    match item with
    | .interest _ | .dividends .. => [paid c.account whole (.earned item)]
    | _ => paid c.account whole (.income item) ::
        (all.filter fun (c : Change) => f.wrapper c.account = .rrsp).map fun (c : Change) => paid c.account (cents e c).toNat .contributed
  | .move, some p, some c =>
    let n := (cents e p).toNat
    if (f.wrapper p.account).pension.isSome then
      [⟨f.owner before p.account, day e.month, p.account, n, .withdrawn (worth before e p.account)⟩]
    else if f.wrapper c.account = .ordinary then []
    else [⟨f.owner before c.account, day e.month, c.account, n, .contributed⟩]
  | .gave, some p, _ => [⟨f.owner before p.account, day e.month, p.account, (cents e p).toNat, .given .cash⟩]
  | _, _, _ => []

/-- US cents in whole Canadian ones, that day. -/
def canadian (e : Event) (n : ℤ) : ℤ := (n / e.market.sell f.loonie).floor

/-- What a purchase cost, in each country's cents. -/
def cost (e : Event) : Option (ℤ × ℤ) := match e.word with
  | .buy => some (cents e (went e), f.canadian e (cents e (went e)))
  | .had us canada => some (us, canada)
  | _ => none

/-- Canada knows no lots: all of a person's shares of a security in accounts Canada taxes have one cost, in Canadian dollars, and each
share costs the average (s. 47(1)). These are everyone's shares and their cost after some events. A spouse who lives in Canada
inherits both (s. 70(6)); we assume they do. -/
def pools (x : Asset) (events : List Event) : Person → ℤ × ℤ :=
  (events.foldl (fun ((before, pool) : List Event × (Person → ℤ × ℤ)) e =>
    let pool : Person → ℤ × ℤ := match e.word with
      | .died who => let heir := f.heir before who
        fun p => if heir = who then pool p else if p = heir then pool heir + pool who else if p = who then 0 else pool p
      | _ => e.changes.foldl (fun (pool : Person → ℤ × ℤ) (c : Change) =>
          if c.asset = x ∧ Merrillfront.Law.Canada.pools (f.wrapper c.account) then
            let who := f.owner before c.account
            let (shares, cost) : ℤ × ℤ := pool who
            Function.update pool who
              (shares + c.amount, cost + if 0 < c.amount then ((f.cost e).getD 0).2 else cost * c.amount / shares)
          else pool) pool
    (before ++ [e], pool)) ([], fun _ => 0)).2

/-- A sale: whose it was, when, of which purchase, of what and how many, in which account, whether the US calls the gain long-term, and
the gain in each country's cents. -/
structure Sale where
  who : Person
  month : ℕ
  purchase : ℕ
  asset : Asset
  shares : ℤ
  account : Account
  long : Bool
  us : ℤ
  canada : ℤ

/-- What a purchase cost, for the US: what it was worth when its owner last died, if one has (§ 1014), and then it has been held long
enough (§ 1223(9)). -/
def basis (before : List Event) (purchase : ℕ) (bought : Event) (lot : Change) : ℤ × Bool :=
  let deaths := before.zipIdx.filter fun (e, i) =>
    let who := f.owner (before.take i) lot.account
    purchase < i ∧ e.word = .died who ∧ Merrillfront.Law.US.atDeath (f.status who) ((f.spouse who).map f.status) = .stepUp
  match deaths.getLast? with
  | some (e, _) => (cents e (some lot), true)
  | none => (((f.cost bought).getD 0).1, false)

/-- The US takes the shares' part of what their purchase cost, and Canada their part of the pool. -/
def sale (before : List Event) (e : Event) : Option Sale := do
  let .sell purchase := e.word | none
  let bought ← before[purchase]?
  let sold ← went e
  let lot ← came bought
  let who := f.owner before sold.account
  let (cost, inherited) := f.basis before purchase bought lot
  let (shares, pooled) := f.pools sold.asset before who
  some { who, month := e.month, purchase, asset := sold.asset, shares := -sold.amount, account := sold.account
         long := inherited ∨ Merrillfront.Law.US.classifyHoldingPeriod (day bought.month) (day e.month) = Merrillfront.Law.US.GainCharacter.longTerm
         us := cents e (came e) + sold.amount * cost / lot.amount
         canada := f.canadian e (cents e (came e)) + pooled * sold.amount / shares }

/-- How many of the same thing were bought within a month of a sale, before or after, in any account, besides those it sold. -/
def replaced (h : Household) (s : Sale) : ℤ :=
  ((h.history.zipIdx.filter fun (e, i) => (f.cost e).isSome ∧ i ≠ s.purchase ∧ e.month ≤ s.month + 1 ∧ s.month ≤ e.month + 1).map
    fun (e, _) => ((came e).filter (·.asset = s.asset)).elim 0 (·.amount)).sum

/-- **Every sale so far.** A loss does not count on as many shares as were replaced (§ 1091; s. 54). We do not add it to the cost of
their replacements, as the statutes do, and the same replacements count again for each sale of a lot, so tax comes out too high, not
too low. We count months, and the statutes 30 days: only a sale
and a purchase around the end of February, at the end of January and the start of March, can be close enough and be missed. -/
def sales (h : Household) : List Sale := (h.history.zipIdx.filterMap fun (e, i) => f.sale (h.history.take i) e).map fun s =>
  let counts := fun (gain : ℤ) => if gain < 0 then -(-gain * max 0 (s.shares - f.replaced h s) / s.shares) else gain
  { s with us := counts s.us, canada := counts s.canada }

/-! ## A year -/

/-- A year's prices: those when something last happened in it. -/
def prices (h : Household) (year : ℕ) : Market := (h.history.filter (·.month / 12 = year)).getLast?.elim h.market (·.market)
def dollar (h : Household) (year : ℕ) : ℚ := (prices h year).sell f.loonie

def usLaw {P : Type} (h : Household) (year : ℕ) : TaxTreatment ⟨year⟩ P Wrapper Status Merrillfront.Law.US.Rates :=
  Merrillfront.Law.US.law ⟨year⟩ (f.figures year (prices h)).us

def canadaLaw {P : Type} (h : Household) (year : ℕ) : TaxTreatment ⟨year⟩ P Wrapper Status Merrillfront.Law.Canada.Rates :=
  Merrillfront.Law.Canada.law ⟨year⟩ (f.figures year (prices h)).canada

/-- One of the household. The statutes want a list of everyone they may read of. -/
abbrev Member := Fin f.people
def member? (who : Person) : Option f.Member := if m : who < f.people then some ⟨who, m⟩ else none

/-- **The year's returns**, from what each person carries into the year and the investment in each account's contract. -/
def returns (h : Household) (year : ℕ) (carried : (f.Member → Carry) × (Account → ℕ)) : Returns f.Member Account :=
  let us : TaxTreatment ⟨year⟩ f.Member _ _ _ := f.usLaw h year
  let canada : TaxTreatment ⟨year⟩ f.Member _ _ _ := f.canadaLaw h year
  let died := fun (who : Person) (before : ℕ) => h.history.any fun e => e.word = .died who ∧ e.month / 12 < before
  let sales := (f.sales h).filter (·.month / 12 = year)
  let paid := (h.history.zipIdx.filter (·.1.month / 12 = year)).flatMap fun (e, i) =>
    (f.payments (h.history.take i) e).filterMap fun x => (f.member? x.person).map ({ x with person := · })
  let gain := fun (s : Sale) => (f.dollar h year * s.canada).floor
  let realized := fun (amount : Sale → ℤ) (long : Sale → Bool) (who : f.Member) =>
    (sales.filter fun s => s.who = who.1 ∧ long s).map fun s => (⟨day s.month, s.account, amount s⟩ : Realized Account)
  Returns.of
    { facts := fun p => {
        member := !died p (year + 1), status := f.status p
        spouse := if died p year then none else ((f.spouse p).filter (!died · year)).bind f.member? }
      born := fun p => f.born p, wrapper := f.wrapper, joint := fun _ => f.joint
      usShort := fun _ p => us.taxed f.wrapper (realized (·.us) (!·.long) p) }
    us canada paid (realized (·.us) (·.long)) (realized gain fun _ => true)
    (fun p => (sales.filter (·.who = p.1)).flatMap fun s =>
      let usGain := us.taxed f.wrapper [⟨day s.month, s.account, s.us⟩]
      Merrillfront.Law.StockSales.residual usGain (canada.taxed f.wrapper [⟨day s.month, s.account, gain s⟩])
        (if s.long then usGain else 0))
    carried.1 carried.2

/-- What has gone under a word, in US cents. -/
def held (h : Household) (word : Word) : ℕ := ((h.history.filter (·.word = word)).map fun e => (cents e (went e)).toNat).sum

/-- What each person carries into a year, and the investment in each account's contract, after the returns of every year since the
first. -/
def carried (h : Household) : ℕ → (f.Member → Carry) × (Account → ℕ)
  | 0 => (fun p => f.before p, f.investment)
  | year + 1 =>
    if year < f.first then (fun p => f.before p, f.investment)
    else
      let r := f.returns h year (carried h year)
      (Merrillfront.Law.Engine.carriedOut r fun p => held h (.withheld .canada year p), r.investment)

def returnsOf (h : Household) (year : ℕ) : Returns f.Member Account := f.returns h year (f.carried h year)

/-! ## What is due so far -/

/-- A year's tax, in US cents. Unused US foreign tax is carried back a year, and lowers what is due. -/
def ofYear (h : Household) (year : ℕ) : Country → ℤ
  | .us => ((f.returnsOf h year).us.map (·.due)).sum - (f.returnsOf h year).refund
  | .canada => ((f.returnsOf h year).canada.map (·.due)).sum

/-- What a country's instalments for a year are figured on: the year before's returns. -/
def base (h : Household) (year : ℕ) (country : Country) : ℕ :=
  if year ≤ f.first then f.lastYear country else match country with
  | .us => Merrillfront.Law.Engine.usBase (f.returnsOf h (year - 1))
  | .canada => Merrillfront.Law.Engine.canadaBase (f.figures (year - 1) (prices h)).canada (f.returnsOf h (year - 1))
      (fun p => held h (.withheld .canada (year - 1) p)) (f.carried h (year - 1)).1

def paying : Country → Merrillfront.Paying
  | .us => Merrillfront.Law.US.paying
  | .canada => Merrillfront.Law.Canada.paying

def index (d : Merrillfront.Date) : ℕ := 12 * d.year + (d.month - 1)

/-- **What is due so far toward a year's tax**, besides what is held back from pay. Once the year's returns are due, that is all of it,
and may be below nothing. In an instalment's month it is the instalments so far: their share of the base, or of the tax on the months
before if that is less. The US counts what is held back toward them. In any other month nothing more is due. -/
def due (h : Household) (country : Country) (year : ℕ) : Bill Word :=
  let unit := if country = .us then Asset.dollar else f.loonie
  let paid := h.paid (.tax country year) unit
  let over := index ((paying country).due.on ⟨year⟩) ≤ h.month
  let h := if over then h else { h with history := h.history.filter (·.month < h.month) }
  let worth := if country = .us then 1 else f.dollar h year
  let held : ℤ := ((List.range f.people).map fun p => (held h (.withheld country year p) + if country = .us then 0 else held h (.premiums year p) : ℤ)).sum
  let whole := f.ofYear h year country - held
  let days := (paying country).instalments.map fun (d, r) => (index (d.on ⟨year⟩), r.of (f.base h year country))
  let share : ℤ := ((days.filter (·.1 ≤ h.month)).map (·.2)).sum - if country = .us then held else 0
  ⟨.tax country year, unit,
    if over then (whole / worth).floor
    else if days.any (·.1 = h.month) then max paid (min share (max 0 whole) / worth).floor
    else paid⟩

/-- **The law of the US and Canada**: every year's bill, from the first year to this one. -/
def law : Law Word := fun h =>
  (List.range' f.first (h.month / 12 + 1 - f.first)).flatMap fun year => [f.due h .us year, f.due h .canada year]

end Facts
end Domain.Tax
