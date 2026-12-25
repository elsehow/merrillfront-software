module

public import Merrillfront.Program.Tax
public import Merrillfront.Program.Extracted.Household
public import Merrillfront.Law.Engine.Proof.Reading

/-! # What a Rust household is

A page's household is its history. The Rust one keeps what the history comes to, and `Is f r h` says that `r` is what the history of
`h` comes to, for a law told `f`. Places in the Rust's lists are the page's names, and a place past a list's end holds nothing. -/

@[expose] public section

namespace Domain.Tax.Proof
open Aeneas.Std Merrillfront.Law

/-! ## Reading the Rust's values -/


/-- The dollar is 0, and any other asset one more than its name. -/
def asset : ℕ → Asset
  | 0 => .dollar
  | n + 1 => .other n

def price (n : U128) : ℚ := n.val / 10 ^ 12

def country : household.Country → Country
  | .Us => .us
  | .Canada => .canada

def word : household.Word → Word
  | .Received item who => .received (RustTaxes.item item) who.val
  | .Withheld c year who => .withheld (country c) year.val who.val
  | .Premiums year who => .premiums year.val who.val
  | .Tax c year => .tax (country c) year.val
  | .Buy => .buy
  | .Had us canada => .had us.val canada.val
  | .Sell purchase => .sell purchase.val
  | .Move => .move
  | .Gave => .gave
  | .Died who => .died who.val
  | .Other what => .other what.val

def change (c : household.Change) : Change := ⟨c.account.val, asset c.asset.val, c.amount.val⟩
def changes (l : alloc.vec.Vec household.Change) : List Change := l.val.map change
def bill (b : household.Bill) : Bill Word := ⟨word b.word, asset b.asset.val, b.amount.val⟩
def trade (t : household.Trade) : Trade Word :=
  ⟨word t.word, t.payer.val, asset t.give.val, t.given.val, t.into.val, asset t.take.val, t.taken.val⟩
def decision (d : household.Decision) : Decision Word :=
  ⟨d.trades.val.map trade, d.payer.val, d.spends.val.map fun (w, x, n) => (word w, asset x.val, n.val), d.notes.val.map word⟩

def flow : Merrillfront.Flow ℕ Item → Merrillfront.Flow Account Item
  | .income item d => .income item (d.map fun d => ⟨⟨d.plan⟩, d.amount⟩)
  | .earned item => .earned item
  | .withdrawn worth => .withdrawn worth
  | .contributed => .contributed
  | .given gift => .given gift
def payment (p : taxes.Payment) : Merrillfront.Payment Person Account Item :=
  ⟨p.person.val, RustTaxes.date p.date, p.account.val, p.amount.val, flow (RustTaxes.flow p.flow)⟩
def sale (s : household.Sale) : Facts.Sale :=
  ⟨s.who.val, s.month.val, s.purchase.val, asset s.asset.val, s.shares.val, s.account.val, s.long, s.us.val, s.canada.val⟩

/-- An amount, or nothing. -/
def amount (n : Option U128) : ℕ := (n.map (·.val)).getD 0
/-- An entry of a table. -/
def entry {α : Type} (t : List (alloc.vec.Vec α)) (i j : ℕ) : Option α := t[i]?.bind (·.val[j]?)

/-- Some prices are those of a market, for the assets listed. -/
def Prices (l : alloc.vec.Vec U128) (page : Asset → ℚ) : Prop := ∀ x n, l.val[x]? = some n → page (asset x) = price n

/-- What the Rust is told is what the page is told, for the people and accounts listed. The law's own proof adds the figures, and what
each person carries into the first year. -/
structure Told (g : household.Facts) (f : Facts) : Prop where
  born : ∀ p d, g.born.val[p]? = some d → f.born p = RustTaxes.date d
  status : ∀ p s, g.status.val[p]? = some s → f.status p = RustTaxes.status s
  spouse : ∀ p s, g.spouse.val[p]? = some s → f.spouse p = s.map (·.val)
  joint : f.joint = g.joint
  wrapper : ∀ a w, g.wrapper.val[a]? = some w → f.wrapper a = RustTaxes.wrapper w
  loonie : f.loonie = asset 1
  first : f.first = g.first.val
  lastUs : f.lastYear .us = g.last_year.val[0]!.val
  lastCanada : f.lastYear .canada = g.last_year.val[1]!.val

/-! ## What a history comes to -/

/-- A purchase with something left, and what all of it cost its owner for the US. -/
structure Lot where
  purchase : ℕ
  account : Account
  asset : Asset
  bought : ℤ
  left : ℤ
  cost : ℤ
  inherited : Bool
  month : ℕ

/-- In the order they were bought. -/
def lots (f : Facts) (events : List Event) : List Lot := events.zipIdx.filterMap fun (e, i) => do
  let _ ← f.cost e
  let c ← came e
  let left := c.amount + ((events.filter (·.word = .sell i)).map fun s => ((went s).map (·.amount)).getD 0).sum
  if 0 < left then some ⟨i, c.account, c.asset, c.amount, left, (f.basis events i e c).1, (f.basis events i e c).2, e.month⟩ else none

def lot (l : household.Lot) : Lot :=
  ⟨l.purchase.val, l.account.val, asset l.asset.val, l.bought.val, l.left.val, l.cost.val, l.inherited, l.month.val⟩

/-- Every sale, its gain as if all of it counted. -/
def sold (f : Facts) (events : List Event) : List Facts.Sale := events.zipIdx.filterMap fun (e, i) => f.sale (events.take i) e

/-- How many shares of an asset an event buys. -/
def buys (f : Facts) (x : Asset) (e : Event) : ℤ := if (f.cost e).isSome then ((came e).filter (·.asset = x)).elim 0 (·.amount) else 0

/-- The events of a year, each with what came before it. -/
def during (events : List Event) (year : ℕ) : List (List Event × Event) :=
  (events.zipIdx.filter fun (e, _) => e.month / 12 = year).map fun (e, i) => (events.take i, e)

/-- What a pool holds, and nothing where there is none. -/
def pool (p : Option household.Pool) : ℤ × ℤ := match p with
  | some p => (p.shares.val, p.cost.val)
  | none => 0

def slot : Country → ℕ
  | .us => 0
  | .canada => 1
def unit (f : Facts) : Country → Asset
  | .us => .dollar
  | .canada => f.loonie

/-- The Rust's record `y` is what the law reads of a year. What follows from its returns, `closed`, is for the law's own proof. -/
structure YearIs (f : Facts) (h : Household) (year : ℕ) (y : household.Year) : Prop where
  payments : y.payments.val.map payment = (during h.history year).filterMap fun (before, e) => f.payment before e
  sales : y.sales.val.map (fun s => (sale s, (s.replaced.val : ℤ))) =
    ((sold f h.history).filter (·.month / 12 = year)).map fun s => (s, f.replaced h s)
  held : ∀ c p, Facts.held h (.withheld c year p) = amount (entry y.held.val (slot c) p)
  premiums : ∀ p, Facts.held h (.premiums year p) = amount y.premiums.val[p]?
  paid : ∀ c, h.paid (.tax c year) (unit f c) = y.paid.val[slot c]!.val
  prices : Option.Rel (fun l (e : Event) => Prices l e.market.sell) y.prices (h.history.filter (·.month / 12 = year)).getLast?

/-- A year in which nothing has happened. -/
def blank : household.Year := ⟨.new _, .new _, Array.repeat 2#usize (.new _), .new _, Array.repeat 2#usize 0#i128, none, none⟩

/-- **The Rust household `r` is what the history of `h` comes to.** -/
structure Is (f : Facts) (r : household.Household) (h : Household) : Prop where
  month : h.month = r.month.val
  buy : Prices r.market.buy h.market.buy
  sell : Prices r.market.sell h.market.sell
  past : ∀ e ∈ h.history, e.month ≤ h.month
  events : h.history.length = r.events.val
  owns : ∀ a x, h.owns a (asset x) = amount (entry r.owns.val a x)
  lots : r.lots.val.map lot = lots f h.history
  /-- Nothing is sold before it is bought. -/
  sold : ∀ e ∈ h.history, ∀ i, e.word = .sell i → i < h.history.length
  owner : ∀ a p, r.owner.val[a]? = some p → f.owner h.history a = p.val
  /-- Nobody dies twice. -/
  died : ∀ p m, r.died.val[p]? = some m → (h.history.filter (·.word = .died p)).map (·.month) = (m.map (·.val)).toList
  /-- Money is in no pool. -/
  pools : ∀ p x, 2 ≤ x → f.pools (asset x) h.history p = pool (entry r.pools.val p x)
  bought : ∀ x, ((h.history.filter (·.month = h.month)).map (buys f (asset x))).sum = amount r.bought.val[x]?
  boughtLast : ∀ x, ((h.history.filter (·.month + 1 = h.month)).map (buys f (asset x))).sum = amount r.bought_last.val[x]?
  /-- Nothing has happened in a year not listed. -/
  years : ∀ i, YearIs f h (f.first + i) (r.years.val[i]?.getD blank)
  /-- A dollar is a dollar. -/
  dollar : r.market.buy.val[0]? = some household.SCALE ∧ r.market.sell.val[0]? = some household.SCALE
  /-- Money is in no lot. -/
  shares : ∀ l ∈ r.lots.val, 1 < l.asset.val
  /-- The lots are of shares that are there. -/
  there : ∀ a x, ((r.lots.val.filter fun l => l.account.val = a ∧ l.asset.val = x).map (·.left.val)).sum ≤ amount (entry r.owns.val a x)

end Domain.Tax.Proof
