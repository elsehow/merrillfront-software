module

public import Merrillfront.Household.OneBasketBuys
public import Merrillfront.Household.OneBasketCompanies
public import Merrillfront.Simulator.Funding.CashOrder

/-!
# The household's rule: one basket for one request

What the rule does, in the order a person would carry it out. The numbers are those of
the conditions below and of the files that state them.

1. S2. In a review, or when spare cash is to be invested, each sheltered account's cash buys
   its stock fund until the household's stock is at its target, and its bond fund with the rest.
2. S5. In a review, if stock is then past a trigger of its band, find the least that brings it
   to the nearer destination.
3. S3. The sheltered accounts named for it exchange stock and bonds toward that, each in turn,
   as far as it can.
4. S4. If the taxable account opens short of the cash to keep, the accounts named before it give
   what is missing, each in turn, from cash, then bonds, then stock.
5. S5. What the sheltered accounts left of the shift, the taxable account does. Stock too high:
   sell stock. Too low: use spare cash first, then sell bonds.
6. S7 to S11. Sell the lots nearest their cost first, whole shares, and the first point that is
   enough. A security left with no whole share is sold to its last part of one, if every lot
   of it may be sold.
7. S12. Where stock is of several companies, the band's sale first takes the lots that remove
   most excess for the gain or loss they carry.
8. S12, S14. In a review, sell more of what is above its target while that is within the price,
   to buy the benchmark fund with it; but not when that fund is barred.
9. S15. Leave out once every security of which less than the least order is sold. What the band
    is then short of it sells of the securities that stay, and of one other if they run out.
10. S13. Bring a company that is past its cap back to it, the furthest first. Name one that no
    lot can move.
11. S16. If the account is still short of the cash to keep, set aside what the review's sales
    are to buy of stock.
12. S17. Then sell more bonds, nearest their cost first, to the first point where the booked
    cents, after every charge, cover both. If the bonds run out, sell stock for the cash alone.
13. S19. Spend what was sold for bonds on bonds, and the rest on the benchmark fund. Spare cash
    left buys stock up to the target, and bonds with the rest.
14. S20. Buy the most whole shares that covers, bonds first, never touching the cash to keep.
    A fund that a recent loss bars is not bought: its money stays cash.
15. S21. The accounts named after the taxable one give what is still missing.

S1 (which funds are barred), S6 and S18 (which lots may be sold) are settled before: the request
offers only those lots, and has no quote of a barred fund. S0 and S22: nothing else is traded.

**What a right basket does not promise.** The cash to keep may still not be there: `short` is
above zero when every account named has given all it can. The basket is given all the same, and
the caller is told the cents that are missing (`cash_short_usd` of its measures). So it is with a
company past its cap that no lot can move: the basket is given, and names it.

`one_right` proves that a request has at most one right basket, and `one_basket`
(`HouseholdRuleDecides.lean`) that the translated Rust gives it (`books::decide::decide`), or
says why not: the request is not `Fit`; or the charges on what must be sold come to more than
there is, and then no basket is right; or a figure is too large, or a name is of no account,
which the theorem only reports. `HouseholdRuleExample.lean` works an invented household
through it.

The rule's caller may ask twice: when the loss check refuses the first basket, it asks again
with fewer lots offered. The theorem holds of each request. Which of the two is used is decided
in Rust outside this proof; `never_refused` (`OneBasketHoldBack.lean`) is why there is no third.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice books.companies
open books.decide (Request Shelter Opening Review Cash Purchases Decision Answer)
open books.broker_cash (Charges Quote)
open Merrillfront.BrokerCash.Native (narrow_spec clipped)

namespace Merrillfront.OneBasket

/-- What each place of an order gives, for the account at `i`. -/
def givenBy (places : List Usize) (cents : List ℕ) (i : ℕ) : ℕ :=
  ((places.zip cents).map fun e => if e.1.val = i then e.2 else 0).sum

/-- The accounts `xs` are those that `places` names. -/
def Named (accounts : List Sheltered) (places : List Usize) (xs : List Sheltered) : Prop :=
  places.map (fun k => accounts[k.val]?) = xs.map some

/-- What orders bring, and what is charged on them, in cents. -/
def bring {k : ℕ} (orders : Fin k → Sold) : ℕ := ∑ s, gross (orders s).worth.val
def cost {k : ℕ} (c : Charges) (orders : Fin k → Sold) : ℕ :=
  ∑ s, charge c (orders s).units.val (orders s).worth.val

section Rule

variable (r : Request)

/-- The lots of each sleeve that may be sold, in the order of its walk. -/
abbrev Bond := Fin (alloc.vec.Vec.deref r.bonds).val.length
abbrev Stock := Fin (alloc.vec.Vec.deref r.stocks).val.length
abbrev bond : Bond r → Offer := lotsOf (alloc.vec.Vec.deref r.bonds)
abbrev stock : Stock r → Offer := lotsOf (alloc.vec.Vec.deref r.stocks)

/-- **A request that can be decided**: its settings agree and its lots are in order. -/
structure Fit : Prop where
  unit : 0 < r.unit.val
  band : InOrder r.settings.band
  target : r.settings.target.val ≤ 1000000
  buys : r.terms.buys = r.stock_fund.isSome
  bonds : ∀ a b : Bond r, a < b → Before (bond r a).rank (bond r b).rank
  stocks : ∀ a b : Stock r, a < b → Before (stock r a).rank (stock r b).rank

/-- What the sheltered accounts trade: `bought` with their cash, `exchanged` in turn. -/
structure Sheltering where
  bought : List (U64 × U64)
  stock : ℕ
  sell : ℕ
  buy : ℕ
  exchanged : List U64
  left : ℕ
  after : List Sheltered

/-- The band's shift, one way or the other; the order that fills it; and what the sheltered
accounts moved of it. -/
def Sheltering.whole (s : Sheltering) : ℕ := if 0 < s.sell then s.sell else s.buy
def Sheltering.order (s : Sheltering) (settings : Settings) : List Usize :=
  if 0 < s.sell then settings.sell_stock_order.val else settings.buy_stock_order.val
def Sheltering.moved (s : Sheltering) : ℕ := s.whole - s.left

/-- Account `a` is `c` once it has bought `b` and exchanged `cents`. -/
structure Trades (a : Sheltered) (b : U64 × U64) (sells : Prop) [Decidable sells] (cents : ℕ)
    (c : Sheltered) : Prop where
  cash : c.cash.val + b.1.val + b.2.val = a.cash.val
  stock : c.stock.val + (if sells then cents else 0) =
    a.stock.val + b.1.val + if sells then 0 else cents
  bond : c.bond.val + (if sells then 0 else cents) =
    a.bond.val + b.2.val + if sells then cents else 0
  same : c.withheld = a.withheld ∧ c.buys_stock = a.buys_stock ∧ c.buys_bonds = a.buys_bonds

/-- **The sheltered accounts come first** (steps 1 to 3). -/
structure Shelters (settings : Settings) (accounts : List Sheltered) (household stock : ℕ)
    (review : Bool) (s : Sheltering) : Prop where
  invests : if review = true ∨ settings.invest_cash = true
    then Invests household settings.target.val accounts stock s.bought s.stock
    else s.bought = accounts.map (fun _ => (0#u64, 0#u64)) ∧ s.stock = stock
  shift : if review = true then Shift settings.band household s.stock s.sell s.buy
    else s.sell = 0 ∧ s.buy = 0
  exchanges : Exchanges accounts s.bought (decide (0 < s.sell)) (s.order settings) s.whole
    s.exchanged s.left
  size : s.after.length = accounts.length
  after : ∀ (i : ℕ) (a : Sheltered) (b : U64 × U64) (c : Sheltered), accounts[i]? = some a →
    s.bought[i]? = some b → s.after[i]? = some c →
    Trades a b (0 < s.sell) (givenBy (s.order settings) (s.exchanged.map (·.val)) i) c

/-- What the accounts named first give, the cash then to keep, and the spare cash. -/
structure Opened where
  first : List Turn
  keep : ℕ
  spare : ℕ

/-- **The accounts named first give** what the account opens short of (step 4). -/
structure Opens (settings : Settings) (after : List Sheltered) (cash : ℕ) (o : Opened) :
    Prop where
  first : ∃ xs short, Named after settings.cash_first.val xs ∧
    Gives xs (settings.keep.val - cash) o.first short
  keep : o.keep = settings.keep.val - (o.first.map (·.net.val)).sum
  spare : o.spare = if settings.invest_cash = true then cash - o.keep else 0

/-- What the review does: what the band asks, the bonds sold for it, and the stock sold for
it, with excess, without small orders, with what the band sells instead, and in all; and the companies it cannot bring back. -/
structure Reviewed where
  askStock : ℕ
  askCash : ℕ
  askBonds : ℕ
  bonds : Bond r → ℕ
  band : Stock r → ℕ
  chosen : Stock r → ℕ
  excess : Stock r → ℕ
  enough : Stock r → ℕ
  stocks : Stock r → ℕ
  beyond : ℕ → Bool

/-- What a cent of account `i`'s stock fund, and of the benchmark, is of company `k`; one, of
stock, when `k` is none. -/
def partOf (i : ℕ) : Option ℕ → ℕ
  | none => 1
  | some k => (((r.account_funds.val[i]?.map (·.val)).getD [])[k]?.getD 0#u64).val
def benchmarkOf : Option ℕ → ℕ
  | none => 1
  | some k => target r.companies k

/-- What the household has of company `k`, or of stock, when the review reads it. It had
`before`; the band buys `bought` cents of the benchmark; each sheltered account has traded, and
given of its stock. -/
def stands (s : Sheltering) (o : Opened) (bought before : ℕ) (k : Option ℕ) : ℕ :=
  before + benchmarkOf r k * bought +
      ∑ i ∈ Finset.range r.accounts.val.length,
        partOf r i k * ((s.after[i]?.map (·.stock.val)).getD 0) -
    ∑ i ∈ Finset.range r.accounts.val.length,
      partOf r i k * (((r.accounts.val[i]?.map (·.stock.val)).getD 0) +
        givenBy r.settings.cash_first.val (o.first.map (·.stock.val)) i)

/-- **What the band asks and the review sells** (steps 5 to 10). -/
structure Reviews (s : Sheltering) (o : Opened) (v : Reviewed r) : Prop where
  asks : Asks s.sell s.buy s.moved o.spare (r.stock_fund.isSome = true) v.askStock v.askCash
    v.askBonds
  bonds : SellsDown (bond r) r.unit.val (v.askBonds * cent) v.bonds
  stocks : if r.review = true then ∃ c : Companies,
      c.of = r.companies.of ∧ c.direct = r.companies.direct ∧
      c.benchmark = r.companies.benchmark ∧ c.policy = r.companies.policy ∧
      c.has.val.length = r.companies.has.val.length ∧
      (∀ (k : ℕ) (h h' : U128), r.companies.has.val[k]? = some h → c.has.val[k]? = some h' →
        h'.val = stands r s o (v.askCash + dollars (bond r) v.bonds / cent) h.val (some k)) ∧
      c.stock.val = stands r s o (v.askCash + dollars (bond r) v.bonds / cent)
        r.companies.stock.val none ∧
      Trims (stock r) c r.unit.val r.terms v.askStock v.band v.chosen v.excess v.enough v.stocks
        v.beyond
    else v.band = (fun _ => 0) ∧ v.chosen = (fun _ => 0) ∧ v.excess = (fun _ => 0) ∧
      v.enough = (fun _ => 0) ∧ v.stocks = (fun _ => 0) ∧ v.beyond = fun _ => false

/-- The orders of a run that sells so much of each lot, one a security. -/
def Orders (bonds : Bond r → ℕ) (stocks : Stock r → ℕ)
    (all : Fin r.companies.of.val.length → Sold) : Prop :=
  ∀ s, (all s).units.val = ofSecurity (bond r) s (fun _ => 1) bonds +
      ofSecurity (stock r) s (fun _ => 1) stocks ∧
    (all s).worth.val = ofSecurity (bond r) s (fun a => (bond r a).price.val) bonds +
      ofSecurity (stock r) s (fun a => (stock r a).price.val) stocks

/-- What is set aside, and what is sold of each lot for the cash to keep. -/
structure Raising where
  aside : ℕ
  bonds : Bond r → ℕ
  stocks : Stock r → ℕ

variable {r}

/-- All that is sold of each lot. -/
def Raising.soldBonds (c : Raising r) (v : Reviewed r) : Bond r → ℕ :=
  fun a => v.bonds a + c.bonds a
def Raising.soldStocks (c : Raising r) (v : Reviewed r) : Stock r → ℕ :=
  fun a => v.stocks a + c.stocks a

/-- What the review sold of stock is worth, and what of that is for bonds. -/
def Reviewed.worth (v : Reviewed r) : ℕ := dollars (stock r) v.stocks
def Reviewed.forBonds (v : Reviewed r) : ℕ := min v.worth (v.askStock * cent)

variable (r)

/-- **What is sold for the cash to keep** (steps 11 and 12). -/
structure Keeps (keep : ℕ) (v : Reviewed r) (c : Raising r) : Prop where
  aside : ∃ all, Orders r v.bonds v.stocks all ∧
    c.aside = (if r.cash.val < keep ∧ r.stock_fund.isSome = true
      then OneBasket.aside all r.settings.charges v.forBonds else 0) ∧
    if r.cash.val < keep then
      Raises (leftOf (bond r) v.bonds) all r.settings.charges r.unit.val r.cash.val
        (keep + c.aside) c.bonds
    else c.bonds = fun _ => 0
  stocks : ∃ all, Orders r (c.soldBonds v) v.stocks all ∧
    if r.cash.val < keep ∧ r.cash.val + bring all < keep + cost r.settings.charges all then
      Raises (leftOf (stock r) v.stocks) all r.settings.charges r.unit.val r.cash.val keep
        c.stocks
    else c.stocks = fun _ => 0

/-- **The charges can be paid**: with them and all that is sold booked, `after` is the cash,
and no less than the cash to keep, or than the opening cash when that is lower. -/
structure Pays (keep : ℕ) (v : Reviewed r) (c : Raising r) (after : ℕ) : Prop where
  booked : ∃ all, Orders r (c.soldBonds v) (c.soldStocks v) all ∧
    after + cost r.settings.charges all = r.cash.val + bring all
  enough : min r.cash.val keep ≤ after

/-- What is bought, with what, and what the accounts named last give. -/
structure Bought where
  spend : Spend
  spareStock : ℕ
  spareBonds : ℕ
  bonds : ℕ
  stock : ℕ
  /-- What the purchases leave of the buying power. -/
  over : ℕ
  last : List Turn
  short : ℕ

/-- The household's stock once the review is done. -/
def stockNow (s : Sheltering) (v : Reviewed r) : ℕ :=
  (if 0 < s.sell then s.stock - s.moved else s.stock + s.moved) + v.askCash -
    nearest v.forBonds cent

/-- **What is bought, and what is then still missing** (steps 13 to 15). -/
structure Buys (s : Sheltering) (o : Opened) (v : Reviewed r) (aside after : ℕ) (b : Bought) :
    Prop where
  spare : if v.askCash < o.spare then
      Splits r.household.val (stockNow r s v) r.settings.target.val (o.spare - v.askCash)
        (r.stock_fund.isSome = true) (r.bond_fund.isSome = true) b.spareStock b.spareBonds
    else b.spareStock = 0 ∧ b.spareBonds = 0
  spend : b.spend.stock_sold.val = v.worth ∧ b.spend.bonds_sold.val = dollars (bond r) v.bonds ∧
    b.spend.for_bonds.val = v.askStock ∧ b.spend.cash_to_stock.val = v.askCash + b.spareStock ∧
    b.spend.cash_to_bonds.val = b.spareBonds ∧ b.spend.power.val = after - o.keep ∧
    b.spend.set_aside.val = aside
  buys : Purchased b.spend r.bond_fund r.stock_fund r.settings.charges b.bonds b.stock b.over
  last : ∃ xs, Named s.after r.settings.cash_last.val xs ∧
    Gives xs (o.keep - (after - (b.spend.power.val - b.over))) b.last b.short

/-- **A basket**: the share units sold of each lot; the whole shares bought of each fund; what
each sheltered account buys, exchanges in the band's order and gives; the companies left past
their cap; and the cents of the cash to keep that are still missing. -/
structure Basket where
  soldBonds : Bond r → ℕ
  soldStocks : Stock r → ℕ
  boughtBonds : ℕ
  boughtStock : ℕ
  invested : List (U64 × U64)
  exchanged : List U64
  gaveFirst : List Turn
  gaveLast : List Turn
  beyond : ℕ → Bool
  short : ℕ

/-- The basket of a run. -/
def basket (s : Sheltering) (o : Opened) (v : Reviewed r) (c : Raising r) (b : Bought) :
    Basket r :=
  ⟨c.soldBonds v, c.soldStocks v, b.bonds, b.stock, s.bought, s.exchanged, o.first, b.last,
    v.beyond, b.short⟩

/-- **A right basket**: every step of it is what its conditions say. -/
def Right (x : Basket r) : Prop :=
  ∃ (s : Sheltering) (o : Opened) (v : Reviewed r) (c : Raising r) (after : ℕ) (b : Bought),
    Shelters r.settings r.accounts.val r.household.val r.stock.val r.review s ∧
    Opens r.settings s.after r.cash.val o ∧ Reviews r s o v ∧ Keeps r o.keep v c ∧
    Pays r o.keep v c after ∧ Buys r s o v c.aside after b ∧ x = basket r s o v c b

end Rule

/-! ## One right basket -/

theorem in_turn_size {α β : Type} {step : α → ℕ → β → ℕ → Prop} :
    ∀ {xs : List α} {s : ℕ} {bs : List β} {e : ℕ}, InTurn step xs s bs e → bs.length = xs.length
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, h => h.elim
  | _ :: _, _, [], _, h => h.elim
  | _ :: _, _, _ :: _, _, ⟨_, _, h⟩ => congrArg (· + 1) (in_turn_size h)

private theorem named_unique {l : List Sheltered} {p : List Usize} {xs ys : List Sheltered}
    (h : Named l p xs) (h' : Named l p ys) : xs = ys :=
  List.map_injective_iff.mpr (Option.some_injective _) (h.symm.trans h')

private theorem trades_unique {a : Sheltered} {b : U64 × U64} {sells : Prop} [Decidable sells]
    {n : ℕ} {c d : Sheltered} (h : Trades a b sells n c) (h' : Trades a b sells n d) : c = d := by
  have e1 := h.cash; have e2 := h'.cash
  have e3 := h.stock; have e4 := h'.stock
  have e5 := h.bond; have e6 := h'.bond
  obtain ⟨s1, s2, s3⟩ := h.same
  obtain ⟨t1, t2, t3⟩ := h'.same
  have c1 : c.cash = d.cash := UScalar.eq_of_val_eq (by omega)
  have c2 : c.stock = d.stock := UScalar.eq_of_val_eq (by omega)
  have c3 : c.bond = d.bond := UScalar.eq_of_val_eq (by omega)
  cases c; cases d
  simp_all

theorem shelters_unique {settings : Settings} {accounts : List Sheltered} {household stock : ℕ}
    {review : Bool} {s s' : Sheltering}
    (h : Shelters settings accounts household stock review s)
    (h' : Shelters settings accounts household stock review s') : s = s' := by
  obtain ⟨b, n, x, y, g, l, a⟩ := s
  obtain ⟨b', n', x', y', g', l', a'⟩ := s'
  obtain ⟨i1, i2, i3, i4, i5⟩ := h
  obtain ⟨j1, j2, j3, j4, j5⟩ := h'
  simp only at i1 i2 i4 i5 j1 j2 j4 j5
  have size : b.length = accounts.length := by
    split at i1
    · exact in_turn_size i1
    · rw [i1.1, List.length_map]
  obtain ⟨rfl, rfl⟩ : b = b' ∧ n = n' := by
    split at i1 <;> rename_i c
    · rw [ite_eq_left c] at j1; exact invests_unique i1 j1
    · rw [ite_eq_right c] at j1; exact ⟨i1.1.trans j1.1.symm, i1.2.trans j1.2.symm⟩
  obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by
    split at i2 <;> rename_i c
    · rw [ite_eq_left c] at j2; exact shift_unique i2 j2
    · rw [ite_eq_right c] at j2; exact ⟨i2.1.trans j2.1.symm, i2.2.trans j2.2.symm⟩
  obtain ⟨rfl, rfl⟩ := exchanges_unique i3 j3
  obtain rfl : a = a' := by
    refine List.ext_getElem (i4.trans j4.symm) fun i h1 h2 => ?_
    exact trades_unique
      (i5 i _ _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem h1))
      (j5 i _ _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem h2))
  rfl

theorem opens_unique {settings : Settings} {after : List Sheltered} {cash : ℕ} {o o' : Opened}
    (h : Opens settings after cash o) (h' : Opens settings after cash o') : o = o' := by
  obtain ⟨f, k, s⟩ := o
  obtain ⟨f', k', s'⟩ := o'
  obtain ⟨⟨xs, m, n, g⟩, i2, i3⟩ := h
  obtain ⟨⟨ys, m', n', g'⟩, j2, j3⟩ := h'
  obtain rfl := named_unique n n'
  obtain ⟨rfl, -⟩ := gives_unique g g'
  obtain rfl : k = k' := i2.trans j2.symm
  obtain rfl : s = s' := i3.trans j3.symm
  rfl

variable {r : Request}

/-- What is left of lots in the order of a walk is in that order. -/
private theorem left_up {n : ℕ} {o : Fin n → Offer} (sold : Fin n → ℕ)
    (up : ∀ a b, a < b → Before (o a).rank (o b).rank) :
    ∀ a b, a < b → Before (leftOf o sold a).rank (leftOf o sold b).rank := up

private theorem same_list {l l' : List U128} (P : ℕ → U128 → ℕ) {base : List U128}
    (s : l.length = base.length) (s' : l'.length = base.length)
    (h : ∀ (k : ℕ) (b x : U128), base[k]? = some b → l[k]? = some x → x.val = P k b)
    (h' : ∀ (k : ℕ) (b x : U128), base[k]? = some b → l'[k]? = some x → x.val = P k b) :
    l = l' := by
  refine List.ext_getElem (s.trans s'.symm) fun i h1 h2 => ?_
  have hb := List.getElem?_eq_getElem (l := base) (i := i) (by omega)
  exact UScalar.eq_of_val_eq ((h i _ _ hb (List.getElem?_eq_getElem h1)).trans
    (h' i _ _ hb (List.getElem?_eq_getElem h2)).symm)

theorem reviews_unique (fit : Fit r) {s : Sheltering} {o : Opened} {v v' : Reviewed r}
    (h : Reviews r s o v) (h' : Reviews r s o v') : v = v' := by
  obtain ⟨a1, a2, a3, b, w, x, e, f, k, y⟩ := v
  obtain ⟨a1', a2', a3', b', w', x', e', f', k', y'⟩ := v'
  obtain ⟨i1, i2, i3⟩ := h
  obtain ⟨j1, j2, j3⟩ := h'
  simp only at i1 i2 i3 j1 j2 j3
  obtain ⟨rfl, rfl, rfl⟩ := asks_unique i1 j1
  obtain rfl := sells_unique fit.bonds i2 j2
  split at i3 <;> rename_i c
  · rw [ite_eq_left c] at j3
    obtain ⟨c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := i3
    obtain ⟨d, g1, g2, g3, g4, g5, g6, g7, g8⟩ := j3
    have has : c.has.val = d.has.val := same_list
      (fun k h => stands r s o (a2 + dollars (bond r) b / cent) h.val (some k)) h5 g5 h6 g6
    have has := alloc.vec.Vec.eq_iff _ _ |>.mpr has
    have stock_ : c.stock = d.stock := UScalar.eq_of_val_eq (h7.trans g7.symm)
    obtain rfl : c = d := by cases c; cases d; simp_all
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := trims_unique fit.stocks h8 g8
    rfl
  · rw [ite_eq_right c] at j3
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := i3
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := j3
    rfl

theorem orders_unique {b : Bond r → ℕ} {s : Stock r → ℕ}
    {a a' : Fin r.companies.of.val.length → Sold} (h : Orders r b s a) (h' : Orders r b s a') :
    a = a' := by
  funext k
  have u := UScalar.eq_of_val_eq ((h k).1.trans (h' k).1.symm)
  have w := UScalar.eq_of_val_eq ((h k).2.trans (h' k).2.symm)
  cases e : a k; cases e' : a' k
  simp_all

theorem keeps_unique (fit : Fit r) {keep : ℕ} {v : Reviewed r} {c c' : Raising r}
    (h : Keeps r keep v c) (h' : Keeps r keep v c') : c = c' := by
  obtain ⟨a, b, s⟩ := c
  obtain ⟨a', b', s'⟩ := c'
  obtain ⟨⟨o1, i1, i2, i3⟩, ⟨o2, i4, i5⟩⟩ := h
  obtain ⟨⟨o1', j1, j2, j3⟩, ⟨o2', j4, j5⟩⟩ := h'
  simp only at i2 i3 i5 j2 j3 j5
  obtain rfl := orders_unique i1 j1
  obtain rfl : a = a' := i2.trans j2.symm
  obtain rfl : b = b' := by
    split at i3 <;> rename_i c
    · rw [ite_eq_left c] at j3; exact sells_unique (left_up _ fit.bonds) i3 j3
    · rw [ite_eq_right c] at j3; exact i3.trans j3.symm
  obtain rfl := orders_unique i4 j4
  obtain rfl : s = s' := by
    split at i5 <;> rename_i c
    · rw [ite_eq_left c] at j5; exact sells_unique (left_up _ fit.stocks) i5 j5
    · rw [ite_eq_right c] at j5; exact i5.trans j5.symm
  rfl

theorem pays_unique {keep : ℕ} {v : Reviewed r} {c : Raising r} {a a' : ℕ}
    (h : Pays r keep v c a) (h' : Pays r keep v c a') : a = a' := by
  obtain ⟨all, i1, i2⟩ := h.booked
  obtain ⟨all', j1, j2⟩ := h'.booked
  obtain rfl := orders_unique i1 j1
  omega

theorem buys_unique {s : Sheltering} {o : Opened} {v : Reviewed r} {aside after : ℕ}
    {b b' : Bought} (h : Buys r s o v aside after b) (h' : Buys r s o v aside after b') :
    b = b' := by
  obtain ⟨p, a1, a2, n, k, l, t, m⟩ := b
  obtain ⟨p', a1', a2', n', k', l', t', m'⟩ := b'
  obtain ⟨i1, ⟨e1, e2, e3, e4, e5, e6, e7⟩, i3, xs, i4, i5⟩ := h
  obtain ⟨j1, ⟨f1, f2, f3, f4, f5, f6, f7⟩, j3, ys, j4, j5⟩ := h'
  simp only at i1 j1 e4 e5 f4 f5 i5 j5
  obtain ⟨rfl, rfl⟩ : a1 = a1' ∧ a2 = a2' := by
    split at i1 <;> rename_i c
    · rw [ite_eq_left c] at j1; exact splits_unique i1 j1
    · rw [ite_eq_right c] at j1; exact ⟨i1.1.trans j1.1.symm, i1.2.trans j1.2.symm⟩
  obtain rfl : p = p' := by
    have := UScalar.eq_of_val_eq (e1.trans f1.symm)
    have := UScalar.eq_of_val_eq (e2.trans f2.symm)
    have := UScalar.eq_of_val_eq (e3.trans f3.symm)
    have := UScalar.eq_of_val_eq (e4.trans f4.symm)
    have := UScalar.eq_of_val_eq (e5.trans f5.symm)
    have := UScalar.eq_of_val_eq (e6.trans f6.symm)
    have := UScalar.eq_of_val_eq (e7.trans f7.symm)
    cases p; cases p'
    simp_all
  obtain ⟨rfl, rfl, rfl⟩ := purchased_unique i3 j3
  obtain rfl := named_unique i4 j4
  obtain ⟨rfl, rfl⟩ := gives_unique i5 j5
  rfl

/-- **A request has at most one right basket.** -/
theorem one_right (fit : Fit r) {x y : Basket r} (hx : Right r x) (hy : Right r y) : x = y := by
  obtain ⟨s, o, v, c, a, b, h1, h2, h3, h4, h5, h6, rfl⟩ := hx
  obtain ⟨s', o', v', c', a', b', g1, g2, g3, g4, g5, g6, rfl⟩ := hy
  obtain rfl := shelters_unique h1 g1
  obtain rfl := opens_unique h2 g2
  obtain rfl := reviews_unique fit h3 g3
  obtain rfl := keeps_unique fit h4 g4
  obtain rfl := pays_unique h5 g5
  obtain rfl := buys_unique h6 g6
  rfl

end Merrillfront.OneBasket
