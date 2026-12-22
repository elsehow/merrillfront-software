module

public import Merrillfront.Simulator.Ledger.TieBasket
public import Merrillfront.Simulator.Ledger.Execute
public import Merrillfront.Simulator.Step.Rebalance

/-!
# The ledger's order of the taxable account against the specification's basket

In the taxable account an order is the stock sale, the bond sale, the fee, the purchase of the bonds
and the purchase of the stocks (`Execute.Runs`); here the order's plan trades nothing elsewhere. Here it is set
against the specification's all-or-nothing basket (`Household.executeBasket`): the pieces of the two
sales are the basket's sales, paid as the specification pays them; the fee is drawn from the taxable
account; the purchases are the basket's buys. The basket is accepted, and the books it leaves agree
with the ledger in the taxable account after the order.

* Section 1: the pieces as the basket's sales, and their proceeds (`proceeds_paidAs`).
* Section 2: a sale leaves each block of its security or empty (`sellOps_blockSec`), so the two sleeves'
  pieces, the bond sale's read after the stock sale's, are paid together as the basket pays them
  (`paidAs_append`).
* Section 3: the fee and the purchases.
* Section 4: what the basket is told (`OrderIn`) and the order (`order_basket`).

**What the basket theorem assumes beyond the inputs.** The household's register holds no acquisition
(`empty`: the state the month starts from), and no sale of the basket leaves a loss a purchase of it
replaces (`no_wash`): the rule's proved loss check (`BrokerLossCheck.Cleared`: no purchase of the
sold lot's security or of one related to it) is what is to discharge it.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieExecute

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.Posts Merrillfront.Simulator.Ledger.Execute
  Merrillfront.Simulator.Ledger.TieBasket

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} {N : ℕ} {L : Type}
  [DecidableEq J] [DecidableEq P] [DecidableEq Sec]

/-! ## 1. The pieces as the basket's sales -/

/-- The sale a piece is, in the account `a`: its shares out of its slot. -/
def toSell (a : Fin N) (p : Piece) : Sell (Fin N) := ⟨a, p.slot, p.shares⟩

omit [DecidableEq J] in
theorem soldOf_toSell (h : Household J P (Fin N) Sec W Status Item Carry) (a : Fin N) (sec : Sec)
    (l : List Piece) : h.soldOf a sec (l.map (toSell a)) = secShares h.books a sec l := by
  have e : (l.map (toSell a)).filter (fun e => decide (e.account = a ∧ h.sold e = some sec)) =
      (l.filter fun p => decide (blockSec h.books a p.slot = some sec)).map (toSell a) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro p _
    exact decide_eq_decide.mpr (by simp [toSell, Household.sold, blockSec])
  unfold Household.soldOf secShares
  rw [e, List.map_map]
  rfl

/-- **Pieces paid as the basket pays its sales**, their blocks read in the books `b`, in the account
`a`, at the prices `price` and with the charges `charge`: each is paid its part of the order of its
block's security, the order being all the pieces sell of it. -/
def PaidAs (b : Books J P (Fin N) Sec W) (a : Fin N) (price charge : Sec → ℕ) (pieces : List Piece) :
    Prop :=
  ∀ pre p post, pieces = pre ++ p :: post → ∃ sec, blockSec b a p.slot = some sec ∧
    p.proceeds = specPart (price sec) (charge sec) (secShares b a sec pieces) (secShares b a sec pre) p.shares

omit [DecidableEq J] in
/-- **Pieces paid as the basket pays its sales are what it pays them**: the specification's proceeds
of the sales the pieces are, in the household's books, are the pieces' proceeds. -/
theorem proceeds_paidAs (h : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ)
    (charges : Fin N → Sec → ℕ) (a : Fin N) (pieces : List Piece)
    (paid : PaidAs h.books a price (charges a) pieces) :
    h.proceeds price charges (pieces.map (toSell a)) [] (pieces.map (toSell a)) = pieces.map (·.proceeds) := by
  suffices key : ∀ rest pre, pieces = pre ++ rest →
      h.proceeds price charges (pieces.map (toSell a)) (pre.map (toSell a)) (rest.map (toSell a)) =
        rest.map (·.proceeds) from key pieces [] rfl
  intro rest
  induction rest with
  | nil => intro pre _; rfl
  | cons p rest ih =>
    intro pre e
    obtain ⟨sec, hsec, hp⟩ := paid pre p rest e
    have tail := ih (pre ++ [p]) (by simp [e])
    have hs : h.sold (toSell a p) = some sec := hsec
    simp only [List.map_cons, Household.proceeds, List.map_append, List.map_nil] at tail ⊢
    rw [tail]
    congr 1
    have e1 : (toSell a p).account = a := rfl
    have e2 : (toSell a p).shares = p.shares := rfl
    simp only [Household.sale, hs, e1, e2, soldOf_toSell, hp, specPart]

/-! ## 2. The two sleeves' pieces -/

omit [DecidableEq J] in
/-- A sale leaves each block of the security it held, or empty. -/
theorem sell_blockSec {b b' : Books J P (Fin N) Sec W} {acc : Fin N} {slot sh paid : ℕ}
    {ex : J → ℕ → ℕ} {k : J → P → Change} (hs : b.sell acc slot sh paid ex = some (b', k))
    (a : Fin N) (s : ℕ) (sec : Sec) (h' : blockSec b' a s = some sec) : blockSec b a s = some sec := by
  unfold Books.sell at hs
  split at hs
  · cases hs
  · rename_i after taken hsold
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    obtain ⟨taking, ht, rfl⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ hsold
    obtain ⟨held, -, hf, -, -, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ ht
    simp only [blockSec, Holdings.deposit] at h' ⊢
    by_cases ha : a = acc
    · subst ha
      simp only [Function.update_self] at h'
      by_cases hsl : s = slot
      · subst hsl
        have hlt : s < (b.holdings.lots a).length := (List.getElem?_eq_some_iff.mp hf).1
        rw [List.getElem?_set_self hlt] at h'
        rw [hf]
        cases hl : held.less sh with
        | none => simp [hl] at h'
        | some rest =>
          simp only [hl, Option.join_some, Option.map_some, Option.some.injEq] at h'
          rw [← h', Holdings.security_less held sh hl]
          rfl
      · rw [List.getElem?_set_ne (Ne.symm hsl)] at h'
        exact h'
    · rw [Function.update_of_ne ha] at h'
      exact h'

/-- **The pieces of a sale leave each block of the security it held, or empty.** -/
theorem sellOps_blockSec (acc : Fin N) (ex : J → ℕ → ℕ) :
    ∀ (ps : List Piece) (b b' : Books J P (Fin N) Sec W) (k : J → P → Change),
      b.run (sellOps acc ex ps) = some (b', k) →
      ∀ a s sec, blockSec b' a s = some sec → blockSec b a s = some sec
  | [], b, b', k, hr => by
    simp only [sellOps, List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    exact fun _ _ _ h => h
  | p :: ps, b, b', k, hr => by
    simp only [sellOps, List.map_cons, Books.run, Books.step, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hr
    obtain ⟨b1, k1, hs, b2, k2, hr, rfl, -⟩ := hr
    exact fun a s sec h' => sell_blockSec hs a s sec (sellOps_blockSec acc ex ps b1 b2 k2 hr a s sec h')

omit [DecidableEq J] in
theorem secShares_append (b : Books J P (Fin N) Sec W) (a : Fin N) (sec : Sec) (l m : List Piece) :
    secShares b a sec (l ++ m) = secShares b a sec l + secShares b a sec m := by
  simp [secShares, List.filter_append]

omit [DecidableEq J] in
/-- Pieces whose blocks are all of other securities sell none of `sec`. -/
theorem secShares_other (b : Books J P (Fin N) Sec W) (a : Fin N) (sec : Sec) (l : List Piece)
    (other : ∀ p ∈ l, ∃ sec', sec' ≠ sec ∧ blockSec b a p.slot = some sec') : secShares b a sec l = 0 := by
  have : l.filter (fun p => blockSec b a p.slot = some sec) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by
      obtain ⟨s', ne, hb⟩ := other p mem
      simp [hb, ne]
  simp [secShares, this]

omit [DecidableEq J] in
/-- Pieces whose blocks are read alike in two books sell as much of each security in both. -/
theorem secShares_congr {b b1 : Books J P (Fin N) Sec W} (a : Fin N) (sec : Sec) (l : List Piece)
    (mono : ∀ s sec', blockSec b1 a s = some sec' → blockSec b a s = some sec')
    (read : ∀ p ∈ l, ∃ sec', blockSec b1 a p.slot = some sec') : secShares b1 a sec l = secShares b a sec l := by
  have : l.filter (fun p => blockSec b1 a p.slot = some sec) = l.filter (fun p => blockSec b a p.slot = some sec) :=
    List.filter_congr fun p mem => by
      obtain ⟨s', hb⟩ := read p mem
      rw [hb, mono _ _ hb]
  simp only [secShares, this]

omit [DecidableEq J] in
theorem priced_mem {b : Books J P (Fin N) Sec W} {a : Fin N} {q : ℕ} {charge : Sec → ℕ}
    {InS : Sec → Prop} {ps : List Piece} (pp : PiecesPriced b a q charge InS ps) {p : Piece} (mem : p ∈ ps) :
    ∃ sec, InS sec ∧ blockSec b a p.slot = some sec := by
  obtain ⟨s, t, e⟩ := List.append_of_mem mem
  obtain ⟨sec, hin, hb, -⟩ := pp s p t e
  exact ⟨sec, hin, hb⟩

omit [DecidableEq J] in
/-- **The two sleeves' pieces are paid together as the basket pays them.** The stock sale's pieces
priced on the books `b`, the bond sale's on the books `b1` the stock sale leaves, no security of both
sleeves, and the price of each sleeve's securities its quote: all the pieces, read on `b`, are paid
as the basket pays its sales. -/
theorem paidAs_append {b b1 : Books J P (Fin N) Sec W} {a : Fin N} {q0 q1 : ℕ} {charge : Sec → ℕ}
    {In0 In1 : Sec → Prop} {ps0 ps1 : List Piece} (apart : ∀ sec, In0 sec → In1 sec → False)
    (mono : ∀ s sec, blockSec b1 a s = some sec → blockSec b a s = some sec)
    (p0 : PiecesPriced b a q0 charge In0 ps0) (p1 : PiecesPriced b1 a q1 charge In1 ps1) (price : Sec → ℕ)
    (hq0 : ∀ sec, In0 sec → price sec = q0) (hq1 : ∀ sec, In1 sec → price sec = q1) :
    PaidAs b a price charge (ps0 ++ ps1) := by
  have read1 : ∀ l : List Piece, (∀ p ∈ l, p ∈ ps1) → ∀ p ∈ l, ∃ sec', blockSec b1 a p.slot = some sec' := by
    intro l sub p mem
    obtain ⟨s', -, hb⟩ := priced_mem p1 (sub p mem)
    exact ⟨s', hb⟩
  have none0 : ∀ sec, In1 sec → secShares b a sec ps0 = 0 := fun sec hin =>
    secShares_other b a sec ps0 fun p mem => by
      obtain ⟨s', h0, hb⟩ := priced_mem p0 mem
      exact ⟨s', fun e => apart sec (e ▸ h0) hin, hb⟩
  have none1 : ∀ sec, In0 sec → secShares b a sec ps1 = 0 := fun sec hin =>
    secShares_other b a sec ps1 fun p mem => by
      obtain ⟨s', h1, hb⟩ := priced_mem p1 mem
      exact ⟨s', fun e => apart sec hin (e ▸ h1), mono _ _ hb⟩
  have late : ∀ pre p post a', pre = ps0 ++ a' → ps1 = a' ++ p :: post → ∃ sec, blockSec b a p.slot = some sec ∧
      p.proceeds = specPart (price sec) (charge sec) (secShares b a sec (ps0 ++ ps1)) (secShares b a sec pre)
        p.shares := by
    intro pre p post a' hpre hps1
    obtain ⟨sec, hin, hb1, hp⟩ := p1 a' p post hps1
    refine ⟨sec, mono _ _ hb1, ?_⟩
    rw [hp, hq1 sec hin, hpre, secShares_append, secShares_append, none0 sec hin, Nat.zero_add, Nat.zero_add,
      secShares_congr a sec ps1 mono (read1 ps1 fun _ m => m),
      secShares_congr a sec a' mono (read1 a' fun x m => by rw [hps1]; exact List.mem_append_left _ m)]
  intro pre p post e
  rcases List.append_eq_append_iff.mp e with ⟨a', hpre, hps1⟩ | ⟨c', hps0, hpost⟩
  · exact late pre p post a' hpre hps1
  · rcases List.cons_eq_append_iff.mp hpost with ⟨rfl, hps1⟩ | ⟨c'', rfl, hpost'⟩
    · exact late pre p post [] (by simpa using hps0.symm) (by simpa using hps1)
    · obtain ⟨sec, hin, hb, hp⟩ := p0 pre p c'' hps0
      refine ⟨sec, hb, ?_⟩
      rw [hp, hq0 sec hin, secShares_append, none1 sec hin, Nat.add_zero]

/-! ## 3. The fee and the purchases -/

/-- **The fee, drawn from the taxable account alone**: what the ledger withdraws is what the
specification's funding draws, when the taxable account is all the funding order lists. -/
theorem fee_taxable {b b' : Books J P (Fin N) Sec W} {k : J → P → Change} (order : FundingOrder (Fin N))
    (t : Fin N) (fee : ℕ) (hacc : order.accounts = [t]) (hr : b.run [Books.Op.withdraw t fee] = some (b', k)) :
    ∃ (fops : List (Books.Op J P (Fin N) Sec)) (k' : J → P → Change),
      b.fundBy .ordered order fee = (fops, 0) ∧ b.run fops = some (b', k') := by
  have hle : fee ≤ b.holdings.cash t := by
    by_contra hc
    have hn : b.withdraw t fee = none := by
      cases hw : b.withdraw t fee with
      | none => rfl
      | some _ => exact absurd ((Books.withdraw_isSome b t fee).mp (by simp [hw])) hc
    simp [Books.run, Books.step, hn] at hr
  have hs := withdraw_step b t fee hle
  have hb' : b' = withCash b (Function.update b.holdings.cash t (b.holdings.cash t - fee)) := by
    simp only [Books.run, hs, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    exact hr.1.symm
  have hf : b.fundBy .ordered order fee = (if fee = 0 then [] else [Books.Op.withdraw t fee], 0) := by
    simp [Books.fundBy, hacc, Books.fund, Nat.min_eq_left hle]
  by_cases hz : fee = 0
  · subst hz
    refine ⟨[], 0, by simpa using hf, ?_⟩
    rw [hb', withCash_eq_self b _ (by funext j; by_cases hj : j = t <;> simp [hj])]
    rfl
  · exact ⟨[Books.Op.withdraw t fee], k, by simpa [hz] using hf, hr⟩

/-- The basket's purchase of the sleeve `s` an order makes: none for no units, else its units of the
sleeve's security in the taxable account, bearing the order's charge on the sleeve. -/
def buyOf (M : Spec J P Sec W N L) (order : books.ledger.Order) (s : Fin 2) : List (Buy (Fin N) Sec) :=
  if order.buys.val[s.val]!.val = 0 then []
  else [⟨M.taxable, M.sleeve s, order.buys.val[s.val]!.val, order.charges.val[s.val]!.val⟩]

omit [DecidableEq J] in
theorem mem_buyOf {M : Spec J P Sec W N L} {order : books.ledger.Order} {s : Fin 2} {bu : Buy (Fin N) Sec}
    (mem : bu ∈ buyOf M order s) :
    bu.account = M.taxable ∧ bu.security = M.sleeve s ∧ 0 < bu.shares := by
  unfold buyOf at mem
  split at mem
  · cases mem
  · rename_i hz
    simp only [List.mem_singleton] at mem
    subst mem
    exact ⟨rfl, rfl, Nat.pos_of_ne_zero hz⟩

theorem worthV_value {u q w : ℕ} (h : worthV u q = some w) : w = Share.value u q := by
  have e : Share.unit * Share.unit = perCent := by simp [Share.unit, perCent]
  unfold worthV ratioV at h
  split_ifs at h
  injection h with h
  rw [← h, Share.value, Share.cents, e]

omit [DecidableEq J] in
/-- **The basket's purchase of a sleeve runs as the ledger's**: at the sleeve's quote, each country
counting the cost as the lots count it, the specification's entry for the purchase is the ledger's. -/
theorem buyOf_ops (M : Spec J P Sec W N L) (order : books.ledger.Order) (ex : books.ledger.Executed)
    (quote : Array U64 2#usize) (s : Fin 2) (price : Sec → ℕ) (exch : J → ℕ → ℕ) (date : Date)
    (cnt : ℕ → J → ℕ)
    (cost : costV order.buys.val[s.val]!.val (quoteAt quote s.val) order.charges.val[s.val]!.val =
      some ex.bought.val[s.val]!.val)
    (q : price (M.sleeve s) = quoteAt quote s.val) (c : ∀ j x, exch j x = cnt x j) :
    (buyOf M order s).map (fun bu => Books.Op.acquire bu.account bu.security date bu.shares
      (Share.value bu.shares (price bu.security) + bu.charge)
      (fun j => exch j (Share.value bu.shares (price bu.security) + bu.charge))) =
    acquireOps M s date order.buys.val[s.val]!.val ex.bought.val[s.val]!.val (cnt ex.bought.val[s.val]!.val) := by
  unfold buyOf acquireOps
  split_ifs with hz
  · rfl
  · simp only [costV, hz, ite_false, Option.map_eq_some_iff] at cost
    obtain ⟨w, hw, hx⟩ := cost
    have hv : Share.value order.buys.val[s.val]!.val (price (M.sleeve s)) + order.charges.val[s.val]!.val =
        ex.bought.val[s.val]!.val := by rw [q, ← worthV_value hw, hx]
    simp only [List.map_cons, List.map_nil, hv]
    congr 2
    funext j
    exact c j _

/-! ## 4. The order against the basket -/

/-- **What the basket of a taxable order is told, and that it is the order's**: the specification's
basket `a`, at the prices `prices`, the policy `policy`, the plans `plans` and the counting `exchange`,
for the ledger's order `order` at `quote` on the lots `lots`, on the date `date` of the month `month`.
* `on_date`, `dated`: the basket is dated `date`, in the month.
* `sellable`, `buyable`: the policy lets the taxable account sell from any slot and buy each sleeve's
  security; `not_forbidden`: the household forbids neither.
* `no_transfers`: the basket moves no cash between accounts.
* `taxable_pays`: the taxable account is all the basket's funding order lists, after the plans are
  skipped; `fee`: the basket's fee is the order's.
* `buys`: the basket's buys are the order's whole units, the bonds then the stocks, of the sleeves'
  securities in the taxable account, each bearing the order's charge on its sleeve.
* `quoted`: each of a sleeve's securities, and the security a sleeve buys, is priced at the sleeve's
  quote.
* `counted`: each country counts the cents as the lots count them.
* `priced`: each sleeve's picks are priced as `Spec.Priced` says, with the basket's charges. -/
structure OrderIn {year : TaxYear} (M : Spec J P Sec W N L) (lots : L) (quote : Array U64 2#usize)
    (order : books.ledger.Order) (h : Household J P (Fin N) Sec W Status Item Carry)
    (plans : Plans J W) (policy : Permissions (Fin N) Sec) (prices : Date → Sec → ℕ)
    (exchange : Date → J → ℕ → ℕ) (date : Date) (month : Month) (a : Action J (Fin N) Sec Election)
    (_law : Laws J P W Status Rates year) : Prop where
  on_date : a.date = date
  dated : date.toMonth = month
  sellable : ∀ slot, policy.sell M.taxable slot = true
  buyable : ∀ s, policy.buy M.taxable (M.sleeve s) = true
  not_forbidden : ∀ s, h.plan.forbidden (M.sleeve s) = false
  no_transfers : a.transfers = []
  taxable_pays : (h.funding plans a.funding).accounts = [M.taxable]
  fee : a.fee = order.fee.val
  buys : a.buys = buyOf M order 1 ++ buyOf M order 0
  quoted : ∀ (s : Fin 2) sec, (M.InSleeve s sec ∨ sec = M.sleeve s) → prices date sec = quoteAt quote s.val
  counted : ∀ j x, exchange date j x = M.counted lots x j
  priced : ∀ s : Fin 2, M.Priced lots s.val (alloc.vec.Vec.deref order.sales.val[s.val]!) (quoteAt quote s.val)
    (a.charges M.taxable)

/-- **A taxable order against the specification's basket.** The order runs as `Runs` says from the
accounts `A` and the lots `lots` to `A'` and `lots'`, its purchases costing what `ExecuteOk` says; the
household's books agree with the ledger in the taxable account before (`TaxTies`). On the lots' day, there are sales of the
taxable account (the order's pieces) such that any basket of them told as `OrderIn` says, on a
household whose register holds no acquisition, none of whose sales leaves a loss a purchase of it
replaces (what `BrokerLossCheck.Cleared` is to discharge), is accepted; the household after is the
one before with other books and register, and the books agree with the ledger in the taxable account
after the order. -/
theorem order_basket [FinEnum J] {year : TaxYear} (M : Spec J P Sec W N L) (A : alloc.vec.Vec books.postings.Account)
    (lots : L) (quote : Array U64 2#usize) (order : books.ledger.Order)
    (A' : alloc.vec.Vec books.postings.Account) (lots' : L) (ex : books.ledger.Executed)
    (runs : Runs M A lots quote order A' lots' ex)
    (costs : ∀ s < 2, costV order.buys.val[s]!.val (quoteAt quote s) order.charges.val[s]!.val =
      some ex.bought.val[s]!.val)
    (h : Household J P (Fin N) Sec W Status Item Carry) (tie : TaxTies M h.books A lots)
    (exchange : Date → J → ℕ → ℕ) (date : Date) (day : date.days = M.day lots) :
    ∃ sells : List (Sell (Fin N)), (∀ s ∈ sells, s.account = M.taxable) ∧
      ∀ (law : Laws J P W Status Rates year) (identical : J → Sec → Sec → Bool) (month : Month)
        (prices : Date → Sec → ℕ) (policy : Permissions (Fin N) Sec) (plans : Plans J W)
        (a : Action J (Fin N) Sec Election),
        a.sells = sells → OrderIn M lots quote order h plans policy prices exchange date month a law →
        (∀ j, h.register.acquisitions j = []) →
        (∀ sold sales, h.trade law identical a.date (prices a.date) exchange a.sells a.charges [] =
            some (sold, sales) →
          ∀ j, ∀ l ∈ sold.register.losses j, ∀ bu ∈ a.buys,
            (decide (bu.security = l.security) || (h.matching law identical j).identical l.security bu.security) =
              false) →
        ∃ h' ops, h.executeBasket law identical month prices policy plans a exchange = some (h', ops) ∧
          h' = { h with books := h'.books, register := h'.register } ∧ TaxTies M h'.books A' lots' := by
  obtain ⟨ps0, ps1, b1, b2, b3, k1, k2, k3, Amid, lotsMid, hr1, hr2, hr3, hT3, hbuy, hpp0, hpp1⟩ :=
    runs h.books tie (exchange date) date day
  obtain ⟨b4, b5, k4, k5, hr4, hr5, hT5⟩ := hbuy b3 hT3
  refine ⟨(ps0 ++ ps1).map (toSell M.taxable), fun s mem => ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp mem
    rfl
  intro law identical month prices policy plans a hsells hin empty no_wash
  obtain rfl := hin.on_date
  have P0 := hpp0 _ (hin.priced 0)
  have P1 := hpp1 _ (hin.priced 1)
  have mono := sellOps_blockSec M.taxable _ ps0 h.books b1 k1 hr1 M.taxable
  have paid : PaidAs h.books M.taxable (prices a.date) (a.charges M.taxable) (ps0 ++ ps1) :=
    paidAs_append M.apart mono P0 P1 _ (fun sec hs => hin.quoted 0 sec (Or.inl hs))
      (fun sec hs => hin.quoted 1 sec (Or.inl hs))
  have hproc := proceeds_paidAs h (prices a.date) a.charges M.taxable _ paid
  have sales_ran : h.books.run ((a.sells.zip (h.proceeds (prices a.date) a.charges a.sells [] a.sells)).map
      fun p => Books.Op.sell p.1.account p.1.slot p.1.shares p.2 (exchange a.date)) = some (b2, k1 + k2) := by
    rw [hsells, hproc, List.zip_map', List.map_map]
    simpa [sellOps, toSell, Function.comp_def] using run_comp hr1 hr2
  obtain ⟨fops, k3', hfee, hfee_ran⟩ :=
    fee_taxable (h.funding plans a.funding) M.taxable order.fee.val hin.taxable_pays hr3
  have purchases_ran : b3.run (a.buys.map fun bu => Books.Op.acquire bu.account bu.security a.date bu.shares
      (Share.value bu.shares (prices a.date bu.security) + bu.charge)
      (fun j => exchange a.date j (Share.value bu.shares (prices a.date bu.security) + bu.charge))) =
      some (b5, k4 + k5) := by
    rw [hin.buys, List.map_append,
      buyOf_ops M order ex quote 1 (prices a.date) (exchange a.date) a.date (M.counted lots) (costs 1 (by decide))
        (hin.quoted 1 _ (Or.inr rfl)) hin.counted,
      buyOf_ops M order ex quote 0 (prices a.date) (exchange a.date) a.date (M.counted lots) (costs 0 (by decide))
        (hin.quoted 0 _ (Or.inr rfl)) hin.counted]
    exact run_comp hr4 hr5
  have allowed : (⟨a.date, a.sells, a.transfers, a.buys, a.fee, h.funding plans a.funding, a.charges⟩ :
      Rebalance (Fin N) Sec).allowed { policy with transfer := h.routeAllowed policy plans } = true := by
    simp only [Rebalance.allowed, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨fun s mem => ?_, by simp [hin.no_transfers]⟩, fun bu mem => ?_⟩
    · rw [hsells] at mem
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp mem
      exact hin.sellable _
    · rw [hin.buys] at mem
      rcases List.mem_append.mp mem with m | m
      · obtain ⟨ha, hs, -⟩ := mem_buyOf m
        rw [ha, hs]; exact hin.buyable 1
      · obtain ⟨ha, hs, -⟩ := mem_buyOf m
        rw [ha, hs]; exact hin.buyable 0
  have forbidden : (a.buys.any fun bu => h.plan.forbidden bu.security) = false := by
    rw [List.any_eq_false]
    intro bu mem
    rw [hin.buys] at mem
    rcases List.mem_append.mp mem with m | m
    · obtain ⟨-, hs, -⟩ := mem_buyOf m
      rw [hs, hin.not_forbidden]; decide
    · obtain ⟨-, hs, -⟩ := mem_buyOf m
      rw [hs, hin.not_forbidden]; decide
  have pos : ∀ bu ∈ a.buys, 0 < bu.shares := fun bu mem => by
    rw [hin.buys] at mem
    rcases List.mem_append.mp mem with m | m
    · exact (mem_buyOf m).2.2
    · exact (mem_buyOf m).2.2
  obtain ⟨h', ops, hreb, heq⟩ := rebalance_runs h law identical month prices
    { policy with transfer := h.routeAllowed policy plans }
    ⟨a.date, a.sells, a.transfers, a.buys, a.fee, h.funding plans a.funding, a.charges⟩ exchange
    hin.dated allowed hin.no_transfers forbidden pos empty b2 b3 b5 (k1 + k2) k3' (k4 + k5) sales_ran fops
    (by rw [hin.fee]; exact hfee) hfee_ran no_wash purchases_ran
  have hb : h'.books = b5 := by rw [heq]
  refine ⟨h', ops, hreb, ?_, hb ▸ hT5⟩
  rw [hb]
  exact heq

end Merrillfront.Simulator.Ledger.TieExecute
