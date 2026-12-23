module

public import Merrillfront.Simulator.Ledger.TieExecute
public import Merrillfront.Simulator.Ledger.TieShelterAll

/-!
# The ledger's whole order against the specification's basket

An order carried out trades the sheltered accounts' sleeves by its plan, then sells the taxable
account's sleeves by its lists, pays its fee and buys the taxable account's whole units. The
specification's all-or-nothing basket sells first, then pays the fee, then buys. Here the two are set
side by side: the basket's sales are the sheltered sales, out of the blocks of the security each
account holds of each sleeve, then the taxable pieces; its buys are the sheltered purchases, then the
taxable ones.

The order is accepted as a basket, and the books it leaves agree with the ledger after the order in
every account (`order_basket`).

* Section 1: the taxable account's entries leave every other account's blocks and cash (`Kept`).
* Section 2: what the plan sold of a sheltered sleeve is what the units are worth (`sold_paid`); what
  it bought cost what the units are worth (`bought_spent`), while a quote is less than a cent a fine
  unit of a share.
* Section 3: the sheltered accounts the plan reaches, their purchases as the basket's
  (`shelterBuys`), and what is told of them (`ShelterStart`, `ShelterAllowed`).
* Section 4: the order's sales: the sheltered ones (`shelterOf`), named, and the taxable ones, bounded
  by the lots' `Spec.Picked` (`TaxableSales`).
* Section 5: the whole order (`order_basket`).

**What the order theorem assumes beyond the inputs.** The household's register holds no acquisition
(the state the month starts from), and no sale of the basket leaves a loss a purchase of it, sheltered
or taxable, replaces (`no_wash`): the rule's proved loss check (`BrokerLossCheck.Cleared`, which reads
the sheltered purchases too) is what is to discharge it.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieOrder

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.Posts Merrillfront.Simulator.Ledger.Execute
  Merrillfront.Simulator.Ledger.TieBasket Merrillfront.Simulator.Ledger.TieExecute
  Merrillfront.Simulator.Ledger.TieShelter Merrillfront.Simulator.Ledger.TieShelterAll

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} {N : ℕ} {L : Type}
  [DecidableEq J] [DecidableEq P] [DecidableEq Sec]

/-! ## 1. Entries of one account keep the others -/

/-- The books `b'` keep every account but `a`, its blocks and its cash, and the wrappers and the
pooling. -/
def Kept (a : Fin N) (b b' : Books J P (Fin N) Sec W) : Prop :=
  b'.holdings.wrapper = b.holdings.wrapper ∧ b'.pools = b.pools ∧
  ∀ a', a' ≠ a → b'.holdings.lots a' = b.holdings.lots a' ∧ b'.holdings.cash a' = b.holdings.cash a'

omit [DecidableEq J] in
theorem Kept.refl (a : Fin N) (b : Books J P (Fin N) Sec W) : Kept a b b := ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

omit [DecidableEq J] in
theorem Kept.trans {a : Fin N} {b b1 b2 : Books J P (Fin N) Sec W} (h1 : Kept a b b1) (h2 : Kept a b1 b2) :
    Kept a b b2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun a' ne =>
    ⟨(h2.2.2 a' ne).1.trans (h1.2.2 a' ne).1, (h2.2.2 a' ne).2.trans (h1.2.2 a' ne).2⟩⟩

omit [DecidableEq J] in
/-- A sale out of an account keeps the others. -/
theorem sell_kept {b b' : Books J P (Fin N) Sec W} {a : Fin N} {slot sh paid : ℕ} {ex : J → ℕ → ℕ}
    {k : J → P → Change} (hs : b.sell a slot sh paid ex = some (b', k)) : Kept a b b' := by
  obtain ⟨taking, taken, took, hh, hp, -⟩ := sell_facts hs
  obtain ⟨held, -, -, -, -, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
  refine ⟨by rw [hh]; rfl, hp, fun a' ne => ?_⟩
  rw [hh]
  simp [Holdings.deposit, Function.update_of_ne ne]

/-- **The pieces of a sale out of an account keep the others.** -/
theorem sellOps_kept (a : Fin N) (ex : J → ℕ → ℕ) :
    ∀ (ps : List Piece) (b b' : Books J P (Fin N) Sec W) (k : J → P → Change),
      b.run (sellOps a ex ps) = some (b', k) → Kept a b b'
  | [], b, b', k, hr => by
    simp only [sellOps, List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    exact Kept.refl a b
  | p :: ps, b, b', k, hr => by
    simp only [sellOps, List.map_cons, Books.run, Books.step, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hr
    obtain ⟨b1, k1, hs, b2, k2, hr, rfl, -⟩ := hr
    exact (sell_kept hs).trans (sellOps_kept a ex ps b1 b2 k2 hr)

/-- **A withdrawal from an account keeps the others.** -/
theorem withdraw_kept {b b' : Books J P (Fin N) Sec W} {a : Fin N} {d : ℕ} {k : J → P → Change}
    (hr : b.run [Books.Op.withdraw a d] = some (b', k)) : Kept a b b' := by
  cases hw : b.withdraw a d with
  | none => simp [Books.run, Books.step, hw] at hr
  | some b1 =>
  simp only [Books.run, Books.step, hw, Option.map_some, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq] at hr
  obtain ⟨rfl, -⟩ := hr
  obtain ⟨hd, hp, -⟩ := Books.withdraw_accepted b b1 a d hw
  obtain ⟨-, hh⟩ := Holdings.withdraw_accepted _ _ _ _ hd
  refine ⟨by rw [hh], hp, fun a' ne => ?_⟩
  rw [hh]
  simp [Function.update_of_ne ne]

/-- **A purchase in the taxable account keeps the others.** -/
theorem acquireOps_kept {L : Type} {M : Spec J P Sec W N L} {s : Fin 2} {date : Date} {u cost : ℕ}
    {c : J → ℕ} {b b' : Books J P (Fin N) Sec W} {k : J → P → Change}
    (hr : b.run (acquireOps M s date u cost c) = some (b', k)) : Kept M.taxable b b' := by
  unfold acquireOps at hr
  split at hr
  · simp only [Books.run, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    exact Kept.refl _ b
  · cases hacq : b.acquire M.taxable (M.sleeve s) date u cost c with
    | none => simp [Books.run, Books.step, hacq] at hr
    | some p =>
    obtain ⟨b1, k1⟩ := p
    simp only [Books.run, Books.step, hacq, Option.map_some, Option.bind_some, Option.some.injEq,
      Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨pos, paidFor, drawn, hh, hp, -⟩ := acquire_facts hacq
    have lots_same : paidFor.lots = b.holdings.lots := Holdings.lots_withdraw _ _ _ _ drawn
    obtain ⟨-, hpf⟩ := Holdings.withdraw_accepted _ _ _ _ drawn
    refine ⟨by rw [hh, hpf]; rfl, hp, fun a' ne => ?_⟩
    rw [hh]
    refine ⟨?_, ?_⟩
    · simp [Holdings.addBlock, Function.update_of_ne ne, lots_same]
    · simp [Holdings.addBlock, hpf, Function.update_of_ne ne]

omit [DecidableEq J] in
/-- Pieces paid as the basket pays its sales on books are paid so on any books with the same blocks
in the account. -/
theorem PaidAs.congr {b b' : Books J P (Fin N) Sec W} {a : Fin N} {price charge : Sec → ℕ}
    {ps : List Piece} (hl : b'.holdings.lots a = b.holdings.lots a) (paid : PaidAs b' a price charge ps) :
    PaidAs b a price charge ps := by
  have e : blockSec b' a = blockSec b a := by funext slot; simp [blockSec, hl]
  have e2 : secShares b' a = secShares b a := by funext sec l; simp [secShares, e]
  unfold PaidAs at paid ⊢
  rw [← e, ← e2]
  exact paid

/-! ## 2. What the plan did to each sheltered sleeve -/

/-- A list built account by account, each account's part its own, filtered to one account: that
account's part, if it is listed. -/
theorem flatMap_filter_own {X : Type} (f : Fin N → List X) (acc : X → Fin N)
    (own : ∀ j x, x ∈ f j → acc x = j) (a : Fin N) :
    ∀ js : List (Fin N), js.Nodup →
      (js.flatMap f).filter (fun x => acc x = a) = if a ∈ js then f a else []
  | [], _ => by simp
  | j :: rest, nd => by
    have ih := flatMap_filter_own f acc own a rest (List.nodup_cons.mp nd).2
    rw [List.flatMap_cons, List.filter_append, ih]
    by_cases hj : j = a
    · subst hj
      have hn : j ∉ rest := (List.nodup_cons.mp nd).1
      have : (f j).filter (fun x => acc x = j) = f j :=
        List.filter_eq_self.mpr fun x mem => by simp [own j x mem]
      simp [this, hn]
    · have : (f j).filter (fun x => acc x = a) = [] :=
        List.filter_eq_nil_iff.mpr fun x mem => by simp [own j x mem, hj]
      have hj' : a ≠ j := Ne.symm hj
      simp [this, hj']

/-- The units the plan sold of sleeve `s` in account `j`, from the accounts `A` to `A1`. -/
def soldUnits (A A1 : alloc.vec.Vec books.postings.Account) (j s : ℕ) : ℕ :=
  unitsOf A.val j s - unitsOf A1.val j s

/-- The units the plan bought of sleeve `s` in account `j`, from the accounts `A` to `A1`. -/
def boughtUnits (A A1 : alloc.vec.Vec books.postings.Account) (j s : ℕ) : ℕ :=
  unitsOf A1.val j s - unitsOf A.val j s

theorem units_after (A A1 : alloc.vec.Vec books.postings.Account) (j s : ℕ) :
    unitsOf A1.val j s + soldUnits A A1 j s = unitsOf A.val j s + boughtUnits A A1 j s := by
  unfold soldUnits boughtUnits
  omega

/-- **What a sheltered sale paid is what the units it sold are worth.** -/
theorem sold_paid {A A1 : alloc.vec.Vec books.postings.Account} {quote : Array U64 2#usize}
    {plan : alloc.vec.Vec (Array I64 2#usize)} {paid spent : ℕ → ℕ → ℕ}
    (t : TradeOkWith A quote plan A1 paid spent) {j s : ℕ} (hj : j < plan.val.length) (hs : s < 2) :
    Share.value (soldUnits A A1 j s) (quoteAt quote s) = paid j s := by
  have zero : ∀ q, Share.value 0 q = 0 := fun q => by simp [Share.value, Share.cents, nearest]
  rcases t.2.2.2.2.2.2 j hj s hs with ⟨e, hp, -⟩ | ⟨-, hw, -⟩ | ⟨lt, hp, -⟩
  · rw [hp, soldUnits, e, Nat.sub_self, zero]
  · exact (worthV_value hw).symm
  · rw [hp, soldUnits, Nat.sub_eq_zero_of_le lt.le, zero]

/-- **What a sheltered purchase spent is what the units it bought are worth**, while the quote is
less than a whole number of cents per fine unit; a sleeve that bought nothing spent nothing. -/
theorem bought_spent {A A1 : alloc.vec.Vec books.postings.Account} {quote : Array U64 2#usize}
    {plan : alloc.vec.Vec (Array I64 2#usize)} {paid spent : ℕ → ℕ → ℕ}
    (t : TradeOkWith A quote plan A1 paid spent) {j s : ℕ} (hj : j < plan.val.length) (hs : s < 2)
    (small : quoteAt quote s < perCent) :
    (boughtUnits A A1 j s = 0 → spent j s = 0) ∧
    (0 < boughtUnits A A1 j s → Share.value (boughtUnits A A1 j s) (quoteAt quote s) = spent j s) := by
  rcases t.2.2.2.2.2.2 j hj s hs with ⟨e, -, hs0⟩ | ⟨le, -, hs0⟩ | ⟨lt, -, -, hu⟩
  · refine ⟨fun _ => hs0, fun pos => ?_⟩
    simp [boughtUnits, e] at pos
  · refine ⟨fun _ => hs0, fun pos => ?_⟩
    simp only [boughtUnits] at pos
    omega
  · refine ⟨fun z => ?_, fun _ => unitsFor_value hu small⟩
    simp only [boughtUnits] at z
    omega

/-- Out of range of the plan, an account is as it was. -/
theorem untouched {A A1 : alloc.vec.Vec books.postings.Account} {quote : Array U64 2#usize}
    {plan : alloc.vec.Vec (Array I64 2#usize)} {paid spent : ℕ → ℕ → ℕ}
    (t : TradeOkWith A quote plan A1 paid spent) {j : ℕ} (hj : plan.val.length ≤ j) :
    cashAt A1.val j = cashAt A.val j ∧ ∀ s < 2, unitsOf A1.val j s = unitsOf A.val j s := by
  by_cases hl : j < A.val.length
  · exact t.2.1 j hj hl
  · have h1 : A.val[j]? = none := List.getElem?_eq_none (by omega)
    have h2 : A1.val[j]? = none := List.getElem?_eq_none (by rw [t.1]; omega)
    simp [cashAt, unitsOf, h1, h2]

/-! ## 3. The sheltered accounts of an order -/

/-- The sheltered accounts an order's plan reaches: its rows, but the taxable account's. -/
def shelteredIn (M : Spec J P Sec W N L) (order : books.ledger.Order) : List (Fin N) :=
  (List.finRange N).filter fun j => decide (j.val < order.plan.val.length ∧ j ≠ M.taxable)

omit [DecidableEq J] in
theorem mem_shelteredIn {M : Spec J P Sec W N L} {order : books.ledger.Order} {j : Fin N} :
    j ∈ shelteredIn M order ↔ j.val < order.plan.val.length ∧ j ≠ M.taxable := by
  simp [shelteredIn]

omit [DecidableEq J] in
theorem shelteredIn_nodup (M : Spec J P Sec W N L) (order : books.ledger.Order) :
    (shelteredIn M order).Nodup :=
  (List.nodup_finRange N).filter _

/-- The basket's purchase of sleeve `s` in the sheltered account `j`: the units the plan bought there,
none if it bought none, of the security the account holds of the sleeve, bearing no charge. -/
def buyAt (M : Spec J P Sec W N L) (A A' : alloc.vec.Vec books.postings.Account) (j : Fin N) (s : Fin 2) :
    List (Buy (Fin N) Sec) :=
  if boughtUnits A A' j.val s.val = 0 then [] else [⟨j, M.held j s, boughtUnits A A' j.val s.val, 0⟩]

/-- **The basket's sheltered purchases**, account by account, the stocks then the bonds. -/
def shelterBuys (M : Spec J P Sec W N L) (order : books.ledger.Order) (A A' : alloc.vec.Vec books.postings.Account) :
    List (Buy (Fin N) Sec) :=
  (shelteredIn M order).flatMap fun j => buyAt M A A' j 0 ++ buyAt M A A' j 1

omit [DecidableEq J] in
theorem mem_buyAt {M : Spec J P Sec W N L} {A A' : alloc.vec.Vec books.postings.Account} {j : Fin N}
    {s : Fin 2} {bu : Buy (Fin N) Sec} (mem : bu ∈ buyAt M A A' j s) :
    bu = ⟨j, M.held j s, boughtUnits A A' j.val s.val, 0⟩ ∧ 0 < boughtUnits A A' j.val s.val := by
  unfold buyAt at mem
  split at mem
  · cases mem
  · rename_i hz
    simp only [List.mem_singleton] at mem
    exact ⟨mem, Nat.pos_of_ne_zero hz⟩

omit [DecidableEq J] in
theorem mem_shelterBuys {M : Spec J P Sec W N L} {order : books.ledger.Order}
    {A A' : alloc.vec.Vec books.postings.Account} {bu : Buy (Fin N) Sec} (mem : bu ∈ shelterBuys M order A A') :
    ∃ j s, j ∈ shelteredIn M order ∧ bu = ⟨j, M.held j s, boughtUnits A A' j.val s.val, 0⟩ ∧
      0 < boughtUnits A A' j.val s.val := by
  obtain ⟨j, hj, m⟩ := List.mem_flatMap.mp mem
  rcases List.mem_append.mp m with m | m
  · exact ⟨j, 0, hj, mem_buyAt m⟩
  · exact ⟨j, 1, hj, mem_buyAt m⟩

/-- **What the household is told of its sheltered accounts before the order, and that it stands for
the ledger's there**, at the prices `prices` on the date `date` and with the charges `charges`:
* `cash`, `units`: each sheltered account's cash is the ledger's, and its blocks of the security it
  holds of each sleeve hold as many shares as the ledger's units (`Tie.CashCorr`);
* `two`: an account holds a different security of each sleeve;
* `quoted`: that security is priced at the sleeve's quote; `small`: each quote is less than a whole
  cent a fine unit of a share;
* `free`: a sheltered sale bears no charge;
* `unpooled`: no country pools a sheltered account's blocks. -/
structure ShelterStart (M : Spec J P Sec W N L) (A : alloc.vec.Vec books.postings.Account)
    (quote : Array U64 2#usize) (h : Household J P (Fin N) Sec W Status Item Carry)
    (prices : Date → Sec → ℕ) (date : Date) (charges : Fin N → Sec → ℕ) : Prop where
  cash : ∀ j, j ≠ M.taxable → h.books.holdings.cash j = cashAt A.val j.val
  units : ∀ j, j ≠ M.taxable → ∀ s : Fin 2, shareOf h.books j (M.held j s) = unitsOf A.val j.val s.val
  two : ∀ j, j ≠ M.taxable → M.held j 0 ≠ M.held j 1
  quoted : ∀ j s, j ≠ M.taxable → prices date (M.held j s) = quoteAt quote s.val
  small : ∀ s : Fin 2, quoteAt quote s.val < perCent
  free : ∀ j s, j ≠ M.taxable → charges j (M.held j s) = 0
  unpooled : ∀ c j, j ≠ M.taxable → h.books.pools c (h.books.holdings.wrapper j) = false

/-- **What the policy and the household allow of the sheltered trades**: a sheltered account may sell
from any slot and buy the security it holds of each sleeve, and the household forbids neither. -/
structure ShelterAllowed (M : Spec J P Sec W N L) (h : Household J P (Fin N) Sec W Status Item Carry)
    (policy : Permissions (Fin N) Sec) : Prop where
  sellable : ∀ j slot, j ≠ M.taxable → policy.sell j slot = true
  buyable : ∀ j s, j ≠ M.taxable → policy.buy j (M.held j s) = true
  not_forbidden : ∀ j s, j ≠ M.taxable → h.plan.forbidden (M.held j s) = false

omit [DecidableEq J] in
/-- The pieces of the taxable account, paid as the basket pays its sales, as sales with their proceeds. -/
theorem paidList_taxable (h : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ)
    (charges : Fin N → Sec → ℕ) (a : Fin N) (ps : List Piece)
    (paid : PaidAs h.books a price (charges a) ps) :
    PaidList h price charges (ps.map fun p => (toSell a p, p.proceeds)) := by
  intro pre x post e
  obtain ⟨l1, l2, hps, h1, h2⟩ := List.map_eq_append_iff.mp e
  obtain ⟨p, rest, hl2, hx, -⟩ := List.map_eq_cons_iff.mp h2
  subst hps hl2 hx h1
  obtain ⟨sec, hsec, hp⟩ := paid l1 p rest rfl
  refine ⟨sec, hsec, ?_⟩
  have m1 : ((l1 ++ p :: rest).map fun p => (toSell a p, p.proceeds)).map (·.1) =
      (l1 ++ p :: rest).map (toSell a) := by simp [List.map_map, Function.comp_def]
  have m2 : (l1.map fun p => (toSell a p, p.proceeds)).map (·.1) = l1.map (toSell a) := by
    simp [List.map_map, Function.comp_def]
  rw [m1, m2]
  show p.proceeds = specPart (price sec) (charges a sec) (h.soldOf a sec _) (h.soldOf a sec _) p.shares
  rw [soldOf_toSell, soldOf_toSell, hp]

omit [DecidableEq J] in
theorem shareOf_congr {b b' : Books J P (Fin N) Sec W} {a : Fin N} (hl : b'.holdings.lots a = b.holdings.lots a)
    (sec : Sec) : shareOf b' a sec = shareOf b a sec := by
  simp [shareOf, hl]

omit [DecidableEq J] in
/-- The shares the sheltered purchases buy of the security an account holds of a sleeve: what the
plan bought of the sleeve there. -/
theorem shelterBuys_shares (M : Spec J P Sec W N L) (order : books.ledger.Order)
    (A A' : alloc.vec.Vec books.postings.Account) (j : Fin N) (hj : j ∈ shelteredIn M order) (s : Fin 2)
    (two : M.held j 0 ≠ M.held j 1) :
    (((shelterBuys M order A A').filter fun bu => bu.account = j ∧ bu.security = M.held j s).map
      (·.shares)).sum = boughtUnits A A' j.val s.val := by
  have own := flatMap_filter_own (fun j => buyAt M A A' j 0 ++ buyAt M A A' j 1) (·.account)
    (fun j bu m => by rcases List.mem_append.mp m with m | m <;> rw [(mem_buyAt m).1]) j
    (shelteredIn M order) (shelteredIn_nodup M order)
  have e : (shelterBuys M order A A').filter (fun bu => bu.account = j ∧ bu.security = M.held j s) =
      ((shelterBuys M order A A').filter (·.account = j)).filter (·.security = M.held j s) := by
    rw [List.filter_filter]
    congr 1
    funext bu
    by_cases h1 : bu.account = j <;> by_cases h2 : bu.security = M.held j s <;> simp [h1, h2]
  rw [e, shelterBuys, own, ite_eq_left_of_eq_true _ _ (eq_true hj), List.filter_append]
  have keep : ∀ t : Fin 2, (buyAt M A A' j t).filter (·.security = M.held j s) =
      if t = s then buyAt M A A' j t else [] := by
    intro t
    split_ifs with ht
    · subst ht
      exact List.filter_eq_self.mpr fun bu m => by simp [(mem_buyAt m).1]
    · refine List.filter_eq_nil_iff.mpr fun bu m => ?_
      rw [(mem_buyAt m).1]
      have : M.held j t ≠ M.held j s := by
        fin_cases t <;> fin_cases s <;> simp_all [eq_comm]
      simpa using this
  have total : ((buyAt M A A' j s).map (·.shares)).sum = boughtUnits A A' j.val s.val := by
    unfold buyAt
    split <;> simp_all
  rw [keep 0, keep 1]
  fin_cases s <;> simp_all

/-! ## 4. The order's sales -/

/-- The accounts the ledger's trade of the plan leaves: its sheltered sales and purchases (the accounts
as they were if the trade is refused). -/
noncomputable def tradedAccounts (A : alloc.vec.Vec books.postings.Account) (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) : alloc.vec.Vec books.postings.Account :=
  open Classical in
  if t : ∃ A1, books.postings.trade A quote plan = .ok (.Ok (), A1) then t.choose else A

theorem tradedAccounts_eq {A A1 : alloc.vec.Vec books.postings.Account} {quote : Array U64 2#usize}
    {plan : alloc.vec.Vec (Array I64 2#usize)} (t : books.postings.trade A quote plan = .ok (.Ok (), A1)) :
    tradedAccounts A quote plan = A1 := by
  have e : ∃ A1, books.postings.trade A quote plan = .ok (.Ok (), A1) := ⟨A1, t⟩
  simp only [tradedAccounts, dite_eq_left e]
  have c := e.choose_spec
  exact ((Prod.mk.inj (Result.ok_injective (c.symm.trans t))).2)

/-- The groups of the sheltered sales: each sheltered account the plan reaches, its stocks, then its
bonds. -/
def shelterGroups (M : Spec J P Sec W N L) (order : books.ledger.Order) : List (Fin N × Fin 2) :=
  (shelteredIn M order).flatMap fun j => [(j, 0), (j, 1)]

/-- **The order's sheltered sales** out of the books `b`: in each sheltered account the plan reaches,
the units the ledger's trade sells of each sleeve's security, out of the account's slots in slot order
(`TieShelterAll.shelterSales`). -/
noncomputable def shelterOf (M : Spec J P Sec W N L) (b : Books J P (Fin N) Sec W) (A : alloc.vec.Vec books.postings.Account)
    (quote : Array U64 2#usize) (order : books.ledger.Order) : List (Sell (Fin N)) :=
  shelterSales b M.held (fun j s => soldUnits A (tradedAccounts A quote order.plan) j.val s.val)
    (shelterGroups M order)

/-- The books `b'` are `b` as far as the account `a` and what the lots read go: its blocks and its
holding, the wrappers, the pooling, and the records under every key that is not another account's
lot (what `Spec.rep_frame` reads). -/
def TaxFrame (a : Fin N) (b b' : Books J P (Fin N) Sec W) : Prop :=
  b'.holdings.lots a = b.holdings.lots a ∧ b'.holdings.holding a = b.holdings.holding a ∧
    b'.holdings.wrapper = b.holdings.wrapper ∧ b'.pools = b.pools ∧
    ∀ (c : J) (m : P) (k : Key (Fin N) Sec), (∀ a' n, k = .lot a' n → a' = a) →
      (b'.records c m).get k = (b.records c m).get k

/-- **The order's taxable sales** `l`, from the books `b` and the lots `lots`: the stock sale's pieces,
then the bond sale's, each out of the taxable account. The stock sale's sell its picks' lots
(`Spec.Picked`) in books `b0` that are `b` in the taxable account (the sheltered sales coming between);
the bond sale's sell its picks' lots in the books the stock sale leaves, of the lots `sell_listed`
leaves after the stock sale. How the countries count the proceeds does not change the books after
(`run_sellOps_exchange`). -/
def TaxableSales (M : Spec J P Sec W N L) (I : books.postings.Lots L) (b : Books J P (Fin N) Sec W)
    (lots : L) (quote : Array U64 2#usize) (order : books.ledger.Order) (l : List (Sell (Fin N))) : Prop :=
  ∃ (ps0 ps1 : List Piece) (b0 b1 : Books J P (Fin N) Sec W) (k : J → P → Change) (o1 : Option U64)
    (lots1 : L),
    TaxFrame M.taxable b b0 ∧
    M.Picked lots 0 (alloc.vec.Vec.deref order.sales.val[0]!) b0 (ps0.map fun p => (p.slot, p.shares)) ∧
    b0.run (sellOps M.taxable (fun _ x => x) ps0) = some (b1, k) ∧
    I.sell_listed lots books.postings.STOCK (alloc.vec.Vec.deref order.sales.val[0]!) quote.val[0]! =
      .ok (o1, lots1) ∧
    M.Picked lots1 1 (alloc.vec.Vec.deref order.sales.val[1]!) b1 (ps1.map fun p => (p.slot, p.shares)) ∧
    l = (ps0 ++ ps1).map (toSell M.taxable)

/-! ## 5. The whole order against the basket -/

set_option maxHeartbeats 1000000 in
/-- **An order against the specification's basket.** The order runs in the taxable account as `Runs`
says and was carried out as `ExecuteOk` says, from the accounts `A` and the lots `lots` to `A'` and
`lots'`; the household's books agree with the ledger in the taxable account (`TaxTies`) and in the
sheltered accounts (`ShelterStart`). On the lots' day, at the prices `prices` and with the charges
`charges`, there are sales, of the sheltered accounts the plan reaches and of the taxable account,
such that any basket of them with those charges, whose buys are the sheltered purchases and the
taxable ones (`OrderIn`), that the policy allows (`ShelterAllowed`), on a household whose register is
clear (`TieBasket.Clear`), is accepted when its sales and purchases leave nothing to match (what
`BrokerLossCheck.Cleared` is to discharge): the losses the sales leave (on a register with nothing
waiting) are apart from the acquisitions waiting, and no purchase is of the security of a loss, waiting
or left by the sales, whose period it falls in, or of one identical to it. The household after is the
one before with other books and a register still clear, and those books agree with the ledger after the order in every account:
the taxable account (`TaxTies`), each other account's cash, and each sheltered account's shares of
each sleeve. -/
theorem order_basket [FinEnum J] {year : TaxYear} {U : L → ℕ → ℕ} (M : Spec J P Sec W N L)
    (I : books.postings.Lots L) (taxable : Usize) (htax : taxable.val = M.taxable.val)
    (A : alloc.vec.Vec books.postings.Account) (lots : L) (quote : Array U64 2#usize)
    (order : books.ledger.Order) (A' : alloc.vec.Vec books.postings.Account) (lots' : L)
    (ex : books.ledger.Executed) (runs : Runs M I A lots quote order A' lots' ex)
    (ok : ExecuteOk U taxable A lots quote order A' lots' ex)
    (h : Household J P (Fin N) Sec W Status Item Carry) (tie : TaxTies M h.books A lots)
    (exchange : Date → J → ℕ → ℕ) (date : Date) (day : date.days = M.day lots)
    (prices : Date → Sec → ℕ) (charges : Fin N → Sec → ℕ)
    (start : ShelterStart M A quote h prices date charges) :
    ∃ sells : List (Sell (Fin N)),
      (∀ s ∈ sells, s.account = M.taxable ∨ s.account ∈ shelteredIn M order) ∧
      (∃ tx, TaxableSales M I h.books lots quote order tx ∧ sells = shelterOf M h.books A quote order ++ tx) ∧
      ∀ (law : Laws J P W Status Rates year) (identical : J → Sec → Sec → Bool) (month : Month)
        (policy : Permissions (Fin N) Sec) (plans : Plans J W) (a : Action J (Fin N) Sec Election),
        a.sells = sells → a.charges = charges →
        OrderIn M lots quote order h plans policy prices exchange date month a law
          (shelterBuys M order A A') → h.isPlan plans M.taxable = false →
        ShelterAllowed M h policy →
        TieBasket.Clear identical h.register →
        (∀ sold sales, ({ h with register := Books.Register.empty } : Household J P (Fin N) Sec W Status Item
            Carry).trade law identical a.date (prices a.date) exchange a.sells a.charges [] = some (sold, sales) →
          TieBasket.Apart identical sold.register.losses h.register.acquisitions ∧
          ∀ j, ∀ l ∈ h.register.losses j ++ sold.register.losses j, l.date.within l.replacing.days a.date →
            ∀ bu ∈ a.buys, (decide (bu.security = l.security) || identical j l.security bu.security) = false) →
        ∃ h' ops, h.executeBasket law identical month prices policy plans a exchange = some (h', ops) ∧
          h' = { h with books := h'.books, register := h'.register } ∧
          TieBasket.Clear identical h'.register ∧ TaxTies M h'.books A' lots' ∧
          (∀ j, j ≠ M.taxable → h'.books.holdings.cash j = cashAt A'.val j.val) ∧
          (∀ j, j ≠ M.taxable → ∀ s : Fin 2, shareOf h'.books j (M.held j s) = unitsOf A'.val j.val s.val) ∧
          ((∀ p ∈ a.sells.zip (h.proceeds (prices a.date) a.charges a.sells [] a.sells), p.1.account = M.taxable →
              ∀ j x, x ≤ p.2 → exchange a.date j x = M.rowsExchange lots j x) →
            ∃ fresh : P → List (Books.Sold J (Fin N)), M.SoldRows lots lots' fresh ∧
              (∀ m, ∀ x ∈ fresh m, x.date = a.date ∧ x.account = M.taxable) ∧
              (∀ m, (fresh m).length ≤ a.sells.length) ∧
              ∀ m, (h'.register.sold m).filter (fun x => x.account = M.taxable) =
                (h.register.sold m).filter (fun x => x.account = M.taxable) ++ fresh m) ∧
          ((∀ j, exchange a.date j 0 = 0) → TieBasket.GrewBySales h.register h'.register) := by
  obtain ⟨A1, -, -, htrade, ⟨paid, spent, hT⟩, -, hcashA, hunitsA, -, hcosts, -⟩ := ok
  have hA1 : tradedAccounts A quote order.plan = A1 := tradedAccounts_eq htrade
  have tne : ∀ j : Fin N, j ≠ M.taxable → j.val ≠ taxable.val := fun j ne e => ne (Fin.ext (e.trans htax))
  have bA : ∀ j s, boughtUnits A A' j s = boughtUnits A A1 j s := fun j s => by simp [boughtUnits, hunitsA]
  have nd := shelteredIn_nodup M order
  have jne : ∀ j ∈ shelteredIn M order, j ≠ M.taxable := fun j hj => (mem_shelteredIn.mp hj).2
  have jlt : ∀ j ∈ shelteredIn M order, j.val < order.plan.val.length := fun j hj => (mem_shelteredIn.mp hj).1
  -- the sheltered sales
  let gs : List (Fin N × Fin 2) := (shelteredIn M order).flatMap fun j => [(j, 0), (j, 1)]
  have mem_gs : ∀ g, g ∈ gs ↔ g.1 ∈ shelteredIn M order := by
    intro g
    simp only [gs, List.mem_flatMap]
    constructor
    · rintro ⟨j, hj, m⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> exact hj
    · intro hg
      refine ⟨g.1, hg, ?_⟩
      obtain ⟨j, s⟩ := g
      fin_cases s <;> simp
  have hne : ∀ g ∈ gs, g.1 ≠ M.taxable := fun g hg => jne _ ((mem_gs g).mp hg)
  have gs_nd : gs.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun j _ => by simp, nd.imp fun {x y} ne => ?_⟩
    intro g h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp_all
  have filterG : ∀ a : Fin N, gs.filter (fun g => g.1 = a) =
      if a ∈ shelteredIn M order then [(a, 0), (a, 1)] else [] :=
    fun a => flatMap_filter_own (fun j => [(j, 0), (j, 1)]) Prod.fst
      (fun j g m => by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> rfl)
      a _ nd
  obtain ⟨lS, bS, kS, hrS, hpaidS, hmemS, hcashS, hsharesS, hlotsS, hwrapS, hholdS, hpoolsS, hrecS, hnamesS⟩ :=
    shelter_sells M.held (fun s => quoteAt quote s.val) (fun j s => soldUnits A A1 j.val s.val) (exchange date)
      h (prices date) charges gs h.books gs_nd
      (fun g hg g' _ e ne => by
        have two := start.two g.1 (hne g hg)
        obtain ⟨j, s⟩ := g
        obtain ⟨j', s'⟩ := g'
        simp only at e ne two ⊢
        subst e
        fin_cases s <;> fin_cases s' <;> simp_all [eq_comm])
      (fun g hg => by rw [start.units g.1 (hne g hg)]; exact Nat.sub_le _ _)
      (fun _ _ _ e => e)
      (fun g hg => start.quoted g.1 g.2 (hne g hg))
      (fun g hg => start.free g.1 g.2 (hne g hg))
  have unpooled_key : ∀ b : Books J P (Fin N) Sec W, b.pools = h.books.pools →
      b.holdings.wrapper = h.books.holdings.wrapper → ∀ (c : J) (j : Fin N) (slot : ℕ) (sec : Sec), j ≠ M.taxable →
        Key.of (b.pools c) b.holdings.wrapper j slot sec = .lot j slot := by
    intro b hp hw c j slot sec ne
    rw [hp, hw]
    simp [Key.of, start.unpooled c j ne]
  have tieS : TaxTies M bS A lots := by
    refine ⟨tie.1, M.rep_frame _ _ _ tie.2.1 (hlotsS _ hne) (by rw [hholdS]) hwrapS hpoolsS
      (fun c m k hk => hrecS c m k fun g hg slot e => ?_), ?_⟩
    · rw [unpooled_key h.books rfl rfl c g.1 slot _ (hne g hg)] at e
      exact hne g hg (hk _ _ e)
    · have : gs.filter (fun g => g.1 = M.taxable) = [] :=
        List.filter_eq_nil_iff.mpr fun g hg => by simpa using hne g hg
      rw [hcashS, this]
      simpa using tie.2.2
  -- the taxable sales and the fee
  obtain ⟨ps0, ps1, b1, b2, b3, k1, k2, k3, Amid, lotsMid, hr1, hr2, hr3, hT3, hbuy, hpp0, hpp1, hpk0,
      ⟨o1, lots1, hl1, hpk1⟩, hrows⟩ :=
    runs bS tieS (exchange date) date day
  have K3 : Kept M.taxable bS b3 :=
    (sellOps_kept _ _ _ _ _ _ hr1).trans ((sellOps_kept _ _ _ _ _ _ hr2).trans (withdraw_kept hr3))
  -- the sheltered purchases
  have filterB : ∀ a : Fin N, (shelterBuys M order A A').filter (fun bu => bu.account = a) =
      if a ∈ shelteredIn M order then buyAt M A A' a 0 ++ buyAt M A A' a 1 else [] :=
    fun a => flatMap_filter_own (fun j => buyAt M A A' j 0 ++ buyAt M A A' j 1) (·.account)
      (fun j bu m => by rcases List.mem_append.mp m with m | m <;> rw [(mem_buyAt m).1]) a _ nd
  have cost_at : ∀ j ∈ shelteredIn M order, ∀ s : Fin 2,
      ((buyAt M A A' j s).map fun bu => Share.value bu.shares (prices date bu.security) + bu.charge).sum =
        spent j.val s.val := by
    intro j hj s
    have bs := bought_spent hT (jlt j hj) s.isLt (start.small s)
    unfold buyAt
    rw [bA]
    split
    · rename_i hz
      simp [bs.1 hz]
    · rename_i hz
      simp [start.quoted j s (jne j hj), bs.2 (Nat.pos_of_ne_zero hz)]
  have cashS_at : ∀ a : Fin N, a ≠ M.taxable → bS.holdings.cash a =
      cashAt A.val a.val + (if a ∈ shelteredIn M order then paid a.val 0 + paid a.val 1 else 0) := by
    intro a ne
    rw [hcashS a, filterG a, start.cash a ne]
    split_ifs with ha
    · have v0 := sold_paid hT (jlt a ha) (s := 0) (by decide)
      have v1 := sold_paid hT (jlt a ha) (s := 1) (by decide)
      simp [v0, v1]
    · simp
  have sumB : ∀ a : Fin N, (((shelterBuys M order A A').filter (fun bu => bu.account = a)).map
      fun bu => Share.value bu.shares (prices date bu.security) + bu.charge).sum =
        if a ∈ shelteredIn M order then spent a.val 0 + spent a.val 1 else 0 := by
    intro a
    rw [filterB a]
    split_ifs with ha
    · rw [List.map_append, List.sum_append, cost_at a ha 0, cost_at a ha 1]
      rfl
    · rfl
  obtain ⟨bB, kB, hrB, hcashB, hsharesB, hlotsB, hwrapB, hholdB, hpoolsB, hrecB⟩ :=
    shelter_buys (prices date) date (exchange date) (shelterBuys M order A A') b3
      (fun bu hbu => by obtain ⟨_, _, _, rfl, pos⟩ := mem_shelterBuys hbu; exact pos)
      (fun a => by
        rw [sumB a]
        split_ifs with ha
        · rw [(K3.2.2 a (jne a ha)).2, cashS_at a (jne a ha), ite_eq_left_of_eq_true _ _ (eq_true ha)]
          have c := hT.2.2.1 a.val (jlt a ha)
          omega
        · exact Nat.zero_le _)
  have bne : ∀ bu ∈ shelterBuys M order A A', bu.account ≠ M.taxable := fun bu hbu => by
    obtain ⟨j, _, hj, rfl, -⟩ := mem_shelterBuys hbu
    exact jne j hj
  have tnot : M.taxable ∉ shelteredIn M order := fun m => jne _ m rfl
  have tieB : TaxTies M bB Amid lotsMid := by
    refine ⟨hT3.1, M.rep_frame _ _ _ hT3.2.1 (hlotsB _ bne) (by rw [hholdB]) hwrapB hpoolsB
      (fun c m k hk => hrecB c m k fun bu hbu slot e => ?_), ?_⟩
    · rw [unpooled_key b3 (K3.2.1.trans hpoolsS) (K3.1.trans hwrapS) c _ slot _ (bne bu hbu)] at e
      exact bne bu hbu (hk _ _ e)
    · have := hcashB M.taxable
      rw [sumB, ite_eq_right_of_eq_false _ _ (eq_false tnot)] at this
      rw [← hT3.2.2]
      simpa using this
  obtain ⟨b4, b5, k4, k5, hr4, hr5, hT5⟩ := hbuy bB tieB
  have K5 : Kept M.taxable bB b5 := (acquireOps_kept hr4).trans (acquireOps_kept hr5)
  -- the sales of the basket
  let lT : List (Sell (Fin N) × ℕ) := (ps0 ++ ps1).map fun p => (toSell M.taxable p, p.proceeds)
  refine ⟨(lS ++ lT).map (·.1), fun s hs => ?_, ⟨(ps0 ++ ps1).map (toSell M.taxable), ?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    rcases List.mem_append.mp hx with m | m
    · obtain ⟨g, hg, e, -⟩ := hmemS x m
      exact Or.inr (e ▸ (mem_gs g).mp hg)
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp m
      exact Or.inl rfl
  · obtain ⟨k1', hr1'⟩ := run_sellOps_exchange M.taxable (exchange date) (fun _ x => x) ps0 bS b1 k1 hr1
    refine ⟨ps0, ps1, bS, b1, k1', o1, lots1, ⟨hlotsS _ hne, by rw [hholdS], hwrapS, hpoolsS, ?_⟩, hpk0, hr1',
      hl1, hpk1, rfl⟩
    intro c m k hk
    refine hrecS c m k fun g hg slot e => ?_
    rw [unpooled_key h.books rfl rfl c g.1 slot _ (hne g hg)] at e
    exact hne g hg (hk _ _ e)
  · rw [List.map_append, hnamesS]
    simp only [shelterOf, shelterGroups, hA1, lT, List.map_map, Function.comp_def]
    rfl
  intro law identical month policy plans a hsells hcharges hin ordinary allowedS clear no_wash
  obtain rfl := hin.on_date
  subst hcharges
  have P0 := hpp0 _ (hin.priced 0)
  have P1 := hpp1 _ (hin.priced 1)
  have mono := sellOps_blockSec M.taxable _ ps0 bS b1 k1 hr1 M.taxable
  have paidT : PaidAs bS M.taxable (prices a.date) (a.charges M.taxable) (ps0 ++ ps1) :=
    paidAs_append M.apart mono P0 P1 _ (fun sec hs => hin.quoted 0 sec (Or.inl hs))
      (fun sec hs => hin.quoted 1 sec (Or.inl hs))
  have pT := paidList_taxable h (prices a.date) a.charges M.taxable _ (PaidAs.congr (hlotsS _ hne) paidT)
  have pAll : PaidList h (prices a.date) a.charges (lS ++ lT) := by
    refine hpaidS.append pT fun x hx y hy e _ => ?_
    obtain ⟨g, hg, ex', -⟩ := hmemS x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    exact hne g hg (ex'.symm.trans e)
  have hproc := proceeds_paidList h (prices a.date) a.charges _ pAll
  have sales_ran : h.books.run ((a.sells.zip (h.proceeds (prices a.date) a.charges a.sells [] a.sells)).map
      fun p => Books.Op.sell p.1.account p.1.slot p.1.shares p.2 (exchange a.date)) =
      some (b2, kS + (k1 + k2)) := by
    rw [hsells, hproc, List.zip_map', List.map_map]
    simpa [lT, sellOps, toSell, Function.comp_def] using run_comp hrS (run_comp hr1 hr2)
  obtain ⟨fops, k3', hfee, hfee_ran⟩ :=
    fee_taxable (h.funding plans (.only a.feeFrom)) M.taxable order.fee.val
      (by simp [Household.funding, FundingOrder.skip, FundingOrder.only, hin.fee_from, ordinary]) hr3
  have purchases_ran : b3.run (a.buys.map fun bu => Books.Op.acquire bu.account bu.security a.date bu.shares
      (Share.value bu.shares (prices a.date bu.security) + bu.charge)
      (fun j => exchange a.date j (Share.value bu.shares (prices a.date bu.security) + bu.charge))) =
      some (b5, kB + (k4 + k5)) := by
    rw [hin.buys, List.map_append, List.map_append,
      buyOf_ops M order ex quote 1 (prices a.date) (exchange a.date) a.date (M.counted lots) (hcosts 1 (by decide))
        (hin.quoted 1 _ (Or.inr rfl)) (hin.counted 1),
      buyOf_ops M order ex quote 0 (prices a.date) (exchange a.date) a.date (M.counted lots) (hcosts 0 (by decide))
        (hin.quoted 0 _ (Or.inr rfl)) (hin.counted 0)]
    exact run_comp hrB (run_comp hr4 hr5)
  have taxable_buy : ∀ bu ∈ buyOf M order 1 ++ buyOf M order 0,
      bu.account = M.taxable ∧ (∃ s, bu.security = M.sleeve s) ∧ 0 < bu.shares := fun bu m => by
    rcases List.mem_append.mp m with m | m
    · obtain ⟨ha, hs, hp⟩ := mem_buyOf m; exact ⟨ha, ⟨1, hs⟩, hp⟩
    · obtain ⟨ha, hs, hp⟩ := mem_buyOf m; exact ⟨ha, ⟨0, hs⟩, hp⟩
  have allowed : (⟨a.date, a.sells, a.transfers, a.buys, a.fee, h.funding plans (.only a.feeFrom), a.charges⟩ :
      Rebalance (Fin N) Sec).allowed { policy with transfer := h.routeAllowed policy plans } = true := by
    simp only [Rebalance.allowed, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨fun s mem => ?_, by simp [hin.no_transfers]⟩, fun bu mem => ?_⟩
    · rw [hsells] at mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      rcases List.mem_append.mp hx with m | m
      · obtain ⟨g, hg, e, -⟩ := hmemS x m
        rw [e]
        exact allowedS.sellable _ _ (hne g hg)
      · obtain ⟨p, -, rfl⟩ := List.mem_map.mp m
        exact hin.sellable _
    · rw [hin.buys] at mem
      rcases List.mem_append.mp mem with m | m
      · obtain ⟨j, s, hj, rfl, -⟩ := mem_shelterBuys m
        exact allowedS.buyable j s (jne j hj)
      · obtain ⟨ha, ⟨s, hs⟩, -⟩ := taxable_buy bu m
        show policy.buy bu.account bu.security = true
        rw [ha, hs]
        exact hin.buyable s
  have forbidden : (a.buys.any fun bu => h.plan.forbidden bu.security) = false := by
    rw [List.any_eq_false]
    intro bu mem
    rw [hin.buys] at mem
    rcases List.mem_append.mp mem with m | m
    · obtain ⟨j, s, hj, rfl, -⟩ := mem_shelterBuys m
      rw [allowedS.not_forbidden j s (jne j hj)]
      decide
    · obtain ⟨-, ⟨s, hs⟩, -⟩ := taxable_buy bu m
      rw [hs, hin.not_forbidden]
      decide
  have pos : ∀ bu ∈ a.buys, 0 < bu.shares := fun bu mem => by
    rw [hin.buys] at mem
    rcases List.mem_append.mp mem with m | m
    · obtain ⟨_, _, _, rfl, p⟩ := mem_shelterBuys m
      exact p
    · exact (taxable_buy bu m).2.2
  obtain ⟨h', ops, hreb, heq, clear', hsold, grew⟩ := rebalance_runs h law identical month prices
    { policy with transfer := h.routeAllowed policy plans }
    ⟨a.date, a.sells, a.transfers, a.buys, a.fee, h.funding plans (.only a.feeFrom), a.charges⟩ exchange
    hin.dated allowed hin.no_transfers forbidden pos clear b2 b3 b5 (kS + (k1 + k2)) k3' (kB + (k4 + k5))
    sales_ran fops (by rw [hin.fee]; exact hfee) hfee_ran no_wash purchases_ran
  have hb : h'.books = b5 := by rw [heq]
  refine ⟨h', ops, hreb, by rw [hb]; exact heq, clear', hb ▸ hT5, fun j ne => ?_, fun j ne s => ?_, fun hex => ?_,
    grew⟩
  rotate_left 2
  · -- the parts of the taxable sales
    have hz : a.sells.zip (h.proceeds (prices a.date) a.charges a.sells [] a.sells) = lS ++ lT := by
      rw [hsells, hproc, List.zip_map']
      simp
    have hT : lT = asSells M.taxable ps0 ++ asSells M.taxable ps1 := by
      simp [lT, asSells, toSell]
    have ex1 : ∀ p ∈ lT, ∀ j x, x ≤ p.2 → exchange a.date j x = M.rowsExchange lots j x := by
      intro p hp j x hx
      refine hex p (by rw [hz]; exact List.mem_append_right _ hp) ?_ j x hx
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
      rfl
    refine ⟨fun m => TieBasket.salesSold a.date (M.rowsExchange lots) (asSells M.taxable ps0) bS m ++
      TieBasket.salesSold a.date (M.rowsExchange lots) (asSells M.taxable ps1) b1 m, hrows, ?_, fun m => ?_,
      fun m => ?_⟩
    · intro m x hx
      rcases List.mem_append.mp hx with hx | hx <;>
      · obtain ⟨d, q, hq, e⟩ := TieBasket.mem_salesSold _ _ _ _ _ x hx
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
        exact ⟨d, e⟩
    · have l0 := TieBasket.salesSold_length a.date (M.rowsExchange lots) (asSells M.taxable ps0) bS m
      have l1 := TieBasket.salesSold_length a.date (M.rowsExchange lots) (asSells M.taxable ps1) b1 m
      have lz : (lS ++ lT).length ≤ a.sells.length := by
        rw [← hz, List.length_zip]; exact Nat.min_le_left _ _
      have lt : lT.length = (asSells M.taxable ps0).length + (asSells M.taxable ps1).length := by
        rw [hT, List.length_append]
      rw [List.length_append]
      simp only [List.length_append] at lz
      omega
    · have run1 : bS.run ((asSells M.taxable ps0).map fun p =>
          Books.Op.sell p.1.account p.1.slot p.1.shares p.2 (exchange a.date)) = some (b1, k1) := by
        simpa [sellOps, asSells, Function.comp_def] using hr1
      have sT : TieBasket.salesSold a.date (exchange a.date) lT bS m =
          TieBasket.salesSold a.date (M.rowsExchange lots) (asSells M.taxable ps0) bS m ++
            TieBasket.salesSold a.date (M.rowsExchange lots) (asSells M.taxable ps1) b1 m := by
        rw [TieBasket.salesSold_congr a.date (exchange a.date) (M.rowsExchange lots) lT bS ex1, hT,
          TieBasket.salesSold_congr a.date (M.rowsExchange lots) (exchange a.date) _ bS
            (fun p hp j x hx => (ex1 p (by rw [hT]; exact hp) j x hx).symm),
          TieBasket.salesSold_append a.date (exchange a.date) _ _ bS b1 k1 run1,
          TieBasket.salesSold_congr a.date (exchange a.date) (M.rowsExchange lots) (asSells M.taxable ps0) bS
            (fun p hp => ex1 p (by rw [hT]; exact List.mem_append_left _ hp)),
          TieBasket.salesSold_congr a.date (exchange a.date) (M.rowsExchange lots) (asSells M.taxable ps1) b1
            (fun p hp => ex1 p (by rw [hT]; exact List.mem_append_right _ hp))]
      have sS : (TieBasket.salesSold a.date (exchange a.date) lS h.books m).filter
          (fun x => x.account = M.taxable) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x hx => ?_
        obtain ⟨-, q, hq, e⟩ := TieBasket.mem_salesSold _ _ _ _ _ x hx
        obtain ⟨g, hg, e', -⟩ := hmemS q hq
        simpa [e, e'] using hne g hg
      have tT : ∀ l : List (Books.Sold J (Fin N)), (∀ x ∈ l, x.account = M.taxable) →
          l.filter (fun x => x.account = M.taxable) = l :=
        fun l hl => List.filter_eq_self.mpr fun x hx => by simpa using hl x hx
      have fT := tT (TieBasket.salesSold a.date (M.rowsExchange lots) (asSells M.taxable ps0) bS m ++
          TieBasket.salesSold a.date (M.rowsExchange lots) (asSells M.taxable ps1) b1 m) fun x hx => by
        rcases List.mem_append.mp hx with hx | hx <;>
        · obtain ⟨-, q, hq, e⟩ := TieBasket.mem_salesSold _ _ _ _ _ x hx
          obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
          exact e
      rw [hsold m, hz, TieBasket.salesSold_append a.date (exchange a.date) lS lT h.books bS kS hrS,
        List.filter_append, List.filter_append, sS, sT, List.nil_append, fT]
  · -- the cash of another account
    rw [hb, (K5.2.2 j ne).2]
    have cB := hcashB j
    rw [sumB j, (K3.2.2 j ne).2, cashS_at j ne] at cB
    rw [hcashA j.val (tne j ne)]
    split_ifs at cB with hj
    · have c := hT.2.2.1 j.val (jlt j hj)
      omega
    · have hl : order.plan.val.length ≤ j.val := by
        by_contra lt
        exact hj (mem_shelteredIn.mpr ⟨by omega, ne⟩)
      rw [(untouched hT hl).1]
      omega
  · -- the shares of a sheltered sleeve
    rw [hb, shareOf_congr (K5.2.2 j ne).1, hsharesB, shareOf_congr (K3.2.2 j ne).1,
      hunitsA j.val s.val]
    by_cases hj : j ∈ shelteredIn M order
    · rw [shelterBuys_shares M order A A' j hj s (start.two j ne)]
      have hS := hsharesS (j, s) ((mem_gs _).mpr hj)
      simp only at hS
      rw [start.units j ne] at hS
      have hu := units_after A A1 j.val s.val
      rw [bA]
      omega
    · have none : (shelterBuys M order A A').filter (fun bu => bu.account = j ∧ bu.security = M.held j s) = [] :=
        List.filter_eq_nil_iff.mpr fun bu hbu => by
          obtain ⟨j', s', hj', rfl, -⟩ := mem_shelterBuys hbu
          have : j' ≠ j := fun e => hj (e ▸ hj')
          simp [this]
      have hl : order.plan.val.length ≤ j.val := by
        by_contra lt
        exact hj (mem_shelteredIn.mpr ⟨by omega, ne⟩)
      rw [none, List.map_nil, List.sum_nil, Nat.add_zero,
        shareOf_congr (hlotsS j fun g hg e => hj (e ▸ (mem_gs g).mp hg)), start.units j ne,
        (untouched hT hl).2 s.val s.isLt]

end Merrillfront.Simulator.Ledger.TieOrder
