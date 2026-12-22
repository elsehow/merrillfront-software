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

* Section 1: the taxable account's entries leave every other account's blocks and cash (`Kept`).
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

end Merrillfront.Simulator.Ledger.TieOrder
