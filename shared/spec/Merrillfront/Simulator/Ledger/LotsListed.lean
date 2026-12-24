module

public import Merrillfront.Simulator.Ledger.Execute
public import Merrillfront.Simulator.Ledger.LotsPriced
public import Merrillfront.Simulator.Ledger.LotsBuy
public import Merrillfront.Simulator.Ledger.LotsSellLoop
public import Merrillfront.Simulator.Ledger.LotsReading
public import Merrillfront.Simulator.Ledger.LotsSales
public import Merrillfront.Simulator.Ledger.SaleTerms

/-!
# The listed sale and the purchase of whole units, for the real sleeves

A listed order reaches the taxable lots by two calls: `lots::sell_listed`, which sells the lots a
list of picks names in one pass over the sleeve's tickets, and `lots::buy_units`, which buys whole
units as one lot of the purchase pool. This file proves both of the real sleeve and lifts them to the
household's contract for a listed order (`Execute.ListedJournal`), so `execute_spec` holds of the real
lots (`execute_real`), and an order whose every part fits for them is one `Execute.execute_of_returns`
carries out (`real_order_returns`).

The sale of one lot (`lot_sale`, then the observer's call after it, `sale_round`) is for the ticket at
the pass's place, with the tickets kept being those already passed and not sold out, then those not
yet reached. The lots of a pool are one order: each lot is paid its part, the pool's units sold
through it valued once less those before it (`poolSold`). The pass keeps what
it sold whether or not the list is met; it answers the cash only when every pick was sold in full, in
the order listed. A list whose places rise through the tickets, each pick selling some units and no
more than its lot holds, and whose cash fits (`ListedPlan`), is met, paid what `plannedPaid` says
(`inheritingListed_met`).

The purchase is one `receive` of exactly the units asked for, at a basis of what they are worth.

The lots realize each sale into the year's gains and rows, which the ledger lends them for the order
(`Spec.lend`, `Spec.kept`), on the terms of the month's day, and date each pool sold at a loss
(`inheritingLots_sell`). Recording a sale's row cannot fail, so the sale asks for no room in the rows it
is handed.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

section Shards

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
open Merrillfront.Simulator.Ledger.Year

variable {W : Type}


/-- **The invariant after the sale.** With the tickets `left` kept, the books as the sales left them
and a cache that reads those books, the sleeve's invariant holds again. -/
theorem SaleBooks.kept {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {records : Slice books.Books}
    {left : List (books.lots.Ticket books.lots.Scheduling)} {bm : ℕ → RustSpecBooks 2 W}
    {sold : List Sold} (st : SaleBooks index shards bs records left bm sold)
    {pools : alloc.vec.Vec (Array (U64 × U64) 2#usize)} {totals : Array (U64 × U64) 2#usize}
    (cached : pools.val.length = index.pools.val.length)
    (cache : CacheAt { index with pools := pools, totals := totals } (poolEntry bm))
    {lots : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)}
    (kept : lots.val = left) :
    LotsInv { index with lots := lots, pools := pools, totals := totals } records bm := by
  have shardAt : ∀ i raw, records.val[i]? = some raw → ∃ raw0, shards.val[i]? = some raw0 :=
    fun i raw at_i => by
      have inside : i < shards.length := by
        rw [← st.len]
        exact (List.getElem?_eq_some_iff.mp at_i).1
      exact ⟨_, List.getElem?_eq_getElem inside⟩
  have first : ∀ t ∈ lots.val, t ∈ left := fun t mem => kept ▸ mem
  have listed : ∀ t ∈ lots.val, t ∈ index.lots.val := fun t mem => st.sub.subset (first t mem)
  -- no total grows, since no pool entry does
  have sumLe : ∀ f g : ℕ → ℕ, (∀ p, f p ≤ g p) →
      ∑ p : Fin pools.val.length, f p ≤ ∑ p : Fin index.pools.val.length, g p := fun f g le => by
    rw [← Finset.sum_range f, ← Finset.sum_range g, cached]
    exact Finset.sum_le_sum fun p _ => le p
  have before : CacheOk index bs := inv.4
  have bound : ∀ o, o < 2 → (totals.val[o]!).1.val ≤ (index.totals.val[o]!).1.val ∧
      (totals.val[o]!).2.val ≤ (index.totals.val[o]!).2.val := fun o small => by
    have units := cache.units o small
    have cost := cache.cost o small
    dsimp only at units cost
    rw [units, cost, before.units o small, before.cost o small]
    exact ⟨sumLe (fun p => sharesIn (poolEntry bm p o)) (fun p => sharesIn (poolEntry bs p o))
        fun p => (st.shrink p o).1,
      sumLe (fun p => basisIn (poolEntry bm p o)) (fun p => basisIn (poolEntry bs p o))
        fun p => (st.shrink p o).2⟩
  refine ⟨st.walk.1, fun p inside => ?_, ?_, cacheOk_of ⟨cache.entries, cache.units, cache.cost⟩, ?_,
    fun t mem => ?_, fun t mem => ?_, ?_, fun i raw at_i a slot blk small found => ?_, ?_,
    ⟨?_, fun t mem => inv.entered.2 t (listed t mem)⟩, fun i raw at_i => ?_⟩
  · have inside' : p < pools.val.length := inside
    rw [st.len]
    exact inv.routed p (by omega)
  · show index.purchase_pool.val < pools.val.length
    rw [cached]
    exact inv.purchase
  · have b0 := bound 0 (by omega)
    have b1 := bound 1 (by omega)
    have fits := inv.fits
    show (totals.val[0]!).1.val + (totals.val[1]!).1.val ≤ U64.max ∧
      (totals.val[0]!).2.val + (totals.val[1]!).2.val ≤ U64.max
    exact ⟨by omega, by omega⟩
  · obtain ⟨inside, small⟩ := inv.ticketShard t (listed t mem)
    exact ⟨by rw [st.len]; exact inside, small⟩
  · obtain ⟨blk, found, sec⟩ := st.live t (first t mem)
    obtain ⟨-, -, -, cachedPool⟩ := inv.live t (listed t mem)
    refine ⟨blk, found, sec, ?_⟩
    show t.pool.val < pools.val.length
    rw [cached]
    exact cachedPool
  · show lots.val.Pairwise _
    rw [kept]
    exact List.Pairwise.sublist st.sub inv.distinct
  · -- a lot of the books after sat where a lot sat before; its ticket is not one of those dropped
    obtain ⟨raw0, at0⟩ := shardAt i raw at_i
    obtain ⟨blk0, found0⟩ := st.old i a slot blk found
    obtain ⟨t, here, shard, holding, slotEq⟩ := inv.complete i raw0 at0 a slot blk0 small found0
    have same : Acct.of t.holding = a := Fin.ext (by simp [Acct.of, holding])
    refine ⟨t, ?_, shard, holding, slotEq⟩
    show t ∈ lots.val
    rw [kept]
    by_contra out
    have gone := st.gone t here out
    rw [same, slotEq, shard, found] at gone
    exact absurd gone (by simp)
  · show TicketsSorted lots.val
    rw [kept]
    exact List.Pairwise.sublist st.sub inv.sorted
  · show (lots.val.map (·.metadata.entered.val)).Nodup
    rw [kept]
    exact List.Nodup.sublist (st.sub.map _) inv.entered.1
  · obtain ⟨raw0, at0⟩ := shardAt i raw at_i
    calc ∑ a : Acct, ((bm i).holdings.lots a).length = ∑ a : Acct, ((bs i).holdings.lots a).length :=
          Finset.sum_congr rfl fun a _ => st.slots i a
      _ ≤ _ := inv.slots i raw0 at0


/-! ## The purchase of whole units -/

/-- **`buy_units`.** No units changes nothing; units whose cost (their worth and the broker's
charge) or its Canadian cost has no value are refused and change nothing; otherwise it is one
`receive` into the purchase pool, at the holding the purchases use, of exactly the units, at a basis
of what they cost in the two countries. -/
theorem buy_units_spec {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) (units quote charge fx day : U64) :
    books.lots.buy_units intake poolBook index shards units quote charge fx day ⦃ out =>
      (units.val = 0 ∧ out = (.Ok (), index, shards)) ∨
      (units.val ≠ 0 ∧ (∀ c, worthV units.val quote.val = some c → top < c + charge.val) ∧
        ∃ why, out = (.Err why, index, shards)) ∨
      (units.val ≠ 0 ∧ (∃ c, worthV units.val quote.val = some c ∧ c + charge.val ≤ top ∧
          convertV (c + charge.val) fx.val = none) ∧
        ∃ why, out = (.Err why, index, shards)) ∨
      (units.val ≠ 0 ∧ ∃ (cents canadian : U64) (acquired : Date),
        (worthV units.val quote.val).map (· + charge.val) = some cents.val ∧
        convertV cents.val fx.val = some canadian.val ∧ acquired.days = day.val ∧
        ReceivePost index shards bs 2#usize index.purchase_pool acquired units
          (Std.Array.make 2#usize [cents, canadian]) out) ⦄ := by
  unfold books.lots.buy_units
  split
  · rename_i h
    simp only [WP.spec_ok]
    exact Or.inl ⟨by rw [h]; rfl, trivial⟩
  rename_i h
  have hu : units.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
  step with Merrillfront.Simulator.Ledger.worth_spec units quote as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    refine Or.inr (Or.inl ⟨hu, fun c hc => ?_, _, rfl⟩)
    rw [← ho] at hc
    cases hc
  | some worth =>
    simp only [Option.map_some] at ho
    simp only [lift, bind_ok]
    have added := U64.checked_add_bv_spec worth charge
    cases hadd : U64.checked_add worth charge with
    | none =>
      rw [hadd] at added
      simp only [WP.spec_ok]
      refine Or.inr (Or.inl ⟨hu, fun c hc => ?_, _, rfl⟩)
      rw [← ho] at hc
      obtain rfl := Option.some.inj hc
      simp only [top]
      scalar_tac
    | some cents =>
      rw [hadd] at added
      simp only
      step with convert_spec cents fx as ⟨o1, ho1⟩
      cases o1 with
      | none =>
        simp only [WP.spec_ok]
        refine Or.inr (Or.inr (Or.inl ⟨hu, ⟨worth.val, ho.symm, ?_, ?_⟩, _, rfl⟩))
        · have := cents.hBounds
          simp only [top]
          scalar_tac
        · rw [← added.2.1]
          simpa using ho1.symm
      | some canadian =>
        simp only [Option.map_some] at ho1
        obtain ⟨acquired, acquiredEq⟩ := exists_date day.val
        rw [purchase_eq]
        have := receive_spec inv 2#usize index.purchase_pool acquired day units quote
          (Std.Array.make 2#usize [cents, canadian]) (by simp) inv.purchase acquiredEq.symm
        apply WP.spec_mono this
        intro out post
        refine Or.inr (Or.inr (Or.inr ⟨hu, cents, canadian, acquired, ?_, ho1.symm, acquiredEq, post⟩))
        rw [← ho, Option.map_some, added.2.1]

/-- The purchase of whole units keeps the number of shards and the purchase pool. -/
theorem buy_units_frame {S : Type} (I1 : books.lots.Intake S) (I2 : books.lots.PoolBook S)
    (index : books.lots.Index) (records : Slice S) (units quote charge fx day : U64)
    (r : core.result.Result Unit Str) (index' : books.lots.Index) (records' : Slice S)
    (h : books.lots.buy_units I1 I2 index records units quote charge fx day =
      Result.ok (r, index', records')) :
    records'.length = records.length ∧ index'.purchase_pool = index.purchase_pool := by
  have fin : ∀ (r0 : core.result.Result Unit Str) (i0 : books.lots.Index) (rs : Slice S),
      (Result.ok (r0, i0, rs) : Result _) = Result.ok (r, index', records') →
      i0 = index ∧ rs = records → records'.length = records.length ∧ index'.purchase_pool = index.purchase_pool := by
    intro r0 i0 rs e ⟨h1, h2⟩
    simp only [Result.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    subst h1 h2; exact ⟨rfl, rfl⟩
  unfold books.lots.buy_units at h
  split at h
  · exact fin _ _ _ h ⟨rfl, rfl⟩
  obtain ⟨o, -, h⟩ := bind_eq_ok' h
  cases o with
  | none => exact fin _ _ _ h ⟨rfl, rfl⟩
  | some worth =>
    dsimp only at h
    simp only [lift, bind_ok] at h
    cases hadd : U64.checked_add worth charge with
    | none => rw [hadd] at h; exact fin _ _ _ h ⟨rfl, rfl⟩
    | some cents =>
      rw [hadd] at h
      dsimp only at h
      obtain ⟨o1, -, h⟩ := bind_eq_ok' h
      cases o1 with
      | none => exact fin _ _ _ h ⟨rfl, rfl⟩
      | some canadian =>
        dsimp only at h
        exact ⟨receive_len _ _ _ _ _ _ _ _ _ _ _ _ _ h, (receive_frame _ _ _ _ _ _ _ _ _ _ _ _ _ h).1⟩

/-! ## The listed sale's pass over the tickets -/

/-- **`note_loss`.** The pool joins the list when the lot was sold at a loss in either country,
while the list is shorter than a vector can be. -/
theorem note_loss_spec (lost : Array Bool 2#usize) (pool : Usize) (losses : alloc.vec.Vec Usize) :
    books.lots.note_loss lost pool losses ⦃ out =>
      out.val.map (·.val) = if (lost.val[0]! || lost.val[1]!) = true ∧
          (losses.val.map (·.val)).length < Usize.max
        then losses.val.map (·.val) ++ [pool.val] else losses.val.map (·.val) ⦄ := by
  unfold books.lots.note_loss
  rw [List.length_map]
  have us0 : books.lots.US = 0#usize := by unfold books.lots.US; rfl
  have len : lost.val.length = 2 := by simp
  rw [us0, canada_eq]
  step with Array.index_usize_spec lost 0#usize (by simp [len]) as ⟨b0, b0_eq⟩
  have push : losses.val.length < Usize.max →
      alloc.vec.Vec.push losses pool ⦃ out => out.val.map (·.val) = losses.val.map (·.val) ++ [pool.val] ⦄ :=
    fun room => by
      step with alloc.vec.Vec.push_spec losses pool room as ⟨out, hout⟩
      simp [hout]
  have at0 : b0 = lost.val[0]! := by rw [b0_eq]; exact (getElem!_pos lost.val 0 (by simp [len])).symm
  split
  · rename_i yes
    by_cases room : losses.val.length < Usize.max
    · have room' : alloc.vec.Vec.len losses < core.num.Usize.MAX := by scalar_tac
      simp only [room', ↓reduceIte, ← at0, yes, Bool.true_or, room, and_self]
      exact push room
    · have full : ¬alloc.vec.Vec.len losses < core.num.Usize.MAX := by scalar_tac
      simp only [full, ↓reduceIte, room, and_false, WP.spec_ok]
  · rename_i no
    step with Array.index_usize_spec lost 1#usize (by simp [len]) as ⟨b1, b1_eq⟩
    have at1 : b1 = lost.val[1]! := by rw [b1_eq]; exact (getElem!_pos lost.val 1 (by simp [len])).symm
    have no' : lost.val[0]! = false := by rw [← at0]; simpa using no
    split
    · rename_i yes
      by_cases room : losses.val.length < Usize.max
      · have room' : alloc.vec.Vec.len losses < core.num.Usize.MAX := by scalar_tac
        simp only [room', ↓reduceIte, no', ← at1, yes, Bool.false_or, room, and_self]
        exact push room
      · have full : ¬alloc.vec.Vec.len losses < core.num.Usize.MAX := by scalar_tac
        simp only [full, ↓reduceIte, room, and_false, WP.spec_ok]
    · rename_i no1
      have no1' : lost.val[1]! = false := by rw [← at1]; simpa using no1
      simp only [no', no1', Bool.false_or, Bool.false_eq_true, false_and, ↓reduceIte, WP.spec_ok]

/-- The pools of the lots `sold` at a loss after the pools `before`, cut at what a vector holds. -/
def lossesAfter (fx : ℕ) (before : List ℕ) (sold : List Sold) : List ℕ :=
  (before ++ (sold.filter fun s => lostFor fx s.changes).map (·.ticket.pool.val)).take Usize.max

/-- What the books would record of each lot sold, after the flags `before`, cut at what a vector
holds: whether one of its owners has a US gain below zero, and whether one has a Canadian gain
below zero. -/
def flagsAfter (fx : ℕ) (before : List (List Bool)) (sold : List Sold) : List (List Bool) :=
  (before ++ sold.map fun s => [lostIn fx s.changes Prod.fst, lostIn fx s.changes Prod.snd]).take Usize.max

/-- One more pool joins a list cut at what a vector holds while it is shorter than that. -/
theorem take_push {α : Type} {l : List α} {n : ℕ} (x : α) :
    (if (l.take n).length < n then l.take n ++ [x] else l.take n) = (l ++ [x]).take n := by
  split
  · rename_i short
    rw [List.length_take] at short
    have fits : l.length < n := by omega
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by simp; omega)]
  · rename_i full
    rw [List.length_take] at full
    rw [List.take_append_of_le_length (by omega)]

/-- The units the running totals `run` hold for pool `p`: none past their end. -/
def runAt (run : List U64) (p : ℕ) : ℕ := ((run[p]?).map (·.val)).getD 0

/-- The units of pool `p` among the lots `sold`, at most the largest count: one order a pool. -/
def poolSold (sold : List Sold) (p : ℕ) : ℕ :=
  min (((sold.filter fun s => s.ticket.pool.val = p).map (·.shares)).sum) U64.max

/-- **`sold_of`.** The running total of a pool: none past the totals' end. -/
theorem sold_of_spec (run : Slice U64) (pool : Usize) :
    books.lots.sold_of run pool ⦃ b => b.val = runAt run.val pool.val ⦄ := by
  unfold books.lots.sold_of
  dsimp only
  split
  · rename_i h
    have h' : pool.val < run.length := by scalar_tac
    step with Slice.index_usize_spec run pool h' as ⟨b, hb⟩
    have : pool.val < run.val.length := by simpa using h'
    simp [runAt, hb, List.getElem?_eq_getElem this]
  · rename_i h
    have : run.val.length ≤ pool.val := by scalar_tac
    simp [runAt, List.getElem?_eq_none this]

/-- **`add_sold`.** `take` more units of a pool within the totals, at most the largest count; the
other totals stay. -/
theorem add_sold_spec (run : Slice U64) (pool : Usize) (take : U64) :
    books.lots.add_sold run pool take ⦃ out => out.val.length = run.val.length ∧
      ∀ q, runAt out.val q = if q = pool.val ∧ pool.val < run.val.length
        then soldThrough (runAt run.val q) take.val else runAt run.val q ⦄ := by
  unfold books.lots.add_sold
  dsimp only
  split
  · rename_i h
    have h' : pool.val < run.length := by scalar_tac
    have h'' : pool.val < run.val.length := by simpa using h'
    step with Slice.index_usize_spec run pool h' as ⟨b, hb⟩
    step with through_spec b take as ⟨c, hc⟩
    step with Slice.update_spec run pool c h' as ⟨out, hout⟩
    subst hout
    refine ⟨by simp, fun q => ?_⟩
    by_cases e : q = pool.val
    · subst e
      simp [runAt, h'', hc, hb]
    · simp [runAt, e, List.getElem?_set_ne (Ne.symm e)]
  · rename_i h
    have : ¬ pool.val < run.val.length := by scalar_tac
    simp [this]

/-- One more lot of pool `p` sold: its units join the pool's total; another pool's stays. -/
theorem poolSold_append (sold : List Sold) (s : Sold) (p : ℕ) :
    poolSold (sold ++ [s]) p =
      if s.ticket.pool.val = p then soldThrough (poolSold sold p) s.shares else poolSold sold p := by
  unfold poolSold soldThrough
  split
  · rename_i e
    simp only [List.filter_append, List.filter_cons, e, decide_true, ↓reduceIte, List.filter_nil,
      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    omega
  · rename_i e
    simp [List.filter_append, e]

/-- The units of pool `p` that the picks `done` sell, each its units, at most the largest count:
what the running total holds for it once they are sold. -/
def picksBefore (lots : List (books.lots.Ticket books.lots.Scheduling)) (done : List books.lots.Pick)
    (p : ℕ) : ℕ :=
  min (((done.filter fun k => (lots[k.place.val]?).map (·.pool.val) = some p).map (·.units.val)).sum) U64.max

/-- What the lots at the places of the picks `rest` are paid, after the picks `done`, when each lot
sells its pick's units: its part of its pool's order after the units of the pool sold before it. -/
def plannedPaid (lots : List (books.lots.Ticket books.lots.Scheduling)) (quote : ℕ) :
    List books.lots.Pick → List books.lots.Pick → ℕ
  | _, [] => 0
  | done, k :: rest =>
    orderPaid quote k.charge.val k.order.val (picksBefore lots done ((lots[k.place.val]?).elim 0 (·.pool.val)))
        k.units.val +
      plannedPaid lots quote (done ++ [k]) rest

/-- A list of picks the sale meets: its places rise and name tickets of the index, each pick sells
some units and no more than the records read for its lot, and what all are paid fits a `u64`. -/
structure ListedPlan (index : books.lots.Index) (records : Slice books.Books) (picks : List books.lots.Pick)
    (quote : ℕ) : Prop where
  rising : picks.Pairwise fun k k' => k.place.val < k'.place.val
  placed : ∀ k ∈ picks, k.place.val < index.lots.val.length
  held : ∀ k ∈ picks, ∀ t, index.lots.val[k.place.val]? = some t →
    0 < k.units.val ∧ k.units.val ≤ indexedVolume records t
  fits : plannedPaid index.lots.val quote [] picks ≤ U64.max

/-- On course for a plan, at place `i`: the list is met, the first `next` picks are placed before
`i` and the next one not, and the cash with what the rest are paid is what all of them are. -/
def OnCourse (lots : List (books.lots.Ticket books.lots.Scheduling)) (picks : List books.lots.Pick)
    (quote paid : ℕ) (met : Bool) (next i : ℕ) : Prop :=
  met = true ∧ next ≤ picks.length ∧ (∀ j k, j < next → picks[j]? = some k → k.place.val < i) ∧
    (∀ k, picks[next]? = some k → i ≤ k.place.val) ∧
    paid + plannedPaid lots quote (picks.take next) (picks.drop next) = plannedPaid lots quote [] picks

theorem sums_of_map (lots : List (books.lots.Ticket books.lots.Scheduling)) (p : ℕ) :
    ∀ (sold : List Sold) (done : List books.lots.Pick),
      sold.map (fun s => (some s.ticket, s.shares)) = done.map (fun k => (lots[k.place.val]?, k.units.val)) →
      ((sold.filter fun s => s.ticket.pool.val = p).map (·.shares)).sum =
        ((done.filter fun k => (lots[k.place.val]?).map (·.pool.val) = some p).map (·.units.val)).sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, k :: ks, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨ht, hs⟩, rest⟩ := h
    have ih := sums_of_map lots p ss ks rest
    rw [List.filter_cons, List.filter_cons, ← ht]
    by_cases e : s.ticket.pool.val = p
    · simp [e, ih, hs]
    · simp [e, ih]

/-- The running total of a pool, for lots sold as the picks `done` list them. -/
theorem poolSold_of_map (lots : List (books.lots.Ticket books.lots.Scheduling)) (p : ℕ) (sold : List Sold)
    (done : List books.lots.Pick)
    (h : sold.map (fun s => (some s.ticket, s.shares)) = done.map (fun k => (lots[k.place.val]?, k.units.val))) :
    poolSold sold p = picksBefore lots done p := by
  unfold poolSold picksBefore
  rw [sums_of_map lots p sold done h]

/-- The lots sold as the picks `done` list them, all placed before `i`, do not include the ticket at `i`. -/
theorem not_sold_of_map {lots : List (books.lots.Ticket books.lots.Scheduling)} (nd : lots.Nodup)
    {sold : List Sold} {done : List books.lots.Pick} {i : ℕ} {t : books.lots.Ticket books.lots.Scheduling}
    (h : sold.map (fun s => (some s.ticket, s.shares)) = done.map (fun k => (lots[k.place.val]?, k.units.val)))
    (before : ∀ k ∈ done, k.place.val < i) (at_i : lots[i]? = some t) : t ∉ sold.map (·.ticket) := by
  intro mem
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
  have : (some s.ticket, s.shares) ∈ done.map (fun k => (lots[k.place.val]?, k.units.val)) := by
    rw [← h]; exact List.mem_map_of_mem hs
  obtain ⟨k, hk, e⟩ := List.mem_map.mp this
  simp only [Prod.mk.injEq] at e
  obtain ⟨b1, e1⟩ := List.getElem?_eq_some_iff.mp e.1
  obtain ⟨b2, e2⟩ := List.getElem?_eq_some_iff.mp at_i
  have := (nd.getElem_inj_iff (hi := b1) (hj := b2)).mp (e1.trans e2.symm)
  have := before k hk
  omega

/-- The listed sale between two tickets of its pass, when the lots `sold` are sold and the books are
`bm`: the shards stand for those books with the tickets `kept` not sold out, the observer's state
reads them and holds the rows of the lots sold, the pools of the lots sold at a loss follow those
the caller gave (`losses0`), each lot's flags of a loss follow those the caller gave (`flags0`), the
running totals `run` hold each pool's units sold, each lot was paid
its part of its pool's order, and while the list is
met the cash is exactly what the lots were paid and the lots sold are, in order, those at the places
of the first `next` picks, each of its pick's units. -/
structure ListedAt {T : Type} (TermsInst : books.lots.Terms T) (index : books.lots.Index)
    (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W) (picks : Slice books.lots.Pick)
    (quote fx : U64) (terms : T) (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize) (losses0 : alloc.vec.Vec Usize)
    (flags0 : alloc.vec.Vec (Array Bool 2#usize)) (bm : ℕ → RustSpecBooks 2 W)
    (sold : List Sold) (records : Slice books.Books) (losses : alloc.vec.Vec Usize)
    (flags : alloc.vec.Vec (Array Bool 2#usize)) (effects : books.lots.Effects T)
    (kept : List (books.lots.Ticket books.lots.Scheduling)) (run : List U64) (paid : U64) (met : Bool)
    (next : ℕ) : Prop where
  state : SaleBooks index shards bs records kept bm sold
  observer : SaleEff TermsInst index fx terms gains rows bm sold effects
  /-- The pools of the lots sold at a loss, at an exchange rate that is not zero. -/
  lossy : fx.val ≠ 0 → losses.val.map (·.val) = lossesAfter fx.val (losses0.val.map (·.val)) sold
  /-- Each lot's flags of a loss in each country, at an exchange rate that is not zero. -/
  flagged : fx.val ≠ 0 → flags.val.map (·.val) = flagsAfter fx.val (flags0.val.map (·.val)) sold
  /-- A running total for each pool: the units of it sold so far. -/
  runLen : run.length = index.pools.val.length
  running : ∀ p, p < index.pools.val.length → runAt run p = poolSold sold p
  /-- The lots of a pool are one order: each lot is paid its part, after the pool's units sold
  before it, less its part of the order's charge, as the pick naming it gives them. -/
  each : ∀ k s, sold[k]? = some s → ∃ p ∈ picks.val, index.lots.val[p.place.val]? = some s.ticket ∧
    s.proceeds = orderPaid quote.val p.charge.val p.order.val
      (poolSold (sold.take k) s.ticket.pool.val) s.shares
  /-- While the list is met: the cash, and which lots were sold. -/
  whenMet : met = true → paid.val = (sold.map (·.proceeds)).sum ∧
    sold.map (fun s => (some s.ticket, s.shares)) =
      (picks.val.take next).map fun p => (index.lots.val[p.place.val]?, p.units.val)
  /-- With no picks the list stays met, none of it taken. -/
  noPicks : picks.val = [] → met = true ∧ next = 0

/-- **The listed sale's pass.** From place `i`, with the tickets passed and not sold out in `kept`,
the pass returns, and at its end the state is as `ListedAt` says with exactly the tickets it kept. -/
theorem sell_listed_loop_spec {T : Type} (TermsInst : books.lots.Terms T) {index : books.lots.Index}
    {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs)
    (picks : Slice books.lots.Pick) (quote fx : U64) (terms : T)
    (gains : Array (Array I64 3#usize) 2#usize) (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize)
    (losses0 : alloc.vec.Vec Usize) (flags0 : alloc.vec.Vec (Array Bool 2#usize))
    (long : ∀ day, ∃ b, TermsInst.long terms day = .ok b)
    (records : Slice books.Books) (losses : alloc.vec.Vec Usize)
    (flags : alloc.vec.Vec (Array Bool 2#usize)) (effects : books.lots.Effects T)
    (kept : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (run : alloc.vec.Vec U64)
    (paid : U64) (met : Bool)
    (next i : Usize) (inside : i.val ≤ index.lots.val.length)
    (first : kept.val.Sublist (index.lots.val.take i.val))
    (ready : ∃ (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold),
      ListedAt TermsInst index shards bs picks quote fx terms gains rows losses0 flags0 bm sold records
        losses flags effects (kept.val ++ index.lots.val.drop i.val) run.val paid met next.val)
    (course : ListedPlan index shards picks.val quote.val →
      OnCourse index.lots.val picks.val quote.val paid.val met next.val i.val) :
    books.lots.sell_listed_loop saleBook poolBook TermsInst index.lots records picks quote fx losses flags
        effects kept run paid met next i ⦃ out =>
      (∃ (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold) (run' : List U64),
        ListedAt TermsInst index shards bs picks quote fx terms gains rows losses0 flags0 bm sold out.1
          out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2.1.val run' out.2.2.2.2.2.1 out.2.2.2.2.2.2.1
          out.2.2.2.2.2.2.2.val) ∧
      (ListedPlan index shards picks.val quote.val → out.2.2.2.2.2.2.1 = true ∧
        out.2.2.2.2.2.2.2.val = picks.val.length ∧
        out.2.2.2.2.2.1.val = plannedPaid index.lots.val quote.val [] picks.val) ⦄ := by
  unfold books.lots.sell_listed_loop
  apply loop.spec_decr_nat
    (measure := fun (x : Slice books.Books × alloc.vec.Vec Usize × alloc.vec.Vec (Array Bool 2#usize) ×
        books.lots.Effects T × alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) ×
        alloc.vec.Vec U64 × U64 × Bool × Usize × Usize) =>
      index.lots.val.length - x.2.2.2.2.2.2.2.2.2.val)
    (inv := fun (x : Slice books.Books × alloc.vec.Vec Usize × alloc.vec.Vec (Array Bool 2#usize) ×
        books.lots.Effects T × alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) ×
        alloc.vec.Vec U64 × U64 × Bool × Usize × Usize) =>
      x.2.2.2.2.2.2.2.2.2.val ≤ index.lots.val.length ∧
      x.2.2.2.2.1.val.Sublist (index.lots.val.take x.2.2.2.2.2.2.2.2.2.val) ∧
      (ListedPlan index shards picks.val quote.val →
        OnCourse index.lots.val picks.val quote.val x.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.1
          x.2.2.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.2.2.val) ∧
      ∃ (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold),
        ListedAt TermsInst index shards bs picks quote fx terms gains rows losses0 flags0 bm sold x.1 x.2.1
          x.2.2.1 x.2.2.2.1 (x.2.2.2.2.1.val ++ index.lots.val.drop x.2.2.2.2.2.2.2.2.2.val)
          x.2.2.2.2.2.1.val x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1.val)
  · rintro ⟨records1, losses1, flags1, effects1, kept1, run1, paid1, met1, next1, i1⟩
      ⟨inside1, first1, course1, bm, sold, at1⟩
    dsimp only at inside1 first1 course1 at1 ⊢
    unfold books.lots.sell_listed_loop.body
    dsimp only
    split
    · -- a ticket is left: its turn
      have here : i1.val < index.lots.val.length := by scalar_tac
      have here' : i1.val < index.lots.length := by simp only [alloc.vec.Vec.length]; omega
      step with alloc.vec.Vec.index_usize_spec index.lots i1 here' as ⟨t, ht⟩
      have found : index.lots.val[i1.val]? = some t := by
        rw [ht]
        exact List.getElem?_eq_getElem here
      have dropEq : index.lots.val.drop i1.val = t :: index.lots.val.drop (i1.val + 1) := by
        rw [ht]
        exact List.drop_eq_getElem_cons here
      have nodup : (index.lots.val.take i1.val ++ t :: index.lots.val.drop (i1.val + 1)).Nodup := by
        rw [← dropEq, List.take_append_drop]
        exact tickets_nodup inv
      have notKept : t ∉ kept1.val := fun mem =>
        (List.nodup_append.mp nodup).2.2 t (first1.subset mem) t List.mem_cons_self rfl
      have notLater : t ∉ index.lots.val.drop (i1.val + 1) :=
        (List.nodup_cons.mp (List.nodup_append.mp nodup).2.1).1
      have mem : t ∈ kept1.val ++ index.lots.val.drop i1.val :=
        List.mem_append_right _ (by rw [dropEq]; exact List.mem_cons_self)
      have gone : dropTicket (kept1.val ++ index.lots.val.drop i1.val) t =
          kept1.val ++ index.lots.val.drop (i1.val + 1) := by
        rw [dropEq]
        exact dropTicket_middle notKept notLater
      have room : kept1.val.length < Usize.max := by
        have short := first1.length_le
        rw [List.length_take] at short
        have fits := index.lots.property
        omega
      have poolIn : t.pool.val < index.pools.val.length := by
        obtain ⟨_, _, _, lt⟩ := inv.live t (List.mem_of_getElem? found)
        exact lt
      refine WP.spec_bind
        (Pₘ := fun (y : Slice books.Books × alloc.vec.Vec Usize × alloc.vec.Vec (Array Bool 2#usize) ×
            books.lots.Effects T × alloc.vec.Vec U64 × U64 × Bool × Usize ×
            books.lots.Ticket books.lots.Scheduling × Bool) =>
          y.2.2.2.2.2.2.2.2.1 = t ∧
          (ListedPlan index shards picks.val quote.val →
            OnCourse index.lots.val picks.val quote.val y.2.2.2.2.2.1.val y.2.2.2.2.2.2.1
              y.2.2.2.2.2.2.2.1.val (i1.val + 1)) ∧
          ∃ (bm' : ℕ → RustSpecBooks 2 W) (sold' : List Sold),
            ListedAt TermsInst index shards bs picks quote fx terms gains rows losses0 flags0 bm' sold' y.1
              y.2.1 y.2.2.1 y.2.2.2.1
              (bif y.2.2.2.2.2.2.2.2.2 then kept1.val ++ index.lots.val.drop (i1.val + 1)
                else kept1.val ++ index.lots.val.drop i1.val)
              y.2.2.2.2.1.val y.2.2.2.2.2.1 y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.1.val) ?_ ?_
      · -- what the turn does to the books, the observer, the running totals and the cash
        split
        · have inPicks : next1.val < picks.length := by scalar_tac
          have filled : picks.val ≠ [] := fun e => by
            have l : next1.val < picks.val.length := inPicks
            rw [e] at l
            exact Nat.not_lt_zero _ l
          step with Slice.index_usize_spec picks next1 inPicks as ⟨p, hp⟩
          have inP : next1.val < picks.val.length := inPicks
          have pIn : p ∈ picks.val := by rw [hp]; exact List.getElem_mem inP
          have atNext : picks.val[next1.val]? = some p := by rw [hp]; exact List.getElem?_eq_getElem inP
          split
          · -- the next pick names this ticket: its lot is sold, after its pool's units sold before
            rename_i place
            step as ⟨next2, hnext2⟩
            step with sold_of_spec (alloc.vec.Vec.deref run1) t.pool as ⟨before, hbefore⟩
            have beforeEq : before.val = poolSold sold t.pool.val := by
              rw [hbefore, alloc.vec.Vec.deref, Slice.from_val]
              exact at1.running _ poolIn
            -- on a plan: the lot holds its pick's units still, and its units before are the picks'
            have lotAt : index.lots.val[p.place.val]? = some t := by rw [place, found]
            have pl : p.place.val = i1.val := by rw [place]
            have onPlan : ListedPlan index shards picks.val quote.val →
                met1 = true ∧ 0 < p.units.val ∧ p.units.val ≤ indexedVolume records1 t ∧
                before.val = picksBefore index.lots.val (picks.val.take next1.val) t.pool.val := by
              intro plan
              obtain ⟨was, -, placed, -, -⟩ := course1 plan
              obtain ⟨-, matched⟩ := at1.whenMet was
              have unsold := not_sold_of_map (tickets_nodup inv) matched (fun k hk => by
                obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hk
                rw [List.getElem?_take] at hj
                split at hj
                · exact placed j k (by assumption) hj
                · cases hj) found
              have kept := at1.state.fresh t mem unsold
              obtain ⟨blk0, here0, vol0⟩ := (SaleBooks.start inv).volume inv (List.mem_of_getElem? found)
              obtain ⟨blk, here, vol⟩ := at1.state.volume inv mem
              rw [kept, here0] at here
              obtain rfl := Option.some.inj (Option.some.inj here)
              obtain ⟨pos, le⟩ := plan.held p pIn t lotAt
              refine ⟨was, pos, by omega, ?_⟩
              rw [beforeEq]
              exact poolSold_of_map _ _ _ _ matched
            rw [ticket_selection_spec]
            simp only [bind_ok]
            refine WP.spec_bind
              (spec_with_result (lot_sale inv at1.state mem before p.units
                { quote, charge := p.charge, units := p.order } false)) ?_
            rintro ⟨o, records2⟩ ⟨returned, -, posting⟩
            simp only [uncurry_apply_pair]
            by_cases none : takeShares false p.units.val (indexedVolume records1 t) = 0
            · -- a pick of no units: nothing is sold and the list is not met
              rw [ite_eq_left none] at posting
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj posting
              simp only [bind_ok]
              refine (WP.spec_ok _).mpr ⟨rfl, fun plan => absurd none ?_, bm, sold,
                { state := at1.state
                  observer := at1.observer
                  lossy := at1.lossy
                  flagged := at1.flagged
                  runLen := at1.runLen
                  running := at1.running
                  each := at1.each
                  whenMet := fun h => absurd h Bool.false_ne_true
                  noPicks := fun e => absurd e filled }⟩
              obtain ⟨-, pos, le, -⟩ := onPlan plan
              simp only [takeShares, Bool.false_eq_true, ↓reduceIte]
              omega
            · rw [ite_eq_right none] at posting
              obtain ⟨sale, bm0, changes0, reply, lot0⟩ := posting
              dsimp only at reply
              subst reply
              have sell : books.lots.sell_lot saleBook books.lots.Order.Insts.BooksLotsProceeds records1
                  (ticketSelection t) before p.units false
                  { quote, charge := p.charge, units := p.order } = .ok (some sale, records2) :=
                returned
              dsimp only
              step with losses_of_spec sale.receipt fx (by simpa using lot0.reports.1)
                (fun c mem => lot0.samePeople c mem ▸ lot0.once) as ⟨lost, lostVal⟩
              step with sale_round TermsInst inv long at1.state at1.observer mem before p.units
                { quote, charge := p.charge, units := p.order } false sell as ⟨effects2, bm', s, ticketEq, shares, proceeds, _, take, left, st', ef', below⟩
              have lostEq : fx.val ≠ 0 → lost.val = [lostIn fx.val s.changes Prod.fst,
                  lostIn fx.val s.changes Prod.snd] := fun ne => by
                rw [lostVal, below ne Prod.fst rfl, below ne Prod.snd rfl]
              step with note_loss_spec lost t.pool losses1 as ⟨losses2, losses2Eq⟩
              have lossy2 : fx.val ≠ 0 →
                  losses2.val.map (·.val) = lossesAfter fx.val (losses0.val.map (·.val)) (sold ++ [s]) := by
                intro ne
                have either : (lost.val[0]! || lost.val[1]!) = lostFor fx.val s.changes := by
                  rw [lostEq ne]
                  rfl
                rw [losses2Eq, at1.lossy ne, either, ← ticketEq]
                unfold lossesAfter
                rw [List.filter_append, List.map_append, ← List.append_assoc]
                cases hl : lostFor fx.val s.changes
                · simp [hl]
                · simp only [List.filter_cons, hl, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
                    true_and]
                  exact take_push _
              apply WP.spec_bind (Pₘ := fun flags2 : alloc.vec.Vec (Array Bool 2#usize) =>
                fx.val ≠ 0 → flags2.val.map (·.val) = flagsAfter fx.val (flags0.val.map (·.val)) (sold ++ [s]))
              · have grown : fx.val ≠ 0 → ∀ l : List (List Bool),
                    l = (if (flags1.val.map (·.val)).length < Usize.max
                      then flags1.val.map (·.val) ++ [lost.val] else flags1.val.map (·.val)) →
                    l = flagsAfter fx.val (flags0.val.map (·.val)) (sold ++ [s]) := by
                  intro ne l eq
                  rw [eq, at1.flagged ne, lostEq ne]
                  unfold flagsAfter
                  rw [List.map_append, ← List.append_assoc]
                  exact take_push _
                split
                · rename_i room
                  have room' : flags1.val.length < Usize.max := by scalar_tac
                  step with alloc.vec.Vec.push_spec flags1 lost room' as ⟨flags2, hflags2⟩
                  exact grown (by assumption) _ (by simp [hflags2, room'])
                · rename_i full
                  have full' : ¬flags1.val.length < Usize.max := by scalar_tac
                  simp only [WP.spec_ok]
                  intro ne
                  exact grown ne _ (by simp [full'])
              intro flags2 flagged2
              step with order_cents_spec { quote, charge := p.charge, units := p.order } before
                sale.take as ⟨c, cEq⟩
              have st2 : SaleBooks index shards bs records2
                  (bif sale.exhausted then kept1.val ++ index.lots.val.drop (i1.val + 1)
                    else kept1.val ++ index.lots.val.drop i1.val) bm' (sold ++ [s]) := by
                cases hx : sale.exhausted
                · rw [hx, ite_eq_right Bool.false_ne_true] at st'
                  exact st'
                · rw [hx, ite_eq_left rfl, gone] at st'
                  exact st'
              have inPicks' : next1.val < picks.val.length := inPicks
              have takeEq : picks.val.take next2.val = picks.val.take next1.val ++ [p] := by
                rw [hnext2, List.take_add_one, List.getElem?_eq_getElem inPicks', Option.toList_some, hp]
              -- on a plan: the lot sells its pick's units, and the cash stays on course
              have cPlan : ListedPlan index shards picks.val quote.val →
                  sale.left.val = 0 ∧ paid1.val + c.val +
                    plannedPaid index.lots.val quote.val (picks.val.take next2.val) (picks.val.drop next2.val) =
                    plannedPaid index.lots.val quote.val [] picks.val := by
                intro plan
                obtain ⟨-, pos, le, bEq⟩ := onPlan plan
                obtain ⟨-, -, -, -, total⟩ := course1 plan
                have tk : sale.take.val = p.units.val := by
                  rw [take]
                  simp only [takeShares, Bool.false_eq_true, ↓reduceIte]
                  omega
                refine ⟨by rw [left, tk]; simp, ?_⟩
                have dropEq' : picks.val.drop next1.val = p :: picks.val.drop next2.val := by
                  rw [hnext2, hp]
                  exact List.drop_eq_getElem_cons inPicks'
                have cv : c.val = orderPaid quote.val p.charge.val p.order.val
                    (picksBefore index.lots.val (picks.val.take next1.val) t.pool.val) p.units.val := by
                  rw [cEq, ← bEq, tk]
                rw [← total, dropEq', plannedPaid, ← takeEq, lotAt]
                simp only [Option.elim]
                omega
              have courseAfter : ∀ (paid2 : U64) (met2 : Bool),
                  (ListedPlan index shards picks.val quote.val → met2 = true ∧ paid2.val = paid1.val + c.val) →
                  ListedPlan index shards picks.val quote.val →
                    OnCourse index.lots.val picks.val quote.val paid2.val met2 next2.val (i1.val + 1) := by
                intro paid2 met2 h plan
                obtain ⟨m2, p2⟩ := h plan
                obtain ⟨-, -, placed, -, -⟩ := course1 plan
                obtain ⟨-, sumEq⟩ := cPlan plan
                refine ⟨m2, by omega, fun j k hj hk => ?_, fun k hk => ?_, by rw [p2]; omega⟩
                · by_cases lt : j < next1.val
                  · have := placed j k lt hk
                    omega
                  · have : j = next1.val := by omega
                    subst this
                    rw [atNext] at hk
                    obtain rfl := Option.some.inj hk
                    omega
                · obtain ⟨hb, hk'⟩ := List.getElem?_eq_some_iff.mp hk
                  have r := List.pairwise_iff_getElem.mp plan.rising next1.val next2.val inPicks' hb (by omega)
                  rw [← hp, hk'] at r
                  omega
              -- the running totals after the lot: its pool's grows by the units it gave
              have runAfter : ∀ run2 : List U64, run2.length = run1.val.length →
                  (∀ q, runAt run2 q = if q = t.pool.val ∧ t.pool.val < run1.val.length
                    then soldThrough (runAt run1.val q) sale.take.val else runAt run1.val q) →
                  ∀ q, q < index.pools.val.length → runAt run2 q = poolSold (sold ++ [s]) q := by
                intro run2 _ eq q hq
                rw [eq q, poolSold_append, ticketEq, shares, ← at1.running q hq]
                have : t.pool.val < run1.val.length := by rw [at1.runLen]; exact poolIn
                by_cases e : q = t.pool.val
                · subst e; simp [this]
                · simp [e, Ne.symm e]
              -- the state after the lot, for the cash and the answer the code keeps
              have after : ∀ (run2 : List U64) (paid2 : U64) (met2 : Bool),
                  run2.length = run1.val.length →
                  (∀ q, runAt run2 q = if q = t.pool.val ∧ t.pool.val < run1.val.length
                    then soldThrough (runAt run1.val q) sale.take.val else runAt run1.val q) →
                  (met2 = true → met1 = true ∧ paid2.val = paid1.val + c.val ∧ sale.left.val = 0) →
                  ∃ (bm' : ℕ → RustSpecBooks 2 W) (sold' : List Sold),
                    ListedAt TermsInst index shards bs picks quote fx terms gains rows losses0 flags0 bm'
                      sold' records2 losses2 flags2 effects2
                      (bif sale.exhausted then kept1.val ++ index.lots.val.drop (i1.val + 1)
                        else kept1.val ++ index.lots.val.drop i1.val)
                      run2 paid2 met2 next2.val := fun run2 paid2 met2 len2 eq2 still =>
                ⟨bm', sold ++ [s],
                  { state := st2
                    observer := ef'
                    lossy := lossy2
                    flagged := flagged2
                    runLen := by rw [len2, ← at1.runLen]
                    running := runAfter run2 len2 eq2
                    each := fun k x at_k => by
                      by_cases lt : k < sold.length
                      · rw [List.getElem?_append_left lt] at at_k
                        rw [List.take_append_of_le_length lt.le]
                        exact at1.each k x at_k
                      · have hk : k = sold.length := by
                          have := (List.getElem?_eq_some_iff.mp at_k).1
                          simp at this; omega
                        subst hk
                        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at at_k
                        simp only [List.getElem?_cons_zero, Option.some.injEq] at at_k
                        subst at_k
                        refine ⟨p, ?_, ?_, ?_⟩
                        · rw [hp]
                          exact List.getElem_mem inPicks'
                        · rw [place, found, ticketEq]
                        · rw [List.take_append_of_le_length le_rfl, List.take_length, proceeds, shares,
                            ticketEq, ← beforeEq]
                    whenMet := fun h => by
                      obtain ⟨was, sum, nothing⟩ := still h
                      obtain ⟨paidEq, matched⟩ := at1.whenMet was
                      have units : s.shares = p.units.val := by
                        simp only [takeShares, Bool.false_eq_true, ↓reduceIte] at take left
                        omega
                      have last : (some s.ticket, s.shares) = (index.lots.val[p.place.val]?, p.units.val) := by
                        rw [place, found, ticketEq, units]
                      refine ⟨?_, ?_⟩
                      · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
                          List.sum_cons, List.sum_nil, Nat.add_zero]
                        omega
                      · rw [takeEq, List.map_append, List.map_append, matched]
                        exact congrArg (fun x => _ ++ [x]) last
                    noPicks := fun e => absurd e filled }⟩
              simp only [lift, bind_ok]
              have added := U64.checked_add_bv_spec paid1 c
              cases total : U64.checked_add paid1 c with
              | none =>
                simp only [bind_ok, alloc.vec.Vec.deref_mut]
                step with add_sold_spec _ t.pool sale.take as ⟨run2, len2, eq2⟩
                refine ⟨fun plan => ?_, after _ paid1 false (by exact len2) (by exact eq2)
                  fun h => absurd h Bool.false_ne_true⟩
                exfalso
                obtain ⟨-, sumEq⟩ := cPlan plan
                have := plan.fits
                rw [total] at added
                simp only at added
                omega
              | some sum =>
                rw [total] at added
                simp only [bind_ok, alloc.vec.Vec.deref_mut]
                step with add_sold_spec _ t.pool sale.take as ⟨run2, len2, eq2⟩
                split
                · rename_i something
                  simp only [uncurry_apply_pair, bind_ok]
                  refine (WP.spec_ok _).mpr ⟨rfl, fun plan => ?_, (after run2.val sum false (by exact len2)
                    (by exact eq2) fun h => absurd h Bool.false_ne_true)⟩
                  exfalso
                  have z := (cPlan plan).1
                  have e : sale.left = 0#u64 := by scalar_tac
                  rw [e] at something
                  simp at something
                · rename_i nothing
                  have leftZero : sale.left.val = 0 := by simpa using nothing
                  simp only [uncurry_apply_pair, bind_ok]
                  exact (WP.spec_ok _).mpr ⟨rfl, courseAfter sum met1
                    (fun plan => ⟨(onPlan plan).1, by omega⟩), after run2.val sum met1 (by exact len2)
                    (by exact eq2) fun h => ⟨h, by omega, leftZero⟩⟩
          · -- the next pick names another ticket: this one is kept
            rename_i other
            refine (WP.spec_ok _).mpr ⟨rfl, fun plan => ?_, bm, sold, at1⟩
            obtain ⟨m, nl, placed, nextP, total⟩ := course1 plan
            refine ⟨m, nl, fun j k hj hk => (placed j k hj hk).trans (Nat.lt_succ_self _), fun k hk => ?_, total⟩
            rw [atNext] at hk
            obtain rfl := Option.some.inj hk
            have := nextP p atNext
            have : p.place.val ≠ i1.val := fun e => other (UScalar.eq_of_val_eq e)
            omega
        · -- no pick is left: this ticket is kept
          rename_i done
          refine (WP.spec_ok _).mpr ⟨rfl, fun plan => ?_, bm, sold, at1⟩
          obtain ⟨m, nl, placed, -, total⟩ := course1 plan
          refine ⟨m, nl, fun j k hj hk => (placed j k hj hk).trans (Nat.lt_succ_self _), fun k hk => ?_, total⟩
          have : picks.val.length ≤ next1.val := by scalar_tac
          rw [List.getElem?_eq_none this] at hk
          cases hk
      · -- the ticket is kept unless its lot was sold out
        rintro ⟨records2, losses2, flags2, effects2, run2, paid2, met2, next2, t2, out⟩
          ⟨same, course2, bm', sold', at2⟩
        simp only [uncurry_apply_pair]
        have same' : t2 = t := same
        rw [same']
        cases out with
        | true =>
          simp only [↓reduceIte, bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by rw [hi2]; exact course2, ⟨bm', sold', ?_⟩, by omega⟩
          · rw [hi2, List.take_add_one, found, Option.toList_some]
            exact first1.trans (List.sublist_append_left _ _)
          · rw [hi2]
            exact at2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          step with alloc.vec.Vec.push_spec kept1 t room as ⟨kept2, hkept2⟩
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by rw [hi2]; exact course2, ⟨bm', sold', ?_⟩, by omega⟩
          · rw [hkept2, hi2, List.take_add_one, found, Option.toList_some]
            exact List.Sublist.append first1 (List.Sublist.refl _)
          · rw [hkept2, hi2, List.append_assoc, List.singleton_append, ← dropEq]
            exact at2
    · -- no ticket is left: the tickets kept are the whole list
      have all : i1.val = index.lots.val.length := by scalar_tac
      refine (WP.spec_ok _).mpr ⟨⟨bm, sold, run1.val, ?_⟩, fun plan => ?_⟩
      · have ending := at1
        rw [all, List.drop_length, List.append_nil] at ending
        exact ending
      · obtain ⟨m, nl, -, nextP, total⟩ := course1 plan
        have whole : next1.val = picks.val.length := by
          by_contra short
          have lt : next1.val < picks.val.length := by omega
          have := nextP _ (List.getElem?_eq_getElem lt)
          have := plan.placed _ (List.getElem_mem lt)
          omega
        refine ⟨m, whole, ?_⟩
        rw [whole, List.drop_length, plannedPaid] at total
        omega
  · exact ⟨inside, first, course, ready⟩

/-! ## The listed sale -/

/-- **A sale's totals are no more than before**: the cache after reads books whose every pool entry
is no larger, over as many pools. -/
theorem totals_shrink {index : books.lots.Index} {pools : alloc.vec.Vec (Array (U64 × U64) 2#usize)}
    {totals : Array (U64 × U64) 2#usize} {bm bs : ℕ → RustSpecBooks 2 W}
    (after : CacheAt { index with pools := pools, totals := totals } (poolEntry bm)) (before : CacheOk index bs)
    (len : pools.val.length = index.pools.val.length)
    (shrink : ∀ p o, sharesIn (poolEntry bm p o) ≤ sharesIn (poolEntry bs p o) ∧
      basisIn (poolEntry bm p o) ≤ basisIn (poolEntry bs p o)) (o : ℕ) (ho : o < 2) :
    (totals.val[o]!).1.val ≤ (index.totals.val[o]!).1.val ∧
      (totals.val[o]!).2.val ≤ (index.totals.val[o]!).2.val := by
  have u := after.units o ho
  have c := after.cost o ho
  dsimp only at u c
  rw [u, c, before.units o ho, before.cost o ho,
    Fin.sum_univ_eq_sum_range (fun p => sharesIn (poolEntry bm p o)),
    Fin.sum_univ_eq_sum_range (fun p => basisIn (poolEntry bm p o)),
    Fin.sum_univ_eq_sum_range (fun p => sharesIn (poolEntry bs p o)),
    Fin.sum_univ_eq_sum_range (fun p => basisIn (poolEntry bs p o)), len]
  exact ⟨Finset.sum_le_sum fun p _ => (shrink p o).1, Finset.sum_le_sum fun p _ => (shrink p o).2⟩

/-- An index with no more in its totals and as many receipts refuses no purchase the other takes. -/
theorem takes_of_shrink {index index' : books.lots.Index} (received : index'.received = index.received)
    (le : ∀ o, o < 2 → (index'.totals.val[o]!).1.val ≤ (index.totals.val[o]!).1.val ∧
      (index'.totals.val[o]!).2.val ≤ (index.totals.val[o]!).2.val)
    {u : U64} {basis : Array U64 2#usize} (takes : ¬ Refuses index u basis) : ¬ Refuses index' u basis := by
  unfold Refuses at *
  have l0 := le 0 (by decide)
  have l1 := le 1 (by decide)
  rw [received]
  omega


/-- What a listed sale of the sleeve's lots did, for the books `bm` after it and the lots `sold` in
order. -/
def ListedPost {T : Type} (TermsInst : books.lots.Terms T) (index : books.lots.Index)
    (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W) (picks : Slice books.lots.Pick)
    (quote fx : U64) (terms : T) (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize) (losses : alloc.vec.Vec Usize)
    (flags : alloc.vec.Vec (Array Bool 2#usize)) (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold)
    (out : Option U64 × books.lots.Index × Slice books.Books × Array (Array I64 3#usize) 2#usize ×
      Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize × alloc.vec.Vec Usize ×
      alloc.vec.Vec (Array Bool 2#usize)) : Prop :=
  -- the shards stand for books reached by the scripts of the lots sold: per lot, a sale then its sweep
  Walk SoldKind out.2.2.1 bs bm (scriptOf sold) (changesOf sold) ∧
  LotsInv out.2.1 out.2.2.1 bm ∧ out.2.2.1.length = shards.length ∧
  -- purchases go to the pool they went to
  out.2.1.purchase_pool = index.purchase_pool ∧
  -- every holding of every shard is titled as it was
  (∀ i, (bm i).holdings.holding = (bs i).holdings.holding) ∧
  -- the units sold have left the sleeve, met or not
  sleeveTotal bm shards.length + (sold.map (·.shares)).sum = sleeveTotal bs shards.length ∧
  -- the lots of a pool are one order: each lot is paid its part after the pool's units before it,
  -- less its part of the order's charge, as the pick naming it gives them
  (∀ k s, sold[k]? = some s → ∃ p ∈ picks.val, index.lots.val[p.place.val]? = some s.ticket ∧
    s.proceeds = orderPaid quote.val p.charge.val p.order.val
      (poolSold (sold.take k) s.ticket.pool.val) s.shares) ∧
  -- a sale that answers the cash was met: the cash is what the lots were paid, and the lots sold
  -- are, in order, those at the picks' places, each of its pick's units
  (∀ paid, out.1 = some paid →
    paid.val = (sold.map (·.proceeds)).sum ∧
    sold.map (fun s => (some s.ticket, s.shares)) =
      picks.val.map fun p => (index.lots.val[p.place.val]?, p.units.val)) ∧
  -- each lot sold is a ticket of the sleeve, with the caller's answer on how long it was held
  (∀ s ∈ sold, s.ticket ∈ index.lots.val ∧ TermsInst.long terms s.ticket.metadata.day = .ok s.long) ∧
  -- the year's rows and tallies are those of the lots sold, in order (at an exchange rate that is
  -- not zero)
  (fx.val ≠ 0 →
    ∀ k t, rowsOf out.2.2.2.2.1 k t =
      (rowsOf rows k t ++ sold.flatMap fun s => rowsFor fx.val (if s.long then 1 else 0) s.changes k t).take
        Usize.max) ∧
  (fx.val ≠ 0 → ∀ i j, cell out.2.2.2.1 i j =
    sold.foldl (fun f s => saleCells fx.val (if s.long then 1 else 0) s.changes f) (cell gains) i j) ∧
  -- the pools of the lots sold at a loss follow those the caller gave, in the order sold
  (fx.val ≠ 0 → out.2.2.2.2.2.1.val.map (·.val) = lossesAfter fx.val (losses.val.map (·.val)) sold) ∧
  -- each lot's flags of a loss in each country follow those the caller gave, in the order sold
  (fx.val ≠ 0 → out.2.2.2.2.2.2.val.map (·.val) = flagsAfter fx.val (flags.val.map (·.val)) sold) ∧
  -- a list of no picks is met
  (picks.val = [] → out.1.isSome) ∧
  -- a list the sale can meet is met, paid what its picks are
  (ListedPlan index shards picks.val quote.val →
    ∃ paid, out.1 = some paid ∧ paid.val = plannedPaid index.lots.val quote.val [] picks.val) ∧
  -- a purchase the index took before it takes after
  (∀ u basis, ¬ Refuses index u basis → ¬ Refuses out.2.1 u basis) ∧
  -- the lots kept are lots of the sleeve, in its order
  out.2.1.lots.val.Sublist index.lots.val ∧
  -- each shard's lots sold, one by one, in the order sold
  ∀ i, Replays (bs i) (sold.filter fun s => s.ticket.pool.val / 8 = i) (bm i)

/-- **The listed sale of the sleeve's lots.** Under the invariant, when the caller's test of long
holding answers for every day (`long`), the call returns, and there are shard books `bm` and lots
`sold`, in the order sold, with what `ListedPost` says: the shards stand for `bm`, reached from the
books before by the scripts of the lots sold; the invariant again, as many shards, the same pool for
purchases, every holding titled as it was; the units sold gone from the sleeve; each lot paid its
part of its pool's order, the pool's units sold before it valued once with it; an answer of cash only for a list met in full and in order, the cash exactly
what the lots were paid; the year's rows and tallies those of the lots sold; and, for each lot
sold, whether the books record a loss for one of its owners in each country. A list not met
answers no cash and keeps what it sold. -/
theorem sell_listed_spec {T : Type} (TermsInst : books.lots.Terms T) {index : books.lots.Index}
    {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs)
    (picks : Slice books.lots.Pick) (quote fx : U64) (terms : T)
    (gains : Array (Array I64 3#usize) 2#usize) (rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize)
    (losses : alloc.vec.Vec Usize) (flags : alloc.vec.Vec (Array Bool 2#usize))
    (long : ∀ day, ∃ b, TermsInst.long terms day = .ok b) :
    books.lots.sell_listed saleBook poolBook TermsInst index shards picks quote fx terms gains rows losses
        flags ⦃ out =>
      ∃ (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold),
        ListedPost TermsInst index shards bs picks quote fx terms gains rows losses flags bm sold out ⦄ := by
  have { cache := reads, .. } := inv
  have opening : SaleEff TermsInst index fx terms gains rows bs []
      { pools := index.pools, totals := index.totals, fx, terms, gains, rows } :=
    { rate := rfl
      test := rfl
      pools := rfl
      cache := cacheAt_of reads
      collected := fun _ k t => by
        rw [List.flatMap_nil, List.append_nil, List.take_of_length_le (rowsOf_length rows k t)]
      tallied := fun _ _ _ => rfl
      longs := fun _ among => absurd among List.not_mem_nil }
  have empty : (alloc.vec.Vec.with_capacity (books.lots.Ticket books.lots.Scheduling)
      (alloc.vec.Vec.len index.lots)).val = [] := rfl
  have none : (0#usize : Usize).val = 0 := by simp
  have start : ∀ run : alloc.vec.Vec U64, run.val = List.replicate index.pools.val.length 0#u64 →
      ListedAt TermsInst index shards bs picks quote fx terms gains rows losses flags bs [] shards losses
      flags { pools := index.pools, totals := index.totals, fx, terms, gains, rows }
      ((alloc.vec.Vec.with_capacity (books.lots.Ticket books.lots.Scheduling)
        (alloc.vec.Vec.len index.lots)).val ++ index.lots.val.drop (0#usize : Usize).val)
      run.val 0#u64 true (0#usize : Usize).val := fun run zeros => by
    rw [empty, none, List.drop_zero, List.nil_append]
    exact
      { state := SaleBooks.start inv
        observer := opening
        lossy := fun _ => by
          unfold lossesAfter
          rw [List.filter_nil, List.map_nil, List.append_nil,
            List.take_of_length_le (by have := losses.property; simp only [List.length_map]; omega)]
        flagged := fun _ => by
          unfold flagsAfter
          rw [List.map_nil, List.append_nil,
            List.take_of_length_le (by have := flags.property; simp only [List.length_map]; omega)]
        runLen := by rw [zeros, List.length_replicate]
        running := fun q hq => by
          simp [runAt, poolSold, zeros, hq]
        each := fun _ _ found => by simp at found
        whenMet := fun _ => ⟨by simp, by simp⟩
        noPicks := fun _ => ⟨rfl, rfl⟩ }
  unfold books.lots.sell_listed
  simp only [core.mem.replace]
  step with alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 (alloc.vec.Vec.len index.pools)
    (by rfl) as ⟨run, runVal, _⟩
  step with sell_listed_loop_spec TermsInst inv picks quote fx terms gains rows losses flags long shards
    losses flags { pools := index.pools, totals := index.totals, fx, terms, gains, rows }
    (alloc.vec.Vec.with_capacity (books.lots.Ticket books.lots.Scheduling) (alloc.vec.Vec.len index.lots))
    run 0#u64 true 0#usize 0#usize (by rw [none]; exact Nat.zero_le _)
    (by rw [empty]; exact List.nil_sublist _) ⟨bs, [], start run (by simpa using runVal)⟩
    (fun _ => ⟨rfl, Nat.zero_le _, fun _ _ lt => absurd lt (Nat.not_lt_zero _), fun _ _ => Nat.zero_le _,
      by simp⟩) as
    ⟨records1, losses1, flags1, effects, kept1, paid, met, next, bm, sold, run', ending, meets⟩
  have cached : CacheAt { index with pools := effects.pools, totals := effects.totals } (poolEntry bm) :=
    ending.observer.cache
  have inv' : LotsInv { index with lots := kept1, pools := effects.pools, totals := effects.totals }
      records1 bm := ending.state.kept inv ending.observer.pools cached rfl
  have post : ∀ o : Option U64, (∀ p, o = some p → p = paid ∧ met = true ∧ next.val = picks.val.length) →
      (picks.val = [] → o.isSome) →
      (ListedPlan index shards picks.val quote.val →
        ∃ paid, o = some paid ∧ paid.val = plannedPaid index.lots.val quote.val [] picks.val) →
      ListedPost TermsInst index shards bs picks quote fx terms gains rows losses flags bm sold
        (o, { index with lots := kept1, pools := effects.pools, totals := effects.totals }, records1,
          effects.gains, effects.rows, losses1, flags1) := by
    intro o answered filled planned
    have room : ∀ u basis, ¬ Refuses index u basis →
        ¬ Refuses { index with lots := kept1, pools := effects.pools, totals := effects.totals } u basis :=
      fun _ _ takes => by
        have le := totals_shrink (pools := effects.pools) (totals := effects.totals) cached reads
          ending.observer.pools ending.state.shrink
        exact takes_of_shrink (index := index)
          (index' := { index with lots := kept1, pools := effects.pools, totals := effects.totals }) rfl le takes
    unfold ListedPost
    dsimp only
    refine ⟨ending.state.walk, inv', ending.state.len, rfl, ending.state.titles, ending.state.total,
      ending.each, fun p some => ?_, ending.observer.longs, ending.observer.collected,
      ending.observer.tallied, ending.lossy, ending.flagged, filled, planned, room, ending.state.sub,
      ending.state.replay⟩
    obtain ⟨rfl, was, all⟩ := answered p some
    have matched := ending.whenMet was
    rw [all, List.take_length] at matched
    exact matched
  split
  · rename_i was
    split
    · rename_i all
      have len : next.val = picks.val.length := by rw [all]; exact Slice.len_val picks
      exact (WP.spec_ok _).mpr ⟨bm, sold, post _ (fun p some => ⟨(Option.some.inj some).symm, was, len⟩)
        (fun _ => rfl) fun plan => ⟨paid, rfl, (meets plan).2.2⟩⟩
    · rename_i short
      refine (WP.spec_ok _).mpr ⟨bm, sold, post _ (fun p some => absurd some (by simp)) (fun e => ?_)
        fun plan => ?_⟩
      on_goal 2 =>
        exfalso
        apply short
        have l1 : next.val = picks.len.val := by rw [Slice.len_val]; exact (meets plan).2.1
        scalar_tac
      exfalso
      apply short
      have n0 := (ending.noPicks e).2
      have l0 : picks.val.length = 0 := by rw [e]; rfl
      have l1 : picks.len.val = 0 := by rw [Slice.len_val]; exact l0
      scalar_tac
  · rename_i unmet
    exact (WP.spec_ok _).mpr ⟨bm, sold, post _ (fun p some => absurd some (by simp))
      (fun e => absurd (ending.noPicks e).1 unmet) fun plan => absurd (meets plan).1 unmet⟩

end Shards

/-! ## The real lots meet the contract of a listed order -/

namespace SaleLift

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger

variable {W Z : Type}

section Lift

open Merrillfront.Simulator.Ledger.Lots.Reading (SalePair pairsOps)


/-- A lot's sale as a shard's sale. -/
def Sold.toPair (s : Sold) : SalePair :=
  ⟨Acct.of s.ticket.holding, s.ticket.slot.val, s.shares, s.proceeds⟩

/-- Shard `i`'s sales, in the order sold. -/
def pairsOf (sold : List Sold) (i : ℕ) : List SalePair :=
  (sold.filter fun s => s.ticket.pool.val / 8 = i).map Sold.toPair

theorem scriptOf_eq (sold : List Sold) (i : ℕ) : scriptOf sold i = pairsOps (pairsOf sold i) := by
  unfold scriptOf pairsOf pairsOps
  rw [List.flatMap_map]
  rfl

/-! ## The model of the call -/

/-! ## Arithmetic of the sale's parts -/

theorem sum_regroup (f : Sold → ℕ) (n : ℕ) :
    ∀ (sold : List Sold), (∀ x ∈ sold, x.ticket.pool.val / 8 < n) →
      ∑ i ∈ Finset.range n, ((sold.filter fun x => x.ticket.pool.val / 8 = i).map f).sum =
        (sold.map f).sum
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x.ticket.pool.val / 8 < n := h x (by simp)
    have ih := sum_regroup f n xs (fun y hy => h y (by simp [hy]))
    have key : ∀ i, (((x :: xs).filter fun y => y.ticket.pool.val / 8 = i).map f).sum =
        (if x.ticket.pool.val / 8 = i then f x else 0) +
          ((xs.filter fun y => y.ticket.pool.val / 8 = i).map f).sum := by
      intro i
      by_cases e : x.ticket.pool.val / 8 = i <;> simp [e]
    simp only [key, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_range, hx, ite_true,
      List.map_cons, List.sum_cons]

/-! ## What a sale does to the real lots -/

/-! ## The contract and the journal of the real sale -/

variable {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}

theorem flatMap_range_sum {α : Type} (g : ℕ → List α) (f : α → ℕ) (n : ℕ) :
    (((List.range n).flatMap g).map f).sum = ∑ i ∈ Finset.range n, ((g i).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- **The household's entries for lots sold from one sleeve.** The real lots stood for `bs` and the
household's books `b` read them; the lots `sold` were sold from sleeve `s'`, whose shards' scripts
replay from `bs s'` to `bm`, and the lots after stand for those books. Then the household's script is
literally `sellOps R.taxable` of one piece per lot sold (shards in index order, each shard's sales in
the order sold), the shard's slot renamed to the household's: the pieces' shares and proceeds add up
to the lots', the script replays on `b` to books that read the lots after, and the taxable account's
cash rises by exactly the proceeds. Both sales of the sleeve, by cents and by list, post this way. -/
theorem sold_entries (R : Reading J P Sec N) (pool : Fin 2 → ℕ) {lots lots' : Inheriting}
    {bs : Fin 2 → ℕ → RustSpecBooks 2 Z} {slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ}
    {b : Books J P (Fin N) Sec W} (st : lots.Stand bs)
    (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b)
    (own : ∀ s, Ownership.MapsParts R.who (b.holdings.holding R.taxable).ownership
      ((bs s (pool s / 8)).holdings.holding (Acct.of books.lots.PURCHASE_HOLDING)).ownership)
    (hpool : ∀ s, (lots.sleeves s).index.purchase_pool.val = pool s)
    (s' : Fin 2) {bm : ℕ → RustSpecBooks 2 Z} {sold : List Sold}
    (st' : lots'.Stand (Function.update bs s' bm))
    (hsl : ∀ t : Fin 2, t ≠ s' → lots'.sleeves t = lots.sleeves t)
    (hlen : (lots'.sleeves s').shards.length = (lots.sleeves s').shards.length)
    (hrunS : ∀ i, (bs s' i).run (scriptOf sold i) = some (bm i, changesOf sold i))
    (hbound : ∀ x ∈ sold, x.ticket.pool.val / 8 < (lots.sleeves s').shards.length)
    (dt : Dated R lots slotOf b) (hkept : ∀ t ∈ (lots'.sleeves s').index.lots.val, t ∈ (lots.sleeves s').index.lots.val) :
    ∃ (pieces : List Piece) (b' : Books J P (Fin N) Sec W) (k : _),
      pieces = ((List.range (lots.sleeves s').shards.length).flatMap fun i =>
        sold.filter fun x => x.ticket.pool.val / 8 = i).map
          (fun x => ⟨slotOf s' (x.ticket.pool.val / 8) (Acct.of x.ticket.holding) x.ticket.slot.val, x.shares,
            x.proceeds⟩) ∧
      (pieces.map (·.shares)).sum = (sold.map (·.shares)).sum ∧
      (pieces.map (·.proceeds)).sum = (sold.map (·.proceeds)).sum ∧
      b.run (sellOps R.taxable (fun _ x => x) pieces) = some (b', k) ∧
      (inheritingSpec (W := W) (Z := Z) R pool).Rep lots' b' ∧
      b'.holdings.cash R.taxable = b.holdings.cash R.taxable + (sold.map (·.proceeds)).sum ∧
      ∀ a, a ≠ R.taxable → b'.holdings.cash a = b.holdings.cash a := by
  have hrun' : ∀ i, i < (lots.sleeves s').shards.length →
      (bs s' i).run (pairsOps (pairsOf sold i)) = some (bm i, changesOf sold i) := by
    intro i _
    rw [← scriptOf_eq]
    exact hrunS i
  obtain ⟨b', k', hrun, ag', hcash, -, hholds, htit'⟩ :=
    ag.composePairs s' bm (pairsOf sold) (changesOf sold) hrun'
  have hcnt : (fun t => (lots'.sleeves t).shards.length) = fun t => (lots.sleeves t).shards.length := by
    funext t
    by_cases ht : t = s'
    · subst ht; exact hlen
    · simp only [hsl t ht]
  have hpl8 : ∀ t : Fin 2, pool t / 8 < (lots.sleeves t).shards.length := fun t => by
    rw [← hpool t]; exact (st t).routed _ (st t).purchase
  have hsumP : ∀ f : Sold → ℕ,
      ∑ i ∈ Finset.range (lots.sleeves s').shards.length,
        ((sold.filter fun x => x.ticket.pool.val / 8 = i).map f).sum = (sold.map f).sum :=
    fun f => sum_regroup f _ sold hbound
  have hpaid : ∑ i ∈ Finset.range (lots.sleeves s').shards.length, ((pairsOf sold i).map (·.paid)).sum =
      (sold.map (·.proceeds)).sum := by
    rw [← hsumP (·.proceeds)]
    exact Finset.sum_congr rfl fun i _ => by simp [pairsOf, List.map_map, Function.comp_def, Sold.toPair]
  refine ⟨(List.range (lots.sleeves s').shards.length).flatMap fun i =>
    (pairsOf sold i).map (SalePair.piece slotOf s' i), b', k', ?_, ?_, ?_, hrun, ?_, ?_, ?_⟩
  · rw [List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    simp only [pairsOf, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    simp [SalePair.piece, Sold.toPair, hx.2]
  · rw [flatMap_range_sum, ← hsumP (·.shares)]
    exact Finset.sum_congr rfl fun i _ => by
      simp [pairsOf, List.map_map, Function.comp_def, SalePair.piece, Sold.toPair]
  · rw [flatMap_range_sum, ← hsumP (·.proceeds)]
    exact Finset.sum_congr rfl fun i _ => by
      simp [pairsOf, List.map_map, Function.comp_def, SalePair.piece, Sold.toPair]
  · refine ⟨Function.update bs s' bm, slotOf, st', ?_, ?_, ?_⟩
    · rw [hcnt]; exact ag'
    · intro t
      rw [hholds]
      by_cases ht : t = s'
      · rw [ht, Function.update_self, htit' _ (hpl8 s')]
        exact own _
      · rw [Function.update_of_ne ht]
        exact own t
    · have kept := Books.run_datesKept b b' _ (fun op mem => by
        simp only [sellOps, List.mem_map] at mem
        obtain ⟨_, -, rfl⟩ := mem
        trivial) _ hrun
      intro t x mem y hy
      have mem' : x ∈ (lots.sleeves t).index.lots.val := by
        by_cases ht : t = s'
        · subst ht; exact hkept x mem
        · rw [← hsl t ht]; exact mem
      obtain ⟨y0, hy0, e⟩ := kept R.taxable _ y hy
      rw [← e]
      exact dt t x mem' y0 hy0
  · rw [hcash, Function.update_self, hpaid]
  · intro a ha
    rw [hcash, Function.update_of_ne ha]

end Lift

open SaleTerms

/-- `losses` with each of the pools in `lost` last lost on `day`. -/
def Dates (losses losses' : List (Option U64)) (lost : List ℕ) (day : U64) : Prop :=
  losses'.length = losses.length ∧ ∀ p < losses.length, losses'[p]? = if p ∈ lost then some (some day) else losses[p]?

/-- **Each pool a sale lost on has the day as its last loss**, and no other pool's changes. -/
theorem date_losses_spec (losses : alloc.vec.Vec (Option U64)) (lost : alloc.vec.Vec Usize) (day : U64) :
    books.lots.date_losses losses lost day ⦃ out => Dates losses.val out.val (lost.val.map (·.val)) day ⦄ := by
  unfold books.lots.date_losses books.lots.date_losses_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => lost.length - i.val)
    (inv := fun (now, i) => i.val ≤ lost.length ∧ Dates losses.val now.val ((lost.val.take i.val).map (·.val)) day)
  · rintro ⟨now, i⟩ ⟨le, len, so⟩
    unfold books.lots.date_losses_loop.body
    simp only
    split_ifs with lt
    · have lt' : i.val < lost.length := by scalar_tac
      step as ⟨pool, hpool⟩
      have next : ∀ now' : alloc.vec.Vec (Option U64), now'.val.length = losses.val.length →
          (∀ p < losses.val.length, now'.val[p]? = if p = pool.val then some (some day) else now.val[p]?) →
          Dates losses.val now'.val ((lost.val.take (i.val + 1)).map (·.val)) day := by
        intro now' len' at'
        refine ⟨len', fun p hp => ?_⟩
        have taken : (lost.val.take (i.val + 1)).map (·.val) = (lost.val.take i.val).map (·.val) ++ [pool.val] := by
          rw [List.take_add_one, List.getElem?_eq_getElem lt', List.map_append, hpool]; rfl
        rw [at' p hp, so p hp, taken]
        simp only [List.mem_append, List.mem_singleton]
        split_ifs <;> first | rfl | (exfalso; tauto)
      split_ifs with inside
      · simp only [vec_mut now pool (by scalar_tac), bind_ok]
        step as ⟨i', hi'⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi']
        refine next _ (by simp [len]) fun p hp => ?_
        by_cases e : p = pool.val
        · subst e; simp [len ▸ hp]
        · simp [e, Ne.symm e]
      · step as ⟨i', hi'⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi']
        exact next now len fun p hp => by
          rw [ite_eq_right]
          rintro rfl
          exact inside (by scalar_tac)
    · have e : i.val = lost.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [e, List.take_length] at so
      exact ⟨len, so⟩
  · exact ⟨by simp, rfl, by simp⟩

/-- **A listed sale of the real lots** (`Lots for Held`) is `lots::sell_listed` of the sleeve's index and
shards at the lots' rate, on the terms of their day, into their gains and rows; and each pool it lost on
is dated that day. -/
theorem inheritingLots_sell (lots : Inheriting) (s : Usize) (hs : s.val < 2) (picks : Slice books.lots.Pick)
    (q : U64) {paid index' shards' gains' rows' lost flags}
    (sale : books.lots.sell_listed saleBook poolBook saleTerms (lots.sleeves ⟨s.val, hs⟩).index
      (lots.sleeves ⟨s.val, hs⟩).shards picks q lots.fx lots.day lots.gains lots.rows (alloc.vec.Vec.new Usize)
      (alloc.vec.Vec.new (Array Bool 2#usize)) = .ok (paid, index', shards', gains', rows', lost, flags)) :
    ∃ losses', Dates (lots.pair.val[s.val]'(by simpa using hs)).losses.val losses'.val (lost.val.map (·.val)) lots.day ∧
      inheritingLots.sell_listed lots s picks q = .ok (paid,
        { lots.withSleeve ⟨s.val, hs⟩ index' shards' losses' with gains := gains', rows := rows' }) := by
  obtain ⟨losses', eq, dated⟩ := spec_ok_val (date_losses_spec (lots.pair.val[s.val]'(by simpa using hs)).losses lost lots.day)
  refine ⟨losses', dated, ?_⟩
  have call : inheritingLots.sell_listed lots s picks q = (do
      let (paid, index', shards', gains', rows', lost, _) ← books.lots.sell_listed saleBook poolBook saleTerms
        (lots.sleeves ⟨s.val, hs⟩).index (lots.sleeves ⟨s.val, hs⟩).shards picks q lots.fx lots.day lots.gains
        lots.rows (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new (Array Bool 2#usize))
      let losses' ← books.lots.date_losses (lots.pair.val[s.val]'(by simpa using hs)).losses lost lots.day
      .ok (paid, { lots.withSleeve ⟨s.val, hs⟩ index' shards' losses' with gains := gains', rows := rows' })) := by
    simp only [books.lots.Held.Insts.BooksPostingsLots.sell_listed, pair_index lots s hs, bind_ok, lift,
      alloc.vec.Vec.deref_mut]
    rfl
  rw [call, sale, bind_ok]
  change (do let losses' ← books.lots.date_losses _ lost lots.day; Result.ok _) = _
  simp only [eq, bind_tc_ok]

/-- **A listed sale of no picks of the real lots pays nothing**: the call answers no cents. -/
theorem inheritingListed_none
    (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (st : lots.Stand bs)
    (s : Usize) (hs : s.val < 2) (picks : Slice books.lots.Pick) (q : U64) (none : picks.val = []) :
    ∃ lots', inheritingLots.sell_listed lots s picks q = Result.ok (some 0#u64, lots') := by
  obtain ⟨⟨o, index', shards', g', r', l', f'⟩, hout, bm, sold, -, -, -, -, -, -, heach, hpaid, -, -, -, -, -,
      filled, -, -⟩ :=
    spec_ok_val (sell_listed_spec saleTerms (st ⟨s.val, hs⟩) picks q lots.fx lots.day lots.gains lots.rows
      (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new (Array Bool 2#usize)) (saleDay_long lots.day))
  simp only at filled hpaid heach
  obtain ⟨paid, rfl⟩ := Option.isSome_iff_exists.mp (filled none)
  have nosold : sold = [] := by
    cases sold with
    | nil => rfl
    | cons x rest =>
      obtain ⟨p, mem, -⟩ := heach 0 x rfl
      rw [none] at mem
      cases mem
  have zero : paid = 0#u64 := by
    have e := (hpaid paid rfl).1
    rw [nosold] at e
    simp at e
    scalar_tac
  subst zero
  obtain ⟨losses', -, call⟩ := inheritingLots_sell lots s hs picks q hout
  exact ⟨_, call⟩

/-- **A listed sale of the real lots that can be met is met**: when the picks rise through the
sleeve's tickets, each sells some units and no more than the records read for its lot, and what they
are paid fits a `u64` (`ListedPlan`), the call answers the cents the picks are paid. -/
theorem inheritingListed_met
    (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (st : lots.Stand bs)
    (s : Usize) (hs : s.val < 2) (picks : Slice books.lots.Pick) (q : U64)
    (plan : ListedPlan (lots.sleeves ⟨s.val, hs⟩).index (lots.sleeves ⟨s.val, hs⟩).shards picks.val q.val) :
    ∃ (paid : U64) (lots' : Inheriting), inheritingLots.sell_listed lots s picks q = Result.ok (some paid, lots') ∧
      paid.val = plannedPaid (lots.sleeves ⟨s.val, hs⟩).index.lots.val q.val [] picks.val ∧
      ∀ u basis, ¬ Refuses (lots.sleeves ⟨s.val, hs⟩).index u basis →
        ¬ Refuses (lots'.sleeves ⟨s.val, hs⟩).index u basis := by
  obtain ⟨⟨o, index', shards', g', r', l', f'⟩, hout, bm, sold, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      planned, room, -⟩ :=
    spec_ok_val (sell_listed_spec saleTerms (st ⟨s.val, hs⟩) picks q lots.fx lots.day lots.gains lots.rows
      (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new (Array Bool 2#usize)) (saleDay_long lots.day))
  obtain ⟨paid, rfl, hpaid⟩ := planned plan
  obtain ⟨losses', -, call⟩ := inheritingLots_sell lots s hs picks q hout
  refine ⟨paid, _, call, hpaid, fun u basis takes => ?_⟩
  rw [Inheriting.sleeves_lent, Inheriting.sleeves_withSleeve]
  exact room u basis takes

/-- **What a listed sale does to the real lots**, from books `bs` they stand for: the call returns,
the lots after stand for the books `bm` in the sleeve sold from and the books before in the other,
with the same shards and purchase pool; the sleeve's shards' scripts of the lots `sold` replay from
the books before to `bm`; the sleeve holds the units sold fewer and the other sleeve the same; and
an answer of cash is exactly what the lots sold were paid. -/
theorem inheritingListed_outcome
    (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (st : lots.Stand bs)
    (s : Usize) (hs : s.val < 2) (picks : Slice books.lots.Pick) (q : U64) :
    ∃ (o : Option U64) (lots' : Inheriting) (bm : ℕ → RustSpecBooks 2 Z) (sold : List Sold),
      inheritingLots.sell_listed lots s picks q = Result.ok (o, lots') ∧
      lots'.Stand (Function.update bs ⟨s.val, hs⟩ bm) ∧
      (∀ t : Fin 2, t ≠ ⟨s.val, hs⟩ → lots'.sleeves t = lots.sleeves t) ∧
      (lots'.sleeves ⟨s.val, hs⟩).shards.length = (lots.sleeves ⟨s.val, hs⟩).shards.length ∧
      (lots'.sleeves ⟨s.val, hs⟩).index.purchase_pool = (lots.sleeves ⟨s.val, hs⟩).index.purchase_pool ∧
      (∀ i, (bs ⟨s.val, hs⟩ i).run (scriptOf sold i) = some (bm i, changesOf sold i)) ∧
      (∀ x ∈ sold, x.ticket.pool.val / 8 < (lots.sleeves ⟨s.val, hs⟩).shards.length) ∧
      inheritingUnits lots' s.val + (sold.map (·.shares)).sum = inheritingUnits lots s.val ∧
      (∀ paid, o = some paid → (sold.map (·.proceeds)).sum = paid.val) ∧
      (∀ x ∈ sold, x.ticket ∈ (lots.sleeves ⟨s.val, hs⟩).index.lots.val) ∧
      (∀ k x, sold[k]? = some x → ∃ p ∈ picks.val,
        (lots.sleeves ⟨s.val, hs⟩).index.lots.val[p.place.val]? = some x.ticket ∧
        x.proceeds = orderPaid q.val p.charge.val p.order.val (poolSold (sold.take k) x.ticket.pool.val) x.shares) ∧
      (∀ paid, o = some paid → sold.map (fun x => (some x.ticket, x.shares)) =
        picks.val.map fun p => ((lots.sleeves ⟨s.val, hs⟩).index.lots.val[p.place.val]?, p.units.val)) ∧
      (∀ t, t < 2 → t ≠ s.val → inheritingUnits lots' t = inheritingUnits lots t) ∧
      lots'.day = lots.day ∧ lots'.fx = lots.fx ∧
      (lots'.sleeves ⟨s.val, hs⟩).index.lots.val.Sublist (lots.sleeves ⟨s.val, hs⟩).index.lots.val ∧
      lots'.steps = lots.steps ∧
      (∀ x ∈ sold, saleTerms.long lots.day x.ticket.metadata.day = .ok x.long) ∧
      (lots.fx.val ≠ 0 → ∀ k t, Year.rowsOf lots'.rows k t =
        (Year.rowsOf lots.rows k t ++
          sold.flatMap fun x => rowsFor lots.fx.val (if x.long then 1 else 0) x.changes k t).take Usize.max) ∧
      (lots.fx.val ≠ 0 → ∀ i j, Year.cell lots'.gains i j =
        sold.foldl (fun f x => saleCells lots.fx.val (if x.long then 1 else 0) x.changes f) (Year.cell lots.gains)
          i j) ∧
      ∀ i, Replays (bs ⟨s.val, hs⟩ i) (sold.filter fun x => x.ticket.pool.val / 8 = i) (bm i) := by
  have st0 := st ⟨s.val, hs⟩
  obtain ⟨⟨o, index', shards', g', r', l', f'⟩, hout, bm, sold, w, li, hlen, hpool, -, htotal, heach, hpaid, hheld,
      hrows, hcells, -, -, -, -, -, hsub, hrep⟩ :=
    spec_ok_val (sell_listed_spec saleTerms st0 picks q lots.fx lots.day lots.gains lots.rows (alloc.vec.Vec.new Usize)
      (alloc.vec.Vec.new (Array Bool 2#usize)) (saleDay_long lots.day))
  simp only at w li hlen hpool hpaid
  obtain ⟨losses', -, hcall⟩ := inheritingLots_sell lots s hs picks q hout
  let after : Inheriting :=
    { lots.withSleeve ⟨s.val, hs⟩ index' shards' losses' with gains := g', rows := r' }
  have hsl : ∀ t : Fin 2, t ≠ ⟨s.val, hs⟩ → after.sleeves t = lots.sleeves t := fun t ht =>
    lots.sleeves_withSleeve_ne ht ..
  have hsl0 : after.sleeves ⟨s.val, hs⟩ = ⟨index', shards'⟩ := lots.sleeves_withSleeve ..
  have st' : after.Stand (Function.update bs ⟨s.val, hs⟩ bm) := by
    intro t
    by_cases ht : t = ⟨s.val, hs⟩
    · subst ht
      rw [hsl0, Function.update_self]
      exact li
    · rw [hsl t ht, Function.update_of_ne ht]
      exact st t
  have hU : inheritingUnits lots s.val = sleeveTotal (bs ⟨s.val, hs⟩) (lots.sleeves ⟨s.val, hs⟩).shards.length :=
    inheritingUnits_eq st hs
  have hU' : inheritingUnits after s.val =
      sleeveTotal bm (lots.sleeves ⟨s.val, hs⟩).shards.length := by
    rw [inheritingUnits_eq st' hs, Function.update_self, hsl0]
    simp only
    rw [hlen]
  refine ⟨o, _, bm, sold, hcall, st', hsl, ?_, ?_, fun i => w.2.1 i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_,
    rfl, fun x hx => (hheld x hx).2, hrows, hcells, hrep⟩
  · rw [hsl0]; exact hlen
  · rw [hsl0]; exact hpool
  · intro x hx
    exact (st0.ticketShard x.ticket (hheld x hx).1).1
  · rw [hU', hU]; exact htotal
  · intro paid some
    exact ((hpaid paid some).1).symm
  · exact fun x hx => (hheld x hx).1
  · exact heach
  · exact fun paid some => (hpaid paid some).2
  · intro t ht hne
    have : (⟨t, ht⟩ : Fin 2) ≠ ⟨s.val, hs⟩ := fun e => hne (by simpa using congrArg Fin.val e)
    simp only [inheritingUnits, ht, ↓reduceDIte]
    rw [hsl _ this]
  · rw [hsl0]; exact hsub

/-- **What the purchase of whole units of a sleeve did**, from books `bs` the real lots stand for.
Either nothing changed (a refusal, or no units), or exactly one acquisition in the shard of the
purchase pool, of exactly the units, at the day of the month, paying nothing from the shard and
costing `cost` in the two countries, when the units are worth `cents`; the real lots afterwards
stand for the books after that acquisition, hold the units more in this sleeve and the same in the
other, and have the same shards. -/
theorem inheritingBuyUnits_outcome (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z)
    (st : lots.Stand bs) (s : Usize) (hs : s.val < 2) (units q charge : U64) :
    ∃ (r : core.result.Result Unit Str) (lots' : Inheriting),
      inheritingLots.buy_units lots s units q charge = Result.ok (r, lots') ∧
      (∀ t : Fin 2, (lots'.sleeves t).index.purchase_pool = (lots.sleeves t).index.purchase_pool) ∧
      lots'.day = lots.day ∧ lots'.fx = lots.fx ∧ lots'.rows = lots.rows ∧ lots'.gains = lots.gains ∧
      ((lots' = lots ∧ ((∃ why, r = core.result.Result.Err why) ∨ (r = core.result.Result.Ok () ∧ units.val = 0))) ∨
       (r = core.result.Result.Ok () ∧ 0 < units.val ∧
        ∃ (cents : U64) (date : Date) (cost : Fin 2 → ℕ) (closing : RustSpecBooks 2 Z)
            (changes : Fin 2 → ℕ → Change),
          (worthV units.val q.val).map (· + charge.val) = some cents.val ∧ date.days = lots.day.val ∧
          cost = (fun i : Fin 2 => if i = 0 then cents.val else (convertV cents.val lots.fx.val).getD 0) ∧
          (lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val / 8 < (lots.sleeves ⟨s.val, hs⟩).shards.length ∧
          (bs ⟨s.val, hs⟩ ((lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val / 8)).acquire
              (Acct.of books.lots.PURCHASE_HOLDING) (lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val date
              units.val 0 cost = some (closing, changes) ∧
          lots'.Stand (Function.update bs ⟨s.val, hs⟩ (Function.update (bs ⟨s.val, hs⟩)
            ((lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val / 8) closing)) ∧
          (∀ t : Fin 2, t ≠ ⟨s.val, hs⟩ → lots'.sleeves t = lots.sleeves t) ∧
          (lots'.sleeves ⟨s.val, hs⟩).shards.length = (lots.sleeves ⟨s.val, hs⟩).shards.length ∧
          inheritingUnits lots' s.val = inheritingUnits lots s.val + units.val ∧
          (∀ t, t < 2 → t ≠ s.val → inheritingUnits lots' t = inheritingUnits lots t) ∧
          ∀ t ∈ (lots'.sleeves ⟨s.val, hs⟩).index.lots.val,
            t ∈ (lots.sleeves ⟨s.val, hs⟩).index.lots.val ∨ (t.holding = books.lots.PURCHASE_HOLDING ∧
              t.pool = (lots.sleeves ⟨s.val, hs⟩).index.purchase_pool ∧
              t.slot.val = ((bs ⟨s.val, hs⟩ ((lots.sleeves ⟨s.val, hs⟩).index.purchase_pool.val / 8)).holdings.lots
                (Acct.of books.lots.PURCHASE_HOLDING)).length ∧ t.metadata.day.val = date.days))) := by
  have st0 := st ⟨s.val, hs⟩
  obtain ⟨out, hout, post⟩ := spec_ok_val (buy_units_spec st0 units q charge lots.fx lots.day)
  obtain ⟨r, index', shards'⟩ := out
  have hb : inheritingLots.buy_units lots s units q charge =
      Result.ok (r, lots.withSleeve ⟨s.val, hs⟩ index' shards') := by
    rw [inheritingLots_buy _ _ hs, hout, bind_ok]
    rfl
  obtain ⟨hlen, hpool⟩ := buy_units_frame _ _ _ _ _ _ _ _ _ _ _ _ hout
  refine ⟨r, _, hb, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · intro t
    by_cases ht : t = ⟨s.val, hs⟩
    · subst ht; simpa using hpool
    · simp [ht]
  have same : ∀ (h1 : index' = (lots.sleeves ⟨s.val, hs⟩).index) (h2 : shards' = (lots.sleeves ⟨s.val, hs⟩).shards),
      lots.withSleeve ⟨s.val, hs⟩ index' shards' = lots := by
    intro h1 h2; subst h1 h2; exact Inheriting.withSleeve_self lots _
  rcases post with ⟨hz, h⟩ | ⟨-, -, ⟨why, h⟩⟩ | ⟨-, -, ⟨why, h⟩⟩ | ⟨hu, cents, canadian, acquired, hw, hcv, hday, rp⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    exact Or.inl ⟨same h1 h2, Or.inr ⟨rfl, hz⟩⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    exact Or.inl ⟨same h1 h2, Or.inl ⟨why, rfl⟩⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    exact Or.inl ⟨same h1 h2, Or.inl ⟨why, rfl⟩⟩
  · rcases received_outcome lots bs st s hs hlen rp with ⟨unchanged, why, hr⟩ |
      ⟨hr, pos, closing, changes, hlt, acq, st', hn, hlen', hun, hot, hnew⟩
    · exact Or.inl ⟨unchanged, Or.inl ⟨why, hr⟩⟩
    · refine Or.inr ⟨hr, pos, cents, acquired, _, closing, changes, hw, hday, ?_, hlt, acq, st', hn, hlen',
        hun, hot, hnew⟩
      funext i
      fin_cases i
      · simp [Std.Array.make]
      · simp [Std.Array.make, hcv]

variable {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-- The shares of a list's members that pass a test, as a sum over the whole list. -/
theorem sum_filter_ite {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [h, ih]

/-- **A listed sale met in full posts pieces paid as the specification pays a basket's sales**, when
its picks are priced as `Priced` says. The lots sold are paid their part of their pool's order
(`each`), each pool's order is all the units the list sells of it, and a pool is a security of the
sleeve; the pieces, shard by shard, keep each pool's lots in the order sold. -/
theorem listed_priced (R : Reading J P Sec N) {pool : Fin 2 → ℕ} {lots : Inheriting}
    {bs : Fin 2 → ℕ → RustSpecBooks 2 Z} {slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ} {b : Books J P (Fin N) Sec W}
    (st : lots.Stand bs) (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b)
    {s : Usize} {hs : s.val < 2} {picks : Slice books.lots.Pick} {q : U64} {sold : List Sold}
    (hmem : ∀ x ∈ sold, x.ticket ∈ (lots.sleeves ⟨s.val, hs⟩).index.lots.val)
    (heach : ∀ k x, sold[k]? = some x → ∃ p ∈ picks.val,
      (lots.sleeves ⟨s.val, hs⟩).index.lots.val[p.place.val]? = some x.ticket ∧
      x.proceeds = orderPaid q.val p.charge.val p.order.val (poolSold (sold.take k) x.ticket.pool.val) x.shares)
    (halign : sold.map (fun x => (some x.ticket, x.shares)) =
      picks.val.map fun p => ((lots.sleeves ⟨s.val, hs⟩).index.lots.val[p.place.val]?, p.units.val))
    {charge : Sec → ℕ} (priced : (inheritingSpec (W := W) (Z := Z) R pool).Priced lots s.val picks q.val charge) :
    Execute.PiecesPriced b R.taxable q.val charge ((inheritingSpec (W := W) (Z := Z) R pool).InSleeve ⟨s.val, hs⟩)
      (((List.range (lots.sleeves ⟨s.val, hs⟩).shards.length).flatMap fun i =>
        sold.filter fun x => x.ticket.pool.val / 8 = i).map
          (fun x => ⟨slotOf ⟨s.val, hs⟩ (x.ticket.pool.val / 8) (Acct.of x.ticket.holding) x.ticket.slot.val,
            x.shares, x.proceeds⟩)) := by
  obtain ⟨hs', hp⟩ := priced
  set sl := lots.sleeves ⟨s.val, hs⟩ with hsl
  let T : ℕ → ℕ := fun P => ((sold.filter fun y => y.ticket.pool.val = P).map (·.shares)).sum
  have hsum : ∀ P, T P = ((picks.val.filter fun p' =>
      (sl.index.lots.val[p'.place.val]?).map (·.pool.val) = some P).map (·.units.val)).sum := by
    intro P
    have := congrArg (fun l : List (Option (books.lots.Ticket books.lots.Scheduling) × ℕ) =>
      (l.map fun x => if x.1.map (·.pool.val) = some P then x.2 else 0).sum) halign
    simp only [List.map_map] at this
    simp only [T, sum_filter_ite]
    convert this using 2 <;> simp [Function.comp_def]
  have grouped : Grouped (fun x : Sold => x.ticket.pool.val) (·.shares) (·.proceeds)
      (fun P before take => Execute.specPart q.val (charge (R.secOf ⟨s.val, hs⟩ P)) (T P) before take) sold := by
    intro pre x post e
    dsimp only
    have hk : sold[pre.length]? = some x := by rw [e]; simp
    have htake : sold.take pre.length = pre := by rw [e]; simp
    obtain ⟨p, hpmem, hplace, hproc⟩ := heach _ _ hk
    rw [htake] at hproc
    obtain ⟨hc, ho, hb⟩ := hp p hpmem x.ticket hplace
    have hT : T x.ticket.pool.val = p.order.val := by rw [hsum, ho]
    have hle : ((pre.filter fun y => y.ticket.pool.val = x.ticket.pool.val).map (·.shares)).sum + x.shares ≤
        T x.ticket.pool.val := by
      simp only [T, e, List.filter_append, List.filter_cons, decide_true, ↓reduceIte, List.map_append,
        List.map_cons, List.sum_append, List.sum_cons]
      omega
    have hmax : p.order.val ≤ U64.max := by scalar_tac
    have hpool : poolSold pre x.ticket.pool.val =
        ((pre.filter fun y => y.ticket.pool.val = x.ticket.pool.val).map (·.shares)).sum := by
      unfold poolSold; exact Nat.min_eq_left (by omega)
    rw [hproc, hpool, hc, orderPaid_eq_specPart (by omega) hmax hb (by simp [top]; scalar_tac), hT]
  have mem_sold : ∀ z ∈ ((List.range sl.shards.length).flatMap fun i =>
      sold.filter fun x => x.ticket.pool.val / 8 = i), z ∈ sold := by
    intro z hz
    simp only [List.mem_flatMap, List.mem_filter] at hz
    obtain ⟨_, _, hz, -⟩ := hz
    exact hz
  refine priced_of_grouped (key := fun x : Sold => x.ticket.pool.val) (sh := (·.shares)) (val := (·.proceeds))
    _ b R.taxable q.val charge _ (R.secOf ⟨s.val, hs⟩) T (grouped.regroup (· / 8) _)
    (fun z _ y _ e => (R.secOf_inj _ _ _ _ e).2) (fun z hz => ?_) (fun _ => rfl) (fun _ => rfl)
    (fun z _ => ⟨_, rfl⟩) (fun z hz => ?_)
  · have ht := hmem z (mem_sold z hz)
    obtain ⟨blk, hblk, hsec, -⟩ := (st ⟨s.val, hs⟩).live z.ticket ht
    have hi : z.ticket.pool.val / 8 < sl.shards.length := ((st ⟨s.val, hs⟩).ticketShard z.ticket ht).1
    have hn := (List.getElem?_eq_some_iff.mp hblk).1
    have rel := ag.blocks ⟨s.val, hs⟩ _ _ _ hi hn
    rw [hblk] at rel
    obtain ⟨y', hy', hys, -⟩ := rel
    simp only [Execute.blockSec, hy', Option.join_some, Option.map_some, hys, hsec]
  · exact (regroup_sum sold (· / 8) _ _ ((st ⟨s.val, hs⟩).ticketShard z.ticket (hmem z (mem_sold z hz))).1).symm

/-- A sum that fits the range is held to itself. -/
theorem clampV_fit {x : ℤ} (h : |x| ≤ Merrillfront.Simulator.Ledger.hi) : clampV x = x := by
  have h' := abs_le.mp h
  have : Merrillfront.Simulator.Ledger.lo ≤ -Merrillfront.Simulator.Ledger.hi := by
    simp [Merrillfront.Simulator.Ledger.lo, Merrillfront.Simulator.Ledger.hi]
  rw [clampV, min_eq_right h'.2, max_eq_right (this.trans h'.1)]

theorem clampV_add_fit {a b : ℤ} (h : |a| + |b| ≤ Merrillfront.Simulator.Ledger.hi) : clampV (a + b) = a + b :=
  clampV_fit ((abs_add_le a b).trans h)

/-- **One lot's sale adds its rows' gains to each owner's tallies**, when the sums fit the range. -/
theorem saleCells_owner (fx τ : ℕ) (hτ : τ < 2) (ch : Fin 2 → ℕ → Change) (f : ℕ → ℕ → ℤ) (k : ℕ)
    (fit0 : ∀ t, t < 2 → |f k t| + colAbs 0 (rowsFor fx τ ch k t) ≤ Merrillfront.Simulator.Ledger.hi)
    (fit2 : |f k 2| + colAbs 1 (rowsFor fx τ ch k 0) + colAbs 1 (rowsFor fx τ ch k 1) ≤
      Merrillfront.Simulator.Ledger.hi) :
    (∀ t, t < 2 → saleCells fx τ ch f k t = f k t + colSum 0 (rowsFor fx τ ch k t)) ∧
    saleCells fx τ ch f k 2 = f k 2 + colSum 1 (rowsFor fx τ ch k 0) + colSum 1 (rowsFor fx τ ch k 1) := by
  by_cases z : changeRow fx ch k = (0, 0)
  · simp [saleCells, rowsFor, z, colSum]
  have f0 := fit0 0 (by omega)
  have f1 := fit0 1 (by omega)
  rcases (by omega : τ = 0 ∨ τ = 1) with rfl | rfl
  · simp only [rowsFor, z, colAbs, colSum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.getD_cons_zero, List.getD_cons_succ, add_zero,
      show (1 : ℕ) ≠ 0 from by omega, ↓reduceIte] at f0 f1 fit2 ⊢
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp [saleCells, Year.recordCells, z, clampV_add_fit f0]
      · simp [saleCells, Year.recordCells, z]
    · simp [saleCells, Year.recordCells, z, clampV_add_fit fit2]
  · simp only [rowsFor, z, colAbs, colSum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.getD_cons_zero, List.getD_cons_succ, add_zero,
      show (0 : ℕ) ≠ 1 from by omega, ↓reduceIte] at f0 f1 fit2 ⊢
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp [saleCells, Year.recordCells, z]
      · simp [saleCells, Year.recordCells, z, clampV_add_fit f1]
    · simp [saleCells, Year.recordCells, z, clampV_add_fit fit2]

/-- **The lots sold in turn add their rows' gains to each owner's tallies**, when the sums fit the
range. -/
theorem foldl_saleCells (fx k : ℕ) :
    ∀ (sold : List Sold) (f : ℕ → ℕ → ℤ),
      (∀ t, t < 2 → |f k t| + colAbs 0 (sold.flatMap fun x => rowsFor fx (if x.long then 1 else 0) x.changes k t) ≤
        Merrillfront.Simulator.Ledger.hi) →
      |f k 2| + colAbs 1 (sold.flatMap fun x => rowsFor fx (if x.long then 1 else 0) x.changes k 0) +
        colAbs 1 (sold.flatMap fun x => rowsFor fx (if x.long then 1 else 0) x.changes k 1) ≤
        Merrillfront.Simulator.Ledger.hi →
      (∀ t, t < 2 → sold.foldl (fun f x => saleCells fx (if x.long then 1 else 0) x.changes f) f k t =
        f k t + colSum 0 (sold.flatMap fun x => rowsFor fx (if x.long then 1 else 0) x.changes k t)) ∧
      sold.foldl (fun f x => saleCells fx (if x.long then 1 else 0) x.changes f) f k 2 =
        f k 2 + colSum 1 (sold.flatMap fun x => rowsFor fx (if x.long then 1 else 0) x.changes k 0) +
          colSum 1 (sold.flatMap fun x => rowsFor fx (if x.long then 1 else 0) x.changes k 1)
  | [], f, _, _ => ⟨fun _ _ => by simp [colSum], by simp [colSum]⟩
  | x :: rest, f, fit0, fit2 => by
    simp only [List.flatMap_cons, colAbs_append, colSum_append, List.foldl_cons] at fit0 fit2 ⊢
    set τ := if x.long then 1 else 0
    have hτ : τ < 2 := by simp only [τ]; split <;> omega
    have one := saleCells_owner fx τ hτ x.changes f k
      (fun t ht => by
        have := fit0 t ht
        have := colAbs_nonneg 0 (rest.flatMap fun x => rowsFor fx (if x.long then 1 else 0) x.changes k t)
        omega)
      (by
        have := colAbs_nonneg 1 (rest.flatMap fun x => rowsFor fx (if x.long then 1 else 0) x.changes k 0)
        have := colAbs_nonneg 1 (rest.flatMap fun x => rowsFor fx (if x.long then 1 else 0) x.changes k 1)
        omega)
    have ih := foldl_saleCells fx k rest (saleCells fx τ x.changes f)
      (fun t ht => by
        rw [one.1 t ht]
        have := fit0 t ht
        have := abs_colSum_le 0 (rowsFor fx τ x.changes k t)
        have := abs_add_le (f k t) (colSum 0 (rowsFor fx τ x.changes k t))
        omega)
      (by
        rw [one.2]
        have := abs_colSum_le 1 (rowsFor fx τ x.changes k 0)
        have := abs_colSum_le 1 (rowsFor fx τ x.changes k 1)
        have := abs_add_le (f k 2 + colSum 1 (rowsFor fx τ x.changes k 0)) (colSum 1 (rowsFor fx τ x.changes k 1))
        have := abs_add_le (f k 2) (colSum 1 (rowsFor fx τ x.changes k 0))
        omega)
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [ih.1 t ht, one.1 t ht]; ring
    · rw [ih.2, one.2]; ring

/-- **`ListedJournal.listed_entries`, for the real sleeves**, from the listed sale's statement and
the reading (`sold_entries`). -/
theorem inheriting_listed_entries
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ) :
    ∀ lots, (inheritingSpec (W := W) (Z := Z) R pool).LInv lots →
      ∀ (s : Usize) (picks : Slice books.lots.Pick) (q : U64) (hs : s.val < 2),
      ∃ (o : Option U64) (lots' : Inheriting) (sold : ℕ),
        inheritingLots.sell_listed lots s picks q = Result.ok (o, lots') ∧
        (inheritingSpec (W := W) (Z := Z) R pool).LInv lots' ∧
        inheritingUnits lots' s.val + sold = inheritingUnits lots s.val ∧
        (∀ t, t < 2 → t ≠ s.val → inheritingUnits lots' t = inheritingUnits lots t) ∧
        (inheritingSpec (W := W) (Z := Z) R pool).day lots' = (inheritingSpec (W := W) (Z := Z) R pool).day lots ∧
        (inheritingSpec (W := W) (Z := Z) R pool).counted lots' =
          (inheritingSpec (W := W) (Z := Z) R pool).counted lots ∧
        (inheritingSpec (W := W) (Z := Z) R pool).rowsExchange lots' =
          (inheritingSpec (W := W) (Z := Z) R pool).rowsExchange lots ∧
        (∀ t, t < 2 → t ≠ s.val → ∀ picks' q' charge,
          (inheritingSpec (W := W) (Z := Z) R pool).Priced lots t picks' q' charge →
          (inheritingSpec (W := W) (Z := Z) R pool).Priced lots' t picks' q' charge) ∧
        ∀ (exchange : J → ℕ → ℕ) (b : Books J P (Fin N) Sec W),
          (inheritingSpec (W := W) (Z := Z) R pool).Rep lots b →
          ∃ (pieces : List Piece) (b' : Books J P (Fin N) Sec W) (k : _),
            (pieces.map (·.shares)).sum = sold ∧
            (∀ paid, o = some paid → (pieces.map (·.proceeds)).sum = paid.val) ∧
            (∀ charge, (inheritingSpec (W := W) (Z := Z) R pool).Priced lots s.val picks q.val charge →
              o.isSome → Execute.PiecesPriced b (inheritingSpec (W := W) (Z := Z) R pool).taxable q.val charge
                ((inheritingSpec (W := W) (Z := Z) R pool).InSleeve ⟨s.val, hs⟩) pieces) ∧
            (o.isSome → (inheritingSpec (W := W) (Z := Z) R pool).Picked lots s.val picks b
              (pieces.map fun p => (p.slot, p.shares))) ∧
            (∀ date : Date, date.days = (inheritingSpec (W := W) (Z := Z) R pool).day lots →
              (inheritingSpec (W := W) (Z := Z) R pool).SoldRows lots lots'
                (TieBasket.salesSold date ((inheritingSpec (W := W) (Z := Z) R pool).rowsExchange lots)
                  (asSells (inheritingSpec (W := W) (Z := Z) R pool).taxable pieces) b)) ∧
            b.run (sellOps (inheritingSpec (W := W) (Z := Z) R pool).taxable exchange pieces) =
              some (b', k) ∧
            (inheritingSpec (W := W) (Z := Z) R pool).Rep lots' b' ∧
            b'.holdings.cash (inheritingSpec (W := W) (Z := Z) R pool).taxable =
              b.holdings.cash (inheritingSpec (W := W) (Z := Z) R pool).taxable +
                (pieces.map (·.proceeds)).sum ∧
            ∀ a, a ≠ (inheritingSpec (W := W) (Z := Z) R pool).taxable →
              b'.holdings.cash a = b.holdings.cash a := by
  intro lots ⟨bs0, st0, hpool⟩ s picks q hs
  obtain ⟨o, lots', bm0, sold0, hc, st0', hsl, -, hpl, -, -, hunits0, -, -, -, -, hother, hday, hfx, -, -, -, -, -⟩ :=
    inheritingListed_outcome lots bs0 st0 s hs picks q
  refine ⟨o, lots', (sold0.map (·.shares)).sum, hc, ⟨_, st0', fun t => ?_⟩, hunits0, hother,
    by simp [inheritingSpec, hday], by simp [inheritingSpec, hfx], by simp [inheritingSpec, hfx],
    fun t ht hne picks' q' charge pr => ?_, ?_⟩
  · by_cases ht : t = ⟨s.val, hs⟩
    · subst ht; rw [hpl]; exact hpool _
    · rw [hsl t ht]; exact hpool t
  · obtain ⟨ht', hp⟩ := pr
    refine ⟨ht', ?_⟩
    have : (⟨t, ht'⟩ : Fin 2) ≠ ⟨s.val, hs⟩ := fun e => hne (by simpa using congrArg Fin.val e)
    rw [hsl _ this]
    exact hp
  intro exchange b ⟨bs, slotOf, st, ag, own, dt⟩
  obtain ⟨o1, lots1, bm, sold, hc1, st', hsl1, hlen, -, hrunS, hbound, hunits, hpaid, hmem, heach, halign, -, -, hfx1,
      hsub, -, hlg, hrows, hcells, hrep⟩ :=
    inheritingListed_outcome lots bs st s hs picks q
  rw [hc] at hc1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc1)
  obtain ⟨pieces, b', k, hpieces, shares, proceeds, run, rep, cash, others⟩ :=
    sold_entries R pool st ag own hpool ⟨s.val, hs⟩ st' hsl1 hlen hrunS hbound dt (fun t ht => hsub.subset ht)
  obtain ⟨k', run'⟩ := run_sellOps_exchange _ _ exchange pieces b b' k run
  refine ⟨pieces, b', k', by omega, fun paid some => proceeds.trans (hpaid paid some), ?_, ?_, ?_, run', rep, ?_,
    others⟩
  · intro charge priced met
    obtain ⟨paid, hsome⟩ := Option.isSome_iff_exists.mp met
    rw [hpieces]
    exact listed_priced R st ag hmem heach (halign paid hsome) priced
  · intro met
    obtain ⟨paid, hsome⟩ := Option.isSome_iff_exists.mp met
    refine ⟨hs, bs, slotOf, st, ag, sold.map fun x => (x.ticket, x.shares), ?_, ?_⟩
    · rw [← halign paid hsome, List.map_map]
      rfl
    · rw [hpieces]
      simp [List.map_flatMap, List.filter_map, Function.comp_def]
  · intro date hdate
    have hl : ∀ x ∈ sold, ∀ y, (b.holdings.lots R.taxable)[(Sold.piece slotOf ⟨s.val, hs⟩ x).slot]? =
        some (some y) → x.long = Books.heldLong y date := by
      intro x hx y hy
      have dy := dt ⟨s.val, hs⟩ x.ticket (hmem x hx) y hy
      have e := (hlg x hx).symm.trans (saleDay_longAgrees lots.day x.ticket.metadata.day date y.acquired hdate dy)
      simpa [Books.heldLong] using e
    have grouped : ((List.range (lots.sleeves ⟨s.val, hs⟩).shards.length).flatMap fun i =>
        sold.filter fun x => x.ticket.pool.val / 8 = i).Perm sold := by
      have := perm_regroup (fun x : Sold => x.ticket.pool.val / 8) sold (lots.sleeves ⟨s.val, hs⟩).shards.length
      rwa [List.filter_eq_self.mpr fun x hx => decide_eq_true (hbound x hx)] at this
    have hpk : pieces = ((List.range (lots.sleeves ⟨s.val, hs⟩).shards.length).flatMap fun i =>
        sold.filter fun x => x.ticket.pool.val / 8 = i).map (Sold.piece slotOf ⟨s.val, hs⟩) := hpieces
    refine ⟨⟨hfx1, fun fx0 fit k t hk ht => ?_⟩, fun fx0 fit k hk => ?_⟩
    rotate_left
    · obtain ⟨-, -, -, hr⟩ := Agree.composeSold (R := R) ag ⟨s.val, hs⟩ fx0 date bm sold (fun i _ => hrep i) hl
      have hsr : ∀ t, t < 2 → ∀ c, colSum c (soldRows R.us R.canada t
            (TieBasket.salesSold date (rowsEx R lots.fx.val) (asSells R.taxable pieces) b (R.who k))) =
            colSum c (sold.flatMap fun x => rowsFor lots.fx.val (if x.long then 1 else 0) x.changes k t) ∧
          colAbs c (soldRows R.us R.canada t
            (TieBasket.salesSold date (rowsEx R lots.fx.val) (asSells R.taxable pieces) b (R.who k))) =
            colAbs c (sold.flatMap fun x => rowsFor lots.fx.val (if x.long then 1 else 0) x.changes k t) :=
        fun t _ c => by
          have p2 := grouped.flatMap_right fun x => rowsFor lots.fx.val (if x.long then 1 else 0) x.changes k t
          rw [hpk, hr k hk t]
          exact ⟨colSum_perm c p2, colAbs_perm c p2⟩
      change ∀ k, k < 2 → _ at fit
      simp only [inheritingSpec] at fit
      have fk := fit k hk
      rw [(hsr 0 (by omega) 1).2, (hsr 1 (by omega) 1).2] at fk
      have fold := foldl_saleCells lots.fx.val k sold (Year.cell lots.gains)
        (fun t ht => by have := fk.1 t ht; rwa [(hsr t ht 0).2] at this) fk.2
      refine ⟨fun t ht => ?_, ?_⟩
      · rw [hcells fx0 k t, fold.1 t ht]
        exact congrArg _ (hsr t ht 0).1.symm
      · rw [hcells fx0 k 2, fold.2]
        exact congrArg₂ _ (congrArg _ (hsr 0 (by omega) 1).1.symm) (hsr 1 (by omega) 1).1.symm
    obtain ⟨-, -, -, hr⟩ := Agree.composeSold (R := R) ag ⟨s.val, hs⟩ fx0 date bm sold (fun i _ => hrep i) hl
    show (Year.rowsOf lots'.rows k t).Perm (Year.rowsOf lots.rows k t ++ soldRows R.us R.canada t
      (TieBasket.salesSold date (rowsEx R lots.fx.val) (asSells R.taxable pieces) b (R.who k)))
    rw [hpk, hr k hk t, hrows fx0 k t]
    have p2 := grouped.flatMap_right fun x => rowsFor lots.fx.val (if x.long then 1 else 0) x.changes k t
    have len : (Year.rowsOf lots.rows k t ++ sold.flatMap fun x =>
        rowsFor lots.fx.val (if x.long then 1 else 0) x.changes k t).length ≤ Usize.max := by
      have f := fit k t hk ht
      have l1 := soldRows_length R.us R.canada t
        (TieBasket.salesSold date (rowsEx R lots.fx.val) (asSells R.taxable pieces) b (R.who k))
      rw [hpk, hr k hk t] at l1
      rw [List.length_append, ← p2.length_eq]
      simp only [inheritingSpec] at f
      rw [hpk] at f
      omega
    rw [List.take_of_length_le len]
    exact (p2.symm.append_left _)
  · rw [proceeds]
    exact cash

/-- **`ListedJournal.units_entries`, for the real sleeves**, from the purchase's statement and the
reading (`received_entries`). -/
theorem inheriting_units_entries (R : Reading J P Sec N) (pool : Fin 2 → ℕ) :
    ∀ lots, (inheritingSpec (W := W) (Z := Z) R pool).LInv lots →
      ∀ (s : Usize) (units q charge : U64) (hs : s.val < 2),
      ∃ (r : core.result.Result Unit Str) (lots' : Inheriting),
        inheritingLots.buy_units lots s units q charge = Result.ok (r, lots') ∧
        (inheritingSpec (W := W) (Z := Z) R pool).LInv lots' ∧
        (∀ t, t < 2 → t ≠ s.val → inheritingUnits lots' t = inheritingUnits lots t) ∧
        (inheritingSpec (W := W) (Z := Z) R pool).day lots' = (inheritingSpec (W := W) (Z := Z) R pool).day lots ∧
        (inheritingSpec (W := W) (Z := Z) R pool).counted lots' =
          (inheritingSpec (W := W) (Z := Z) R pool).counted lots ∧
        (inheritingSpec (W := W) (Z := Z) R pool).rowsExchange lots' =
          (inheritingSpec (W := W) (Z := Z) R pool).rowsExchange lots ∧
        (inheritingSpec (W := W) (Z := Z) R pool).SoldRows lots lots' (fun _ => []) ∧
        (∀ why, r = core.result.Result.Err why → inheritingUnits lots' s.val = inheritingUnits lots s.val) ∧
        (r = core.result.Result.Ok () → inheritingUnits lots' s.val = inheritingUnits lots s.val + units.val) ∧
        ∀ b : Books J P (Fin N) Sec W, (inheritingSpec (W := W) (Z := Z) R pool).Rep lots b →
          (∀ why, r = core.result.Result.Err why → (inheritingSpec (W := W) (Z := Z) R pool).Rep lots' b) ∧
          (r = core.result.Result.Ok () → ∀ cost, 0 < units.val →
            Execute.costV units.val q.val charge.val = some cost →
            cost ≤ b.holdings.cash (inheritingSpec (W := W) (Z := Z) R pool).taxable →
            ∃ (date : _) (c : _) (b' : Books J P (Fin N) Sec W) (k : _),
              date.days = (inheritingSpec (W := W) (Z := Z) R pool).day lots ∧
              c = (inheritingSpec (W := W) (Z := Z) R pool).counted lots cost ∧
              b.run [Books.Op.acquire (inheritingSpec (W := W) (Z := Z) R pool).taxable
                  ((inheritingSpec (W := W) (Z := Z) R pool).sleeve ⟨s.val, hs⟩) date units.val cost c] =
                some (b', k) ∧
              (inheritingSpec (W := W) (Z := Z) R pool).Rep lots' b' ∧
              b'.holdings.cash (inheritingSpec (W := W) (Z := Z) R pool).taxable + cost =
                b.holdings.cash (inheritingSpec (W := W) (Z := Z) R pool).taxable ∧
              ∀ a, a ≠ (inheritingSpec (W := W) (Z := Z) R pool).taxable →
                b'.holdings.cash a = b.holdings.cash a) := by
  intro lots ⟨bs0, st0, hlpool⟩ s units q charge hs
  obtain ⟨r, lots', hb, hpl, hday, hfx, hrw, hgw, out0⟩ :=
    inheritingBuyUnits_outcome lots bs0 st0 s hs units q charge
  have hp' : ∀ t, (lots'.sleeves t).index.purchase_pool.val = pool t := fun t => by rw [hpl t]; exact hlpool t
  refine ⟨r, lots', hb, ?_, ?_, by simp [inheritingSpec, hday], by simp [inheritingSpec, hfx],
    by simp [inheritingSpec, hfx], ⟨⟨hfx, fun _ _ k t _ _ => ?_⟩, fun _ => hgw ▸ CellsGrow.refl R lots.gains⟩, ?_, ?_, ?_⟩
  on_goal 3 =>
    simp only [hrw, soldRows, List.filterMap_nil, List.append_nil]
    exact List.Perm.refl _
  · rcases out0 with ⟨rfl, -⟩ | ⟨-, -, cents, date, cost, closing, changes, -, -, -, -, -, st', -⟩
    · exact ⟨bs0, st0, hp'⟩
    · exact ⟨_, st', hp'⟩
  · rcases out0 with ⟨rfl, -⟩ | ⟨-, -, cents, date, cost, closing, changes, -, -, -, -, -, -, -, -, -, hot, -⟩
    · exact fun _ _ _ => rfl
    · exact hot
  · intro why hr
    rcases out0 with ⟨rfl, -⟩ | ⟨hok, -⟩
    · rfl
    · rw [hok] at hr; cases hr
  · intro hr
    rcases out0 with ⟨rfl, ⟨why, h1⟩ | ⟨-, hz⟩⟩ | ⟨-, -, cents, date, cost, closing, changes, -, -, -, -, -, -, -, -, hun, -⟩
    · rw [h1] at hr; cases hr
    · omega
    · exact hun
  intro b ⟨bs, slotOf, st, ag, own, dt⟩
  obtain ⟨r1, lots1, hb1, -, -, -, -, -, out⟩ := inheritingBuyUnits_outcome lots bs st s hs units q charge
  rw [hb] at hb1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hb1)
  rcases out with ⟨rfl, h1 | ⟨-, hz⟩⟩ |
    ⟨hr, -, cents, date, cost0, closing, changes, hw, hday, hcost0, hlt, acq, st', hother, hlen, -, -, hnew⟩
  · obtain ⟨why, rfl⟩ := h1
    exact ⟨fun _ _ => ⟨bs, slotOf, st, ag, own, dt⟩, fun h => (by cases h)⟩
  · exact ⟨fun _ _ => ⟨bs, slotOf, st, ag, own, dt⟩, fun _ _ pos => absurd hz (by omega)⟩
  · refine ⟨fun why h => (by rw [hr] at h; cases h), fun _ cost pos worth hcash => ?_⟩
    obtain ⟨b', k, run, rep, cash, others⟩ :=
      received_entries R pool st ag own hlpool s hs hlt acq st' hother hlen hcash dt hnew
    have hc : cost = cents.val := by
      have : units.val ≠ 0 := by omega
      simp only [Execute.costV, this, ↓reduceIte] at worth
      rw [hw] at worth
      exact (Option.some.inj worth).symm
    refine ⟨date, _, b', k, hday, ?_, run, rep, cash, others⟩
    rw [hcost0, hc]
    rfl

/-- **The real lots take a purchase that fits**: of some units, whose cost with its charge (`cents`)
and that cost in Canadian cents at the lots' rate (`canadian`) fit, and which the sleeve's index takes
(not `Refuses`: the units, the cost and the sleeve's totals after them fit, and the index has room for
one more receipt). -/
theorem inheriting_buy_ok (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z)
    (st : lots.Stand bs) (s : Usize) (hs : s.val < 2) (units q charge cents canadian : U64)
    (hz : 0 < units.val) (hc : (worthV units.val q.val).map (· + charge.val) = some cents.val)
    (hcv : convertV cents.val lots.fx.val = some canadian.val)
    (takes : ¬ Refuses (lots.sleeves ⟨s.val, hs⟩).index units (Std.Array.make 2#usize [cents, canadian])) :
    ∃ lots', inheritingLots.buy_units lots s units q charge = Result.ok (.Ok (), lots') := by
  obtain ⟨out, hout, post⟩ := spec_ok_val (buy_units_spec (st ⟨s.val, hs⟩) units q charge lots.fx lots.day)
  obtain ⟨r, index', shards'⟩ := out
  have hb : inheritingLots.buy_units lots s units q charge =
      Result.ok (r, lots.withSleeve ⟨s.val, hs⟩ index' shards') := by
    rw [inheritingLots_buy _ _ hs, hout, bind_ok]
    rfl
  obtain ⟨w, hw, hwc⟩ := Option.map_eq_some_iff.mp hc
  rcases post with ⟨hz0, -⟩ | ⟨-, big, -⟩ | ⟨-, ⟨c, hw', -, none⟩, -⟩ | ⟨-, cents', canadian', acquired, hw', hcv', -, rp⟩
  · omega
  · have h1 := big w hw
    have h2 : cents.val ≤ U64.max := by scalar_tac
    rw [top_eq] at h1; omega
  · rw [hw] at hw'; obtain rfl := Option.some.inj hw'
    rw [hwc, hcv] at none; cases none
  · have e1 : cents' = cents := by
      apply UScalar.eq_of_val_eq
      rw [hc] at hw'; exact (Option.some.inj hw').symm
    subst e1
    have e2 : canadian' = canadian := by
      apply UScalar.eq_of_val_eq
      rw [hcv] at hcv'; exact (Option.some.inj hcv').symm
    subst e2
    rcases rp with ⟨refuses, -⟩ | ⟨-, ok, -⟩
    · exact absurd refuses takes
    · simp only at ok
      subst ok
      exact ⟨_, hb⟩

/-- **The real lots meet the contract of a listed order.** The listed sale's statement is discharged
by `sell_listed_spec`, the purchase's by `buy_units_spec`. -/
theorem inheritingListedJournal
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ) :
    Execute.ListedJournal
      inheritingLots
      inheritingUnits (inheritingSpec (W := W) (Z := Z) R pool) where
  listed_entries := inheriting_listed_entries R pool
  listed_none lots hI s picks q hs none := by
    obtain ⟨o, lots', -, hcall, hinv, -⟩ := inheriting_listed_entries R pool lots hI s
      picks q hs
    obtain ⟨bs, st, -⟩ := hI
    obtain ⟨lots'', hnone⟩ := inheritingListed_none lots bs st s hs picks q none
    have e := hcall.symm.trans hnone
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective e)
    exact ⟨lots', hcall, hinv⟩
  units_entries := inheriting_units_entries R pool

/-- **`execute`, of the real lots.** `execute_spec` with the real sleeves for the taxable lots: for
lots in the invariant, a taxable index that is the books' taxable account and one of the ledger's
accounts, and accounts no more than the books', the order returns and is as `execute_spec` says. No
hypothesis is left about the lots but their invariant. -/
theorem execute_real
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ)
    (cash : books.ledger.Cash) (who : books.ledger.Who) (lots : Inheriting)
    (taxable month : Usize) (quote : Array U64 2#usize) (order : books.ledger.Order)
    (hI : (inheritingSpec (W := W) (Z := Z) R pool).LInv lots)
    (htax : taxable.val = R.taxable.val)
    (ha : taxable.val < cash.accounts.val.length) (hlN : cash.accounts.val.length ≤ N) :
    books.ledger.execute
        inheritingLots
        cash who lots taxable month quote order ⦃ p =>
      (inheritingSpec (W := W) (Z := Z) R pool).LInv p.2.2.2 ∧ p.2.2.1 = { who with tax_month := month } ∧
      p.2.1 = { cash with accounts := p.2.1.accounts } ∧
      Execute.Posts (inheritingSpec (W := W) (Z := Z) R pool) cash.accounts lots p.2.1.accounts p.2.2.2 ∧
      (∀ ex, p.1 = .Ok ex →
        Execute.ExecuteOk
          inheritingUnits taxable cash.accounts lots quote order p.2.1.accounts p.2.2.2 ex) ∧
      (∀ ex, p.1 = .Ok ex →
        Execute.Runs (inheritingSpec (W := W) (Z := Z) R pool)
          inheritingLots cash.accounts lots quote order p.2.1.accounts
          p.2.2.2 ex) ∧
      (¬ Execute.OrderFits taxable cash.accounts order →
        p.1 = .Err .Range ∧ p.2.1 = cash ∧ p.2.2.2 = lots) ⦄ :=
  Execute.execute_spec (inheritingListedJournal R pool) cash who lots taxable month quote order hI
    htax ha hlN

/-- A purchase of whole units in sleeve `s` of the real lots `lots` that the lots take: no units,
or units whose cost converts at the lots' rate and which the sleeve's index does not refuse. -/
def RealBuy (lots : Inheriting) (s : Fin 2) (units q charge : U64) : Prop :=
  units.val = 0 ∨ ∃ cents canadian : U64, (worthV units.val q.val).map (· + charge.val) = some cents.val ∧
    convertV cents.val lots.fx.val = some canadian.val ∧
    ¬ Refuses (lots.sleeves s).index units (Std.Array.make 2#usize [cents, canadian])

/-- A purchase leaves the real lots standing for some books, with the other sleeve and the rate as
they were. -/
theorem inheriting_buy_frame (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z)
    (st : lots.Stand bs) (s : Usize) (hs : s.val < 2) (units q charge : U64) {r} {lots' : Inheriting}
    (call : inheritingLots.buy_units lots s units q charge = Result.ok (r, lots')) :
    (∃ bs' : Fin 2 → ℕ → RustSpecBooks 2 Z, lots'.Stand bs') ∧
      (∀ t : Fin 2, t ≠ ⟨s.val, hs⟩ → lots'.sleeves t = lots.sleeves t) ∧ lots'.fx = lots.fx := by
  obtain ⟨r', lots'', call', -, -, fx, -, -, outcome⟩ := inheritingBuyUnits_outcome lots bs st s hs units q charge
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans call'))
  refine ⟨?_, ?_, fx⟩
  · rcases outcome with ⟨rfl, -⟩ | ⟨-, -, _, _, _, _, _, -, -, -, -, -, st', -⟩
    · exact ⟨bs, st⟩
    · exact ⟨_, st'⟩
  · rcases outcome with ⟨rfl, -⟩ | ⟨-, -, _, _, _, _, _, -, -, -, -, -, -, other, -⟩
    · exact fun _ _ => rfl
    · exact other

/-- A real purchase that the lots take and whose cost fits the cash fits it (`Execute.BuyFits`). -/
theorem realBuy_fits (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (st : lots.Stand bs)
    (s : Usize) (hs : s.val < 2) (units q charge : U64) (cash : ℕ) (next : Inheriting → ℕ → Prop)
    (buy : RealBuy lots ⟨s.val, hs⟩ units q charge) (cost : ℕ)
    (hcost : Execute.costV units.val q.val charge.val = some cost) (le : cost ≤ cash)
    (hnext : ∀ lots', (units.val = 0 → lots' = lots) →
      (∃ bs' : Fin 2 → ℕ → RustSpecBooks 2 Z, lots'.Stand bs') →
      (∀ t : Fin 2, t ≠ ⟨s.val, hs⟩ → lots'.sleeves t = lots.sleeves t) → lots'.fx = lots.fx →
      next lots' (cash - cost)) :
    Execute.BuyFits inheritingLots lots s units q charge cash next := by
  rcases buy with hz | ⟨cents, canadian, hc, hcv, takes⟩
  · have : cost = 0 := by simp [Execute.costV, hz] at hcost; omega
    subst this
    exact .inl ⟨hz, by simpa using hnext lots (fun _ => rfl) ⟨bs, st⟩ (fun _ _ => rfl) rfl⟩
  · by_cases hz : units.val = 0
    · have : cost = 0 := by simp [Execute.costV, hz] at hcost; omega
      subst this
      exact .inl ⟨hz, by simpa using hnext lots (fun _ => rfl) ⟨bs, st⟩ (fun _ _ => rfl) rfl⟩
    obtain ⟨lots', call⟩ := inheriting_buy_ok lots bs st s hs units q charge cents canadian
      (Nat.pos_of_ne_zero hz) hc hcv takes
    obtain ⟨stood, other, fx⟩ := inheriting_buy_frame lots bs st s hs units q charge call
    exact .inr ⟨cost, lots', Nat.pos_of_ne_zero hz, hcost, le, call,
      hnext lots' (fun h => absurd h hz) stood other fx⟩

/-- A purchase the lots take still takes after a change that refuses nothing more, at the same rate. -/
theorem RealBuy.mono {lots lots' : Inheriting} {s : Fin 2} {units q charge : U64} (fx : lots'.fx = lots.fx)
    (takes : ∀ u basis, ¬ Refuses (lots.sleeves s).index u basis → ¬ Refuses (lots'.sleeves s).index u basis)
    (buy : RealBuy lots s units q charge) : RealBuy lots' s units q charge := by
  rcases buy with hz | ⟨cents, canadian, hc, hcv, refuses⟩
  · exact .inl hz
  · exact .inr ⟨cents, canadian, hc, fx ▸ hcv, takes _ _ refuses⟩

/-- **An order of the real lots whose every part fits** (`Execute.OrderReturns`). For lots in the
invariant and a plan that fits and trades through to `A1`: each sleeve's picks are a list its sale can
meet (`ListedPlan`), paying what `plannedPaid` says; each sleeve's purchase is one the lots take
(`RealBuy`), costing `cost0` and `cost1`; the taxable account's cash with what the sales pay fits a
`u64` and covers the fee and both purchases. -/
theorem real_order_returns
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ) (lots : Inheriting)
    (accounts : alloc.vec.Vec books.postings.Account)
    (taxable : Usize) (quote : Array U64 2#usize) (order : books.ledger.Order)
    (hI : (inheritingSpec (W := W) (Z := Z) R pool).LInv lots)
    (fits : Execute.OrderFits taxable accounts order) (A1 : alloc.vec.Vec books.postings.Account)
    (traded : books.postings.trade accounts quote order.plan = Result.ok (.Ok (), A1))
    (plan0 : ListedPlan (lots.sleeves 0).index (lots.sleeves 0).shards
      (alloc.vec.Vec.deref order.sales.val[0]!).val quote.val[0]!.val)
    (plan1 : ListedPlan (lots.sleeves 1).index (lots.sleeves 1).shards
      (alloc.vec.Vec.deref order.sales.val[1]!).val quote.val[1]!.val)
    (buy0 : RealBuy lots 0 order.buys.val[0]! quote.val[0]! order.charges.val[0]!)
    (buy1 : RealBuy lots 1 order.buys.val[1]! quote.val[1]! order.charges.val[1]!)
    (cost0 cost1 : ℕ)
    (hcost0 : Execute.costV order.buys.val[0]!.val quote.val[0]!.val order.charges.val[0]!.val = some cost0)
    (hcost1 : Execute.costV order.buys.val[1]!.val quote.val[1]!.val order.charges.val[1]!.val = some cost1)
    (room : cashAt A1.val taxable.val +
      plannedPaid (lots.sleeves 0).index.lots.val quote.val[0]!.val [] (alloc.vec.Vec.deref order.sales.val[0]!).val +
      plannedPaid (lots.sleeves 1).index.lots.val quote.val[1]!.val [] (alloc.vec.Vec.deref order.sales.val[1]!).val ≤
        top)
    (covers : order.fee.val + cost1 + cost0 ≤ cashAt A1.val taxable.val +
      plannedPaid (lots.sleeves 0).index.lots.val quote.val[0]!.val [] (alloc.vec.Vec.deref order.sales.val[0]!).val +
      plannedPaid (lots.sleeves 1).index.lots.val quote.val[1]!.val [] (alloc.vec.Vec.deref order.sales.val[1]!).val) :
    Execute.OrderReturns inheritingLots lots accounts taxable quote order := by
  obtain ⟨bs, st, -⟩ := hI
  have h0 : books.postings.STOCK.val < 2 := by simp [books.postings.STOCK]
  have h1 : books.postings.BOND.val < 2 := by simp [books.postings.BOND]
  have f0 : (⟨books.postings.STOCK.val, h0⟩ : Fin 2) = 0 := Fin.ext (by simp [books.postings.STOCK])
  have f1 : (⟨books.postings.BOND.val, h1⟩ : Fin 2) = 1 := Fin.ext (by simp [books.postings.BOND])
  -- the stock sale
  obtain ⟨paid0, lots1, call0, hpaid0, room0⟩ := inheritingListed_met lots bs st
    books.postings.STOCK h0 _ _ (by rw [f0]; exact plan0)
  obtain ⟨o, lots1', bm1, sold1, call0', st1, other1, -, -, -, -, -, -, -, -, -, -, -, fx1, -, -, -, -, -⟩ :=
    inheritingListed_outcome lots bs st books.postings.STOCK h0
      (alloc.vec.Vec.deref order.sales.val[0]!) quote.val[0]!
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (call0.symm.trans call0'))
  rw [f0] at hpaid0 room0 other1
  have s11 : lots1.sleeves 1 = lots.sleeves 1 := other1 1 (by decide)
  -- the bond sale
  obtain ⟨paid1, lots2, call1, hpaid1, room1⟩ := inheritingListed_met lots1 _ st1
    books.postings.BOND h1 _ _ (by rw [f1, s11]; exact plan1)
  obtain ⟨o', lots2', bm2, sold2, call1', st2, other2, -, -, -, -, -, -, -, -, -, -, -, fx2, -, -, -, -, -⟩ :=
    inheritingListed_outcome lots1 _ st1 books.postings.BOND h1
      (alloc.vec.Vec.deref order.sales.val[1]!) quote.val[1]!
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (call1.symm.trans call1'))
  rw [f1, s11] at hpaid1
  rw [f1] at room1 other2
  have s20 : lots2.sleeves 0 = lots1.sleeves 0 := other2 0 (by decide)
  refine ⟨fits, A1, paid0, paid1, lots1, lots2, traded, call0, call1, by omega, by omega, ?_⟩
  -- the bonds' purchase, then the stocks'
  have bond : RealBuy lots2 ⟨books.postings.BOND.val, h1⟩ order.buys.val[1]! quote.val[1]! order.charges.val[1]! := by
    rw [f1]
    refine RealBuy.mono (fx2.trans fx1) (fun u basis takes => room1 u basis ?_) buy1
    rw [s11]
    exact takes
  refine realBuy_fits lots2 _ st2 books.postings.BOND h1 _ _ _ _ _ bond cost1 hcost1 (by omega) ?_
  rintro lots3 - ⟨bs3, st3⟩ other3 fx3
  rw [f1] at other3
  have stock : RealBuy lots3 ⟨books.postings.STOCK.val, h0⟩ order.buys.val[0]! quote.val[0]!
      order.charges.val[0]! := by
    rw [f0]
    refine RealBuy.mono (fx3.trans (fx2.trans fx1)) (fun u basis takes => ?_) buy0
    rw [other3 0 (by decide), s20]
    exact room0 u basis takes
  exact realBuy_fits lots3 bs3 st3 books.postings.STOCK h0 _ _ _ _ _ stock cost0 hcost0 (by omega)
    fun _ _ _ _ _ => trivial

end SaleLift

end Merrillfront.Simulator.Ledger.Lots
