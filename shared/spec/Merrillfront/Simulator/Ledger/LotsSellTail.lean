module

public import Merrillfront.Simulator.Ledger.LotsSellFits

/-!
# The end of a sale of the sleeve's lots

Once its lots are sold, `lots::sell` puts the observer's cache back in the index, keeps the tickets
not consumed (the first of the list), and prices the units sold, rounded once for the whole sale.
`sellTail` names that part of the code, and `sellTail_spec` says what it gives (`SellPost`): the
sleeve's invariant holds again for the books the sales left, the units sold are those the sale was
asked for as far as the sleeve goes, the cash is their worth, the lots' proceeds add up to it, and
the year's rows and tallies are those of the lots sold.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
open Merrillfront.Simulator.Ledger.Year

variable {W : Type}

/-- What the sale does once its lots are sold: keep the tickets not consumed, and price the units sold. -/
def sellTail {T : Type} (index : books.lots.Index) (asked held quote : U64) (full : Bool) (left : U64)
    (records1 : Slice books.Books) (active1 : Usize) (effects : books.lots.Effects T) :
    Result (U64 × books.lots.Index × Slice books.Books × Array (Array I64 3#usize) 2#usize ×
      Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) := do
  let i := alloc.vec.Vec.len index.lots
  if active1 < i
  then
    let kept :=
      alloc.vec.Vec.with_capacity (books.lots.Ticket books.lots.Scheduling) active1
    let kept1 ← books.lots.sell_loop index.lots active1 kept 0#usize
    let sold ← if full
                 then ok held
                 else asked - left
    let o1 ← books.postings.worth sold quote
    match o1 with
    | none =>
      ok (core.num.U64.MAX,
        {
          index
            with
            lots := kept1, pools := effects.pools, totals := effects.totals
        }, records1, effects.gains, effects.rows)
    | some cents1 =>
      ok (cents1,
        {
          index
            with
            lots := kept1, pools := effects.pools, totals := effects.totals
        }, records1, effects.gains, effects.rows)
  else
    let sold ← if full
                 then ok held
                 else asked - left
    let o1 ← books.postings.worth sold quote
    match o1 with
    | none =>
      ok (core.num.U64.MAX,
        { index with pools := effects.pools, totals := effects.totals },
        records1, effects.gains, effects.rows)
    | some cents1 =>
      ok (cents1,
        { index with pools := effects.pools, totals := effects.totals },
        records1, effects.gains, effects.rows)

/-- `sell` is: the units to raise, the units held, the loop over the lots, then `sellTail`. -/
theorem sell_eq {T : Type} (TermsInst : books.lots.Terms T) (index : books.lots.Index)
    (records : Slice books.Books) (cents quote fx : U64) (full : Bool) (terms : T)
    (gains : Array (Array I64 3#usize) 2#usize) (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) :
    books.lots.sell saleBook poolBook TermsInst index records cents quote fx full terms gains rows = (do
      let o ← books.postings.units_to_raise cents quote
      let asked ← (match o with | none => ok core.num.U64.MAX | some units => ok units)
      let held ← books.lots.total_units index
      let (left, records1, active1, effects) ←
        books.lots.liquidate saleBook scheduledTickets
          (books.lots.Effects.Insts.BooksLotsObserveSTicketSchedulingSaleClause0_Receipt saleBook poolBook TermsInst)
          books.U64.Insts.BooksLotsProceeds records (alloc.vec.Vec.deref index.lots)
          (alloc.vec.Vec.len index.lots) asked full quote
          { pools := index.pools, totals := index.totals, fx, terms, gains, rows }
      sellTail index asked held quote full left records1 active1 effects) := by
  unfold books.lots.sell sellTail
  rfl

/-- What a sale of the sleeve's lots did, for the books `bm` after it and the lots `sold` in order. -/
def SellPost {T : Type} (TermsInst : books.lots.Terms T) (index : books.lots.Index)
    (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W) (cents quote fx : U64) (full : Bool)
    (terms : T) (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) (bm : ℕ → RustSpecBooks 2 W)
    (sold : List Sold)
    (out : U64 × books.lots.Index × Slice books.Books × Array (Array I64 3#usize) 2#usize ×
      Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) : Prop :=
  let units := lotsSold full (sleeveTotal bs shards.length) cents.val quote.val
  -- the shards stand for books reached by the scripts of the lots sold: per lot, a sale then its sweep
  Walk SoldKind out.2.2.1 bs bm (scriptOf sold) (changesOf sold) ∧
  LotsInv out.2.1 out.2.2.1 bm ∧ out.2.2.1.length = shards.length ∧
  -- purchases go to the pool they went to
  out.2.1.purchase_pool = index.purchase_pool ∧
  -- every holding of every shard is titled as it was
  (∀ i, (bm i).holdings.holding = (bs i).holdings.holding) ∧
  -- the units sold are the fall in the sleeve's units, as `LotsContract.sell` counts them
  (sold.map (·.shares)).sum = units ∧
  sleeveTotal bm shards.length = sleeveTotal bs shards.length - units ∧
  -- the cash is the worth of all the units sold, rounded once; the lots' proceeds add up to it,
  -- each lot paid its part after the units sold before it
  out.1.val = lotsWorth units quote.val ∧
  (sold.map (·.proceeds)).sum = out.1.val ∧
  sold.map (·.proceeds) = saleParts (partPaid quote.val) 0 (sold.map fun s => (0, s.shares)) ∧
  -- each lot sold is a ticket of the sleeve, with the caller's answer on how long it was held
  (∀ s ∈ sold, s.ticket ∈ index.lots.val ∧ TermsInst.long terms s.ticket.metadata.day = .ok s.long) ∧
  -- the year's rows and tallies are those of the lots sold, in order, from what each sale changed
  -- (stated at an exchange rate that is not zero, as `SaleEff.collected` and `SaleEff.tallied` are)
  (fx.val ≠ 0 →
    ∀ k, rowsOf out.2.2.2.2 k = rowsOf rows k ++ sold.flatMap fun s => rowsFor fx.val s.changes k) ∧
  (fx.val ≠ 0 → ∀ i j, cell out.2.2.2.1 i j =
    sold.foldl (fun f s => saleCells fx.val (if s.long then 1 else 0) s.changes f) (cell gains) i j)

/-- The loop that keeps the tickets not consumed copies the tickets from place `i` up to the count
kept, after those already copied. -/
theorem sell_loop_spec (v : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (active : Usize)
    (kept : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (i : Usize)
    (le : i.val ≤ active.val) (inside : active.val ≤ v.val.length)
    (room : kept.val.length + (active.val - i.val) ≤ Usize.max) :
    books.lots.sell_loop v active kept i ⦃ out =>
      out.val = kept.val ++ (v.val.take active.val).drop i.val ⦄ := by
  unfold books.lots.sell_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) × Usize) =>
      active.val - x.2.val)
    (inv := fun (x : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) × Usize) =>
      x.2.val ≤ active.val ∧ x.1.val.length + (active.val - x.2.val) ≤ Usize.max ∧
        x.1.val ++ (v.val.take active.val).drop x.2.val = kept.val ++ (v.val.take active.val).drop i.val)
  · rintro ⟨kept1, i1⟩ ⟨le1, room1, eq⟩
    dsimp only at le1 room1 eq ⊢
    unfold books.lots.sell_loop.body
    split
    · have lt : i1.val < active.val := by scalar_tac
      have here : i1.val < v.length := by simp only [alloc.vec.Vec.length]; omega
      step with alloc.vec.Vec.index_usize_spec v i1 here as ⟨t, ht⟩
      step with alloc.vec.Vec.push_spec kept1 t (by omega) as ⟨kept2, hkept2⟩
      step as ⟨i2, hi2⟩
      have inTake : i1.val < (v.val.take active.val).length := by rw [List.length_take]; omega
      have room2 : kept2.val.length + (active.val - i2.val) ≤ Usize.max := by
        rw [hkept2, List.length_append, List.length_singleton]
        omega
      have eq2 : kept2.val ++ (v.val.take active.val).drop i2.val =
          kept.val ++ (v.val.take active.val).drop i.val := by
        rw [← eq, hkept2, hi2, ht, List.append_assoc, List.drop_eq_getElem_cons inTake, List.getElem_take]
        rfl
      exact ⟨by omega, room2, eq2, by omega⟩
    · have all : i1.val = active.val := by scalar_tac
      refine (WP.spec_ok _).mpr ?_
      rw [← eq, all, List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.append_nil]
  · exact ⟨le, room, rfl⟩

/-- **The invariant after the sale.** With the first `n` tickets kept, the books as the sales left
them and a cache that reads those books, the sleeve's invariant holds again. -/
theorem SaleBooks.kept {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {records : Slice books.Books} {n : ℕ} {bm : ℕ → RustSpecBooks 2 W}
    {sold : List Sold} (st : SaleBooks index shards bs records n bm sold)
    {pools : alloc.vec.Vec (Array (U64 × U64) 2#usize)} {totals : Array (U64 × U64) 2#usize}
    (cached : pools.val.length = index.pools.val.length)
    (cache : CacheAt { index with pools := pools, totals := totals } (poolEntry bm))
    {lots : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)}
    (kept : lots.val = index.lots.val.take n) :
    LotsInv { index with lots := lots, pools := pools, totals := totals } records bm := by
  have shardAt : ∀ i raw, records.val[i]? = some raw → ∃ raw0, shards.val[i]? = some raw0 :=
    fun i raw at_i => by
      have inside : i < shards.length := by
        rw [← st.len]
        exact (List.getElem?_eq_some_iff.mp at_i).1
      exact ⟨_, List.getElem?_eq_getElem inside⟩
  have first : ∀ t ∈ lots.val, t ∈ index.lots.val.take n := fun t mem => kept ▸ mem
  have listed : ∀ t ∈ lots.val, t ∈ index.lots.val := fun t mem => List.mem_of_mem_take (first t mem)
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
    exact List.Pairwise.sublist (List.take_sublist _ _) inv.distinct
  · -- a lot of the books after sat where a lot sat before; its ticket is not one of those dropped
    obtain ⟨raw0, at0⟩ := shardAt i raw at_i
    obtain ⟨blk0, found0⟩ := st.old i a slot blk found
    obtain ⟨t, here, shard, holding, slotEq⟩ := inv.complete i raw0 at0 a slot blk0 small found0
    have same : Acct.of t.holding = a := Fin.ext (by simp [Acct.of, holding])
    refine ⟨t, ?_, shard, holding, slotEq⟩
    show t ∈ lots.val
    rw [kept]
    by_contra out
    have split : t ∈ index.lots.val.take n ++ index.lots.val.drop n := by
      rw [List.take_append_drop]
      exact here
    have gone := st.gone t ((List.mem_append.mp split).resolve_left out)
    rw [same, slotEq, shard, found] at gone
    exact absurd gone (by simp)
  · show TicketsSorted lots.val
    rw [kept]
    exact List.Pairwise.sublist (List.take_sublist _ _) inv.sorted
  · show (lots.val.map (·.metadata.entered.val)).Nodup
    rw [kept]
    exact List.Nodup.sublist ((List.take_sublist _ _).map _) inv.entered.1
  · obtain ⟨raw0, at0⟩ := shardAt i raw at_i
    calc ∑ a : Acct, ((bm i).holdings.lots a).length = ∑ a : Acct, ((bs i).holdings.lots a).length :=
          Finset.sum_congr rfl fun a _ => st.slots i a
      _ ≤ _ := inv.slots i raw0 at0

/-- A sleeve with no ticket holds no unit. -/
theorem sleeveTotal_empty {index : books.lots.Index} {shards : Slice books.Books}
    {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs) (none : index.lots.val = []) :
    sleeveTotal bs shards.length = 0 := by
  unfold sleeveTotal
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨raw, at_i⟩ : ∃ raw, shards.val[i.val]? = some raw := ⟨_, List.getElem?_eq_getElem i.isLt⟩
  unfold Holdings.totalShares Holdings.sum
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases small : a.val < 3
  · refine (slotsSum_congr _ (fun _ _ => 0) 0 _ fun slot blk mem => ?_).trans (slotsSum_zero _ _)
    obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨t, here, -⟩ := inv.complete i raw at_i a k blk small found
    rw [none] at here
    exact absurd here List.not_mem_nil
  · have ok := inv.shard i raw at_i
    have empty : (bs i).holdings.lots a = [] :=
      (ok.represents.1 a (by have := ok.opened; simp only [alloc.vec.Vec.length] at this; omega)).2
    simp [empty, Holdings.slotsSum]

/-- The end of the sale once the tickets kept are in hand: the units sold are priced. -/
private theorem priced_spec {T : Type} (TermsInst : books.lots.Terms T) {index : books.lots.Index}
    {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs)
    (cents asked held quote fx : U64) (full : Bool) (terms : T)
    (gains : Array (Array I64 3#usize) 2#usize) (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize)
    (askedEq : asked.val = (unitsToRaiseV cents.val quote.val).getD top)
    (heldEq : held.val = sleeveTotal bs shards.length)
    {left : U64} {records1 : Slice books.Books} {active1 : Usize} {effects : books.lots.Effects T}
    {bm : ℕ → RustSpecBooks 2 W} {sold : List Sold}
    (st : SaleBooks index shards bs records1 active1.val bm sold)
    (ef : SaleEff TermsInst index bs fx terms gains rows active1.val bm sold effects)
    (paid : sold.map (·.proceeds) = saleParts (partPaid quote.val) 0 (sold.map fun s => (0, s.shares)))
    (whole : full = true → active1.val = 0)
    (limited : full = false → left.val + (sold.map (·.shares)).sum = asked.val ∧
      (left.val = 0 ∨ active1.val = 0))
    (lots : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling))
    (kept : lots.val = index.lots.val.take active1.val) :
    (do
      let units ← if full then ok held else asked - left
      let o ← books.postings.worth units quote
      match o with
      | none =>
        ok (core.num.U64.MAX, { index with lots := lots, pools := effects.pools, totals := effects.totals },
          records1, effects.gains, effects.rows)
      | some cents1 =>
        ok (cents1, { index with lots := lots, pools := effects.pools, totals := effects.totals },
          records1, effects.gains, effects.rows)) ⦃ out =>
      SellPost TermsInst index shards bs cents quote fx full terms gains rows bm sold out ⦄ := by
  have reads : CacheAt { index with pools := effects.pools, totals := effects.totals } (poolEntry bm) := ef.4
  have inv' := st.kept inv ef.pools reads kept
  have total := st.total
  have fitsHeld := total_units_le inv
  have none : active1.val = 0 → sleeveTotal bm shards.length = 0 := fun zero => by
    rw [← st.len]
    exact sleeveTotal_empty inv' (by show lots.val = []; rw [kept, zero, List.take_zero])
  -- the units sold: all when asked for all, else the units asked for as far as the sleeve goes
  have units : (sold.map (·.shares)).sum =
      lotsSold full (sleeveTotal bs shards.length) cents.val quote.val := by
    unfold lotsSold
    rw [← askedEq]
    cases full
    · obtain ⟨sum, last | last⟩ := limited rfl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have := none last
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
    · have := none (whole rfl)
      simp only [↓reduceIte]
      omega
  -- what holds of the result, whatever the cash, once it is the worth of the units sold
  have post : ∀ cash : U64, cash.val = lotsWorth (sold.map (·.shares)).sum quote.val →
      SellPost TermsInst index shards bs cents quote fx full terms gains rows bm sold
        (cash, { index with lots := lots, pools := effects.pools, totals := effects.totals },
          records1, effects.gains, effects.rows) := by
    intro cash cashEq
    have snd : (sold.map fun s => ((0 : ℕ), s.shares)).map Prod.snd = sold.map (·.shares) := by
      rw [List.map_map]
      rfl
    have partsSum := parts_paid quote.val (sold.map fun s => (0, s.shares)) (by
      rw [snd, ← top_eq]
      omega)
    rw [snd] at partsSum
    unfold SellPost
    dsimp only
    refine ⟨st.walk, inv', st.len, rfl, st.titles, units, by omega, by rw [← units]; exact cashEq, ?_, paid, ef.longs,
      ef.collected, ef.tallied⟩
    rw [paid, partsSum, cashEq]
  -- the units the code prices are the units sold
  have counted : (if full then ok held else asked - left) ⦃ u => u.val = (sold.map (·.shares)).sum ⦄ := by
    cases full
    · obtain ⟨sum, -⟩ := limited rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨u, hu⟩
      omega
    · have := none (whole rfl)
      simp only [↓reduceIte, WP.spec_ok]
      omega
  step with counted as ⟨u, hu⟩
  step with Merrillfront.Simulator.Ledger.worth_spec u quote as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    refine (WP.spec_ok _).mpr (post _ ?_)
    rw [← hu, lotsWorth, ← ho, Option.getD_none, max_val, top_eq]
  | some c =>
    simp only [Option.map_some] at ho
    refine (WP.spec_ok _).mpr (post _ ?_)
    rw [← hu, lotsWorth, ← ho, Option.getD_some]

/-- **The end of the sale.** Given what the loop over the lots left (the books and the lots sold, the
observer's cache, rows and tallies, each lot paid its part, and the loop stopped with nothing left to
sell or no ticket left), the tickets not consumed are kept and the units sold are priced: the
sleeve's invariant holds again, and the sale did what `SellPost` says. -/
theorem sellTail_spec {T : Type} (TermsInst : books.lots.Terms T) {index : books.lots.Index}
    {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs)
    (cents asked held quote fx : U64) (full : Bool) (terms : T)
    (gains : Array (Array I64 3#usize) 2#usize) (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize)
    (askedEq : asked.val = (unitsToRaiseV cents.val quote.val).getD top)
    (heldEq : held.val = sleeveTotal bs shards.length)
    {left : U64} {records1 : Slice books.Books} {active1 : Usize} {effects : books.lots.Effects T}
    {bm : ℕ → RustSpecBooks 2 W} {sold : List Sold}
    (st : SaleBooks index shards bs records1 active1.val bm sold)
    (ef : SaleEff TermsInst index bs fx terms gains rows active1.val bm sold effects)
    (paid : sold.map (·.proceeds) = saleParts (partPaid quote.val) 0 (sold.map fun s => (0, s.shares)))
    (le : active1.val ≤ index.lots.val.length)
    (whole : full = true → active1.val = 0)
    (limited : full = false → left.val + (sold.map (·.shares)).sum = asked.val ∧
      (left.val = 0 ∨ active1.val = 0)) :
    sellTail index asked held quote full left records1 active1 effects ⦃ out =>
      SellPost TermsInst index shards bs cents quote fx full terms gains rows bm sold out ⦄ := by
  have priced := priced_spec TermsInst inv cents asked held quote fx full terms gains rows askedEq heldEq
    st ef paid whole limited
  unfold sellTail
  dsimp only
  split
  · -- some tickets were consumed: the list kept is the first of the old one
    have empty : (alloc.vec.Vec.with_capacity (books.lots.Ticket books.lots.Scheduling) active1).val = [] := rfl
    step with sell_loop_spec index.lots active1
      (alloc.vec.Vec.with_capacity (books.lots.Ticket books.lots.Scheduling) active1) 0#usize (Nat.zero_le _) le
      (by rw [empty]; scalar_tac) as ⟨kept1, hkept⟩
    exact priced kept1 (by rw [hkept, empty]; simp)
  · -- none was: the list is kept as it is
    have all : active1.val = index.lots.val.length := by scalar_tac
    exact priced index.lots (by rw [all, List.take_length])

end Merrillfront.Simulator.Ledger.Lots
