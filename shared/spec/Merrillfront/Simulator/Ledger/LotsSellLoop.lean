module

public import Merrillfront.Simulator.Ledger.LotsSellFits
public import Merrillfront.Simulator.Ledger.LotsSellReceipt
public import Merrillfront.Simulator.Ledger.LotsSellObserve

/-!
# The sale of one lot

A sale of the taxable lots sells the lot of each ticket it reaches and hands the receipt to the
observer. The sale of one lot comes first (`lot_sale`), then the observer's call after it
(`sale_round`); both are for the lot of any ticket kept, wherever it is in the list, so the listed
sale (`LotsListed.lean`) uses them for each pick.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
open Merrillfront.Simulator.Ledger.Year

variable {W : Type}

/-! ## The sale of one lot -/

/-- What the sale of the lot of ticket `t`, one of the tickets `kept`, leaves: `sale` is what the lot's
sale returned, `after` are the shards and `bm'` the books they stand for, and `changes` is what the
books' sale changed. -/
structure LotSold (index : books.lots.Index) (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W)
    (records : Slice books.Books) (kept : List (books.lots.Ticket books.lots.Scheduling))
    (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold)
    (t : books.lots.Ticket books.lots.Scheduling) (before left : U64) (o : books.lots.Order) (full : Bool)
    (sale : books.lots.Taken books.Sale) (after : Slice books.Books) (bm' : ℕ → RustSpecBooks 2 W)
    (changes : Fin 2 → ℕ → Change) : Prop where
  /-- The units taken: all the lot holds, or no more than what is left to sell. -/
  take : sale.take.val = takeShares full left.val (indexedVolume records t)
  /-- The lot is reported sold out exactly when all its units were taken. -/
  exhausted : sale.exhausted = decide (sale.take.val = indexedVolume records t)
  /-- What is left to sell after the lot. -/
  remains : sale.left.val = if full then left.val else left.val - sale.take.val
  /-- The books after: the lot's entries go last in the scripts, and a lot sold out drops its ticket. -/
  state : ∀ long : Bool,
    SaleBooks index shards bs after (if sale.exhausted then dropTicket kept t else kept) bm'
      (sold ++ [⟨t, sale.take.val, orderPaid o.quote.val o.charge.val o.units.val before.val sale.take.val,
        long, changes⟩])
  /-- The entries of every other pool are as they were. -/
  same : ∀ q o, q ≠ t.pool.val → poolEntry bm' q o = poolEntry bm q o
  /-- The receipt reports what the sale changed. -/
  reports : SaleReports (parts sale.receipt.proceeds) (sale.receipt.costs.val.map parts) changes
  /-- The receipt names each person once. -/
  once : ((parts sale.receipt.proceeds).map (·.1)).Nodup
  /-- The receipt names only the two owners. -/
  people : ∀ x ∈ parts sale.receipt.proceeds, x.1 < 2
  /-- Each country's costs name the same people in the same order. -/
  samePeople : ∀ c ∈ sale.receipt.costs.val, (parts c).map (·.1) = (parts sale.receipt.proceeds).map (·.1)

/-- **What a ticket kept holds**: its lot, and the units the records read for it are the lot's. -/
theorem SaleBooks.volume {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {records : Slice books.Books}
    {kept : List (books.lots.Ticket books.lots.Scheduling)} {bm : ℕ → RustSpecBooks 2 W}
    {sold : List Sold} (st : SaleBooks index shards bs records kept bm sold)
    {t : books.lots.Ticket books.lots.Scheduling} (found : t ∈ kept) :
    ∃ blk, ((bm (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]? = some (some blk) ∧
      indexedVolume records t = blk.shares := by
  obtain ⟨inside, small, -⟩ := st.routed inv (st.sub.subset found)
  obtain ⟨blk, here, -⟩ := st.live t found
  have bound : t.pool.val / 8 < records.val.length := inside
  have got : records.val[t.pool.val / 8]? = some (records.val[t.pool.val / 8]'bound) :=
    List.getElem?_eq_getElem bound
  have shard : ShardOk (records.val[t.pool.val / 8]'bound) (bm (t.pool.val / 8)) := st.walk.1 _ _ got
  have account : t.holding.val < (records.val[t.pool.val / 8]'bound).accounts.length := by
    rw [shard.opened]
    exact small
  refine ⟨blk, here, (indexed_volume_at got shard.represents account).trans ?_⟩
  simp [List.getD_eq_getElem?_getD, here]

/-- **The sale of one lot.** With the books as `SaleBooks` says and `t` a ticket kept, the sale of
its lot returns. The lot holds some units. If none is to be taken, nothing changes; otherwise the
sale is as `LotSold` says, paid as the part of the order `o` after `before` units, less the part of its charge. -/
theorem lot_sale {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {records : Slice books.Books}
    {kept : List (books.lots.Ticket books.lots.Scheduling)} {bm : ℕ → RustSpecBooks 2 W}
    {sold : List Sold} (st : SaleBooks index shards bs records kept bm sold)
    {t : books.lots.Ticket books.lots.Scheduling} (found : t ∈ kept)
    (before left : U64) (o : books.lots.Order) (full : Bool) :
    books.lots.sell_lot saleBook books.lots.Order.Insts.BooksLotsProceeds records (ticketSelection t) before left
        full o ⦃ out =>
      0 < indexedVolume records t ∧
        (if takeShares full left.val (indexedVolume records t) = 0 then out = (none, records) else
          ∃ sale bm' changes, out.1 = some sale ∧
            LotSold index shards bs records kept bm sold t before left o full sale out.2 bm' changes) ⦄ := by
  obtain ⟨inside, small, -⟩ := st.routed inv (st.sub.subset found)
  obtain ⟨blk, here, -⟩ := st.live t found
  -- the ticket's shard, and the books it stands for
  have fitsIndex : t.pool.val / 8 < 2 ^ UScalarTy.Usize.numBits := by
    have := records.length_ineq
    scalar_tac
  let i := Usize.ofNatCore (t.pool.val / 8) fitsIndex
  have route : i.val = t.pool.val / 8 := by simp [i]
  have bound : i.val < records.length := route.symm ▸ inside
  have got : records.val[t.pool.val / 8]? = some (records.val[i.val]'bound) := by
    rw [← route]
    exact List.getElem?_eq_getElem bound
  have shard : ShardOk (records.val[i.val]'bound) (bm (t.pool.val / 8)) := st.walk.1 _ _ got
  have account : t.holding.val < (records.val[i.val]'bound).accounts.length := by
    rw [shard.opened]
    exact small
  have heldEq : (((bm (t.pool.val / 8)).holdings.lots (Acct.of t.holding)).getD t.slot.val none).elim 0
      Block.shares = blk.shares := by
    simp [List.getD_eq_getElem?_getD, here]
  have volume : indexedVolume records t = blk.shares :=
    (indexed_volume_at got shard.represents account).trans heldEq
  -- the price of the units taken, and the room for it
  have priced : ∀ q : U64, ∃ c : U64, books.lots.Order.Insts.BooksLotsProceeds.cents o before q = .ok c ∧
      c.val = orderPaid o.quote.val o.charge.val o.units.val before.val q.val :=
    fun q => WP.spec_exists (spec_with_result (order_cents_spec o before q))
  choose rounded priced value using priced
  have cash : ∀ q : U64,
      (bm (t.pool.val / 8)).holdings.cash (Acct.of t.holding) + (rounded q).val ≤ U64.max := fun q => by
    rw [shard.cash]
    scalar_tac
  have journal := sell_lot_journal books.lots.Order.Insts.BooksLotsProceeds o records (ticketSelection t) before
    left full i route bound (bm (t.pool.val / 8)) shard.represents account rounded (fun q _ => priced q)
    (fun q _ => cash q)
  have named := sell_lot_people books.lots.Order.Insts.BooksLotsProceeds o records (ticketSelection t) before
    left full i route bound (bm (t.pool.val / 8)) shard.represents account rounded (fun q _ => priced q)
    (fun q _ => cash q)
  simp only [ticketSelection, heldEq] at journal named
  apply WP.spec_mono (WP.spec_and journal named)
  rintro out ⟨posting, people⟩
  refine ⟨by rw [volume]; exact blk.shares_pos, ?_⟩
  rw [volume, takeShares]
  by_cases zero : (if full then blk.shares else min left.val blk.shares) = 0
  · rw [ite_eq_left zero]
    simpa only [zero, ite_true] using posting
  · rw [ite_eq_right zero]
    simp only [zero, ite_false] at posting
    obtain ⟨sale, after, closing, changes, q, rfl, rep', accounts, qEq, rfl, exhausted, remains, -, ran,
      reports⟩ := posting
    rw [← qEq] at exhausted remains ran
    rw [value] at ran
    have acc : ∀ raw, records.val[i.val]? = some raw → after.accounts.length = raw.accounts.length := by
      intro raw at_i
      obtain rfl : records.val[i.val]'bound = raw :=
        Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans at_i)
      exact accounts
    obtain ⟨held, here', -, -, enough, same, -, -⟩ :=
      st.step inv found route false rep' acc ran
    obtain rfl : blk = held := Option.some.inj (Option.some.inj (here.symm.trans here'))
    obtain ⟨owned, here'', once, owners, samePeople⟩ := people sale rfl
    obtain rfl : blk = owned := Option.some.inj (Option.some.inj (here.symm.trans here''))
    refine ⟨sale, Function.update bm (t.pool.val / 8) closing, changes, rfl, ?_⟩
    exact
      { take := by rw [volume]; exact qEq
        exhausted := by rw [volume]; exact exhausted
        remains := remains
        state := fun long => by
          obtain ⟨lot, there, -, -, -, -, whole, fewer⟩ := st.step inv found route long rep' acc ran
          obtain rfl : blk = lot := Option.some.inj (Option.some.inj (here.symm.trans there))
          by_cases all : sale.take.val = blk.shares
          · have gone : sale.exhausted = true := by rw [exhausted]; exact decide_eq_true all
            rw [gone, ite_eq_left rfl]
            exact whole all
          · have stays : sale.exhausted = false := by rw [exhausted]; exact decide_eq_false all
            rw [stays, ite_eq_right Bool.false_ne_true]
            exact fewer (lt_of_le_of_ne enough all)
        same := same
        reports := reports
        once := once
        people := fun x among => by
          obtain ⟨y, owner, is⟩ := List.mem_map.mp (owners x among)
          rw [← is]
          exact shard.blockOwned (Acct.of t.holding) small _ blk here y owner
        samePeople := samePeople }

/-! ## The observer's call after a lot is sold -/

/-- **One round of the loop.** The sale of the lot of a ticket kept returned `sale` and the shards
`after`. Then the observer's call returns, and after it the shards stand for books reached by one
more lot's entries, the lot paid its part of the order after `before` units less its part of the
charge, and the observer's state reads those books and holds the lot's rows. A lot sold out drops its ticket. The receipt gives an
owner a gain below zero in a country exactly when the lot's changes do (`partsBelow`, `lostIn`). -/
theorem sale_round {T : Type} (TermsInst : books.lots.Terms T) {index : books.lots.Index}
    {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs) {terms : T}
    (long : ∀ day, ∃ b, TermsInst.long terms day = .ok b)
    {rows : Array (Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize) 2#usize}
    {gains : Array (Array I64 3#usize) 2#usize} {fx : U64} {records : Slice books.Books}
    {kept : List (books.lots.Ticket books.lots.Scheduling)}
    {bm : ℕ → RustSpecBooks 2 W} {sold : List Sold} {eff : books.lots.Effects T}
    (st : SaleBooks index shards bs records kept bm sold)
    (ef : SaleEff TermsInst index fx terms gains rows bm sold eff)
    {t : books.lots.Ticket books.lots.Scheduling}
    (found : t ∈ kept) (before left : U64) (o : books.lots.Order) (full : Bool)
    {sale : books.lots.Taken books.Sale} {after : Slice books.Books}
    (sell : books.lots.sell_lot saleBook books.lots.Order.Insts.BooksLotsProceeds records (ticketSelection t)
      before left full o = .ok (some sale, after)) :
    books.lots.Effects.observe
        TermsInst saleBook poolBook eff after t sale.receipt ⦃ eff' =>
      ∃ (bm' : ℕ → RustSpecBooks 2 W) (s : Sold), s.ticket = t ∧ s.shares = sale.take.val ∧
        s.proceeds = orderPaid o.quote.val o.charge.val o.units.val before.val sale.take.val ∧
        sale.exhausted = decide (sale.take.val = indexedVolume records t) ∧
        sale.take.val = takeShares full left.val (indexedVolume records t) ∧
        (sale.left.val = if full then left.val else left.val - sale.take.val) ∧
        SaleBooks index shards bs after (if sale.exhausted then dropTicket kept t else kept) bm'
          (sold ++ [s]) ∧
        SaleEff TermsInst index fx terms gains rows bm' (sold ++ [s]) eff' ∧
        (fx.val ≠ 0 → ∀ f : ℤ × ℤ → ℤ, f (0, 0) = 0 →
          partsBelow fx.val sale.receipt f (parts sale.receipt.proceeds) = lostIn fx.val s.changes f) ⦄ := by
  obtain ⟨-, posting⟩ := spec_of_eq (lot_sale inv st found before left o full) sell
  by_cases zero : takeShares full left.val (indexedVolume records t) = 0
  · rw [ite_eq_left zero] at posting
    cases posting
  · rw [ite_eq_right zero] at posting
    obtain ⟨sold', bm', changes, reply, lot⟩ := posting
    obtain rfl : sale = sold' := Option.some.inj reply
    have mem : t ∈ index.lots.val := st.sub.subset found
    obtain ⟨-, -, cached⟩ := st.routed inv mem
    obtain ⟨held, answer⟩ := long t.metadata.day
    have st' := lot.state held
    have { cache := reads, .. } := ef
    apply WP.spec_mono (observe_step TermsInst inv eff after bm bm' t sale.receipt changes reads ef.pools
      st'.walk.1 st'.len cached lot.same st'.shrink ⟨held, by rw [ef.test]; exact answer⟩ lot.reports lot.once
      lot.people lot.samePeople)
    rintro eff' ⟨rate, test, pools, cache, held', answer', rowsEq, cellsEq⟩
    obtain rfl : held = held' := by
      rw [ef.test, answer] at answer'
      exact Result.ok_injective answer'
    exact ⟨bm', ⟨t, sale.take.val, orderPaid o.quote.val o.charge.val o.units.val before.val sale.take.val,
      held, changes⟩, rfl, rfl,
      rfl, lot.exhausted, lot.take, lot.remains, st',
        { rate := rate.trans ef.rate
          test := test.trans ef.test
          pools := pools.trans ef.pools
          cache := cache
          collected := fun ne k t => by
            rw [rowsEq (by rw [ef.rate]; exact ne) k t, ef.rate, ef.collected ne k t, take_append_take]
            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.append_assoc]
          tallied := fun ne i j => by
            have tally : cell eff.gains = sold.foldl
                (fun f s => saleCells fx.val (if s.long then 1 else 0) s.changes f) (cell gains) :=
              funext fun i => funext fun j => ef.tallied ne i j
            rw [cellsEq (by rw [ef.rate]; exact ne) i j, ef.rate, tally]
            simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
          longs := fun s among => by
            rcases List.mem_append.mp among with earlier | latest
            · exact ef.longs s earlier
            · rw [List.mem_singleton.mp latest]
              exact ⟨mem, answer⟩ },
        fun ne f zero => partsBelow_changes f zero lot.reports lot.once lot.samePeople lot.people ne⟩

/-! ## What the loop's general statement asks of each step -/

/-! ## The record of sales, read back -/

/-! ## The loop -/

end Merrillfront.Simulator.Ledger.Lots
