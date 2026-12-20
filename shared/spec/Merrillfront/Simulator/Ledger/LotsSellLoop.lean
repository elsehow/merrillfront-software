module

public import Merrillfront.Simulator.Ledger.LotsSellFits
public import Merrillfront.Simulator.Ledger.LotsSellReceipt
public import Merrillfront.Simulator.Ledger.LotsSellObserve

/-!
# The sale's loop over the lots

A sale of the sleeve walks its tickets from the end of the list. It sells the lot of each ticket in
turn, hands the receipt to the observer, and stops when a lot gives nothing, when a lot is sold only
in part, or when no ticket is left. This file says what the loop returns: books reached by the
scripts of the lots sold, each lot paid its part of the sale after the units sold before it, the
observer's state reading those books and holding the rows of the lots sold, and why the loop stopped.

The sale of one lot comes first (`lot_sale`), then the observer's call after it (`sale_round`). The
two give what the general statement of the loop (`liquidate_replays`) asks of each step, and the
record of sales that statement returns is read back, sale by sale, into the state after the last one
(`history_sale`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
open Merrillfront.Simulator.Ledger.Year

variable {W : Type}

/-! ## The sale of one lot -/

/-- What the sale of the lot of ticket `t`, the last ticket kept, leaves: `sale` is what the lot's
sale returned, `after` are the shards and `bm'` the books they stand for, and `changes` is what the
books' sale changed. -/
structure LotSold (index : books.lots.Index) (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W)
    (records : Slice books.Books) (n : ℕ) (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold)
    (t : books.lots.Ticket books.lots.Scheduling) (before left quote : U64) (full : Bool)
    (sale : books.lots.Taken books.Sale) (after : Slice books.Books) (bm' : ℕ → RustSpecBooks 2 W)
    (changes : Fin 2 → ℕ → Change) : Prop where
  /-- The units taken: all the lot holds, or no more than what is left to sell. -/
  take : sale.take.val = takeShares full left.val (indexedVolume records t)
  /-- The lot is reported sold out exactly when all its units were taken. -/
  exhausted : sale.exhausted = decide (sale.take.val = indexedVolume records t)
  /-- What is left to sell after the lot. -/
  remains : sale.left.val = if full then left.val else left.val - sale.take.val
  /-- The books after: the lot's entries go last in the scripts, and a lot sold out drops its ticket. -/
  state : ∀ long : Bool, SaleBooks index shards bs after (if sale.exhausted then n else n + 1) bm'
    (sold ++ [⟨t, sale.take.val, partPaid quote.val before.val sale.take.val, long, changes⟩])
  /-- The entries of every other pool are as they were. -/
  same : ∀ q o, q ≠ t.pool.val → poolEntry bm' q o = poolEntry bm q o
  /-- The lots of the tickets before this one are as they were. -/
  kept : ∀ u ∈ index.lots.val.take n,
    ((bm' (u.pool.val / 8)).holdings.lots (Acct.of u.holding))[u.slot.val]? =
      ((bm (u.pool.val / 8)).holdings.lots (Acct.of u.holding))[u.slot.val]?
  /-- A lot that is not sold out is not as it was. -/
  part : sale.exhausted = false →
    ((bm' (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]? ≠
      ((bm (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]?
  /-- The receipt reports what the sale changed. -/
  reports : SaleReports (parts sale.receipt.proceeds) (sale.receipt.costs.val.map parts) changes
  /-- The receipt names each person once. -/
  once : ((parts sale.receipt.proceeds).map (·.1)).Nodup
  /-- The receipt names only the two owners. -/
  people : ∀ x ∈ parts sale.receipt.proceeds, x.1 < 2
  /-- Each country's costs name the same people in the same order. -/
  samePeople : ∀ c ∈ sale.receipt.costs.val, (parts c).map (·.1) = (parts sale.receipt.proceeds).map (·.1)

/-- **The sale of one lot.** With the books as `SaleBooks` says and `t` the last ticket kept, the
sale of its lot returns. The lot holds some units. If none is to be taken, nothing changes;
otherwise the sale is as `LotSold` says, paid as the part of the sale after `before` units. -/
theorem lot_sale {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {records : Slice books.Books} {n : ℕ} {bm : ℕ → RustSpecBooks 2 W}
    {sold : List Sold} (st : SaleBooks index shards bs records (n + 1) bm sold)
    {t : books.lots.Ticket books.lots.Scheduling} (found : index.lots.val[n]? = some t)
    (before left quote : U64) (full : Bool) :
    books.lots.sell_lot saleBook books.U64.Insts.BooksLotsProceeds records (ticketSelection t) before left full
        quote ⦃ out =>
      0 < indexedVolume records t ∧
        (if takeShares full left.val (indexedVolume records t) = 0 then out = (none, records) else
          ∃ sale bm' changes, out.1 = some sale ∧
            LotSold index shards bs records n bm sold t before left quote full sale out.2 bm' changes) ⦄ := by
  obtain ⟨inside, small, -⟩ := st.routed inv (List.mem_of_getElem? found)
  have last : t ∈ index.lots.val.take (n + 1) := by
    rw [List.take_add_one, found, Option.toList_some]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨blk, here, -⟩ := st.live t last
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
  have priced : ∀ q : U64, ∃ c : U64, books.U64.Insts.BooksLotsProceeds.cents quote before q = .ok c ∧
      c.val = partPaid quote.val before.val q.val :=
    fun q => WP.spec_exists (spec_with_result (cents_spec quote before q))
  choose rounded priced value using priced
  have cash : ∀ q : U64,
      (bm (t.pool.val / 8)).holdings.cash (Acct.of t.holding) + (rounded q).val ≤ U64.max := fun q => by
    rw [shard.cash]
    scalar_tac
  have journal := sell_lot_journal books.U64.Insts.BooksLotsProceeds quote records (ticketSelection t) before
    left full i route bound (bm (t.pool.val / 8)) shard.represents account rounded (fun q _ => priced q)
    (fun q _ => cash q)
  have named := sell_lot_people books.U64.Insts.BooksLotsProceeds quote records (ticketSelection t) before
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
    obtain ⟨held, here', -, -, enough, same, untouched, -, part⟩ :=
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
          obtain ⟨lot, there, -, -, -, -, -, whole, fewer⟩ := st.step inv found route long rep' acc ran
          obtain rfl : blk = lot := Option.some.inj (Option.some.inj (here.symm.trans there))
          by_cases all : sale.take.val = blk.shares
          · have gone : sale.exhausted = true := by rw [exhausted]; exact decide_eq_true all
            rw [gone, ite_eq_left rfl]
            exact whole all
          · have stays : sale.exhausted = false := by rw [exhausted]; exact decide_eq_false all
            rw [stays, ite_eq_right Bool.false_ne_true]
            exact (fewer (lt_of_le_of_ne enough all)).2
        same := same
        kept := untouched
        part := fun stays => by
          have fewer : sale.take.val < blk.shares := lt_of_le_of_ne enough fun all => by
            rw [exhausted, decide_eq_true all] at stays
            exact Bool.noConfusion stays
          obtain ⟨⟨rest, left', smaller⟩, -⟩ := part fewer
          rw [Function.update_self, left', here]
          intro alike
          rw [Option.some.inj (Option.some.inj alike)] at smaller
          exact lt_irrefl _ smaller
        reports := reports
        once := once
        people := fun x among => by
          obtain ⟨y, owner, is⟩ := List.mem_map.mp (owners x among)
          rw [← is]
          exact shard.blockOwned (Acct.of t.holding) small _ blk here y owner
        samePeople := samePeople }

/-! ## The observer's call after a lot is sold -/

/-- **One round of the loop.** A lot's sale returned `sale` and the shards `after`, from books where
no kept ticket's lot had been sold in part. Then the observer's call returns, and after it the
shards stand for books reached by one more lot's entries, the lot paid its part of the sale after
`before` units, and the observer's state reads those books and holds the lot's rows. A lot sold out
drops its ticket, and then again no kept ticket's lot has been sold in part. -/
theorem sale_round {T : Type} (TermsInst : books.lots.Terms T) {index : books.lots.Index}
    {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs) {terms : T}
    {rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize} (fits : SellFits TermsInst terms index rows)
    {gains : Array (Array I64 3#usize) 2#usize} {fx : U64} {records : Slice books.Books} {n : ℕ}
    {bm : ℕ → RustSpecBooks 2 W} {sold : List Sold} {eff : books.lots.Effects T}
    (st : SaleBooks index shards bs records (n + 1) bm sold)
    (ef : SaleEff TermsInst index bs fx terms gains rows (n + 1) bm sold eff)
    (whole : Whole index bs bm (n + 1)) {t : books.lots.Ticket books.lots.Scheduling}
    (found : index.lots.val[n]? = some t) (before left quote : U64) (full : Bool)
    {sale : books.lots.Taken books.Sale} {after : Slice books.Books}
    (sell : books.lots.sell_lot saleBook books.U64.Insts.BooksLotsProceeds records (ticketSelection t) before
      left full quote = .ok (some sale, after)) :
    books.lots.Effects.Insts.BooksLotsObserveSTicketSchedulingSaleClause0_Receipt.observe
        saleBook poolBook TermsInst eff after t sale.receipt ⦃ eff' =>
      ∃ (bm' : ℕ → RustSpecBooks 2 W) (s : Sold), s.shares = sale.take.val ∧
        s.proceeds = partPaid quote.val before.val sale.take.val ∧
        sale.exhausted = decide (sale.take.val = indexedVolume records t) ∧
        SaleBooks index shards bs after (if sale.exhausted then n else n + 1) bm' (sold ++ [s]) ∧
        SaleEff TermsInst index bs fx terms gains rows (if sale.exhausted then n else n + 1) bm' (sold ++ [s])
          eff' ∧
        (sale.exhausted = true → Whole index bs bm' n) ⦄ := by
  obtain ⟨-, posting⟩ := spec_of_eq (lot_sale inv st found before left quote full) sell
  by_cases zero : takeShares full left.val (indexedVolume records t) = 0
  · rw [ite_eq_left zero] at posting
    cases posting
  · rw [ite_eq_right zero] at posting
    obtain ⟨sold', bm', changes, reply, lot⟩ := posting
    obtain rfl : sale = sold' := Option.some.inj reply
    have mem : t ∈ index.lots.val := List.mem_of_getElem? found
    obtain ⟨-, -, cached⟩ := st.routed inv mem
    obtain ⟨long, answer⟩ := fits.long t.metadata.day
    have st' := lot.state long
    have last : index.lots.val.take (n + 1) = index.lots.val.take n ++ [t] := by
      rw [List.take_add_one, found, Option.toList_some]
    have isLast : t ∈ index.lots.val.take (n + 1) := by
      rw [last]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have { cache := reads, .. } := ef
    apply WP.spec_mono (observe_step TermsInst inv eff after bm bm' t sale.receipt changes reads ef.pools
      st'.walk.1 st'.len cached lot.same st'.shrink ⟨long, by rw [ef.test]; exact answer⟩ lot.reports lot.once
      lot.people lot.samePeople fun k small => by have := ef.room whole k small; omega)
    rintro eff' ⟨rate, test, pools, cache, lengths, long', answer', rowsEq, cellsEq⟩
    obtain rfl : long = long' := by
      rw [ef.test, answer] at answer'
      exact Result.ok_injective answer'
    refine ⟨bm', ⟨t, sale.take.val, partPaid quote.val before.val sale.take.val, long, changes⟩, rfl, rfl,
      lot.exhausted, st', ?_, fun _ u kept => ?_⟩
    · exact
        { rate := rate.trans ef.rate
          test := test.trans ef.test
          pools := pools.trans ef.pools
          cache := cache
          collected := fun ne k => by
            rw [rowsEq (by rw [ef.rate]; exact ne) k, ef.rate, ef.collected ne k]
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
              exact ⟨mem, answer⟩
          room := fun whole' k small => by
            by_cases gone : sale.exhausted = true
            · rw [ite_eq_left gone]
              have had := ef.room whole k small
              have grown := lengths k small
              omega
            · rw [ite_eq_right gone] at whole'
              exact absurd ((whole' t isLast).trans (whole t isLast).symm) (lot.part (by simpa using gone)) }
    · exact (lot.kept u kept).trans (whole u (List.take_subset_take_left _ (Nat.le_succ n) kept))

/-! ## What the loop's general statement asks of each step -/

/-- The books between two lots of the sale, for the loop: the shards stand for books reached by the
scripts of the lots sold, and no kept ticket's lot has been sold in part. -/
abbrev saleReady (index : books.lots.Index) (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W)
    (records : Slice books.Books) (n : ℕ) : Prop :=
  ∃ (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold),
    SaleBooks index shards bs records n bm sold ∧ Whole index bs bm n

/-- The observer between two lots of the sale, for the loop: its state reads the books the shards
stand for and holds the rows of the lots sold. -/
abbrev effReady {T : Type} (TermsInst : books.lots.Terms T) (index : books.lots.Index)
    (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W) (fx : U64) (terms : T)
    (gains : Array (Array I64 3#usize) 2#usize) (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize)
    (eff : books.lots.Effects T) (records : Slice books.Books) (n : ℕ) : Prop :=
  ∃ (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold), SaleBooks index shards bs records n bm sold ∧
    SaleEff TermsInst index bs fx terms gains rows n bm sold eff

/-- A lot's sale as the loop records it: the real sale of the ticket's lot, after `before` units,
returned the shards `after`, the receipt, and `shares` units taken. -/
abbrev lotPosted (full : Bool) (quote : U64) (records after : Slice books.Books)
    (t : books.lots.Ticket books.lots.Scheduling) (before shares : ℕ) (receipt : books.Sale) : Prop :=
  ∃ (b left : U64) (sale : books.lots.Taken books.Sale), b.val = before ∧
    books.lots.sell_lot saleBook books.U64.Insts.BooksLotsProceeds records (ticketSelection t) b left full
      quote = .ok (some sale, after) ∧
    sale.receipt = receipt ∧ sale.take.val = shares

/-- The observer's call as the loop records it: the real call returned the state `eff'`. -/
abbrev lotObserved {T : Type} (TermsInst : books.lots.Terms T) (eff : books.lots.Effects T)
    (after : Slice books.Books) (t : books.lots.Ticket books.lots.Scheduling) (receipt : books.Sale)
    (eff' : books.lots.Effects T) : Prop :=
  books.lots.Effects.Insts.BooksLotsObserveSTicketSchedulingSaleClause0_Receipt.observe
    saleBook poolBook TermsInst eff after t receipt = .ok eff'

/-- The tickets the loop walks are the index's list of tickets. -/
private theorem tickets_val (index : books.lots.Index) : (alloc.vec.Vec.deref index.lots).val = index.lots.val := by
  simp [alloc.vec.Vec.deref]

/-- **Each step of the loop is as its general statement asks**: the ticket gives its lot's place,
the lot's sale returns and is recorded, and the observer's call after it returns and is recorded. -/
theorem sale_operations {T : Type} (TermsInst : books.lots.Terms T) {index : books.lots.Index}
    {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs) {terms : T}
    {rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize} (fits : SellFits TermsInst terms index rows)
    (gains : Array (Array I64 3#usize) 2#usize) (quote fx : U64) (full : Bool) :
    LiquidationOperations scheduledTickets saleBook books.U64.Insts.BooksLotsProceeds
      (books.lots.Effects.Insts.BooksLotsObserveSTicketSchedulingSaleClause0_Receipt saleBook poolBook TermsInst)
      quote full (alloc.vec.Vec.deref index.lots) indexedVolume ticketSelection (lotPosted full quote)
      (lotObserved TermsInst) (saleReady index shards bs)
      (effReady TermsInst index shards bs fx terms gains rows) := by
  refine ⟨ticket_selection_spec, ?_, ?_⟩
  · intro records n t before left found ⟨bm, sold, st, whole⟩
    rw [tickets_val] at found
    dsimp only
    apply WP.spec_mono (spec_with_result (lot_sale inv st found before left quote full))
    rintro out ⟨returned, -, posting⟩
    by_cases zero : takeShares full left.val (indexedVolume records t) = 0
    · rw [ite_eq_left zero] at posting ⊢
      exact posting
    · rw [ite_eq_right zero] at posting ⊢
      obtain ⟨sale, bm', changes, reply, lot⟩ := posting
      have next := lot.state false
      refine ⟨sale, reply, ⟨before, left, sale, rfl, ?_, rfl, lot.take⟩, lot.take, ?_, ?_,
        fun gone => ⟨bm', sold ++ [⟨t, sale.take.val, partPaid quote.val before.val sale.take.val, false, changes⟩],
          by rwa [gone, ite_eq_left rfl] at next, fun u kept => ?_⟩⟩
      · exact returned.trans (congrArg Result.ok (Prod.ext reply rfl))
      · rw [lot.exhausted, lot.take]
      · rw [lot.remains, lot.take]
      · exact (lot.kept u kept).trans (whole u (List.take_subset_take_left _ (Nat.le_succ n) kept))
  · intro eff records after n t before left sale found ⟨bm₁, _, st₁, whole₁⟩ ⟨bm, sold, st, ef⟩ sell _
    rw [tickets_val] at found
    have whole : Whole index bs bm (n + 1) := fun u kept => by
      obtain ⟨inside, -, -⟩ := st.routed inv (List.mem_of_mem_take kept)
      have at_u := List.getElem?_eq_getElem inside
      rw [lots_agree (st.walk.1 _ _ at_u).represents (st₁.walk.1 _ _ at_u).represents]
      exact whole₁ u kept
    apply WP.spec_mono
      (spec_with_result (sale_round TermsInst inv fits st ef whole found before left quote full sell))
    rintro eff' ⟨returned, bm', s, -, -, -, st', ef', -⟩
    exact ⟨returned, bm', sold ++ [s], st', ef'⟩

/-! ## The record of sales, read back -/

/-- **The loop's record of sales, read back.** From books where no kept ticket's lot has been sold
in part, a record of sales that starts after `count` units ends in books reached by the entries of
the lots it sold, each paid its part of the sale after the units sold before it, with the observer's
state reading those books. The units sold are those of the record. A full sale ends with no ticket;
a limited one with nothing left to raise or no ticket. -/
theorem history_sale {T : Type} (TermsInst : books.lots.Terms T) {index : books.lots.Index}
    {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs) {terms : T}
    {rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize} (fits : SellFits TermsInst terms index rows)
    {gains : Array (Array I64 3#usize) 2#usize} {fx : U64} (quote : U64) (full : Bool)
    {records closing : Slice books.Books} {n count left kept remainder : ℕ}
    {eff final : books.lots.Effects T} {sales : List (ℕ × ℕ)}
    (history : LiquidationHistory indexedVolume (lotPosted full quote) (lotObserved TermsInst) index.lots.val
      full records n count left eff closing kept remainder final sales)
    {bm : ℕ → RustSpecBooks 2 W} {sold : List Sold} (st : SaleBooks index shards bs records n bm sold)
    (ef : SaleEff TermsInst index bs fx terms gains rows n bm sold eff) (whole : Whole index bs bm n) :
    ∃ (bm' : ℕ → RustSpecBooks 2 W) (more : List Sold),
      SaleBooks index shards bs closing kept bm' (sold ++ more) ∧
      SaleEff TermsInst index bs fx terms gains rows kept bm' (sold ++ more) final ∧
      more.map (·.proceeds) = saleParts (partPaid quote.val) count (more.map fun s => (0, s.shares)) ∧
      more.map (·.shares) = sales.map Prod.snd ∧
      (full = true → kept = 0) ∧ (full = false → remainder = 0 ∨ kept = 0) := by
  induction history generalizing bm sold with
  | empty =>
    exact ⟨bm, [], by rwa [List.append_nil], by rwa [List.append_nil], rfl, rfl, fun _ => rfl,
      fun _ => Or.inr rfl⟩
  | unsold found zero =>
    obtain ⟨-, positive, -⟩ := WP.spec_exists (lot_sale inv st found 0#u64 0#u64 quote full)
    refine ⟨bm, [], by rwa [List.append_nil], by rwa [List.append_nil], rfl, rfl, fun all => ?_,
      fun limited => Or.inl ?_⟩
    · rw [takeShares, ite_eq_left all] at zero
      omega
    · rw [takeShares, ite_eq_right (by rw [limited]; exact Bool.false_ne_true)] at zero
      omega
  | partly limited found _ fewer posting seen =>
    obtain ⟨b, l, sale, rfl, sell, rfl, take⟩ := posting
    obtain ⟨bm', s, shares, proceeds, exhausted, st', ef', -⟩ :=
      spec_of_eq (sale_round TermsInst inv fits st ef whole found b l quote full sell) seen
    have stays : sale.exhausted = false := by
      rw [exhausted]
      exact decide_eq_false (by rw [take]; exact Nat.ne_of_lt fewer)
    rw [stays, ite_eq_right Bool.false_ne_true] at st' ef'
    refine ⟨bm', [s], st', ef', ?_, ?_, fun all => absurd (limited.symm.trans all) Bool.false_ne_true,
      fun _ => Or.inl rfl⟩
    · simp only [List.map_cons, List.map_nil, saleParts, proceeds, shares]
    · simp only [List.map_cons, List.map_nil, shares, take]
  | exhausted found _ _ posting seen _ ih =>
    obtain ⟨b, l, sale, rfl, sell, rfl, take⟩ := posting
    obtain ⟨bm', s, shares, proceeds, exhausted, st', ef', whole'⟩ :=
      spec_of_eq (sale_round TermsInst inv fits st ef whole found b l quote full sell) seen
    have gone : sale.exhausted = true := by
      rw [exhausted]
      exact decide_eq_true take
    rw [gone, ite_eq_left rfl] at st' ef'
    obtain ⟨bm'', more, st'', ef'', paid, units, ending⟩ := ih st' ef' (whole' gone)
    rw [List.append_assoc] at st'' ef''
    refine ⟨bm'', s :: more, st'', ef'', ?_, ?_, ending⟩
    · simp only [List.map_cons, saleParts, proceeds, shares, take, paid]
    · simp only [List.map_cons, shares, take, units]

/-! ## The loop -/

/-- **The sale's loop.** Under the invariant and the range `SellFits`, the liquidation `lots::sell`
runs returns; the shards then stand for books reached by the scripts of the lots sold, each lot paid
its part of the sale after the units sold before it; the observer's state reads those books and holds
the rows of the lots sold; a full sale drops every ticket, a limited one ends with nothing left to
raise or no ticket left. -/
theorem liquidate_sale {T : Type} (TermsInst : books.lots.Terms T) {index : books.lots.Index}
    {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs)
    (asked quote fx : U64) (full : Bool) (terms : T) (gains : Array (Array I64 3#usize) 2#usize)
    (rows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize)
    (fits : SellFits TermsInst terms index rows) :
    books.lots.liquidate saleBook scheduledTickets
      (books.lots.Effects.Insts.BooksLotsObserveSTicketSchedulingSaleClause0_Receipt saleBook poolBook TermsInst)
      books.U64.Insts.BooksLotsProceeds shards (alloc.vec.Vec.deref index.lots)
      (alloc.vec.Vec.len index.lots) asked full quote
      { pools := index.pools, totals := index.totals, fx, terms, gains, rows } ⦃ out =>
      ∃ (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold),
        SaleBooks index shards bs out.2.1 out.2.2.1.val bm sold ∧
        SaleEff TermsInst index bs fx terms gains rows out.2.2.1.val bm sold out.2.2.2 ∧
        sold.map (·.proceeds) = saleParts (partPaid quote.val) 0 (sold.map fun s => (0, s.shares)) ∧
        out.2.2.1.val ≤ index.lots.val.length ∧
        (full = true → out.2.2.1.val = 0) ∧
        (full = false → out.1.val + (sold.map (·.shares)).sum = asked.val ∧
          (out.1.val = 0 ∨ out.2.2.1.val = 0)) ⦄ := by
  have lenEq : (alloc.vec.Vec.len index.lots).val = index.lots.val.length :=
    alloc.vec.Vec.len_val index.lots
  have whole : Whole index bs bs index.lots.val.length := fun _ _ => rfl
  have { cache := reads, .. } := inv
  have opening : SaleEff TermsInst index bs fx terms gains rows index.lots.val.length bs []
      { pools := index.pools, totals := index.totals, fx, terms, gains, rows } :=
    { rate := rfl
      test := rfl
      pools := rfl
      cache := cacheAt_of reads
      collected := fun _ _ => by simp
      tallied := fun _ _ _ => rfl
      longs := fun _ among => absurd among List.not_mem_nil
      room := fun _ k small => fits.room k small }
  have ready : saleReady index shards bs shards (alloc.vec.Vec.len index.lots).val := by
    rw [lenEq]
    exact ⟨bs, [], SaleBooks.start inv, whole⟩
  have observing : effReady TermsInst index shards bs fx terms gains rows
      { pools := index.pools, totals := index.totals, fx, terms, gains, rows } shards
      (alloc.vec.Vec.len index.lots).val := by
    rw [lenEq]
    exact ⟨bs, [], SaleBooks.start inv, opening⟩
  apply WP.spec_mono (liquidate_replays scheduledTickets saleBook books.U64.Insts.BooksLotsProceeds
    (books.lots.Effects.Insts.BooksLotsObserveSTicketSchedulingSaleClause0_Receipt saleBook poolBook TermsInst)
    quote full (alloc.vec.Vec.deref index.lots) indexedVolume ticketSelection (lotPosted full quote)
    (lotObserved TermsInst) (saleReady index shards bs) (effReady TermsInst index shards bs fx terms gains rows)
    (sale_operations TermsInst inv fits gains quote fx full) shards (alloc.vec.Vec.len index.lots) asked
    { pools := index.pools, totals := index.totals, fx, terms, gains, rows }
    (le_of_eq (lenEq.trans (congrArg List.length (tickets_val index).symm))) ready observing)
  rintro out ⟨sales, history, -⟩
  have short := (LiquidationHistory.ordered full (alloc.vec.Vec.deref index.lots) _ _ _ history).1
  have conserved := LiquidationHistory.conserves full (alloc.vec.Vec.deref index.lots) _ _ _ history
  rw [lenEq] at short
  rw [lenEq, tickets_val] at history
  obtain ⟨bm, sold, st, ef, paid, units, all, limited⟩ :=
    history_sale TermsInst inv fits quote full history (SaleBooks.start inv) opening whole
  refine ⟨bm, sold, st, ef, paid, ?_, all, fun part => ⟨?_, limited part⟩⟩
  · exact short
  · rw [ite_eq_right (by rw [part]; exact Bool.false_ne_true)] at conserved
    rw [units]
    exact conserved

end Merrillfront.Simulator.Ledger.Lots
