module

public import Merrillfront.Simulator.Ledger.LotsSellBooks
public import Merrillfront.Simulator.Ledger.LotsDeath

/-!
# The books while a sale of the sleeve runs

A sale of the sleeve sells the lots of its tickets from the end of the list, one lot at a time, each
in its pool's shard: a sale of the lot, then a sweep of its proceeds out. `SaleBooks` says what holds
of the books between two lots: the shards stand for books reached from the books before the sale by
the entries of the lots sold so far, every ticket kept names a lot of its pool, the slot of every
ticket dropped is empty, no lot and no slot appears, no pool entry grows, and the units sold have
left the books. It holds before any lot is sold, and selling the lot of the last ticket kept keeps
it: sold whole, the ticket is dropped; sold in part, it stays.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type}

/-- One lot's sale within a sale of the sleeve: its ticket, the units taken, the cents it was paid,
whether it was held long, and what the books' sale changed in each country for each owner. -/
structure Sold where
  ticket : books.lots.Ticket books.lots.Scheduling
  shares : ℕ
  proceeds : ℕ
  long : Bool
  changes : Fin 2 → ℕ → Change

/-- The kinds of operation of a sale's script on a shard (the same for every shard): a sale of
shares of a slot of one of the sleeve's three holdings, which pays into the holding the cash its
proceeds are counted at in both countries; and a withdrawal of cash from such a holding. In a script
they come in pairs (`Sold.ops`): each sale is followed by the withdrawal of exactly what it paid, from
its holding, so the shard's cash is zero again. -/
def SoldKind (_ : ℕ) (op : Books.Op (Fin 2) ℕ Acct ℕ) : Prop :=
  (∃ (a : Acct) (slot shares p : ℕ), a.val < 3 ∧ op = .sell a slot shares p fun _ => p) ∨
    ∃ (a : Acct) (p : ℕ), a.val < 3 ∧ op = .withdraw a p

/-- The entries of one lot's sale in its shard: the sale, then the sweep of its proceeds out. -/
def Sold.ops (s : Sold) : List (Books.Op (Fin 2) ℕ Acct ℕ) :=
  [.sell (Acct.of s.ticket.holding) s.ticket.slot.val s.shares s.proceeds (fun _ => s.proceeds),
    .withdraw (Acct.of s.ticket.holding) s.proceeds]

/-- The script of shard `i`: the entries of the lots sold from it, in the order sold. -/
def scriptOf (sold : List Sold) (i : ℕ) : List (Books.Op (Fin 2) ℕ Acct ℕ) :=
  (sold.filter fun s => s.ticket.pool.val / 8 = i).flatMap Sold.ops

/-- What the lots sold from shard `i` changed, added up in the order sold. -/
def changesOf (sold : List Sold) (i : ℕ) : Fin 2 → ℕ → Change :=
  (sold.filter fun s => s.ticket.pool.val / 8 = i).foldl (fun c s => c + s.changes) 0

/-- The script of a shard once one more lot is sold: the lot's entries go last in its own shard's
script, and the other shards' scripts are as they were. -/
theorem scriptOf_append (sold : List Sold) (s : Sold) (i : ℕ) :
    scriptOf (sold ++ [s]) i =
      if s.ticket.pool.val / 8 = i then scriptOf sold i ++ s.ops else scriptOf sold i := by
  unfold scriptOf
  rw [List.filter_append, List.flatMap_append]
  by_cases h : s.ticket.pool.val / 8 = i
  · simp [h]
  · simp [h]

/-- What a shard's lots changed once one more lot is sold: the lot's changes are added last in its
own shard, and the other shards' changes are as they were. -/
theorem changesOf_append (sold : List Sold) (s : Sold) (i : ℕ) :
    changesOf (sold ++ [s]) i =
      if s.ticket.pool.val / 8 = i then changesOf sold i + s.changes else changesOf sold i := by
  unfold changesOf
  rw [List.filter_append, List.foldl_append]
  by_cases h : s.ticket.pool.val / 8 = i
  · simp [h]
  · simp [h]

/-- Counted shard by shard, the lots sold add up to what they add up to in the order sold: so do the
cash the scripts' sales pay and the units they take. -/
theorem sold_by_shard (sold : List Sold) (n : ℕ) (f : Sold → ℕ)
    (inside : ∀ s ∈ sold, s.ticket.pool.val / 8 < n) :
    ∑ i ∈ Finset.range n, ((sold.filter fun s => s.ticket.pool.val / 8 = i).map f).sum =
      (sold.map f).sum := by
  induction sold with
  | nil => simp
  | cons s rest ih =>
    have here := inside s List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ← ih fun t mem => inside t (List.mem_cons_of_mem _ mem)]
    have one : ∀ i, (((s :: rest).filter fun s => s.ticket.pool.val / 8 = i).map f).sum =
        (if s.ticket.pool.val / 8 = i then f s else 0) +
          ((rest.filter fun s => s.ticket.pool.val / 8 = i).map f).sum := by
      intro i
      by_cases same : s.ticket.pool.val / 8 = i <;> simp [same]
    simp only [one, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range, here, ↓reduceIte]

/-- The books while the sale runs, when the tickets from `n` up are sold out: `bm` are the books the
real shards `records` stand for, reached from `bs` by the scripts of the lots `sold`. -/
structure SaleBooks (index : books.lots.Index) (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W)
    (records : Slice books.Books) (n : ℕ) (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold) : Prop where
  walk : Walk SoldKind records bs bm (scriptOf sold) (changesOf sold)
  len : records.length = shards.length
  /-- Every ticket kept still names a lot of its pool. -/
  live : ∀ t ∈ index.lots.val.take n, ∃ blk,
    ((bm (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]? = some (some blk) ∧
      blk.security = t.pool.val
  /-- The slot of every ticket dropped is empty. -/
  gone : ∀ t ∈ index.lots.val.drop n,
    ((bm (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]? = some none
  /-- No lot appears where there was none. -/
  old : ∀ i (a : Acct) (slot : ℕ) (blk : Block ℕ ℕ), ((bm i).holdings.lots a)[slot]? = some (some blk) →
    ∃ blk0, ((bs i).holdings.lots a)[slot]? = some (some blk0)
  /-- No slot is opened or closed. -/
  slots : ∀ i (a : Acct), ((bm i).holdings.lots a).length = ((bs i).holdings.lots a).length
  /-- No owner's pool entry grows, in shares or in cost. -/
  shrink : ∀ p o, sharesIn (poolEntry bm p o) ≤ sharesIn (poolEntry bs p o) ∧
    basisIn (poolEntry bm p o) ≤ basisIn (poolEntry bs p o)
  /-- The units sold have left the books. -/
  total : sleeveTotal bm shards.length + (sold.map (·.shares)).sum = sleeveTotal bs shards.length
  /-- Every holding of every shard is titled as it was. -/
  titles : ∀ i, (bm i).holdings.holding = (bs i).holdings.holding

/-- Before any lot is sold. -/
theorem SaleBooks.start {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) : SaleBooks index shards bs shards index.lots.val.length bs [] where
  walk := ⟨inv.shard, fun _ => rfl, fun _ _ mem => by simp [scriptOf] at mem⟩
  len := rfl
  live := fun t mem => by
    rw [List.take_length] at mem
    obtain ⟨blk, found, sec, -⟩ := inv.live t mem
    exact ⟨blk, found, sec⟩
  gone := fun t mem => by simp at mem
  old := fun _ _ _ blk found => ⟨blk, found⟩
  slots := fun _ _ => rfl
  shrink := fun _ _ => ⟨le_rfl, le_rfl⟩
  total := by simp
  titles := fun _ => rfl

/-- A ticket at another place in the list than the ticket at place `n` names another slot: another
shard, another holding, or another slot of the holding. -/
private theorem ticket_apart {index : books.lots.Index} {shards : Slice books.Books}
    {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs) {n : ℕ}
    {t u : books.lots.Ticket books.lots.Scheduling} (found : index.lots.val[n]? = some t)
    (mem : u ∈ index.lots.val.take n ∨ u ∈ index.lots.val.drop (n + 1)) :
    ¬ (Acct.of u.holding = Acct.of t.holding ∧ u.slot.val = t.slot.val ∧
      u.pool.val / 8 = t.pool.val / 8) := by
  rintro ⟨holding, slot, shard⟩
  have holding' : u.holding.val = t.holding.val := by rw [acct_inj.mp holding]
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp found
  have apart := List.pairwise_iff_getElem.mp inv.distinct
  rcases mem with mem | mem
  · obtain ⟨j, below, rfl⟩ := List.mem_take_iff_getElem.mp mem
    rcases apart j n (by omega) lt (by omega) with h | h | h
    · exact h holding'
    · exact h slot
    · exact h shard
  · obtain ⟨j, below, rfl⟩ := List.mem_drop_iff_getElem.mp mem
    rcases apart n (n + 1 + j) lt (by omega) (by omega) with h | h | h
    · exact h holding'.symm
    · exact h slot.symm
    · exact h shard.symm

/-- A sale leaves every other slot of the sleeve as it was: the other shards, the other holdings of
the shard, and the other slots of the holding. -/
private theorem other_lot (bm : ℕ → RustSpecBooks 2 W) (i : ℕ) {closing : RustSpecBooks 2 W} {a : Acct}
    {slot : ℕ} {left : Option (Block ℕ ℕ)}
    (lots : closing.holdings.lots =
      Function.update (bm i).holdings.lots a (((bm i).holdings.lots a).set slot left))
    (j : ℕ) (a' : Acct) (slot' : ℕ) (apart : ¬ (a' = a ∧ slot' = slot ∧ j = i)) :
    ((Function.update bm i closing j).holdings.lots a')[slot']? = ((bm j).holdings.lots a')[slot']? := by
  by_cases shard : j = i
  · subst shard
    rw [Function.update_self, lots]
    by_cases acct : a' = a
    · subst acct
      rw [Function.update_self, List.getElem?_set_ne fun same => apart ⟨rfl, same.symm, rfl⟩]
    · rw [Function.update_of_ne acct]
  · rw [Function.update_of_ne shard]

/-- A sale in one shard touches only the sleeve's pool entries of the security sold, and no owner's
entry grows, in shares or in cost. -/
private theorem sale_pool_entries {raw : books.Books} (bm : ℕ → RustSpecBooks 2 W) (i : ℕ)
    {closing : RustSpecBooks 2 W} {a : Acct} {slot shares p : ℕ} {changes : Fin 2 → ℕ → Change}
    (ok : ShardOk raw (bm i)) (small : a.val < 3)
    (ran : (bm i).run [.sell a slot shares p (fun _ => p), .withdraw a p] = some (closing, changes))
    {held : Block ℕ ℕ} (found : ((bm i).holdings.lots a)[slot]? = some (some held)) (q o : ℕ) :
    (q ≠ held.security → poolEntry (Function.update bm i closing) q o = poolEntry bm q o) ∧
      sharesIn (poolEntry (Function.update bm i closing) q o) ≤ sharesIn (poolEntry bm q o) ∧
      basisIn (poolEntry (Function.update bm i closing) q o) ≤ basisIn (poolEntry bm q o) := by
  by_cases shard : q / 8 = i
  · have after : poolEntry (Function.update bm i closing) q o = (closing.records 1 o).get (.pool q) := by
      unfold poolEntry
      rw [shard, Function.update_self]
    have before : poolEntry bm q o = ((bm i).records 1 o).get (.pool q) := by
      unfold poolEntry
      rw [shard]
    rw [after, before]
    exact sale_entries ok small ran found o q
  · have same : poolEntry (Function.update bm i closing) q o = poolEntry bm q o := by
      unfold poolEntry
      rw [Function.update_of_ne shard]
    rw [same]
    exact ⟨fun _ => rfl, le_rfl, le_rfl⟩

/-- The shares one shard's sale takes leave the sleeve's total. -/
private theorem sleeveTotal_sale (bm : ℕ → RustSpecBooks 2 W) (closing : RustSpecBooks 2 W)
    (n i shares : ℕ) (inside : i < n)
    (less : closing.holdings.totalShares + shares = (bm i).holdings.totalShares) :
    sleeveTotal (Function.update bm i closing) n + shares = sleeveTotal bm n := by
  unfold sleeveTotal
  exact (sum_pool_shift n i inside (fun j => (Function.update bm i closing j).holdings.totalShares)
    (fun j => (bm j).holdings.totalShares) shares
    (fun j ne => by simp only [Function.update_of_ne ne])
    (by simp only [Function.update_self]; exact less.symm)).symm

/-- The units sold once one more lot is sold. -/
private theorem shares_append (sold : List Sold) (s : Sold) :
    ((sold ++ [s]).map (·.shares)).sum = (sold.map (·.shares)).sum + s.shares := by
  simp

/-- **One lot sold.** The lot of the last active ticket is there, of the ticket's pool; its sale and
sweep touch no other pool's entries and no other kept ticket's lot; sold whole, the ticket is
dropped; sold in part, it stays, its lot left with fewer shares. -/
theorem SaleBooks.step {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {records : Slice books.Books} {n : ℕ} {bm : ℕ → RustSpecBooks 2 W}
    {sold : List Sold} (st : SaleBooks index shards bs records (n + 1) bm sold)
    {t : books.lots.Ticket books.lots.Scheduling} (found : index.lots.val[n]? = some t)
    {i : Usize} (route : i.val = t.pool.val / 8)
    {after : books.Books} {closing : RustSpecBooks 2 W} {changes : Fin 2 → ℕ → Change} {shares p : ℕ}
    (long : Bool) (rep' : Represents 2 after closing)
    (acc : ∀ raw, records.val[i.val]? = some raw → after.accounts.length = raw.accounts.length)
    (ran : (bm (t.pool.val / 8)).run [.sell (Acct.of t.holding) t.slot.val shares p (fun _ => p),
      .withdraw (Acct.of t.holding) p] = some (closing, changes)) :
    ∃ held, ((bm (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]? = some (some held) ∧
      held.security = t.pool.val ∧ 0 < shares ∧ shares ≤ held.shares ∧
      (∀ q o, q ≠ t.pool.val →
        poolEntry (Function.update bm (t.pool.val / 8) closing) q o = poolEntry bm q o) ∧
      (∀ u ∈ index.lots.val.take n,
        ((Function.update bm (t.pool.val / 8) closing (u.pool.val / 8)).holdings.lots
            (Acct.of u.holding))[u.slot.val]? =
          ((bm (u.pool.val / 8)).holdings.lots (Acct.of u.holding))[u.slot.val]?) ∧
      (shares = held.shares → SaleBooks index shards bs (records.set i after) n
        (Function.update bm (t.pool.val / 8) closing) (sold ++ [⟨t, shares, p, long, changes⟩])) ∧
      (shares < held.shares →
        (∃ rest, ((closing.holdings.lots (Acct.of t.holding))[t.slot.val]? = some (some rest)) ∧
          rest.shares < held.shares) ∧
        SaleBooks index shards bs (records.set i after) (n + 1)
          (Function.update bm (t.pool.val / 8) closing) (sold ++ [⟨t, shares, p, long, changes⟩])) := by
  -- the ticket, its place in the list, and its lot
  obtain ⟨inside, small⟩ := inv.ticketShard t (List.mem_of_getElem? found)
  have small' : (Acct.of t.holding).val < 3 := small
  have kept : index.lots.val.take (n + 1) = index.lots.val.take n ++ [t] := by
    rw [List.take_add_one, found, Option.toList_some]
  have dropped : index.lots.val.drop n = t :: index.lots.val.drop (n + 1) := by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp found
    exact List.drop_eq_getElem_cons lt
  obtain ⟨held, here, pos, enough, lots, whole, part⟩ := sale_block ran
  obtain ⟨blk, here', sec⟩ :=
    st.live t (by rw [kept]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
  obtain rfl : held = blk := Option.some.inj (Option.some.inj (here.symm.trans here'))
  -- the shard of the ticket, before and after
  have at_i : i.val < records.val.length := (route.trans_lt inside).trans_eq st.len.symm
  obtain ⟨raw, got⟩ : ∃ raw, records.val[i.val]? = some raw := ⟨_, List.getElem?_eq_getElem at_i⟩
  have ok : ShardOk raw (bm (t.pool.val / 8)) := st.walk.1 _ raw (by rw [← route]; exact got)
  have ok' : ShardOk after closing := shardOk_sale ok ran rep' (acc raw got)
  have entries := fun q o => sale_pool_entries bm (t.pool.val / 8) ok small' ran here q o
  have slot_after : (closing.holdings.lots (Acct.of t.holding))[t.slot.val]? = some (held.less shares) := by
    rw [lots, Function.update_self, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1]
  have untouched : ∀ u, u ∈ index.lots.val.take n ∨ u ∈ index.lots.val.drop (n + 1) →
      ((Function.update bm (t.pool.val / 8) closing (u.pool.val / 8)).holdings.lots
          (Acct.of u.holding))[u.slot.val]? =
        ((bm (u.pool.val / 8)).holdings.lots (Acct.of u.holding))[u.slot.val]? :=
    fun u mem => other_lot bm (t.pool.val / 8) lots _ _ _ (ticket_apart inv found mem)
  -- what holds after, whether the ticket is dropped or stays
  have kinds : ∀ j, ∀ op ∈ scriptOf (sold ++ [(⟨t, shares, p, long, changes⟩ : Sold)]) j, SoldKind j op := by
    intro j op mem
    rw [scriptOf_append] at mem
    split_ifs at mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact st.walk.2.2 j op mem
      · simp only [Sold.ops, List.mem_cons, List.mem_nil_iff, or_false] at mem
        rcases mem with rfl | rfl
        · exact .inl ⟨_, _, _, _, small', rfl⟩
        · exact .inr ⟨_, _, small', rfl⟩
    · exact st.walk.2.2 j op mem
  have walk : Walk SoldKind (records.set i after) bs (Function.update bm (t.pool.val / 8) closing)
      (scriptOf (sold ++ [⟨t, shares, p, long, changes⟩]))
      (changesOf (sold ++ [⟨t, shares, p, long, changes⟩])) := by
    refine ⟨fun j raw' got' => ?_, fun j => ?_, kinds⟩
    · rw [Slice.set_val_eq, List.getElem?_set] at got'
      by_cases same : i.val = j
      · rw [ite_eq_left same, ite_eq_left at_i] at got'
        obtain rfl := Option.some.inj got'
        obtain rfl : j = t.pool.val / 8 := same.symm.trans route
        rw [Function.update_self]
        exact ok'
      · rw [ite_eq_right same] at got'
        rw [Function.update_of_ne fun e => same (route.trans e.symm)]
        exact st.walk.1 j raw' got'
    · rw [scriptOf_append, changesOf_append]
      by_cases same : t.pool.val / 8 = j
      · subst same
        simp only [↓reduceIte, Function.update_self]
        rw [Books.run_append, st.walk.2.1]
        simp [Sold.ops, ran]
      · simp only [same, ↓reduceIte]
        rw [Function.update_of_ne (Ne.symm same)]
        exact st.walk.2.1 j
  have len : (records.set i after).length = shards.length := by rw [Slice.set_length]; exact st.len
  have old : ∀ j (a : Acct) (slot : ℕ) (blk : Block ℕ ℕ),
      ((Function.update bm (t.pool.val / 8) closing j).holdings.lots a)[slot]? = some (some blk) →
        ∃ blk0, ((bs j).holdings.lots a)[slot]? = some (some blk0) := by
    intro j a slot blk got'
    by_cases same : a = Acct.of t.holding ∧ slot = t.slot.val ∧ j = t.pool.val / 8
    · obtain ⟨rfl, rfl, rfl⟩ := same
      exact st.old _ _ _ held here
    · rw [other_lot bm (t.pool.val / 8) lots j a slot same] at got'
      exact st.old j a slot blk got'
  have slots : ∀ j (a : Acct), ((Function.update bm (t.pool.val / 8) closing j).holdings.lots a).length =
      ((bs j).holdings.lots a).length := by
    intro j a
    rw [← st.slots j a]
    by_cases shard : j = t.pool.val / 8
    · subst shard
      rw [Function.update_self]
      exact sale_slot_count _ _ _ _ _ _ _ ran a
    · rw [Function.update_of_ne shard]
  have shrink : ∀ q o,
      sharesIn (poolEntry (Function.update bm (t.pool.val / 8) closing) q o) ≤ sharesIn (poolEntry bs q o) ∧
        basisIn (poolEntry (Function.update bm (t.pool.val / 8) closing) q o) ≤ basisIn (poolEntry bs q o) :=
    fun q o => ⟨(entries q o).2.1.trans (st.shrink q o).1, (entries q o).2.2.trans (st.shrink q o).2⟩
  have total : sleeveTotal (Function.update bm (t.pool.val / 8) closing) shards.length +
      ((sold ++ [(⟨t, shares, p, long, changes⟩ : Sold)]).map (·.shares)).sum =
        sleeveTotal bs shards.length := by
    have moved := sleeveTotal_sale bm closing shards.length (t.pool.val / 8) shares inside (sale_total ran)
    have before := st.total
    simp only [shares_append]
    omega
  have titles : ∀ j, (Function.update bm (t.pool.val / 8) closing j).holdings.holding =
      (bs j).holdings.holding := by
    intro j
    by_cases shard : j = t.pool.val / 8
    · subst shard
      rw [Function.update_self, sale_titles ran]
      exact st.titles _
    · rw [Function.update_of_ne shard]
      exact st.titles j
  refine ⟨held, here, sec, pos, enough, fun q o ne => (entries q o).1 (by rw [sec]; exact ne),
    fun u mem => untouched u (Or.inl mem), fun all => ?_, fun fewer => ?_⟩
  · -- sold whole: the ticket is dropped and its slot is empty
    refine ⟨walk, len, fun u mem => ?_, fun u mem => ?_, old, slots, shrink, total, titles⟩
    · rw [untouched u (Or.inl mem)]
      exact st.live u (by rw [kept]; exact List.mem_append_left _ mem)
    · rw [dropped] at mem
      rcases List.mem_cons.mp mem with same | mem
      · rw [same, Function.update_self, slot_after, whole all]
      · rw [untouched u (Or.inr mem)]
        exact st.gone u mem
  · -- sold in part: the ticket stays, its lot left with fewer shares
    obtain ⟨rest, left, same⟩ := part fewer
    have smaller : rest.shares < held.shares := by
      have sum := held.shares_less shares enough
      rw [left] at sum
      simp only [Option.elim_some] at sum
      omega
    refine ⟨⟨rest, by rw [slot_after, left], smaller⟩,
      walk, len, fun u mem => ?_, fun u mem => ?_, old, slots, shrink, total, titles⟩
    · rw [kept] at mem
      rcases List.mem_append.mp mem with mem | mem
      · rw [untouched u (Or.inl mem)]
        exact st.live u (by rw [kept]; exact List.mem_append_left _ mem)
      · rw [List.mem_singleton.mp mem, Function.update_self, slot_after, left]
        exact ⟨rest, rfl, same.trans sec⟩
    · rw [untouched u (Or.inr mem)]
      exact st.gone u mem

/-- A ticket's shard is there, its holding is one of the sleeve's three, and its pool is cached. -/
theorem SaleBooks.routed {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {records : Slice books.Books} {n : ℕ} {bm : ℕ → RustSpecBooks 2 W}
    {sold : List Sold} (st : SaleBooks index shards bs records n bm sold)
    {t : books.lots.Ticket books.lots.Scheduling} (mem : t ∈ index.lots.val) :
    t.pool.val / 8 < records.length ∧ t.holding.val < 3 ∧ t.pool.val < index.pools.val.length := by
  obtain ⟨inside, small⟩ := inv.ticketShard t mem
  obtain ⟨_, _, _, cached⟩ := inv.live t mem
  exact ⟨inside.trans_eq st.len.symm, small, cached⟩

end Merrillfront.Simulator.Ledger.Lots
