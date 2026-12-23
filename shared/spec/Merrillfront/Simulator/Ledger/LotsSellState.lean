module

public import Merrillfront.Simulator.Ledger.LotsSellBooks
public import Merrillfront.Simulator.Ledger.LotsDeath

/-!
# The books while a sale of the sleeve runs

A sale of the sleeve sells the lots of its tickets one lot at a time, each in its pool's shard: a
sale of the lot, then a sweep of its proceeds out. `SaleBooks` says what holds of the books between
two lots, for the tickets still kept (some of the index's, in its order): the shards stand for
books reached from the books before the sale by the entries of the lots sold so far, every ticket
kept names a lot of its pool, the slot of every ticket dropped is empty, no lot and no slot appears,
no pool entry grows, and the units sold have left the books. It holds before any lot is sold, with
every ticket kept, and selling the lot of any ticket kept keeps it: sold whole, the ticket is
dropped; sold in part, it stays. A sale from the end of the list keeps the first tickets
(`dropTicket_last`); a sale of listed lots keeps tickets on both sides of the one it sells.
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
  (∃ (a : Acct) (slot shares p : ℕ), a.val < 3 ∧ op = .sell a slot shares p fun _ x => x) ∨
    ∃ (a : Acct) (p : ℕ), a.val < 3 ∧ op = .withdraw a p

/-- The entries of one lot's sale in its shard: the sale, then the sweep of its proceeds out. -/
def Sold.ops (s : Sold) : List (Books.Op (Fin 2) ℕ Acct ℕ) :=
  [.sell (Acct.of s.ticket.holding) s.ticket.slot.val s.shares s.proceeds (fun _ x => x),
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

open Classical in
/-- The tickets kept once the ticket `t` is dropped. -/
noncomputable def dropTicket (kept : List (books.lots.Ticket books.lots.Scheduling))
    (t : books.lots.Ticket books.lots.Scheduling) : List (books.lots.Ticket books.lots.Scheduling) :=
  kept.filter fun u => u ≠ t

theorem dropTicket_sublist (kept : List (books.lots.Ticket books.lots.Scheduling))
    (t : books.lots.Ticket books.lots.Scheduling) : (dropTicket kept t).Sublist kept :=
  List.filter_sublist

theorem mem_dropTicket {kept : List (books.lots.Ticket books.lots.Scheduling)}
    {t u : books.lots.Ticket books.lots.Scheduling} : u ∈ dropTicket kept t ↔ u ∈ kept ∧ u ≠ t := by
  simp [dropTicket]

open Classical in
/-- Dropping a ticket that is in the list once leaves the tickets on both sides of it. -/
theorem dropTicket_middle {before after : List (books.lots.Ticket books.lots.Scheduling)}
    {t : books.lots.Ticket books.lots.Scheduling} (left : t ∉ before) (right : t ∉ after) :
    dropTicket (before ++ t :: after) t = before ++ after := by
  have keep : ∀ l : List (books.lots.Ticket books.lots.Scheduling), t ∉ l → dropTicket l t = l :=
    fun l out => List.filter_eq_self.mpr fun u mem => decide_eq_true fun same => out (same ▸ mem)
  have split : dropTicket (before ++ t :: after) t = dropTicket before t ++ dropTicket after t := by
    simp [dropTicket, List.filter_append]
  rw [split, keep before left, keep after right]

/-- **A shard's lots sold, one by one**: from the books `b`, each lot of `l` in turn runs its entries
(`Sold.ops`) to what it changed (`Sold.changes`), reaching `b'`. -/
def Replays : RustSpecBooks 2 W → List Sold → RustSpecBooks 2 W → Prop
  | b, [], d => d = b
  | b, x :: l, d => ∃ c, b.run x.ops = some (c, x.changes) ∧ Replays c l d

/-- One more lot sold, last. -/
theorem Replays.snoc {x : Sold} {c d : RustSpecBooks 2 W} (ran : c.run x.ops = some (d, x.changes)) :
    ∀ (l : List Sold) (b : RustSpecBooks 2 W), Replays b l c → Replays b (l ++ [x]) d
  | [], b, h => by
    simp only [Replays] at h
    subst h
    exact ⟨d, ran, rfl⟩
  | y :: l, b, ⟨c', hy, h⟩ => ⟨c', hy, Replays.snoc ran l c' h⟩

/-- The books while the sale runs, when the tickets `kept` are those not sold out: `bm` are the books
the real shards `records` stand for, reached from `bs` by the scripts of the lots `sold`. -/
structure SaleBooks (index : books.lots.Index) (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W)
    (records : Slice books.Books) (kept : List (books.lots.Ticket books.lots.Scheduling))
    (bm : ℕ → RustSpecBooks 2 W) (sold : List Sold) : Prop where
  walk : Walk SoldKind records bs bm (scriptOf sold) (changesOf sold)
  len : records.length = shards.length
  /-- The tickets kept are tickets of the index, in its order. -/
  sub : kept.Sublist index.lots.val
  /-- Every ticket kept still names a lot of its pool. -/
  live : ∀ t ∈ kept, ∃ blk,
    ((bm (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]? = some (some blk) ∧
      blk.security = t.pool.val
  /-- The slot of every ticket dropped is empty. -/
  gone : ∀ t ∈ index.lots.val, t ∉ kept →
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
  /-- A ticket kept that no lot sold names holds its lot as it was. -/
  fresh : ∀ t ∈ kept, t ∉ sold.map (·.ticket) →
    ((bm (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]? =
      ((bs (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]?
  /-- Each shard's lots sold, one by one, in the order sold. -/
  replay : ∀ i, Replays (bs i) (sold.filter fun s => s.ticket.pool.val / 8 = i) (bm i)

/-- Before any lot is sold: every ticket is kept. -/
theorem SaleBooks.start {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) : SaleBooks index shards bs shards index.lots.val bs [] where
  walk := ⟨inv.shard, fun _ => rfl, fun _ _ mem => by simp [scriptOf] at mem⟩
  len := rfl
  sub := List.Sublist.refl _
  live := fun t mem => by
    obtain ⟨blk, found, sec, -⟩ := inv.live t mem
    exact ⟨blk, found, sec⟩
  gone := fun t mem out => absurd mem out
  old := fun _ _ _ blk found => ⟨blk, found⟩
  slots := fun _ _ => rfl
  shrink := fun _ _ => ⟨le_rfl, le_rfl⟩
  total := by simp
  titles := fun _ => rfl
  fresh := fun _ _ _ => rfl
  replay := fun _ => rfl

/-- No ticket is in the index's list twice. -/
theorem tickets_nodup {index : books.lots.Index} {shards : Slice books.Books}
    {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs) : index.lots.val.Nodup :=
  inv.distinct.imp fun apart same => by
    subst same
    rcases apart with h | h | h <;> exact h rfl

/-- Another ticket of the list names another slot: another shard, another holding, or another slot
of the holding. -/
private theorem ticket_apart {index : books.lots.Index} {shards : Slice books.Books}
    {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs)
    {t u : books.lots.Ticket books.lots.Scheduling} (here : t ∈ index.lots.val)
    (there : u ∈ index.lots.val) (other : u ≠ t) :
    ¬ (Acct.of u.holding = Acct.of t.holding ∧ u.slot.val = t.slot.val ∧
      u.pool.val / 8 = t.pool.val / 8) := by
  rintro ⟨holding, slot, shard⟩
  have holding' : u.holding.val = t.holding.val := by rw [acct_inj.mp holding]
  obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp here
  obtain ⟨j, below, rfl⟩ := List.mem_iff_getElem.mp there
  have apart := List.pairwise_iff_getElem.mp inv.distinct
  rcases Nat.lt_trichotomy j i with before | same | after
  · rcases apart j i below lt before with h | h | h
    · exact h holding'
    · exact h slot
    · exact h shard
  · subst same
    exact other rfl
  · rcases apart i j lt below after with h | h | h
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
    (ran : (bm i).run [.sell a slot shares p (fun _ x => x), .withdraw a p] = some (closing, changes))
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

/-- **One lot sold.** The lot of a ticket kept is there, of the ticket's pool; its sale and sweep
touch no other pool's entries; sold whole, the ticket is dropped; sold in part, it stays. -/
theorem SaleBooks.step {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {records : Slice books.Books}
    {kept : List (books.lots.Ticket books.lots.Scheduling)} {bm : ℕ → RustSpecBooks 2 W}
    {sold : List Sold} (st : SaleBooks index shards bs records kept bm sold)
    {t : books.lots.Ticket books.lots.Scheduling} (found : t ∈ kept)
    {i : Usize} (route : i.val = t.pool.val / 8)
    {after : books.Books} {closing : RustSpecBooks 2 W} {changes : Fin 2 → ℕ → Change} {shares p : ℕ}
    (long : Bool) (rep' : Represents 2 after closing)
    (acc : ∀ raw, records.val[i.val]? = some raw → after.accounts.length = raw.accounts.length)
    (ran : (bm (t.pool.val / 8)).run [.sell (Acct.of t.holding) t.slot.val shares p (fun _ x => x),
      .withdraw (Acct.of t.holding) p] = some (closing, changes)) :
    ∃ held, ((bm (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]? = some (some held) ∧
      held.security = t.pool.val ∧ 0 < shares ∧ shares ≤ held.shares ∧
      (∀ q o, q ≠ t.pool.val →
        poolEntry (Function.update bm (t.pool.val / 8) closing) q o = poolEntry bm q o) ∧
      (shares = held.shares → SaleBooks index shards bs (records.set i after) (dropTicket kept t)
        (Function.update bm (t.pool.val / 8) closing) (sold ++ [⟨t, shares, p, long, changes⟩])) ∧
      (shares < held.shares →
        SaleBooks index shards bs (records.set i after) kept
          (Function.update bm (t.pool.val / 8) closing) (sold ++ [⟨t, shares, p, long, changes⟩])) := by
  -- the ticket and its lot
  have listed : t ∈ index.lots.val := st.sub.subset found
  obtain ⟨inside, small⟩ := inv.ticketShard t listed
  have small' : (Acct.of t.holding).val < 3 := small
  obtain ⟨held, here, pos, enough, lots, whole, part⟩ := sale_block ran
  obtain ⟨blk, here', sec⟩ := st.live t found
  obtain rfl : held = blk := Option.some.inj (Option.some.inj (here.symm.trans here'))
  -- the shard of the ticket, before and after
  have at_i : i.val < records.val.length := (route.trans_lt inside).trans_eq st.len.symm
  obtain ⟨raw, got⟩ : ∃ raw, records.val[i.val]? = some raw := ⟨_, List.getElem?_eq_getElem at_i⟩
  have ok : ShardOk raw (bm (t.pool.val / 8)) := st.walk.1 _ raw (by rw [← route]; exact got)
  have ok' : ShardOk after closing := shardOk_sale ok ran rep' (acc raw got)
  have entries := fun q o => sale_pool_entries bm (t.pool.val / 8) ok small' ran here q o
  have slot_after : (closing.holdings.lots (Acct.of t.holding))[t.slot.val]? = some (held.less shares) := by
    rw [lots, Function.update_self, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1]
  have untouched : ∀ u ∈ index.lots.val, u ≠ t →
      ((Function.update bm (t.pool.val / 8) closing (u.pool.val / 8)).holdings.lots
          (Acct.of u.holding))[u.slot.val]? =
        ((bm (u.pool.val / 8)).holdings.lots (Acct.of u.holding))[u.slot.val]? :=
    fun u mem other => other_lot bm (t.pool.val / 8) lots _ _ _ (ticket_apart inv listed mem other)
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
  have replay : ∀ j, Replays (bs j) ((sold ++ [(⟨t, shares, p, long, changes⟩ : Sold)]).filter
      fun s => s.ticket.pool.val / 8 = j) (Function.update bm (t.pool.val / 8) closing j) := by
    intro j
    rw [List.filter_append]
    by_cases same : t.pool.val / 8 = j
    · subst same
      rw [Function.update_self]
      simp only [List.filter_cons, decide_true, ↓reduceIte, List.filter_nil]
      exact Replays.snoc (by simpa [Sold.ops] using ran) _ _ (st.replay _)
    · rw [Function.update_of_ne (Ne.symm same)]
      simp only [List.filter_cons, same, decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.append_nil]
      exact st.replay j
  refine ⟨held, here, sec, pos, enough, fun q o ne => (entries q o).1 (by rw [sec]; exact ne),
    fun all => ?_, fun fewer => ?_⟩
  · -- sold whole: the ticket is dropped and its slot is empty
    refine ⟨walk, len, (dropTicket_sublist kept t).trans st.sub, fun u mem => ?_, fun u mem out => ?_,
      old, slots, shrink, total, titles, fun u mem out => ?_, replay⟩
    · obtain ⟨mem', other⟩ := mem_dropTicket.mp mem
      rw [untouched u (st.sub.subset mem') other]
      exact st.live u mem'
    · by_cases same : u = t
      · rw [same, Function.update_self, slot_after, whole all]
      · rw [untouched u mem same]
        exact st.gone u mem fun mem' => out (mem_dropTicket.mpr ⟨mem', same⟩)
    · obtain ⟨mem', other⟩ := mem_dropTicket.mp mem
      rw [untouched u (st.sub.subset mem') other]
      exact st.fresh u mem' fun was => out (by rw [List.map_append]; exact List.mem_append_left _ was)
  · -- sold in part: the ticket stays, its lot left with fewer shares
    obtain ⟨rest, left, same⟩ := part fewer
    refine ⟨walk, len, st.sub, fun u mem => ?_, fun u mem out => ?_, old, slots, shrink, total, titles,
      fun u mem out => ?_, replay⟩
    · by_cases here : u = t
      · rw [here, Function.update_self, slot_after, left]
        exact ⟨rest, rfl, same.trans sec⟩
      · rw [untouched u (st.sub.subset mem) here]
        exact st.live u mem
    · rw [untouched u mem fun same => out (same ▸ found)]
      exact st.gone u mem out
    · have other : u ≠ t := fun e => out (by simp [e])
      rw [untouched u (st.sub.subset mem) other]
      exact st.fresh u mem fun was => out (by rw [List.map_append]; exact List.mem_append_left _ was)

/-- A ticket's shard is there, its holding is one of the sleeve's three, and its pool is cached. -/
theorem SaleBooks.routed {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {records : Slice books.Books}
    {kept : List (books.lots.Ticket books.lots.Scheduling)} {bm : ℕ → RustSpecBooks 2 W}
    {sold : List Sold} (st : SaleBooks index shards bs records kept bm sold)
    {t : books.lots.Ticket books.lots.Scheduling} (mem : t ∈ index.lots.val) :
    t.pool.val / 8 < records.length ∧ t.holding.val < 3 ∧ t.pool.val < index.pools.val.length := by
  obtain ⟨inside, small⟩ := inv.ticketShard t mem
  obtain ⟨_, _, _, cached⟩ := inv.live t mem
  exact ⟨inside.trans_eq st.len.symm, small, cached⟩

end Merrillfront.Simulator.Ledger.Lots
