module

public import Merrillfront.Simulator.Run.ShardedHoldings
public import Merrillfront.Simulator.Ledger.Amounts
public import Merrillfront.Simulator.Ledger.Sleeves

/-!
# The real taxable lots of one sleeve

One sleeve's lots are an `Index` (the tickets in sale order, a cache of each pool's Canadian entry
for each owner, the totals over the pools) and a vector of shards, each a real `Books`; pool `p`
lives in shard `p / 8`, and the sleeve has three holdings (accounts `0`, `1` and `2` of every
shard; purchases enter holding `2`). `LotsInv` says what the real code keeps true of them, in terms
of specification books `bs i` that the shards represent.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type}

/-- The Canadian record entry of owner `o` under pool `p`, which lives in shard `p / 8`. -/
def poolEntry (bs : ℕ → RustSpecBooks 2 W) (p o : ℕ) : Option Lot :=
  ((bs (p / 8)).records 1 o).get (.pool p)

/-- What the real code needs of one shard and the specification books it stands for. -/
structure ShardOk (raw : books.Books) (b : RustSpecBooks 2 W) : Prop where
  /-- Every spec of the real books is about books that stand for specification books. -/
  represents : Represents 2 raw b
  /-- A sale's proceeds are swept out at once, and a receipt pays nothing: the sale's room
  condition on cash (`cash + proceeds ≤ u64::MAX`) is then the proceeds' own. -/
  cash : ∀ a, b.holdings.cash a = 0
  /-- Only the sleeve's three holdings are opened, so no block sits elsewhere: the pool entries
  count every block. -/
  opened : raw.accounts.length = 3
  /-- The US keeps a cost per lot, so a new lot's US entry is new: its room needs no total. -/
  lotKeyed : ∀ a : Acct, a.val < 3 → b.pools 0 (b.holdings.wrapper a) = false
  /-- Canada pools identical shares: a block's Canadian entry is its security's pool entry. -/
  pooled : ∀ a : Acct, a.val < 3 → b.pools 1 (b.holdings.wrapper a) = true
  /-- Only the two owners are named by a holding, so a new block is owned by them: the two
  owners' totals are the sleeve's (`fits` guards the sum of the two). -/
  owned : ∀ a : Acct, a.val < 3 → ∀ x ∈ (b.holdings.holding a).ownership.owners, x.1 < 2
  /-- The same of every block already there (a sale only takes owners' parts, a death passes
  them on to the two). -/
  blockOwned : ∀ a : Acct, a.val < 3 → ∀ (slot : ℕ) (blk : Block ℕ ℕ), (b.holdings.lots a)[slot]? = some (some blk) →
    ∀ x ∈ blk.owners.owners, x.1 < 2


/-- A scheduled lot's place in the sale order, as the key the sale order compares. -/
def lotKeyOf (m : books.lots.Scheduling) : books.postings.LotKey := ⟨m.cost, m.day, m.entered⟩

/-- A list of tickets is ascending in the sale order: the lot sold first is last. -/
def TicketsSorted (l : List (books.lots.Ticket books.lots.Scheduling)) : Prop :=
  l.Pairwise fun t u => SellsBefore (lotKeyOf u.metadata) (lotKeyOf t.metadata)

/-- `k` is where a lot of this key goes: after every lot that sells after it (those it sells
before, a prefix of the list) and before every other. -/
def PartitionPoint (l : List (books.lots.Ticket books.lots.Scheduling)) (key : books.postings.LotKey) (k : ℕ) :
    Prop :=
  k ≤ l.length ∧ (∀ i (h : i < l.length), i < k → SellsBefore key (lotKeyOf l[i].metadata)) ∧
    (∀ i (h : i < l.length), k ≤ i → ¬ SellsBefore key (lotKeyOf l[i].metadata))

/-- The cache of the index and its totals read the books: each cached entry is the owner's
Canadian pool entry in the pool's shard, and each total is the sum of the entries over the pools.
This is the part `refresh` restores after a posting. -/
structure CacheOk (index : books.lots.Index) (bs : ℕ → RustSpecBooks 2 W) : Prop where
  /-- The cached entry of pool `p` for owner `o` is what the books hold under the pool's key. -/
  entries : ∀ p o, p < index.pools.val.length → o < 2 →
    (index.pools.val[p]!.val[o]!).1.val = sharesIn (poolEntry bs p o) ∧
    (index.pools.val[p]!.val[o]!).2.val = basisIn (poolEntry bs p o)
  /-- The total units of owner `o` is the sum of the pools' shares. -/
  units : ∀ o, o < 2 → (index.totals.val[o]!).1.val =
    ∑ p : Fin index.pools.val.length, sharesIn (poolEntry bs p o)
  /-- The total Canadian cost of owner `o` is the sum of the pools' basis. -/
  cost : ∀ o, o < 2 → (index.totals.val[o]!).2.val =
    ∑ p : Fin index.pools.val.length, basisIn (poolEntry bs p o)

/-- **What the real code keeps true of one sleeve's lots**: the index `index` and the shards
`shards`, which stand for the specification books `bs i`. -/
structure LotsInv (index : books.lots.Index) (shards : Slice books.Books)
    (bs : ℕ → RustSpecBooks 2 W) : Prop where
  /-- Every shard is as `ShardOk` says; each spec of the real books needs its `Represents`. -/
  shard : ∀ i raw, shards.val[i]? = some raw → ShardOk raw (bs i)
  /-- Every cached pool has a shard: `refresh` and `receive` index `records[pool / 8]`. -/
  routed : ∀ p, p < index.pools.val.length → p / 8 < shards.length
  /-- A purchase's pool is cached: `receive` indexes `pools[purchase_pool]`. -/
  purchase : index.purchase_pool.val < index.pools.val.length
  /-- The cache and the totals read the books (`totals_units` makes them the sleeve's units). -/
  cache : CacheOk index bs
  /-- The two owners' totals add up to a `u64`, for the units and for the Canadian cost: exactly
  the bound `fits` re-establishes at every receipt, and what `total_units` needs. -/
  fits : (index.totals.val[0]!).1.val + (index.totals.val[1]!).1.val ≤ U64.max ∧
    (index.totals.val[0]!).2.val + (index.totals.val[1]!).2.val ≤ U64.max
  /-- A ticket lies in a routed shard and a holding of the sleeve. -/
  ticketShard : ∀ t ∈ index.lots.val, t.pool.val / 8 < shards.length ∧ t.holding.val < 3
  /-- A ticket is live: its slot holds a block of its pool (`sell` needs the lot to be there and
  its pool to route it, `refresh` after the sale needs the pool cached). -/
  live : ∀ t ∈ index.lots.val, ∃ blk, ((bs (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]? =
    some (some blk) ∧ blk.security = t.pool.val ∧ t.pool.val < index.pools.val.length
  /-- No two tickets address one slot (a lot is sold once; a slot is counted once). -/
  distinct : index.lots.val.Pairwise fun t u =>
    t.holding.val ≠ u.holding.val ∨ t.slot.val ≠ u.slot.val ∨ t.pool.val / 8 ≠ u.pool.val / 8
  /-- Every block of the sleeve has its ticket (the sale takes lots from the list; the units of
  the books are the units of the tickets). -/
  complete : ∀ i raw, shards.val[i]? = some raw → ∀ (a : Acct) slot blk, a.val < 3 →
    ((bs i).holdings.lots a)[slot]? = some (some blk) →
    ∃ t ∈ index.lots.val, t.pool.val / 8 = i ∧ t.holding.val = a.val ∧ t.slot.val = slot
  /-- Ascending in the sale order: the lot sold first is last. -/
  sorted : TicketsSorted index.lots.val
  /-- The order is total on the tickets: `entered` is distinct, and below the count received. -/
  entered : (index.lots.val.map (·.metadata.entered.val)).Nodup ∧
    ∀ t ∈ index.lots.val, t.metadata.entered.val < index.received.val
  /-- The slots opened are no more than the lots received: `receive` has room to open one more
  (and a record has room for one more entry) while `received` is below `usize::MAX`. -/
  slots : ∀ i raw, shards.val[i]? = some raw → ∑ a : Acct, ((bs i).holdings.lots a).length ≤ index.received.val

/-! ## The units of the books, and the totals

The units the sleeve holds are a function of the books: the shares of the blocks of the three
holdings, which the cache only reads. -/

/-- The owner `o`'s units in one set of books: their weight in every block. -/
def unitsIn (b : RustSpecBooks 2 W) (o : ℕ) : ℕ := b.holdings.sum fun _ _ blk => blk.owners.weightOf o

/-- The sleeve's units of owner `o`: the units of its `n` shards. -/
def sleeveUnits (bs : ℕ → RustSpecBooks 2 W) (n o : ℕ) : ℕ := ∑ i : Fin n, unitsIn (bs i) o

/-- The sleeve's units, both owners: every block's shares. -/
def sleeveTotal (bs : ℕ → RustSpecBooks 2 W) (n : ℕ) : ℕ := ∑ i : Fin n, (bs i).holdings.totalShares

theorem slotsSum_congr {P S : Type} (f g : ℕ → Block P S → ℕ) (first : ℕ)
    (l : List (Option (Block P S))) (h : ∀ slot blk, some blk ∈ l → f slot blk = g slot blk) :
    Holdings.slotsSum f first l = Holdings.slotsSum g first l := by
  induction l generalizing first with
  | nil => rfl
  | cons x rest ih =>
    simp only [Holdings.slotsSum]
    congr 1
    · cases x with
      | none => rfl
      | some blk => exact h first blk (by simp)
    · exact ih (first + 1) fun slot blk m => h slot blk (List.mem_cons_of_mem _ m)

/-- Summing, over the pools below `n`, what the blocks of a pool give is summing what all the
blocks give, when every block is of a pool below `n`. -/
theorem slotsSum_pools {P S : Type} [DecidableEq S] (sec : Block P S → ℕ) (g : ℕ → Block P S → ℕ) (n : ℕ)
    (first : ℕ) (l : List (Option (Block P S))) (h : ∀ blk, some blk ∈ l → sec blk < n) :
    ∑ p ∈ Finset.range n, Holdings.slotsSum (fun s blk => if sec blk = p then g s blk else 0) first l
      = Holdings.slotsSum g first l := by
  induction l generalizing first with
  | nil => simp [Holdings.slotsSum]
  | cons x rest ih =>
    simp only [Holdings.slotsSum, Finset.sum_add_distrib]
    congr 1
    · cases x with
      | none => simp
      | some blk =>
        have := h blk (by simp)
        simp [this]
    · exact ih (first + 1) fun blk m => h blk (List.mem_cons_of_mem _ m)

theorem sum_pools {P A S Wr : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S] [Fintype A]
    (h : Holdings P A S Wr) (g : Block P S → ℕ) (n : ℕ) (sec : Block P S → ℕ)
    (all : ∀ a blk, some blk ∈ h.lots a → sec blk < n) :
    ∑ p ∈ Finset.range n, h.sum (fun _ _ blk => if sec blk = p then g blk else 0)
      = h.sum fun _ _ blk => g blk := by
  unfold Holdings.sum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => slotsSum_pools sec (fun _ blk => g blk) n 0 _ (all a)

/-- A shard's Canadian entry under a pool is the weight of the owner in every block of that
security. -/
theorem entry_shares {raw : books.Books} {b : RustSpecBooks 2 W} (ok : ShardOk raw b) (p o : ℕ) :
    sharesIn ((b.records 1 o).get (.pool p)) =
      b.holdings.sum fun _ _ blk => if blk.security = p then blk.owners.weightOf o else 0 := by
  have agrees := b.agrees 1 o (.pool p)
  have lhs : sharesIn ((b.records 1 o).get (.pool p)) = (b.records 1 o).sharesAt (.pool p) := rfl
  rw [lhs, agrees]
  unfold Holdings.sharesUnder Holdings.sum
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases small : a.val < 3
  · refine slotsSum_congr _ _ _ _ fun slot blk _ => ?_
    simp [Holdings.under, Key.of, ok.pooled a small]
  · have empty : b.holdings.lots a = [] :=
      (ok.represents.1 a (by have := ok.opened; simp only [alloc.vec.Vec.length] at this; omega)).2
    simp [empty, Holdings.slotsSum]

theorem slotsSum_zero {P S : Type} (first : ℕ) (l : List (Option (Block P S))) :
    Holdings.slotsSum (fun _ _ => 0) first l = 0 := by
  induction l generalizing first with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [Holdings.slotsSum, ih]

variable {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}

/-- A block of the sleeve is of a cached pool, and of the pool's shard. -/
theorem block_pool (inv : LotsInv index shards bs) {i : ℕ} {raw : books.Books}
    (at_i : shards.val[i]? = some raw) (a : Acct) (small : a.val < 3) {slot : ℕ} {blk : Block ℕ ℕ}
    (found : ((bs i).holdings.lots a)[slot]? = some (some blk)) :
    blk.security / 8 = i ∧ blk.security < index.pools.val.length := by
  obtain ⟨t, mem, shard, holding, slotEq⟩ := inv.complete i raw at_i a slot blk small found
  obtain ⟨blk', found', sec, lt⟩ := inv.live t mem
  have same : Acct.of t.holding = a := Fin.ext (by simp [Acct.of, holding])
  rw [same, slotEq, shard] at found'
  rw [found] at found'
  obtain rfl : blk = blk' := Option.some.inj (Option.some.inj found')
  exact ⟨by rw [sec]; exact shard, by rw [sec]; exact lt⟩

theorem totals_units (inv : LotsInv index shards bs) (o : ℕ) (ho : o < 2) :
    (index.totals.val[o]!).1.val = sleeveUnits bs shards.length o := by
  rw [inv.cache.units o ho]
  set n := index.pools.val.length with hn
  have shard_at : ∀ i, i < shards.length → ∃ raw, shards.val[i]? = some raw := fun i hi =>
    ⟨_, List.getElem?_eq_getElem hi⟩
  -- the units of shard `i`, by pools
  have by_pool : ∀ i : Fin shards.length, unitsIn (bs i) o =
      ∑ p ∈ Finset.range n, (bs i).holdings.sum fun _ _ blk =>
        if blk.security = p then blk.owners.weightOf o else 0 := by
    intro i
    obtain ⟨raw, at_i⟩ := shard_at i i.isLt
    refine (sum_pools (bs i).holdings _ n (·.security) fun a blk mem => ?_).symm
    by_cases small : a.val < 3
    · obtain ⟨slot, found⟩ := List.mem_iff_getElem?.mp mem
      exact (block_pool inv at_i a small found).2
    · have empty : (bs i).holdings.lots a = [] :=
        ((inv.shard i raw at_i).represents.1 a (by
          have := (inv.shard i raw at_i).opened; simp only [alloc.vec.Vec.length] at this; omega)).2
      simp [empty] at mem
  -- a pool's entry lies in its shard only
  have off : ∀ (i : Fin shards.length) (p : ℕ), p / 8 ≠ i →
      ((bs i).holdings.sum fun _ _ blk => if blk.security = p then blk.owners.weightOf o else 0) = 0 := by
    intro i p ne
    obtain ⟨raw, at_i⟩ := shard_at i i.isLt
    unfold Holdings.sum
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases small : a.val < 3
    · refine (slotsSum_congr _ (fun _ _ => 0) 0 _ fun slot blk mem => ?_).trans (slotsSum_zero _ _)
      obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp mem
      have := (block_pool inv at_i a small found).1
      simp only
      by_cases e : blk.security = p
      · exact absurd (by rw [← e]; exact this) ne
      · simp [e]
    · have empty : (bs i).holdings.lots a = [] :=
        ((inv.shard i raw at_i).represents.1 a (by
          have := (inv.shard i raw at_i).opened; simp only [alloc.vec.Vec.length] at this; omega)).2
      simp [empty, Holdings.slotsSum]
  unfold sleeveUnits
  simp only [by_pool]
  rw [Finset.sum_comm, ← Finset.sum_range (fun p => sharesIn (poolEntry bs p o))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have routed : p / 8 < shards.length := inv.routed p (Finset.mem_range.mp hp)
  obtain ⟨raw, at_p⟩ := shard_at _ routed
  rw [poolEntry, entry_shares (inv.shard _ raw at_p) p o]
  symm
  exact Finset.sum_eq_single (⟨p / 8, routed⟩ : Fin shards.length)
    (fun i _ ne => off i p fun e => ne (Fin.ext e.symm)) (fun h => absurd (Finset.mem_univ _) h)

theorem slotsSum_add {P S : Type} (f g : ℕ → Block P S → ℕ) (first : ℕ) (l : List (Option (Block P S))) :
    Holdings.slotsSum (fun s b => f s b + g s b) first l = Holdings.slotsSum f first l + Holdings.slotsSum g first l := by
  induction l generalizing first with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp [Holdings.slotsSum, ih]
    omega

theorem amountOf_two (es : List (ℕ × ℕ)) (two : ∀ x ∈ es, x.1 < 2) :
    (es.map (·.2)).sum = Ownership.amountOf 0 es + Ownership.amountOf 1 es := by
  induction es with
  | nil => simp [Ownership.amountOf_nil]
  | cons x rest ih =>
    have hx := two x (by simp)
    have := ih fun y m => two y (List.mem_cons_of_mem _ m)
    simp only [Ownership.amountOf_cons, List.map_cons, List.sum_cons]
    have : x.1 = 0 ∨ x.1 = 1 := by omega
    rcases this with h | h
    · simp [h]; omega
    · simp [h]; omega

/-- The units of both owners are the shares of every block. -/
theorem sleeveTotal_eq (inv : LotsInv index shards bs) :
    sleeveTotal bs shards.length = sleeveUnits bs shards.length 0 + sleeveUnits bs shards.length 1 := by
  unfold sleeveTotal sleeveUnits
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨raw, at_i⟩ : ∃ raw, shards.val[i.val]? = some raw := ⟨_, List.getElem?_eq_getElem i.isLt⟩
  have ok := inv.shard i raw at_i
  unfold Holdings.totalShares unitsIn Holdings.sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases small : a.val < 3
  · rw [← slotsSum_add]
    refine slotsSum_congr _ _ _ _ fun slot blk mem => ?_
    obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp mem
    exact amountOf_two _ (ok.blockOwned a small k blk found)
  · have empty : (bs i).holdings.lots a = [] :=
      (ok.represents.1 a (by have := ok.opened; simp only [alloc.vec.Vec.length] at this; omega)).2
    simp [empty, Holdings.slotsSum]

/-! ## Reading the sleeve -/

theorem total_units_le (inv : LotsInv index shards bs) :
    sleeveTotal bs shards.length ≤ top := by
  rw [sleeveTotal_eq inv, ← totals_units inv 0 (by omega), ← totals_units inv 1 (by omega)]
  have := inv.fits.1
  simp only [top]
  scalar_tac

theorem get2 {α : Type} [Inhabited α] (a : Array α 2#usize) (i : ℕ) (h : i < 2) :
    a.val[i]! = a.val[i]'(by simp [a.property, h]) :=
  getElem!_pos a.val i (by simp [a.property, h])

/-- The units of both owners, as the books hold them. -/
theorem total_units_spec (inv : LotsInv index shards bs) :
    books.lots.total_units index ⦃ t => t.val = sleeveTotal bs shards.length ⦄ := by
  have h0 := totals_units inv 0 (by omega)
  have h1 := totals_units inv 1 (by omega)
  have fits := inv.fits.1
  have eq := sleeveTotal_eq inv
  rw [get2 index.totals 0 (by omega)] at h0 fits
  rw [get2 index.totals 1 (by omega)] at h1 fits
  unfold books.lots.total_units
  step with Array.index_usize_spec index.totals 0#usize (by simp) as ⟨e0, he0, q0⟩
  step with Array.index_usize_spec index.totals 1#usize (by simp) as ⟨e1, he1, q1⟩
  rw [← q0] at h0 fits
  rw [← q1] at h1 fits
  simp only at h0 h1 fits
  step as ⟨t, ht⟩
  · scalar_tac

/-- The units each owner holds, as the books hold them. -/
theorem owned_spec (inv : LotsInv index shards bs) :
    books.lots.owned index ⦃ r => ∀ o, o < 2 → (r.val[o]!).val = sleeveUnits bs shards.length o ⦄ := by
  have h0 := totals_units inv 0 (by omega)
  have h1 := totals_units inv 1 (by omega)
  rw [get2 index.totals 0 (by omega)] at h0
  rw [get2 index.totals 1 (by omega)] at h1
  unfold books.lots.owned
  step with Array.index_usize_spec index.totals 0#usize (by simp) as ⟨e0, he0, q0⟩
  step with Array.index_usize_spec index.totals 1#usize (by simp) as ⟨e1, he1, q1⟩
  rw [← q0] at h0
  rw [← q1] at h1
  simp only at h0 h1
  intro o ho
  have : (Array.make 2#usize [e0, e1] (by simp)).val = [e0, e1] := rfl
  rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl <;> simp [this, h0, h1]

/-- What selling every unit pays, from the totals: the worth of the sleeve's units, or the
largest amount when the product does not fit (`LotsContract.worth`). -/
theorem worth_spec (inv : LotsInv index shards bs) (quote : U64) :
    books.lots.worth index quote ⦃ w => w.val = lotsWorth (sleeveTotal bs shards.length) quote.val ⦄ := by
  unfold books.lots.worth
  step with total_units_spec inv as ⟨u, hu⟩
  step with Merrillfront.Simulator.Ledger.worth_spec u quote as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    simp [WP.spec_ok, lotsWorth, ← hu, ← ho, top, U64.rMax]
  | some c =>
    simp only [Option.map_some] at ho
    simp [WP.spec_ok, lotsWorth, ← hu, ← ho]

/-! ## Where a new lot goes -/

/-- If a lot sells before a later ticket it sells before every earlier one. -/
theorem sorted_prefix {l : List (books.lots.Ticket books.lots.Scheduling)} (sorted : TicketsSorted l)
    (key : books.postings.LotKey) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (lt : i < j)
    (later : SellsBefore key (lotKeyOf l[j].metadata)) : SellsBefore key (lotKeyOf l[i].metadata) := by
  have := List.pairwise_iff_getElem.mp sorted i j hi hj lt
  exact sellsBefore_trans later this

theorem insertion_point_spec (list : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling))
    (key : books.postings.LotKey) (sorted : TicketsSorted list.val) :
    books.lots.insertion_point list key ⦃ k => PartitionPoint list.val key k.val ⦄ := by
  unfold books.lots.insertion_point books.lots.insertion_point_loop
  apply loop.spec_decr_nat (measure := fun (lo, hi) => hi.val - lo.val)
    (inv := fun (lo, hi) => lo.val ≤ hi.val ∧ hi.val ≤ list.val.length ∧
      (∀ i (h : i < list.val.length), i < lo.val → SellsBefore key (lotKeyOf list.val[i].metadata)) ∧
      (∀ i (h : i < list.val.length), hi.val ≤ i → ¬ SellsBefore key (lotKeyOf list.val[i].metadata)))
  · rintro ⟨lo, hi⟩ ⟨le, bound, before, after⟩
    dsimp only
    unfold books.lots.insertion_point_loop.body
    split
    · rename_i lt
      step as ⟨d, hd⟩
      step as ⟨h2, hh2⟩
      step as ⟨mid, hmid⟩
      have hmid_lt : mid.val < hi.val := by scalar_tac
      have inb : mid.val < list.val.length := by omega
      step with alloc.vec.Vec.index_usize_spec _ _ inb as ⟨t, ht⟩
      have key_eq : t.metadata.key = .ok (lotKeyOf t.metadata) := rfl
      rw [key_eq, bind_ok]
      step with Merrillfront.Simulator.Ledger.sells_before_spec key (lotKeyOf t.metadata) as ⟨b, hb⟩
      have at_mid : lotKeyOf t.metadata = lotKeyOf (list.val[mid.val]'inb).metadata := by rw [ht]
      cases b with
      | true =>
        have P : SellsBefore key (lotKeyOf (list.val[mid.val]'inb).metadata) := at_mid ▸ hb.mp rfl
        simp only [↓reduceIte]
        step as ⟨lo1, hlo1⟩
        refine ⟨by scalar_tac, by scalar_tac, fun i hi' ilt => ?_, after, by scalar_tac⟩
        by_cases e : i = mid.val
        · subst e; exact P
        · by_cases small : i < lo.val
          · exact before i hi' small
          · exact sorted_prefix sorted key hi' inb (by omega) P
      | false =>
        have P : ¬ SellsBefore key (lotKeyOf (list.val[mid.val]'inb).metadata) := fun h => by
          have := hb.mpr (at_mid ▸ h); simp at this
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨by scalar_tac, by scalar_tac, before, fun i hi' ile => ?_, by scalar_tac⟩
        by_cases e : i = mid.val
        · subst e; exact P
        · intro h
          exact P (sorted_prefix sorted key inb hi' (by omega) h)
    · rename_i nlt
      simp only [WP.spec_ok]
      have eq : lo.val = hi.val := by scalar_tac
      refine ⟨by omega, before, fun i hi' ile => after i hi' (by omega)⟩
  · refine ⟨by scalar_tac, le_rfl, fun i hi' h => by simp at h, fun i hi' h => by simp [alloc.vec.Vec.len] at h; omega⟩

/-! ## Refreshing a pool -/

theorem getElem!_set {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (a : α) (h : j < l.length) :
    (l.set i a)[j]! = if i = j then a else l[j]! := by
  rw [getElem!_pos (l.set i a) j (by simpa using h), getElem!_pos l j h, List.getElem_set]

/-- One owner's refresh: the new cached entry is what the books hold, and the total moves by the
difference, to the sum over the pools of the books' entries. -/
theorem refresh_one (shards : Slice books.Books) (bs bs0 : ℕ → RustSpecBooks 2 W) (pool owner : Usize)
    (n : ℕ) (inside : pool.val < n) (routed : pool.val / 8 < shards.length)
    (ok : ∀ i raw, shards.val[i]? = some raw → ShardOk raw (bs i))
    (same : ∀ p, p ≠ pool.val → poolEntry bs p owner.val = poolEntry bs0 p owner.val)
    (total cached : U64 × U64)
    (cachedEq : cached.1.val = sharesIn (poolEntry bs0 pool.val owner.val) ∧
      cached.2.val = basisIn (poolEntry bs0 pool.val owner.val))
    (totalEq : total.1.val = ∑ p : Fin n, sharesIn (poolEntry bs0 p owner.val) ∧
      total.2.val = ∑ p : Fin n, basisIn (poolEntry bs0 p owner.val))
    (fitsU : ∑ p : Fin n, sharesIn (poolEntry bs p owner.val) ≤ U64.max)
    (fitsC : ∑ p : Fin n, basisIn (poolEntry bs p owner.val) ≤ U64.max) :
    books.lots.refresh_pool_entry poolBook shards total cached pool owner ⦃ out =>
      out.2.1.val = sharesIn (poolEntry bs pool.val owner.val) ∧
      out.2.2.val = basisIn (poolEntry bs pool.val owner.val) ∧
      out.1.1.val = ∑ p : Fin n, sharesIn (poolEntry bs p owner.val) ∧
      out.1.2.val = ∑ p : Fin n, basisIn (poolEntry bs p owner.val) ⦄ := by
  obtain ⟨raw, at_i⟩ : ∃ raw, shards.val[pool.val / 8]? = some raw := ⟨_, List.getElem?_eq_getElem routed⟩
  have rep := (ok _ raw at_i).represents
  have fits : pool.val / 8 < 2 ^ UScalarTy.Usize.numBits := by
    have := shards.length_ineq
    scalar_tac
  let i := Usize.ofNatCore (pool.val / 8) fits
  have iEq : i.val = pool.val / 8 := by simp [i]
  have bound : i.val < shards.length := iEq.symm ▸ routed
  have getRaw : shards.val[i.val] = raw := by
    have h1 : shards.val[i.val]? = some raw := by rw [iEq]; exact at_i
    exact Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans h1)
  have q : ∀ (f : Option Lot → ℕ), Function.update (fun k : Fin n => f (poolEntry bs0 k owner.val))
      ⟨pool.val, inside⟩ (f ((((bs (pool.val / 8)).records 1 owner.val).get (.pool pool.val)))) =
      fun k : Fin n => f (poolEntry bs k owner.val) := by
    intro f
    funext k
    by_cases e : k = ⟨pool.val, inside⟩
    · subst e; simp [poolEntry]
    · have : k.val ≠ pool.val := fun h => e (Fin.ext h)
      simp [Function.update_of_ne e, same k.val this]
  have := refresh_pool_entry_spec (W := W) shards pool owner i inside iEq bound (bs (pool.val / 8))
    (by rw [getRaw]; exact rep) total cached (fun k => sharesIn (poolEntry bs0 k owner.val))
    (fun k => basisIn (poolEntry bs0 k owner.val)) cachedEq totalEq
  have qs := q sharesIn
  have qc := q basisIn
  have h := this (by rw [qs]; exact fitsU) (by rw [qc]; exact fitsC)
  refine WP.spec_mono h fun out ⟨a, b, c, d⟩ => ⟨?_, ?_, ?_, ?_⟩
  · simpa [poolEntry] using a
  · simpa [poolEntry] using b
  · rw [qs] at c; exact c
  · rw [qc] at d; exact d

theorem refresh_spec (index : books.lots.Index) (shards : Slice books.Books)
    (bs bs0 : ℕ → RustSpecBooks 2 W) (pool : Usize)
    (old : CacheOk index bs0) (ok : ∀ i raw, shards.val[i]? = some raw → ShardOk raw (bs i))
    (routed : ∀ p, p < index.pools.val.length → p / 8 < shards.length)
    (inside : pool.val < index.pools.val.length)
    (same : ∀ p o, p ≠ pool.val → poolEntry bs p o = poolEntry bs0 p o)
    (fitsU : ∀ o, o < 2 → ∑ p : Fin index.pools.val.length, sharesIn (poolEntry bs p o) ≤ U64.max)
    (fitsC : ∀ o, o < 2 → ∑ p : Fin index.pools.val.length, basisIn (poolEntry bs p o) ≤ U64.max) :
    books.lots.refresh poolBook index shards pool ⦃ out =>
      out.lots = index.lots ∧ out.purchase_pool = index.purchase_pool ∧ out.received = index.received ∧
        out.pools.val.length = index.pools.val.length ∧ CacheOk out bs ⦄ := by
  have n2 : index.totals.val.length = 2 := by simp
  unfold books.lots.refresh books.lots.refresh_totals
  step as ⟨a, back1, ha, hback1⟩
  step as ⟨pp, hp, hback⟩
  obtain ⟨p, back⟩ := pp
  dsimp only at hp hback ⊢
  have a2 : a.val.length = 2 := by simp
  step as ⟨pp1, hp1, hback2⟩
  obtain ⟨p1, back2⟩ := pp1
  dsimp only at hp1 hback2 ⊢
  obtain ⟨t0, t1, tv⟩ := List.length_eq_two.mp n2
  obtain ⟨a0, a1, av⟩ := List.length_eq_two.mp a2
  have pool_get : index.pools.val[pool.val]! = a := by
    rw [getElem!_pos index.pools.val pool.val inside]; exact ha.symm
  have sameE : ∀ o, ∀ p, p ≠ pool.val → poolEntry bs p o = poolEntry bs0 p o := fun o p h => same p o h
  -- owner 0
  have c0 := old.entries pool.val 0 inside (by omega)
  rw [pool_get, getElem!_pos a.val 0 (by omega), ← hp1] at c0
  have u0 := old.units 0 (by omega)
  have k0 := old.cost 0 (by omega)
  rw [getElem!_pos index.totals.val 0 (by omega), ← hp] at u0 k0
  step with refresh_one shards bs bs0 pool 0#usize index.pools.val.length inside (routed _ inside) ok
    (sameE 0) p p1 c0 ⟨u0, k0⟩ (fitsU 0 (by omega)) (fitsC 0 (by omega)) as ⟨pq, e1, e2, e3, e4⟩
  obtain ⟨p2, p3⟩ := pq
  dsimp only at e1 e2 e3 e4 ⊢
  step as ⟨pp4, hp4, hback3⟩
  obtain ⟨p4, back3⟩ := pp4
  dsimp only at hp4 hback3 ⊢
  step as ⟨pp5, hp5, hback5⟩
  obtain ⟨p5, back5⟩ := pp5
  dsimp only at hp5 hback5 ⊢
  have bv : (back p2).val = [p2, t1] := by simp [hback, tv, Std.Array.set]
  have a1v : (back2 p3).val = [p3, a1] := by
    simp [hback2, Std.Array.set, av]
  have hp4' : p4 = t1 := by rw [hp4]; simp [bv]
  have hp5' : p5 = a1 := by rw [hp5]; simp [a1v]
  have c1 := old.entries pool.val 1 inside (by omega)
  rw [pool_get] at c1
  simp only [av] at c1
  simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at c1
  have u1 := old.units 1 (by omega)
  have k1 := old.cost 1 (by omega)
  simp only [tv] at u1 k1
  simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at u1 k1
  rw [hp4', hp5']
  step with refresh_one shards bs bs0 pool 1#usize index.pools.val.length inside (routed _ inside) ok
    (sameE 1) t1 a1 c1 ⟨u1, k1⟩ (fitsU 1 (by omega)) (fitsC 1 (by omega)) as ⟨pq2, f1, f2, f3, f4⟩
  obtain ⟨p6, p7⟩ := pq2
  dsimp only at f1 f2 f3 f4 ⊢
  have tot' : (back3 p6).val = [p2, p6] := by simp [hback3, Std.Array.set, bv]
  have row' : (back5 p7).val = [p3, p7] := by simp [hback5, Std.Array.set, a1v]
  have pools' : (back1 (back5 p7)).val = index.pools.val.set pool.val (back5 p7) := by
    simp [hback1, alloc.vec.Vec.set]
  have len' : (back1 (back5 p7)).val.length = index.pools.val.length := by simp [pools']
  have conv : ∀ f : ℕ → ℕ, ∑ p : Fin (back1 (back5 p7)).val.length, f p =
      ∑ p : Fin index.pools.val.length, f p := by
    intro f; rw [← Finset.sum_range, ← Finset.sum_range, len']
  refine WP.spec_bind (m := Result.ok (back5 p7, back3 p6)) (Pₘ := fun r => r = (back5 p7, back3 p6))
    ((WP.spec_ok _).mpr rfl) ?_
  rintro ⟨r1, r2⟩ hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
  refine (WP.spec_ok _).mpr ?_
  refine ⟨rfl, rfl, rfl, len', ?_, ?_, ?_⟩
  · intro q o hq ho
    dsimp only at hq ⊢
    rw [len'] at hq
    rw [pools', getElem!_set _ _ _ _ hq]
    by_cases e : pool.val = q
    · subst e
      simp only [↓reduceIte, row']
      rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl
      · simpa using ⟨e1, e2⟩
      · simpa using ⟨f1, f2⟩
    · simp only [e, ↓reduceIte]
      have := old.entries q o hq ho
      rwa [sameE o q (Ne.symm e)]
  · intro o ho
    dsimp only
    rw [conv (fun p => sharesIn (poolEntry bs p o)), tot']
    rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl
    · simpa using e3
    · simpa using f3
  · intro o ho
    dsimp only
    rw [conv (fun p => basisIn (poolEntry bs p o)), tot']
    rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl
    · simpa using e4
    · simpa using f4

/-! ## What a receipt does to the books -/

/-- The specification books after an acquisition with no cash paid: the block joins the account's
slots, nothing else of the holdings moves, the pools are as they were, and each owner's part
enters their records. -/
theorem acquire_books (b : RustSpecBooks 2 W) (a : Acct) (sec : ℕ) (acquired : Date) (q : ℕ)
    (cost : Fin 2 → ℕ) (pos : 0 < q) (b' : RustSpecBooks 2 W) (changes : Fin 2 → ℕ → Change)
    (h : b.acquire a sec acquired q 0 cost = some (b', changes)) :
    b'.holdings = { b.holdings with
      lots := Function.update b.holdings.lots a (b.holdings.lots a ++ [some (b.holdings.block a sec acquired q pos)]) } ∧
    b'.pools = b.pools ∧
    b'.records = Books.enter b.records (b.keyOf a (b.holdings.lots a).length sec)
      (b.holdings.block a sec acquired q pos).owners.weightOf
      (fun j member => (b.holdings.block a sec acquired q pos).owners.partOf (cost j) member) := by
  obtain ⟨after, bought⟩ := Option.isSome_iff_exists.mp
    ((b.holdings.acquire_isSome a sec acquired q 0).mpr ⟨pos, Nat.zero_le _⟩)
  obtain ⟨b'', ch, acc, hold, pools, records⟩ := acquire_fields b a sec acquired q 0 cost pos after bought
  rw [h] at acc
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj acc)
  obtain ⟨pos', paidFor, withdrawn, after_eq⟩ := Holdings.acquire_accepted _ _ _ _ _ _ _ bought
  obtain ⟨-, paidFor_eq⟩ := Holdings.withdraw_accepted _ _ _ _ withdrawn
  refine ⟨?_, pools, records⟩
  rw [hold, after_eq, paidFor_eq]
  simp [Holdings.addBlock]

section Enter

variable {J P K : Type} [DecidableEq K]

/-- A person's record under any other key is as it was. -/
theorem get_enter_ne (records : J → P → Record K) (key : J → K) (count : P → ℕ) (cost : J → P → ℕ)
    (j : J) (m : P) (k : K) (ne : k ≠ key j) :
    (Books.enter records key count cost j m).get k = (records j m).get k := by
  unfold Books.enter
  split
  · simp [Record.put, Record.get_set, ne]
  · rfl

/-- Under the key it enters, a record holds the shares that entered. -/
theorem sharesIn_enter (records : J → P → Record K) (key : J → K) (count : P → ℕ) (cost : J → P → ℕ)
    (j : J) (m : P) :
    sharesIn ((Books.enter records key count cost j m).get (key j)) =
      sharesIn ((records j m).get (key j)) + count m := by
  have := Books.sharesAt_enter records key count cost j m (key j)
  simpa [Record.sharesAt] using this

/-- And the cost that entered, if any shares did. -/
theorem basisIn_enter (records : J → P → Record K) (key : J → K) (count : P → ℕ) (cost : J → P → ℕ)
    (j : J) (m : P) :
    basisIn ((Books.enter records key count cost j m).get (key j)) =
      basisIn ((records j m).get (key j)) + if 0 < count m then cost j m else 0 := by
  unfold Books.enter
  split
  · rename_i pos
    simp only [Record.put, Record.get_set, ↓reduceIte]
    cases (records j m).get (key j) <;> simp [basisIn, Lot.add]
  · rename_i pos
    simp

end Enter

/-- Every day is a date's. -/
theorem exists_date (n : ℕ) : ∃ d : Date, d.days = n := by
  obtain ⟨d, hd⟩ := (Date.days_bijective).2 n
  exact ⟨d, hd⟩

/-! ## How many entries a record has -/

theorem exists_of_slotsSum_pos {P S : Type} (f : ℕ → Block P S → ℕ) (first : ℕ) (l : List (Option (Block P S)))
    (pos : 0 < Holdings.slotsSum f first l) :
    ∃ i, ∃ h : i < l.length, ∃ blk, l[i] = some blk ∧ 0 < f (first + i) blk := by
  induction l generalizing first with
  | nil => simp [Holdings.slotsSum] at pos
  | cons x rest ih =>
    simp only [Holdings.slotsSum] at pos
    cases x with
    | none =>
      obtain ⟨i, h, blk, found, p⟩ := ih (first + 1) (by simpa using pos)
      exact ⟨i + 1, by simpa using h, blk, by simpa using found, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using p⟩
    | some blk =>
      by_cases here : 0 < f first blk
      · exact ⟨0, by simp, blk, rfl, by simpa using here⟩
      · have : Holdings.slotsSum f (first + 1) rest > 0 := by simp at pos; omega
        obtain ⟨i, h, blk', found, p⟩ := ih (first + 1) this
        exact ⟨i + 1, by simpa using h, blk', by simpa using found, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using p⟩

theorem find_of_mem {K : Type} [DecidableEq K] (entries : List (K × Lot)) (once : (entries.map (·.1)).Nodup)
    (k : K) (lot : Lot) (mem : (k, lot) ∈ entries) : Record.find k entries = some lot := by
  induction entries with
  | nil => simp at mem
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at once
    simp only [Record.find]
    by_cases same : e.1 = k
    · simp only [same, ↓reduceIte]
      rcases List.mem_cons.mp mem with h | h
      · rw [← h]
      · exact absurd (List.mem_map.mpr ⟨_, h, rfl⟩) (same ▸ once.1)
    · simp only [same, ↓reduceIte]
      rcases List.mem_cons.mp mem with h | h
      · exact absurd (by rw [← h]) same
      · exact ih once.2 h

/-- A record has no more entries than its books have blocks: each entry's key is the key of some
block of the books. -/
theorem entries_le_blocks (b : RustSpecBooks 2 W) (j : Fin 2) (m : ℕ) :
    (b.records j m).entries.length ≤ ∑ a : Acct, (b.holdings.lots a).length := by
  classical
  let ψ : (Σ a : Acct, Fin (b.holdings.lots a).length) → Key Acct ℕ := fun x =>
    match (b.holdings.lots x.1)[x.2] with
    | some blk => Key.of (b.pools j) b.holdings.wrapper x.1 x.2 blk.security
    | none => .lot x.1 x.2
  have sub : ((b.records j m).entries.map (·.1)).toFinset ⊆ Finset.univ.image ψ := by
    intro k hk
    obtain ⟨⟨k', lot⟩, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    have get : (b.records j m).get k' = some lot := find_of_mem _ (b.records j m).once k' lot mem
    have shares : 0 < (b.records j m).sharesAt k' := by simp [Record.sharesAt, get, sharesIn, lot.held]
    rw [b.agrees] at shares
    unfold Holdings.sharesUnder Holdings.sum at shares
    obtain ⟨a, -, pa⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp shares)
    obtain ⟨i, hi, blk, found, p⟩ := exists_of_slotsSum_pos _ _ _ (Nat.pos_iff_ne_zero.mpr pa)
    simp only [Holdings.under, Nat.zero_add] at p
    have key : Key.of (b.pools j) b.holdings.wrapper a i blk.security = k' := by
      by_contra ne; simp [ne] at p
    refine Finset.mem_image.mpr ⟨⟨a, ⟨i, hi⟩⟩, Finset.mem_univ _, ?_⟩
    simp only [ψ]
    rw [show (b.holdings.lots a)[(⟨i, hi⟩ : Fin (b.holdings.lots a).length)] = some blk from found]
    exact key
  calc (b.records j m).entries.length = ((b.records j m).entries.map (·.1)).toFinset.card := by
        rw [List.toFinset_card_of_nodup (b.records j m).once]; simp
    _ ≤ (Finset.univ.image ψ).card := Finset.card_le_card sub
    _ ≤ (Finset.univ : Finset (Σ a : Acct, Fin (b.holdings.lots a).length)).card := Finset.card_image_le
    _ = ∑ a : Acct, (b.holdings.lots a).length := by simp

/-! ## The room a receipt needs -/

theorem slotsSum_lt {P S : Type} (f : ℕ → Block P S → ℕ) (first : ℕ) (l : List (Option (Block P S)))
    (h : ∀ s blk, first ≤ s → s < first + l.length → f s blk = 0) : Holdings.slotsSum f first l = 0 := by
  induction l generalizing first with
  | nil => rfl
  | cons x rest ih =>
    simp only [Holdings.slotsSum]
    have tail : Holdings.slotsSum f (first + 1) rest = 0 :=
      ih (first + 1) fun s blk h1 h2 => h s blk (by omega) (by simp at h2 ⊢; omega)
    rw [tail]
    cases x with
    | none => rfl
    | some blk => simpa using h first blk le_rfl (by simp)

/-- The US record holds nothing under the lot a new block is about to take: its key is new. -/
theorem sharesIn_fresh {raw : books.Books} {b : RustSpecBooks 2 W} (ok : ShardOk raw b) (a : Acct)
    (small : a.val < 3) (m : ℕ) :
    sharesIn ((b.records 0 m).get (.lot a (b.holdings.lots a).length)) = 0 := by
  have agrees := b.agrees 0 m (.lot a (b.holdings.lots a).length)
  have lhs : sharesIn ((b.records 0 m).get (.lot a (b.holdings.lots a).length)) =
      (b.records 0 m).sharesAt (.lot a (b.holdings.lots a).length) := rfl
  rw [lhs, agrees]
  unfold Holdings.sharesUnder Holdings.sum
  refine Finset.sum_eq_zero fun a' _ => ?_
  by_cases small' : a'.val < 3
  · refine slotsSum_lt _ _ _ fun s blk _ hs => ?_
    simp only [Holdings.under, Key.of, ok.lotKeyed a' small']
    by_cases e : a' = a
    · subst e; simp only [zero_add] at hs
      simp [Nat.ne_of_lt hs]
    · simp [e]
  · have empty : b.holdings.lots a' = [] :=
      (ok.represents.1 a' (by have := ok.opened; simp only [alloc.vec.Vec.length] at this; omega)).2
    simp [empty, Holdings.slotsSum]

theorem basisIn_zero_of_sharesIn {o : Option Lot} (h : sharesIn o = 0) : basisIn o = 0 := by
  cases o with
  | none => rfl
  | some l => exact absurd h (by simpa [sharesIn] using Nat.pos_iff_ne_zero.mp l.held)

/-- A member who owns no block holds nothing under a pool. -/
theorem sharesIn_stranger {raw : books.Books} {b : RustSpecBooks 2 W} (ok : ShardOk raw b) (p m : ℕ)
    (stranger : 2 ≤ m) : sharesIn ((b.records 1 m).get (.pool p)) = 0 := by
  rw [entry_shares ok p m]
  unfold Holdings.sum
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases small : a.val < 3
  · refine (slotsSum_congr _ (fun _ _ => 0) 0 _ fun slot blk mem => ?_).trans (slotsSum_zero _ _)
    obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp mem
    have owners := ok.blockOwned a small k blk found
    have : blk.owners.weightOf m = 0 := by
      unfold Ownership.weightOf Ownership.amountOf
      rw [List.filter_eq_nil_iff.mpr (fun x hx => by
        have := owners x hx
        simp only [decide_eq_true_eq]; omega)]
      simp
    simp [this]
  · have empty : b.holdings.lots a = [] :=
      (ok.represents.1 a (by have := ok.opened; simp only [alloc.vec.Vec.length] at this; omega)).2
    simp [empty, Holdings.slotsSum]

/-- **The room a receipt needs, from the guards and the invariant.** For a new block of `q` shares
and Canadian cost `cost 1` in `holding` of the shard of `pool`:

* the account has room for another slot, and no record has `usize::MAX` entries: from the count of
  lots received (`slots`) and `received < usize::MAX`, which no guard of `receive` ensures;
* the US entry, keyed by the lot, is new, so it has room (`lotKeyed`);
* the Canadian pool entry has room for the shares by `fits` on the units, and for the cost by
  `fits` on the Canadian cost. -/
theorem receipt_rooms (inv : LotsInv index shards bs) {raw : books.Books} {holding pool : Usize}
    (at_i : shards.val[pool.val / 8]? = some raw) (hold : holding.val < 3)
    (inside : pool.val < index.pools.val.length) (room : index.received.val < Usize.max)
    (q : ℕ) (cost : Fin 2 → ℕ) (qle : q ≤ U64.max) (c0 : cost 0 ≤ U64.max) (c1 : cost 1 ≤ U64.max)
    (fitU : (index.totals.val[0]!).1.val + (index.totals.val[1]!).1.val + q ≤ U64.max)
    (fitC : (index.totals.val[0]!).2.val + (index.totals.val[1]!).2.val + cost 1 ≤ U64.max) :
    ((bs (pool.val / 8)).holdings.lots (Acct.of holding)).length < Usize.max ∧
    ∀ (j : Fin 2) (m : ℕ), ((bs (pool.val / 8)).records j m).Room
      ((bs (pool.val / 8)).keyOf (Acct.of holding) ((bs (pool.val / 8)).holdings.lots (Acct.of holding)).length
        pool.val j) q (cost j) := by
  have ok := inv.shard _ raw at_i
  have small : (Acct.of holding).val < 3 := by simpa [Acct.of] using hold
  have blocks : ∑ a : Acct, ((bs (pool.val / 8)).holdings.lots a).length < Usize.max :=
    lt_of_le_of_lt (inv.slots _ raw at_i) room
  refine ⟨lt_of_le_of_lt (Finset.single_le_sum (f := fun a : Acct => ((bs (pool.val / 8)).holdings.lots a).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Acct.of holding))) blocks,
    Fin.forall_fin_two.mpr ⟨fun m => ?_, fun m => ?_⟩⟩
  · have count := lt_of_le_of_lt (entries_le_blocks (bs (pool.val / 8)) 0 m) blocks
    simp only [Books.keyOf, Key.of, ok.lotKeyed _ small]
    have z := sharesIn_fresh ok (Acct.of holding) small m
    refine ⟨?_, ?_, count⟩
    · simp [z]; exact qle
    · simp [basisIn_zero_of_sharesIn z]; exact c0
  · have count := lt_of_le_of_lt (entries_le_blocks (bs (pool.val / 8)) 1 m) blocks
    simp only [Books.keyOf, Key.of, ok.pooled _ small, ↓reduceIte]
    by_cases stranger : 2 ≤ m
    · have z := sharesIn_stranger ok pool.val m stranger
      refine ⟨?_, ?_, count⟩
      · simp [z]; exact qle
      · simp [basisIn_zero_of_sharesIn z]; exact c1
    · have mlt : m < 2 := by omega
      have unit := inv.cache.units m mlt
      have costs := inv.cache.cost m mlt
      have le1 : sharesIn (poolEntry bs pool.val m) ≤ (index.totals.val[m]!).1.val := by
        rw [unit]
        exact Finset.single_le_sum (f := fun p : Fin index.pools.val.length => sharesIn (poolEntry bs p m))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨pool.val, inside⟩)
      have le2 : basisIn (poolEntry bs pool.val m) ≤ (index.totals.val[m]!).2.val := by
        rw [costs]
        exact Finset.single_le_sum (f := fun p : Fin index.pools.val.length => basisIn (poolEntry bs p m))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨pool.val, inside⟩)
      refine ⟨?_, ?_, count⟩
      · show sharesIn (poolEntry bs pool.val m) + q ≤ U64.max
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> omega
      · show basisIn (poolEntry bs pool.val m) + cost 1 ≤ U64.max
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> omega

/-! ## The shard after a receipt -/

theorem block_owners_small {b : RustSpecBooks 2 W} (a : Acct) (sec : ℕ) (acquired : Date) (q : ℕ) (pos : 0 < q)
    (small : ∀ x ∈ (b.holdings.holding a).ownership.owners, x.1 < 2) :
    ∀ x ∈ (b.holdings.block a sec acquired q pos).owners.owners, x.1 < 2 := by
  intro x hx
  have members := ((b.holdings.holding a).ownership.divide_whole q).1
  have : x.1 ∈ (b.holdings.holding a).ownership.members := by
    rw [← members]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.mp this
  rw [← e]; exact small y hy

/-- The shard stays as the code needs it after a receipt. -/
theorem shardOk_receipt {raw raw' : books.Books} {b closing : RustSpecBooks 2 W} (ok : ShardOk raw b)
    (a : Acct) (small : a.val < 3) (sec : ℕ) (acquired : Date) (q : ℕ) (pos : 0 < q)
    (cost : Fin 2 → ℕ) (changes : Fin 2 → ℕ → Change)
    (acq : b.acquire a sec acquired q 0 cost = some (closing, changes))
    (rep' : Represents 2 raw' closing) (len : raw'.accounts.length = raw.accounts.length) :
    ShardOk raw' closing := by
  obtain ⟨hold, pools, -⟩ := acquire_books b a sec acquired q cost pos closing changes acq
  have wrapper : closing.holdings.wrapper = b.holdings.wrapper := by rw [hold]
  have holding : closing.holdings.holding = b.holdings.holding := by rw [hold]
  have cash : closing.holdings.cash = b.holdings.cash := by rw [hold]
  have lots : closing.holdings.lots = Function.update b.holdings.lots a
      (b.holdings.lots a ++ [some (b.holdings.block a sec acquired q pos)]) := by rw [hold]
  refine ⟨rep', fun x => by rw [cash]; exact ok.cash x, by rw [len]; exact ok.opened, ?_, ?_, ?_, ?_⟩
  · intro a' h; rw [pools, wrapper]; exact ok.lotKeyed a' h
  · intro a' h; rw [pools, wrapper]; exact ok.pooled a' h
  · intro a' h; rw [holding]; exact ok.owned a' h
  · intro a' h slot blk found
    rw [lots] at found
    by_cases e : a' = a
    · subst e
      simp only [Function.update_self] at found
      rcases lt_or_ge slot (b.holdings.lots a').length with lt | ge
      · rw [List.getElem?_append_left lt] at found
        exact ok.blockOwned a' h slot blk found
      · rw [List.getElem?_append_right ge] at found
        by_cases s0 : slot - (b.holdings.lots a').length = 0
        · rw [s0] at found
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          exact block_owners_small a' sec acquired q pos (ok.owned a' h)
        · exfalso
          have : slot - (b.holdings.lots a').length = (slot - (b.holdings.lots a').length - 1) + 1 := by omega
          rw [this] at found
          simp at found
    · rw [Function.update_of_ne e] at found
      exact ok.blockOwned a' h slot blk found

/-! ## The list after a receipt -/

theorem insertIdx_eq_take_drop {α : Type} (l : List α) (i : ℕ) (h : i ≤ l.length) (x : α) :
    l.insertIdx i x = l.take i ++ x :: l.drop i := by
  induction l generalizing i with
  | nil => simp at h; subst h; simp
  | cons y rest ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.insertIdx_succ_cons, ih i (by simpa using h)]

theorem pairwise_insert {α : Type} (R : α → α → Prop) (l : List α) (i : ℕ) (hi : i ≤ l.length) (x : α)
    (hl : l.Pairwise R) (before : ∀ y ∈ l.take i, R y x) (after : ∀ y ∈ l.drop i, R x y) :
    (l.insertIdx i x).Pairwise R := by
  rw [insertIdx_eq_take_drop l i hi]
  have split := hl
  rw [← List.take_append_drop i l, List.pairwise_append] at split
  obtain ⟨hp, hq, cross⟩ := split
  refine List.pairwise_append.mpr ⟨hp, List.pairwise_cons.mpr ⟨after, hq⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact before a ha
  · exact cross a ha b hb

/-- The blocks of a shard after a receipt: the old ones where they were, and the new one in the
next slot of its account. -/
theorem lots_after_receipt {b closing : RustSpecBooks 2 W} {a : Acct} {sec : ℕ} {acquired : Date} {q : ℕ}
    {pos : 0 < q} {cost : Fin 2 → ℕ} {changes : Fin 2 → ℕ → Change}
    (acq : b.acquire a sec acquired q 0 cost = some (closing, changes)) (a' : Acct) (slot : ℕ) :
    (closing.holdings.lots a')[slot]? =
      if a' = a ∧ slot = (b.holdings.lots a).length then some (some (b.holdings.block a sec acquired q pos))
      else (b.holdings.lots a')[slot]? := by
  obtain ⟨hold, -, -⟩ := acquire_books b a sec acquired q cost pos closing changes acq
  have lots : closing.holdings.lots = Function.update b.holdings.lots a
      (b.holdings.lots a ++ [some (b.holdings.block a sec acquired q pos)]) := by rw [hold]
  rw [lots]
  by_cases e : a' = a
  · subst e
    simp only [Function.update_self, true_and]
    by_cases s : slot = (b.holdings.lots a').length
    · subst s; simp
    · simp only [s, ↓reduceIte]
      rcases lt_or_gt_of_ne s with lt | gt
      · rw [List.getElem?_append_left lt]
      · have ne : slot - (b.holdings.lots a').length ≠ 0 := by omega
        rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (show (b.holdings.lots a').length ≤ slot by omega)]
        simp [ne]
  · simp [e]

/-- The Canadian pool entries after a receipt: only the pool of the new block's security moves,
by the shares each owner takes and by the cost entered with them. -/
theorem entry_after_receipt {raw : books.Books} {b closing : RustSpecBooks 2 W} (ok : ShardOk raw b)
    (a : Acct) (small : a.val < 3) (sec : ℕ) (acquired : Date) (q : ℕ) (pos : 0 < q)
    (cost : Fin 2 → ℕ) (changes : Fin 2 → ℕ → Change)
    (acq : b.acquire a sec acquired q 0 cost = some (closing, changes)) (o : ℕ) :
    (∀ p, p ≠ sec → (closing.records 1 o).get (.pool p) = (b.records 1 o).get (.pool p)) ∧
    sharesIn ((closing.records 1 o).get (.pool sec)) =
      sharesIn ((b.records 1 o).get (.pool sec)) + (b.holdings.block a sec acquired q pos).owners.weightOf o ∧
    basisIn ((closing.records 1 o).get (.pool sec)) = basisIn ((b.records 1 o).get (.pool sec)) +
      if 0 < (b.holdings.block a sec acquired q pos).owners.weightOf o then
        (b.holdings.block a sec acquired q pos).owners.partOf (cost 1) o else 0 := by
  obtain ⟨-, -, records⟩ := acquire_books b a sec acquired q cost pos closing changes acq
  have hk : b.keyOf a (b.holdings.lots a).length sec 1 = .pool sec := by
    simp [Books.keyOf, Key.of, ok.pooled a small]
  rw [records]
  refine ⟨fun p ne => ?_, ?_, ?_⟩
  · refine get_enter_ne _ _ _ _ 1 o _ ?_
    rw [hk]; intro e; exact ne (Key.pool.inj e)
  · have := sharesIn_enter b.records (b.keyOf a (b.holdings.lots a).length sec)
      (b.holdings.block a sec acquired q pos).owners.weightOf
      (fun j member => (b.holdings.block a sec acquired q pos).owners.partOf (cost j) member) 1 o
    rwa [hk] at this
  · have := basisIn_enter b.records (b.keyOf a (b.holdings.lots a).length sec)
      (b.holdings.block a sec acquired q pos).owners.weightOf
      (fun j member => (b.holdings.block a sec acquired q pos).owners.partOf (cost j) member) 1 o
    rwa [hk] at this

/-- The two owners' parts of an amount are all of it, when only the two own. -/
theorem parts_two (o : Ownership ℕ) (small : ∀ x ∈ o.owners, x.1 < 2) (c : ℕ) :
    o.partOf c 0 + o.partOf c 1 = c := by
  have keys : ∀ x ∈ o.divide c, x.1 < 2 := by
    intro x hx
    have members := (o.divide_whole c).1
    have : x.1 ∈ o.members := by rw [← members]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp this
    rw [← e]; exact small y hy
  have := amountOf_two _ keys
  rw [(o.divide_whole c).2.2] at this
  exact this.symm

theorem weights_two (o : Ownership ℕ) (small : ∀ x ∈ o.owners, x.1 < 2) :
    o.weightOf 0 + o.weightOf 1 = o.total := by
  have := amountOf_two o.owners small
  simpa [Ownership.weightOf, Ownership.total] using this.symm

theorem sum_pool_shift (n pool : ℕ) (inside : pool < n) (f f' : ℕ → ℕ) (d : ℕ)
    (same : ∀ p, p ≠ pool → f' p = f p) (here : f' pool = f pool + d) :
    ∑ p : Fin n, f' p = ∑ p : Fin n, f p + d := by
  have : ∀ p : Fin n, f' p = f p + if p = (⟨pool, inside⟩ : Fin n) then d else 0 := by
    intro p
    by_cases e : p = (⟨pool, inside⟩ : Fin n)
    · subst e; simp [here]
    · have : p.val ≠ pool := fun h => e (Fin.ext h)
      simp [e, same _ this]
  simp only [this, Finset.sum_add_distrib]
  simp

/-! ## The invariant after a receipt -/

section Receipt

variable {index index1 : books.lots.Index} {shards shards' : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
  {holding pool : Usize} {raw raw' : books.Books} {closing : RustSpecBooks 2 W} {acquired : Date}
  {q : ℕ} {cost : Fin 2 → ℕ} {changes : Fin 2 → ℕ → Change}

theorem run_acquire {b closing : RustSpecBooks 2 W} {a : Acct} {sec : ℕ} {acquired : Date} {q : ℕ}
    {cost : Fin 2 → ℕ} {changes : Fin 2 → ℕ → Change}
    (h : b.acquire a sec acquired q 0 cost = some (closing, changes)) :
    b.run [.acquire a sec acquired q 0 cost] = some (closing, changes) := by
  simp [Books.run, Books.step, h]
  funext j member
  ext <;> simp

/-- The block a receipt makes: its weights add up to the shares and its parts to the cost. -/
theorem block_split {raw : books.Books} {b : RustSpecBooks 2 W} (ok : ShardOk raw b) (a : Acct)
    (small : a.val < 3) (sec : ℕ) (acquired : Date) (q : ℕ) (pos : 0 < q) (c : ℕ) :
    (b.holdings.block a sec acquired q pos).owners.weightOf 0 +
        (b.holdings.block a sec acquired q pos).owners.weightOf 1 = q ∧
      (b.holdings.block a sec acquired q pos).owners.partOf c 0 +
        (b.holdings.block a sec acquired q pos).owners.partOf c 1 = c := by
  have blkSmall := block_owners_small a sec acquired q pos (ok.owned a small)
  refine ⟨?_, parts_two _ blkSmall _⟩
  rw [weights_two _ blkSmall]
  exact Ownership.total_apportion _ q pos

/-- Pool entries of other pools do not move in a receipt. -/
theorem receipt_other {raw : books.Books} {b closing : RustSpecBooks 2 W} (ok : ShardOk raw b)
    (a : Acct) (small : a.val < 3) (sec : ℕ) (acquired : Date) (q : ℕ) (pos : 0 < q)
    (cost : Fin 2 → ℕ) (changes : Fin 2 → ℕ → Change)
    (acq : b.acquire a sec acquired q 0 cost = some (closing, changes)) (bs : ℕ → RustSpecBooks 2 W)
    (i : ℕ) (bi : bs i = b) (p o : ℕ) (ne : p ≠ sec) :
    poolEntry (Function.update bs i closing) p o = poolEntry bs p o := by
  have ent := entry_after_receipt ok a small sec acquired q pos cost changes acq
  unfold poolEntry
  by_cases e : p / 8 = i
  · rw [e, Function.update_self, bi]; exact (ent o).1 p ne
  · rw [Function.update_of_ne e]

theorem key_spec (s : books.lots.Scheduling) : books.lots.Scheduling.key s ⦃ k => k = lotKeyOf s ⦄ := by
  unfold books.lots.Scheduling.key
  simp [lotKeyOf]

theorem nodup_length_le (l : List ℕ) (r : ℕ) (nd : l.Nodup) (lt : ∀ x ∈ l, x < r) : l.length ≤ r := by
  have sub : l.toFinset ⊆ Finset.range r := fun x hx => Finset.mem_range.mpr (lt x (List.mem_toFinset.mp hx))
  have := Finset.card_le_card sub
  rwa [List.toFinset_card_of_nodup nd, Finset.card_range] at this

/-- The two owners' units and Canadian cost over all pools, after a receipt, before the cache is
refreshed: each rises by the block's weight and the cost it brings. -/
theorem receipt_sums (inv : LotsInv index shards bs) (at_i : shards.val[pool.val / 8]? = some raw)
    (hold : holding.val < 3) (inside : pool.val < index.pools.val.length) (pos : 0 < q)
    (acq : (bs (pool.val / 8)).acquire (Acct.of holding) pool.val acquired q 0 cost = some (closing, changes)) :
    ∀ o, o < 2 →
      (∑ p : Fin index.pools.val.length, sharesIn (poolEntry (Function.update bs (pool.val / 8) closing) p o) =
        (index.totals.val[o]!).1.val +
          ((bs (pool.val / 8)).holdings.block (Acct.of holding) pool.val acquired q pos).owners.weightOf o) ∧
      (∑ p : Fin index.pools.val.length, basisIn (poolEntry (Function.update bs (pool.val / 8) closing) p o) =
        (index.totals.val[o]!).2.val +
          if 0 < ((bs (pool.val / 8)).holdings.block (Acct.of holding) pool.val acquired q pos).owners.weightOf o then
            ((bs (pool.val / 8)).holdings.block (Acct.of holding) pool.val acquired q pos).owners.partOf (cost 1) o
          else 0) := by
  have ok := inv.shard _ raw at_i
  have small : (Acct.of holding).val < 3 := by simpa [Acct.of] using hold
  have ent := entry_after_receipt ok (Acct.of holding) small pool.val acquired q pos cost changes acq
  have poolEntry_other : ∀ p o, p ≠ pool.val →
      poolEntry (Function.update bs (pool.val / 8) closing) p o = poolEntry bs p o := by
    intro p o ne
    unfold poolEntry
    by_cases e : p / 8 = pool.val / 8
    · rw [e, Function.update_self]; exact (ent o).1 p ne
    · rw [Function.update_of_ne e]
  have here : ∀ o, poolEntry (Function.update bs (pool.val / 8) closing) pool.val o =
      (closing.records 1 o).get (.pool pool.val) := by
    intro o; unfold poolEntry; rw [Function.update_self]
  have oldEntry : ∀ o, poolEntry bs pool.val o = ((bs (pool.val / 8)).records 1 o).get (.pool pool.val) :=
    fun o => rfl
  intro o ho
  refine ⟨?_, ?_⟩
  · rw [inv.cache.units o ho]
    exact sum_pool_shift _ pool.val inside (fun p => sharesIn (poolEntry bs p o))
      (fun p => sharesIn (poolEntry (Function.update bs (pool.val / 8) closing) p o)) _
      (fun p ne => by rw [poolEntry_other p o ne])
      (by rw [here, oldEntry, (ent o).2.1])
  · rw [inv.cache.cost o ho]
    exact sum_pool_shift _ pool.val inside (fun p => basisIn (poolEntry bs p o))
      (fun p => basisIn (poolEntry (Function.update bs (pool.val / 8) closing) p o)) _
      (fun p ne => by rw [poolEntry_other p o ne])
      (by rw [here, oldEntry, (ent o).2.2])

/-- **The invariant holds after a receipt.** The shard of the pool took the one acquisition
(`closing`), the cache was refreshed (`cache1`, in `index1`), and a ticket for the new block was
inserted where the sale order puts it. -/
theorem receipt_inv (inv : LotsInv index shards bs)
    (at_i : shards.val[pool.val / 8]? = some raw)
    (hold : holding.val < 3) (inside : pool.val < index.pools.val.length)
    (pos : 0 < q)
    (acq : (bs (pool.val / 8)).acquire (Acct.of holding) pool.val acquired q 0 cost = some (closing, changes))
    (ok' : ShardOk raw' closing)
    (shardsEq : shards'.val = shards.val.set (pool.val / 8) raw')
    (i1pur : index1.purchase_pool = index.purchase_pool)
    (i1len : index1.pools.val.length = index.pools.val.length)
    (cache1 : CacheOk index1 (Function.update bs (pool.val / 8) closing))
    (fitU : (index.totals.val[0]!).1.val + (index.totals.val[1]!).1.val + q ≤ U64.max)
    (fitC : (index.totals.val[0]!).2.val + (index.totals.val[1]!).2.val + cost 1 ≤ U64.max)
    (t : books.lots.Ticket books.lots.Scheduling) (tHolding : t.holding = holding) (tPool : t.pool = pool)
    (tSlot : t.slot.val = ((bs (pool.val / 8)).holdings.lots (Acct.of holding)).length)
    (tEntered : t.metadata.entered = index.received)
    (lots' : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (at' : ℕ)
    (part : PartitionPoint index.lots.val (lotKeyOf t.metadata) at')
    (lotsEq : lots'.val = index.lots.val.insertIdx at' t) (received' : U64)
    (receivedEq : received'.val = index.received.val + 1) :
    LotsInv { index1 with lots := lots', received := received' } shards' (Function.update bs (pool.val / 8) closing) := by
  have atLen : (at_i : shards.val[pool.val / 8]? = some raw) → pool.val / 8 < shards.length :=
    fun h => (List.getElem?_eq_some_iff.mp h).1
  have iLt : pool.val / 8 < shards.length := atLen at_i
  have ok := inv.shard _ raw at_i
  have small : (Acct.of holding).val < 3 := by simpa [Acct.of] using hold
  have lenShards : shards'.length = shards.length := by
    simp [Slice.length, shardsEq]
  obtain ⟨holdingEq, poolsEq, -⟩ := acquire_books _ _ _ _ _ _ pos _ _ acq
  have lotsAfter := fun (a' : Acct) (slot : ℕ) => lots_after_receipt (pos := pos) acq a' slot
  have memLots : ∀ x, x ∈ lots'.val ↔ x = t ∨ x ∈ index.lots.val := by
    intro x
    rw [lotsEq]
    exact List.mem_insertIdx part.1
  -- pool entries after
  have ent := entry_after_receipt ok (Acct.of holding) small pool.val acquired q pos cost changes acq
  have poolEntry_other : ∀ p o, p ≠ pool.val →
      poolEntry (Function.update bs (pool.val / 8) closing) p o = poolEntry bs p o := by
    intro p o ne
    unfold poolEntry
    by_cases e : p / 8 = pool.val / 8
    · rw [e, Function.update_self]; exact (ent o).1 p ne
    · rw [Function.update_of_ne e]
  set i := pool.val / 8 with hi
  set bs' := Function.update bs i closing with hbs'
  set blk := (bs i).holdings.block (Acct.of holding) pool.val acquired q pos with hblk
  have blkSmall : ∀ x ∈ blk.owners.owners, x.1 < 2 := block_owners_small _ _ _ _ pos (ok.owned _ small)
  have countSum : blk.owners.weightOf 0 + blk.owners.weightOf 1 = q := by
    rw [weights_two _ blkSmall]
    exact Ownership.total_apportion _ q pos
  have partSum : blk.owners.partOf (cost 1) 0 + blk.owners.partOf (cost 1) 1 = cost 1 := parts_two _ blkSmall _
  have sumFin : ∀ {n m : ℕ} (h : n = m) (f : ℕ → ℕ), ∑ p : Fin n, f p = ∑ p : Fin m, f p := by
    intro n m h f; subst h; rfl
  have here : ∀ o, poolEntry bs' pool.val o = (closing.records 1 o).get (.pool pool.val) := by
    intro o; unfold poolEntry; rw [← hi, hbs', Function.update_self]
  have oldEntry : ∀ o, poolEntry bs pool.val o = ((bs i).records 1 o).get (.pool pool.val) := fun o => rfl
  have newU : ∀ o, o < 2 → (index1.totals.val[o]!).1.val = (index.totals.val[o]!).1.val + blk.owners.weightOf o := by
    intro o ho
    rw [cache1.units o ho, sumFin i1len (fun p => sharesIn (poolEntry bs' p o)), inv.cache.units o ho]
    exact sum_pool_shift _ pool.val inside (fun p => sharesIn (poolEntry bs p o))
      (fun p => sharesIn (poolEntry bs' p o)) (blk.owners.weightOf o)
      (fun p ne => by rw [poolEntry_other p o ne])
      (by rw [here, oldEntry, (ent o).2.1])
  have newC : ∀ o, o < 2 → (index1.totals.val[o]!).2.val = (index.totals.val[o]!).2.val +
      (if 0 < blk.owners.weightOf o then blk.owners.partOf (cost 1) o else 0) := by
    intro o ho
    rw [cache1.cost o ho, sumFin i1len (fun p => basisIn (poolEntry bs' p o)), inv.cache.cost o ho]
    exact sum_pool_shift _ pool.val inside (fun p => basisIn (poolEntry bs p o))
      (fun p => basisIn (poolEntry bs' p o)) (if 0 < blk.owners.weightOf o then blk.owners.partOf (cost 1) o else 0)
      (fun p ne => by rw [poolEntry_other p o ne])
      (by rw [here, oldEntry, (ent o).2.2])
  have shardsGet : ∀ j r, shards'.val[j]? = some r → (j = i ∧ r = raw') ∨ (j ≠ i ∧ shards.val[j]? = some r) := by
    intro j r h
    rw [shardsEq, List.getElem?_set] at h
    by_cases e : i = j
    · subst e; simp [iLt] at h; exact Or.inl ⟨rfl, h.symm⟩
    · simp only [e, ↓reduceIte] at h; exact Or.inr ⟨fun h' => e h'.symm, h⟩
  -- the shard `j` of the books after
  have bsNe : ∀ j, j ≠ i → bs' j = bs j := fun j ne => by rw [hbs', Function.update_of_ne ne]
  have bsI : bs' i = closing := by rw [hbs', Function.update_self]
  have oldKept : ∀ j (a' : Acct) (slot : ℕ) (b0 : Block ℕ ℕ),
      ((bs j).holdings.lots a')[slot]? = some (some b0) → ((bs' j).holdings.lots a')[slot]? = some (some b0) := by
    intro j a' slot b0 found
    by_cases e : j = i
    · rw [e] at found ⊢
      rw [bsI, lotsAfter a' slot]
      by_cases c : a' = Acct.of holding ∧ slot = ((bs i).holdings.lots (Acct.of holding)).length
      · obtain ⟨rfl, rfl⟩ := c
        rw [List.getElem?_eq_none (Nat.le_refl _)] at found
        cases found
      · simp only [c, ↓reduceIte]; exact found
    · rw [bsNe j e]; exact found
  have newBlock : ((bs' i).holdings.lots (Acct.of holding))[((bs i).holdings.lots (Acct.of holding)).length]? =
      some (some blk) := by
    rw [bsI, lotsAfter]; simp
  have tIn : t ∈ lots'.val := (memLots t).mpr (Or.inl rfl)
  have tPool_i : t.pool.val / 8 = i := by rw [tPool]
  -- an old ticket is not at the new address
  have fresh : ∀ y ∈ index.lots.val, y.holding.val ≠ t.holding.val ∨ y.slot.val ≠ t.slot.val ∨
      y.pool.val / 8 ≠ t.pool.val / 8 := by
    intro y hy
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨b0, found, -, -⟩ := inv.live y hy
    have same : Acct.of y.holding = Acct.of holding := Fin.ext (by simp [Acct.of, h1, tHolding])
    rw [same, h3, tPool_i] at found
    have := (List.getElem?_eq_some_iff.mp found).1
    omega
  have entered_lt : ∀ y ∈ index.lots.val, y.metadata.entered.val < index.received.val := fun y hy => inv.entered.2 y hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j r h
    rcases shardsGet j r h with ⟨rfl, rfl⟩ | ⟨ne, h'⟩
    · rw [hbs', Function.update_self]; exact ok'
    · rw [hbs', Function.update_of_ne ne]; exact inv.shard j r h'
  · intro p hp
    dsimp only at hp
    rw [i1len] at hp
    rw [lenShards]; exact inv.routed p hp
  · dsimp only; rw [i1pur, i1len]; exact inv.purchase
  · exact ⟨cache1.entries, cache1.units, cache1.cost⟩
  · dsimp only
    have u0 := newU 0 (by omega)
    have u1 := newU 1 (by omega)
    have c0 := newC 0 (by omega)
    have c1 := newC 1 (by omega)
    constructor
    · omega
    · split_ifs at c0 c1 <;> omega
  · -- ticketShard
    intro x hx
    dsimp only at hx
    rcases (memLots x).mp hx with rfl | hx
    · exact ⟨by rw [lenShards, tPool_i]; exact iLt, by rw [tHolding]; exact hold⟩
    · obtain ⟨h1, h2⟩ := inv.ticketShard x hx
      exact ⟨by rw [lenShards]; exact h1, h2⟩
  · -- live
    intro x hx
    dsimp only at hx ⊢
    rw [i1len]
    rcases (memLots x).mp hx with hxt | hx
    · subst hxt
      refine ⟨blk, ?_, by simp [blk, Holdings.block, tPool], by rw [tPool]; exact inside⟩
      rw [tPool_i, tHolding, tSlot]; exact newBlock
    · obtain ⟨b0, found, sec, lt⟩ := inv.live x hx
      exact ⟨b0, oldKept _ _ _ _ found, sec, lt⟩
  · -- distinct
    dsimp only
    rw [lotsEq]
    refine pairwise_insert _ _ _ part.1 t inv.distinct (fun y hy => ?_) (fun y hy => ?_)
    · have := fresh y (List.mem_of_mem_take hy)
      tauto
    · have := fresh y (List.mem_of_mem_drop hy)
      tauto
  · -- complete
    intro j r h a' slot b0 hlt found
    dsimp only
    rcases shardsGet j r h with ⟨rfl, rfl⟩ | ⟨ne, h'⟩
    · rw [bsI, lotsAfter] at found
      by_cases c : a' = Acct.of holding ∧ slot = ((bs i).holdings.lots (Acct.of holding)).length
      · simp only [c, and_self, ↓reduceIte, Option.some.injEq] at found
        refine ⟨t, (memLots t).mpr (Or.inl rfl), tPool_i, ?_, ?_⟩
        · rw [tHolding, c.1]; simp [Acct.of]
        · rw [tSlot, c.2]
      · simp only [c, ↓reduceIte] at found
        obtain ⟨x, hx, h1, h2, h3⟩ := inv.complete _ raw at_i a' slot b0 hlt found
        exact ⟨x, (memLots x).mpr (Or.inr hx), h1, h2, h3⟩
    · rw [bsNe j ne] at found
      obtain ⟨x, hx, h1, h2, h3⟩ := inv.complete j r h' a' slot b0 hlt found
      exact ⟨x, (memLots x).mpr (Or.inr hx), h1, h2, h3⟩
  · -- sorted
    dsimp only
    unfold TicketsSorted
    rw [lotsEq]
    refine pairwise_insert _ _ _ part.1 t inv.sorted (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      have kl : k < index.lots.val.length := by simp at hk; omega
      have kt : k < at' := by simp at hk; omega
      simpa using part.2.1 k kl kt
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      have kl : at' + k < index.lots.val.length := by simp at hk; omega
      have notP := part.2.2 (at' + k) kl (by omega)
      simp only [List.getElem_drop]
      have ne : (lotKeyOf t.metadata).entered ≠ (lotKeyOf (index.lots.val[at' + k]).metadata).entered := by
        have := entered_lt _ (List.getElem_mem kl)
        simp only [lotKeyOf, tEntered]
        intro e
        have := congrArg UScalar.val e
        omega
      rcases sellsBefore_total ne with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h1 notP
      · exact h1
  · -- entered
    dsimp only
    constructor
    · have perm := (List.perm_insertIdx t index.lots.val part.1).map (fun x : books.lots.Ticket books.lots.Scheduling => x.metadata.entered.val)
      rw [lotsEq]
      refine (perm.nodup_iff).mpr ?_
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, inv.entered.1⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.mp hmem
      have := entered_lt y hy
      rw [tEntered] at e
      omega
    · intro x hx
      rcases (memLots x).mp hx with rfl | hx
      · rw [tEntered, receivedEq]; omega
      · rw [receivedEq]; have := entered_lt x hx; omega
  · -- slots
    intro j r h
    dsimp only
    rw [receivedEq]
    rcases shardsGet j r h with ⟨rfl, rfl⟩ | ⟨ne, h'⟩
    · have step : ∀ a' : Acct, ((bs' i).holdings.lots a').length =
          ((bs i).holdings.lots a').length + if a' = Acct.of holding then 1 else 0 := by
        intro a'
        rw [bsI, holdingEq]
        by_cases e : a' = Acct.of holding
        · subst e; simp
        · simp [e]
      simp only [step, Finset.sum_add_distrib]
      have := inv.slots _ raw at_i
      simp
      omega
    · rw [bsNe j ne]
      have := inv.slots j r h'
      omega

end Receipt

/-! ## Receiving a lot -/

/-- The hand instance of `Intake` for the real books: the extracted methods. -/
def intake : books.lots.Intake books.Books :=
  ⟨books.Books.Insts.BooksLotsIntake.slots, books.Books.Insts.BooksLotsIntake.acquire⟩

theorem fits_spec (a b extra : U64) :
    books.lots.fits a b extra ⦃ r => r = true ↔ a.val + b.val + extra.val ≤ U64.max ⦄ := by
  unfold books.lots.fits
  simp only [lift, bind_ok]
  have h1 := U64.checked_add_bv_spec a b
  cases e1 : U64.checked_add a b with
  | none =>
    rw [e1] at h1
    simp only [WP.spec_ok]
    exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => by omega⟩
  | some both =>
    rw [e1] at h1
    have h2 := U64.checked_add_bv_spec both extra
    cases e2 : U64.checked_add both extra with
    | none =>
      rw [e2] at h2
      simp only [e2, WP.spec_ok]
      exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => by omega⟩
    | some all =>
      rw [e2] at h2
      simp only [e2, WP.spec_ok]
      exact ⟨fun _ => by omega, fun _ => trivial⟩

/-- The intake's acquisition is one acquisition of the specification books, with the two costs
the basis holds. -/
theorem intake_acquire_spec {r : books.Books} {b : RustSpecBooks 2 W} (rep : Represents 2 r b) (a : Usize)
    (lt : a.val < r.accounts.length) (pool : Usize) (acquired : Date) (day q : U64)
    (basis : Std.Array U64 2#usize) (room : (b.holdings.lots (Acct.of a)).length < Usize.max)
    (dayEq : day.val = acquired.days) (pos : 0 < q.val)
    (rooms : ∀ j member, (b.records j member).Room
      (b.keyOf (Acct.of a) (b.holdings.lots (Acct.of a)).length pool.val j) q.val (basis.val[j.val]!).val) :
    books.Books.Insts.BooksLotsIntake.acquire r a pool day q basis ⦃ out =>
      out.accounts.length = r.accounts.length ∧ ∃ closing changes, Represents 2 out closing ∧
        b.acquire (Acct.of a) pool.val acquired q.val 0 (fun j => (basis.val[j.val]!).val) =
          some (closing, changes) ⦄ := by
  obtain ⟨⟨closing, changes⟩, acquiredEq⟩ := Option.isSome_iff_exists.mp
    ((b.acquire_isSome (Acct.of a) pool.val acquired q.val 0 (fun j => (basis.val[j.val]!).val)).mpr
      ⟨pos, Nat.zero_le _⟩)
  unfold books.Books.Insts.BooksLotsIntake.acquire
  step as ⟨c0, c0_eq⟩
  step as ⟨costs, costs_eq⟩
  step as ⟨c1, c1_eq⟩
  step as ⟨costs1, costs1_eq⟩
  have costsEq : costs1.val.map (·.val) = List.ofFn (fun j : Fin 2 => (basis.val[j.val]!).val) := by
    rw [costs1_eq, costs_eq]
    simp [alloc.vec.Vec.new, List.ofFn_succ, c0_eq, c1_eq]
  step with acquire_spec rep a lt pool acquired day q 0#u64 costs1 _ room dayEq costsEq (by simpa using rooms)
    as ⟨flag, out, outLen, acquiredRep⟩
  simp only [acquiredEq, Option.map_some, InPlace] at acquiredRep
  step
  refine ⟨outLen, closing, changes, acquiredRep.2, acquiredEq⟩

theorem canada_eq : books.lots.CANADA = 1#usize := by
  unfold books.lots.CANADA; rfl

theorem max_val : core.num.U64.MAX.val = U64.max := by
  simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits_eq]

theorem cast_max : (UScalar.cast .U64 core.num.Usize.MAX).val = Usize.max := by
  rw [UScalar.cast_val_eq]
  have : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  rw [this]
  rcases Usize.bounds_eq with h | h
  · rw [h]; simp [U32.max, U32.numBits]
  · rw [h]; simp [U64.max, U64.numBits]

/-- The refusals of `receive`: what it checks before it changes anything. -/
def Refuses (index : books.lots.Index) (q : U64) (basis : Std.Array U64 2#usize) : Prop :=
  q.val = 0 ∨ q.val = U64.max ∨ (basis.val[0]!).val = U64.max ∨ (basis.val[1]!).val = U64.max ∨
  U64.max < (index.totals.val[0]!).1.val + (index.totals.val[1]!).1.val + q.val ∨
  U64.max < (index.totals.val[0]!).2.val + (index.totals.val[1]!).2.val + (basis.val[1]!).val ∨
  Usize.max ≤ index.received.val

/-- What a successful `receive` did, in terms of the specification books. -/
def Received (index : books.lots.Index) (bs : ℕ → RustSpecBooks 2 W)
    (holding pool : Usize) (acquired : Date) (q : U64) (basis : Std.Array U64 2#usize)
    (out : books.lots.Index × Slice books.Books) : Prop :=
  ∃ (closing : RustSpecBooks 2 W) (changes : Fin 2 → ℕ → Change) (blk : Block ℕ ℕ),
    (bs (pool.val / 8)).acquire (Acct.of holding) pool.val acquired q.val 0
        (fun j => (basis.val[j.val]!).val) = some (closing, changes) ∧
    (bs (pool.val / 8)).run [.acquire (Acct.of holding) pool.val acquired q.val 0
        (fun j => (basis.val[j.val]!).val)] = some (closing, changes) ∧
    ((closing.holdings.lots (Acct.of holding))[((bs (pool.val / 8)).holdings.lots (Acct.of holding)).length]? =
      some (some blk)) ∧
    blk.security = pool.val ∧ blk.owners.total = q.val ∧
    blk.owners.weightOf 0 + blk.owners.weightOf 1 = q.val ∧
    LotsInv out.1 out.2 (Function.update bs (pool.val / 8) closing) ∧
    out.1.received.val = index.received.val + 1 ∧
    (∀ o, o < 2 → (out.1.totals.val[o]!).1.val = (index.totals.val[o]!).1.val + blk.owners.weightOf o) ∧
    (∀ o, o < 2 → (out.1.totals.val[o]!).2.val = (index.totals.val[o]!).2.val +
      if 0 < blk.owners.weightOf o then blk.owners.partOf (basis.val[1]!).val o else 0)

/-- The two outcomes of `receive`: a refusal that changes nothing, or one acquisition. -/
def ReceivePost (index : books.lots.Index) (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W)
    (holding pool : Usize) (acquired : Date) (q : U64) (basis : Std.Array U64 2#usize)
    (out : core.result.Result Unit Str × books.lots.Index × Slice books.Books) : Prop :=
  (Refuses index q basis ∧ ∃ why, out.1 = .Err why ∧ out.2.1 = index ∧ out.2.2 = shards) ∨
  (¬ Refuses index q basis ∧ out.1 = .Ok () ∧ Received index bs holding pool acquired q basis out.2)

/-- **`receive`** returns in every state with the invariant. A refusal changes nothing. Otherwise it
is one acquisition in the shard of the pool, and the invariant holds after. -/
theorem receive_spec (inv : LotsInv index shards bs) (holding pool : Usize) (acquired : Date) (day q cost : U64)
    (basis : Std.Array U64 2#usize) (hold : holding.val < 3) (inside : pool.val < index.pools.val.length)
    (dayEq : day.val = acquired.days) :
    books.lots.receive intake poolBook index shards holding pool day q basis cost ⦃ out =>
      ReceivePost index shards bs holding pool acquired q basis out ⦄ := by
  unfold books.lots.receive
  have refuse : ∀ (r : Refuses index q basis) (why : Str), (Result.ok (core.result.Result.Err why, index, shards) :
      Result ((core.result.Result Unit Str) × books.lots.Index × (Slice books.Books))) ⦃ out =>
      ReceivePost index shards bs holding pool acquired q basis out ⦄ :=
    fun r why => by simp only [WP.spec_ok, ReceivePost]; exact Or.inl ⟨r, why, rfl, trivial, trivial⟩
  split
  · rename_i h0
    exact refuse (Or.inl (by rw [h0]; rfl)) _
  rename_i h0
  split
  · rename_i h1
    exact refuse (Or.inr (Or.inl (by rw [h1]; exact max_val))) _
  rename_i h1
  have b0 : basis.val[0]! = basis.val[0] := get2 basis 0 (by omega)
  have b1 : basis.val[1]! = basis.val[1] := get2 basis 1 (by omega)
  step as ⟨x0, x0_eq⟩
  split
  · rename_i h2
    exact refuse (Or.inr (Or.inr (Or.inl (by rw [b0, ← x0_eq, h2]; exact max_val)))) _
  rename_i h2
  step as ⟨x1, x1_eq⟩
  split
  · rename_i h3
    exact refuse (Or.inr (Or.inr (Or.inr (Or.inl (by rw [b1, ← x1_eq, h3]; exact max_val))))) _
  rename_i h3
  step as ⟨y0, k0, t0⟩
  step as ⟨y1, k1, t1⟩
  have e0 : index.totals.val[0]! = (y0, k0) := by rw [get2 index.totals 0 (by omega)]; exact t0.symm
  have e1 : index.totals.val[1]! = (y1, k1) := by rw [get2 index.totals 1 (by omega)]; exact t1.symm
  step with fits_spec y0 y1 q as ⟨fitsU, hU⟩
  by_cases bU : fitsU = true
  · simp only [bU, ↓reduceIte]
    rw [canada_eq]
    step as ⟨c1v, c1v_eq⟩
    step with fits_spec k0 k1 c1v as ⟨fitsC, hC⟩
    by_cases bC : fitsC = true
    · simp only [bC, ↓reduceIte]
      simp only [lift, bind_ok]
      split
      · rename_i hg
        refine refuse (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))) _
        have := cast_max
        scalar_tac
      rename_i hg
      have room : index.received.val < Usize.max := by
        have := cast_max
        scalar_tac
      have iLt := inv.routed pool.val inside
      obtain ⟨raw, at_i⟩ : ∃ raw, shards.val[pool.val / 8]? = some raw := ⟨_, List.getElem?_eq_getElem iLt⟩
      have ok := inv.shard _ raw at_i
      have hlt : holding.val < raw.accounts.length := by rw [ok.opened]; exact hold
      step with shard_spec pool as ⟨i7, hi7⟩
      have i7lt : i7.val < shards.length := by rw [hi7]; exact iLt
      step with Slice.index_usize_spec shards i7 i7lt as ⟨t, t_eq⟩
      have t_raw : t = raw := by
        rw [t_eq]
        have : shards.val[i7.val]? = some raw := by rw [hi7]; exact at_i
        rw [List.getElem?_eq_getElem i7lt] at this
        exact Option.some.inj this
      subst t_raw
      simp only [intake]
      unfold books.Books.Insts.BooksLotsIntake.slots
      step with slots_spec ok.represents holding hlt as ⟨slot, slot_eq⟩
      step with Slice.index_mut_usize_spec shards i7 i7lt as ⟨opened, back, openedEq, backEq⟩
      have opened_t : opened = t := by rw [openedEq, ← t_eq]
      subst opened_t
      subst backEq
      have small : (Acct.of holding).val < 3 := by simpa [Acct.of] using hold
      have pos : 0 < q.val := by scalar_tac
      have qle : q.val ≤ U64.max := by scalar_tac
      have c0le : (basis.val[0]!).val ≤ U64.max := by scalar_tac
      have c1le : (basis.val[1]!).val ≤ U64.max := by scalar_tac
      have c1eq : c1v = basis.val[1]! := by rw [b1]; exact c1v_eq
      have fitU : (index.totals.val[0]!).1.val + (index.totals.val[1]!).1.val + q.val ≤ U64.max := by
        rw [e0, e1]; exact hU.mp bU
      have fitC : (index.totals.val[0]!).2.val + (index.totals.val[1]!).2.val +
          (fun j : Fin 2 => (basis.val[j.val]!).val) 1 ≤ U64.max := by
        rw [e0, e1]; simp only [Fin.val_one]; rw [← c1eq]; exact hC.mp bC
      obtain ⟨roomLen, rooms⟩ := receipt_rooms inv at_i hold inside room q.val (fun j : Fin 2 => (basis.val[j.val]!).val)
        qle (by simpa using c0le) (by simpa using c1le) fitU fitC
      step with intake_acquire_spec ok.represents holding hlt pool acquired day q basis roomLen dayEq pos
        (by simpa using rooms) as ⟨t2, len2, closing, changes, rep2, acq⟩
      have shardsVal : (shards.set i7 t2).val = shards.val.set (pool.val / 8) t2 := by
        rw [Slice.set_val_eq, hi7]
      have ok2 : ∀ j r, (shards.set i7 t2).val[j]? = some r →
          ShardOk r (Function.update bs (pool.val / 8) closing j) := by
        intro j r h
        rw [shardsVal, List.getElem?_set] at h
        by_cases e : pool.val / 8 = j
        · subst e
          simp only [iLt, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [Function.update_self]
          exact shardOk_receipt ok (Acct.of holding) small pool.val acquired q.val pos _ changes acq rep2 len2
        · simp only [e, ↓reduceIte] at h
          rw [Function.update_of_ne (fun h' => e h'.symm)]
          exact inv.shard j r h
      have routed2 : ∀ p, p < index.pools.val.length → p / 8 < (shards.set i7 t2).length := by
        intro p hp
        have := inv.routed p hp
        simpa [Slice.length, shardsVal] using this
      have sums := receipt_sums inv at_i hold inside pos acq
      obtain ⟨w01, c01⟩ := block_split ok (Acct.of holding) small pool.val acquired q.val pos
        ((fun j : Fin 2 => (basis.val[j.val]!).val) 1)
      beta_reduce at fitC c01
      have fitsU2 : ∀ o, o < 2 → ∑ p : Fin index.pools.val.length,
          sharesIn (poolEntry (Function.update bs (pool.val / 8) closing) p o) ≤ U64.max := by
        intro o ho
        rw [(sums o ho).1]
        rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl <;> omega
      have fitsC2 : ∀ o, o < 2 → ∑ p : Fin index.pools.val.length,
          basisIn (poolEntry (Function.update bs (pool.val / 8) closing) p o) ≤ U64.max := by
        intro o ho
        rw [(sums o ho).2]
        rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl <;> split_ifs <;> omega
      step with refresh_spec index (shards.set i7 t2) (Function.update bs (pool.val / 8) closing) bs pool
        inv.cache ok2 routed2 inside
        (fun p o ne => receipt_other ok (Acct.of holding) small pool.val acquired q.val pos _ changes acq bs _ rfl p o ne)
        fitsU2 fitsC2 as ⟨index1, l_eq, pur_eq, rec_eq, len_eq, cache1⟩
      have hmax : Usize.max ≤ U64.max := by
        rcases Usize.bounds_eq with h | h
        · rw [h]; scalar_tac
        · rw [h]
      have iRec : index1.received.val + 1 ≤ U64.max := by rw [rec_eq]; omega
      step as ⟨i8, i8_eq⟩
      step with key_spec { day := day, cost := cost, entered := index1.received } as ⟨lk, lk_eq⟩
      have sorted1 : TicketsSorted index1.lots.val := by rw [l_eq]; exact inv.sorted
      step with insertion_point_spec index1.lots lk sorted1 as ⟨at', part⟩
      have sameAt : ∀ i (h1 : i < index1.lots.val.length) (h2 : i < index.lots.val.length),
          index1.lots.val[i]'h1 = index.lots.val[i]'h2 := fun i h1 h2 => by simp only [l_eq]
      have lenLt : index1.lots.val.length < Usize.max := by
        have := nodup_length_le (index.lots.val.map (·.metadata.entered.val)) index.received.val inv.entered.1
          (by intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact inv.entered.2 y hy)
        rw [List.length_map] at this
        rw [l_eq]; omega
      have finish : ∀ v : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling),
          v.val = index1.lots.val.insertIdx at'.val
            { holding := holding, slot := slot, pool := pool,
              metadata := { day := day, cost := cost, entered := index1.received } } →
          ReceivePost index shards bs holding pool acquired q basis
            (core.result.Result.Ok (), { index1 with lots := v, received := i8 }, shards.set i7 t2) := by
        intro v v_eq
        have fitC' : (index.totals.val[0]!).2.val + (index.totals.val[1]!).2.val + (basis.val[1]!).val ≤ U64.max := by
          rw [e0, e1, ← c1eq]; exact hC.mp bC
        simp only [ReceivePost]
        refine Or.inr ⟨?_, trivial, ?_⟩
        · rintro (h | h | h | h | h | h)
          · omega
          · exact h1 (UScalar.eq_of_val_eq (h.trans max_val.symm))
          · exact h2 (UScalar.eq_of_val_eq (by rw [x0_eq, ← b0]; exact h.trans max_val.symm))
          · exact h3 (UScalar.eq_of_val_eq (by rw [x1_eq, ← b1]; exact h.trans max_val.symm))
          · omega
          · omega
        have sumFin : ∀ {n m : ℕ} (h : n = m) (f : ℕ → ℕ), ∑ p : Fin n, f p = ∑ p : Fin m, f p := by
          intro n m h f; subst h; rfl
        have lotsAfter := lots_after_receipt (pos := pos) acq (Acct.of holding) ((bs (pool.val / 8)).holdings.lots (Acct.of holding)).length
        refine ⟨closing, changes, (bs (pool.val / 8)).holdings.block (Acct.of holding) pool.val acquired q.val pos,
          acq, ?_, ?_, ?_, ?_, w01, ?_, ?_, ?_, ?_⟩
        · exact run_acquire acq
        · simpa using lotsAfter
        · simp [Holdings.block]
        · exact Ownership.total_apportion _ q.val pos
        · exact receipt_inv inv at_i hold inside pos acq (shardOk_receipt ok (Acct.of holding) small pool.val acquired q.val pos
            _ changes acq rep2 len2) (by rw [shardsVal]) pur_eq len_eq cache1 fitU (by simpa using fitC)
            { holding := holding, slot := slot, pool := pool,
              metadata := { day := day, cost := cost, entered := index1.received } } rfl rfl
            (by simpa using slot_eq) (by simpa using rec_eq) v at'.val
            (by rw [← l_eq]; rw [lk_eq] at part; exact part) (by rw [v_eq, l_eq]) i8 (by rw [i8_eq, rec_eq])
        · simp only [i8_eq, rec_eq]
        · intro o ho
          rw [cache1.units o ho, sumFin len_eq (fun p => sharesIn (poolEntry (Function.update bs (pool.val / 8) closing) p o))]
          exact (sums o ho).1
        · intro o ho
          rw [cache1.cost o ho, sumFin len_eq (fun p => basisIn (poolEntry (Function.update bs (pool.val / 8) closing) p o))]
          exact (sums o ho).2
      split
      · rename_i heq
        have atEq : at'.val = index1.lots.val.length := by
          have := congrArg (fun x : Usize => x.val) heq
          simpa using this
        step with alloc.vec.Vec.push_spec index1.lots _ lenLt as ⟨v, v_eq⟩
        refine finish v ?_
        rw [v_eq, atEq]
        exact (List.insertIdx_length_self).symm
      · rename_i hne
        have atlt : at'.val < index1.lots.val.length := by
          have : at'.val ≠ index1.lots.val.length := fun e => hne (UScalar.eq_of_val_eq (by simpa using e))
          have := part.1
          omega
        step with alloc.vec.Vec.insert_spec index1.lots at' _ atlt lenLt as ⟨v, v_eq⟩
        exact finish v v_eq

    · simp only [bC]
      refine refuse (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))) _
      rw [e0, e1]
      have : c1v = basis.val[1]! := by rw [b1]; exact c1v_eq
      rw [← this]
      have := hC.not.mp bC
      simp only [not_le] at this
      exact this
  · simp only [bU]
    refine refuse (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))) _
    rw [e0, e1]
    have := hU.not.mp bU
    simp only [not_le] at this
    exact this

theorem purchase_eq : books.lots.PURCHASE_HOLDING = 2#usize := by
  unfold books.lots.PURCHASE_HOLDING; rfl

/-- **`buy`**, in the shape of `LotsContract.buy`. No cents changes nothing; an unrepresentable
quantity or cost is refused and changes nothing; otherwise it is one `receive` into the purchase
pool, at the holding the purchases use, of `unitsForV` units. -/
theorem buy_spec (inv : LotsInv index shards bs) (cents quote fx day : U64)
    :
    books.lots.buy intake poolBook index shards cents quote fx day ⦃ out =>
      (cents.val = 0 ∧ out = (.Ok (), index, shards)) ∨
      (cents.val ≠ 0 ∧ unitsForV cents.val quote.val = none ∧
        ∃ why, out = (.Err why, index, shards)) ∨
      (cents.val ≠ 0 ∧ (∃ u, unitsForV cents.val quote.val = some u) ∧ convertV cents.val fx.val = none ∧
        ∃ why, out = (.Err why, index, shards)) ∨
      (cents.val ≠ 0 ∧ ∃ (q canadian : U64) (acquired : Date), unitsForV cents.val quote.val = some q.val ∧
        convertV cents.val fx.val = some canadian.val ∧ acquired.days = day.val ∧
        ReceivePost index shards bs 2#usize index.purchase_pool acquired q
          (Std.Array.make 2#usize [cents, canadian]) out) ⦄ := by
  unfold books.lots.buy
  split
  · rename_i h
    simp only [WP.spec_ok]
    exact Or.inl ⟨by rw [h]; rfl, trivial⟩
  rename_i h
  have hc : cents.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
  step with units_for_spec cents quote as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    refine Or.inr (Or.inl ⟨hc, ?_, _, rfl⟩)
    simpa using ho.symm
  | some q =>
    simp only [Option.map_some] at ho
    step with convert_spec cents fx as ⟨o1, ho1⟩
    cases o1 with
    | none =>
      simp only [WP.spec_ok]
      refine Or.inr (Or.inr (Or.inl ⟨hc, ⟨q.val, ho.symm⟩, ?_, _, rfl⟩))
      simpa using ho1.symm
    | some canadian =>
      simp only [Option.map_some] at ho1
      obtain ⟨acquired, acquiredEq⟩ := exists_date day.val
      rw [purchase_eq]
      have := receive_spec inv 2#usize index.purchase_pool acquired day q quote (Std.Array.make 2#usize [cents, canadian])
        (by simp) inv.purchase acquiredEq.symm
      apply WP.spec_mono this
      intro out post
      exact Or.inr (Or.inr (Or.inr ⟨hc, q, canadian, acquired, ho.symm, ho1.symm, acquiredEq, post⟩))

/-! ## The opening state

The shell opens a sleeve with no lots, a zero cache and zero totals, nothing received, and one
empty shard per eight pools (three accounts, each pooling Canada, all with the same empty
books). The invariant holds there, so the statements above are not vacuous. -/

/-- With no blocks in a shard, every pool entry in it is empty. -/
theorem entry_empty {raw : books.Books} {b : RustSpecBooks 2 W} (ok : ShardOk raw b)
    (empty : ∀ a, b.holdings.lots a = []) (p o : ℕ) :
    sharesIn ((b.records 1 o).get (.pool p)) = 0 ∧ basisIn ((b.records 1 o).get (.pool p)) = 0 := by
  have z : sharesIn ((b.records 1 o).get (.pool p)) = 0 := by
    rw [entry_shares ok p o]
    unfold Holdings.sum
    exact Finset.sum_eq_zero fun a _ => by simp [empty a, Holdings.slotsSum]
  exact ⟨z, basisIn_zero_of_sharesIn z⟩

/-- **The opening state keeps the invariant.** The index has no lots, a zero cache and zero totals
and a cached purchase pool; every pool is routed to a shard, and every shard is
`ShardOk` and holds no block. -/
theorem opening_inv (index : books.lots.Index) (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W)
    (noLots : index.lots.val = [])
    (zeroCache : ∀ p o, p < index.pools.val.length → o < 2 →
      (index.pools.val[p]!.val[o]!).1.val = 0 ∧ (index.pools.val[p]!.val[o]!).2.val = 0)
    (zeroTotals : ∀ o, o < 2 → (index.totals.val[o]!).1.val = 0 ∧ (index.totals.val[o]!).2.val = 0)
    (purchase : index.purchase_pool.val < index.pools.val.length)
    (routed : ∀ p, p < index.pools.val.length → p / 8 < shards.length)
    (shardsOk : ∀ i raw, shards.val[i]? = some raw → ShardOk raw (bs i) ∧ ∀ a, (bs i).holdings.lots a = []) :
    LotsInv index shards bs := by
  have entries : ∀ p o, p < index.pools.val.length → o < 2 →
      (index.pools.val[p]!.val[o]!).1.val = sharesIn (poolEntry bs p o) ∧
      (index.pools.val[p]!.val[o]!).2.val = basisIn (poolEntry bs p o) := by
    intro p o hp ho
    have hs := shardsOk (p / 8) _ (List.getElem?_eq_getElem (routed p hp))
    have z := entry_empty hs.1 hs.2 p o
    obtain ⟨a, b⟩ := zeroCache p o hp ho
    unfold poolEntry
    rw [z.1, z.2]
    exact ⟨a, b⟩
  refine ⟨fun i raw h => (shardsOk i raw h).1, routed, purchase, ⟨entries, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o ho
    rw [(zeroTotals o ho).1]
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    exact (by rw [← (entries p o p.2 ho).1]; exact (zeroCache p o p.2 ho).1)
  · intro o ho
    rw [(zeroTotals o ho).2]
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    exact (by rw [← (entries p o p.2 ho).2]; exact (zeroCache p o p.2 ho).2)
  · rw [(zeroTotals 0 (by omega)).1, (zeroTotals 1 (by omega)).1, (zeroTotals 0 (by omega)).2,
      (zeroTotals 1 (by omega)).2]
    simp
  · intro t ht; rw [noLots] at ht; cases ht
  · intro t ht; rw [noLots] at ht; cases ht
  · rw [noLots]; exact List.Pairwise.nil
  · intro i raw h a slot blk _ found
    rw [(shardsOk i raw h).2 a] at found
    simp at found
  · rw [noLots]; exact List.Pairwise.nil
  · rw [noLots]; exact ⟨List.nodup_nil, fun t ht => by cases ht⟩
  · intro i raw h
    simp [(shardsOk i raw h).2]

end Merrillfront.Simulator.Ledger.Lots
