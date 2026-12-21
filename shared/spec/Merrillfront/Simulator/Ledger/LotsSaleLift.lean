module

public import Merrillfront.Simulator.Ledger.LotsBuy
public import Merrillfront.Simulator.Ledger.LotsSell

/-!
# The real sale, lifted to the household's contract and journal

The shell's `Lots for Taxable` reaches the sleeve's `lots::sell`. The sale's own proof (`sell_spec`) says
what it does to the shards; this file lifts that to `LotsContract.sell` and `LotsJournal.sell_entries` of
the real lots, so that `inheritingJournal_real` has no sale hypothesis except one fact about the
caller's test of whether a lot was held long (`hlong`: it answers for every day), a fact about the
constant `terms`, not about any state.

**The one known gap of this model.** The shell's lots (`Taxable` in the simulator's shell) realize each
sale into the year's gains and rows. The model does not yet carry them: it hands the sale fixed ones
(`gains0`, and empty rows) and drops what comes back. Carrying them is the next step. Nothing about
room stands in its way any more: recording a sale's row cannot fail, so the sale asks for no room in
the rows it is handed.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger

open Merrillfront.Simulator.Ledger.Lots.Reading (SalePair pairsOps)

namespace SaleLift

variable {W Z : Type}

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

/-- The rows the model hands the sale: both owners' empty. -/
def emptyRows : Array (alloc.vec.Vec (Array I64 2#usize)) 2#usize :=
  Array.make 2#usize [alloc.vec.Vec.new (Array I64 2#usize), alloc.vec.Vec.new (Array I64 2#usize)]

/-- The real taxable lots' sale: `lots::sell` of the sleeve's index and shards at the month's exchange
rate, handed `gains0` and empty rows; the lots keep the new index and shards. -/
def inheritingSell {T : Type} (TI : books.lots.Terms T) (terms : T)
    (gains0 : Array (Array I64 3#usize) 2#usize)
    (lots : Inheriting) (s : Usize) (cents q : U64) (full : Bool) : Result (U64 × Inheriting) :=
  if h : s.val < 2 then do
    let (paid, index', shards', _, _) ← books.lots.sell saleBook poolBook TI
      (lots.sleeves ⟨s.val, h⟩).index (lots.sleeves ⟨s.val, h⟩).shards cents q lots.fx full terms gains0 emptyRows
    Result.ok (paid, lots.withSleeve ⟨s.val, h⟩ index' shards')
  else Result.fail Error.panic

/-! ## Arithmetic of the sale's parts -/

theorem lotsSold_le (full : Bool) (held c q : ℕ) : lotsSold full held c q ≤ held := by
  unfold lotsSold
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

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

theorem inheritingSell_outcome {T : Type} {TI : books.lots.Terms T} {terms : T}
    {gains0 : Array (Array I64 3#usize) 2#usize}
    (hlong : ∀ day, ∃ b, TI.long terms day = Result.ok b)
    (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (st : lots.Stand bs)
    (s : Usize) (hs : s.val < 2) (cents q : U64) (full : Bool) :
    ∃ (paid : U64) (lots' : Inheriting) (bm : ℕ → RustSpecBooks 2 Z) (sold : List Sold),
      inheritingSell TI terms gains0 lots s cents q full = Result.ok (paid, lots') ∧
      lots'.Stand (Function.update bs ⟨s.val, hs⟩ bm) ∧
      (∀ t : Fin 2, t ≠ ⟨s.val, hs⟩ → lots'.sleeves t = lots.sleeves t) ∧
      (lots'.sleeves ⟨s.val, hs⟩).shards.length = (lots.sleeves ⟨s.val, hs⟩).shards.length ∧
      (lots'.sleeves ⟨s.val, hs⟩).index.purchase_pool = (lots.sleeves ⟨s.val, hs⟩).index.purchase_pool ∧
      (∀ i, (bs ⟨s.val, hs⟩ i).run (scriptOf sold i) = some (bm i, changesOf sold i)) ∧
      (∀ x ∈ sold, x.ticket.pool.val / 8 < (lots.sleeves ⟨s.val, hs⟩).shards.length) ∧
      (sold.map (·.shares)).sum = inheritingUnits lots s.val - inheritingUnits lots' s.val ∧
      (sold.map (·.proceeds)).sum = paid.val ∧
      paid.val = lotsWorth (lotsSold full (inheritingUnits lots s.val) cents.val q.val) q.val ∧
      inheritingUnits lots' s.val =
        inheritingUnits lots s.val - lotsSold full (inheritingUnits lots s.val) cents.val q.val ∧
      (∀ t, t < 2 → t ≠ s.val → inheritingUnits lots' t = inheritingUnits lots t) ∧
      (∀ i, i < (lots.sleeves ⟨s.val, hs⟩).shards.length →
        (bm i).holdings.holding = (bs ⟨s.val, hs⟩ i).holdings.holding) := by
  have st0 := st ⟨s.val, hs⟩
  obtain ⟨⟨paid, index', shards', g', r'⟩, hout, bm, sold, w, li, hlen, hpool, htitle, hsum, hrest, hcash,
    hproc, -, hheld, -, -⟩ := spec_ok_val (sell_spec TI st0 cents q lots.fx full terms gains0 emptyRows hlong)
  simp only at w li hlen hpool hcash hproc
  have hcall : inheritingSell TI terms gains0 lots s cents q full =
      Result.ok (paid, lots.withSleeve ⟨s.val, hs⟩ index' shards') := by
    simp only [inheritingSell, hs, ↓reduceDIte]
    rw [hout]
    simp only [bind_ok]
    rfl
  have hsl : ∀ t : Fin 2, t ≠ ⟨s.val, hs⟩ →
      (lots.withSleeve ⟨s.val, hs⟩ index' shards').sleeves t = lots.sleeves t := by
    intro t ht
    simp [Inheriting.withSleeve, Function.update_of_ne ht]
  have hsl0 : (lots.withSleeve ⟨s.val, hs⟩ index' shards').sleeves ⟨s.val, hs⟩ = ⟨index', shards'⟩ := by
    simp [Inheriting.withSleeve]
  have st' : (lots.withSleeve ⟨s.val, hs⟩ index' shards').Stand (Function.update bs ⟨s.val, hs⟩ bm) := by
    intro t
    by_cases ht : t = ⟨s.val, hs⟩
    · subst ht
      rw [hsl0, Function.update_self]
      exact li
    · rw [hsl t ht, Function.update_of_ne ht]
      exact st t
  have hU : inheritingUnits lots s.val = sleeveTotal (bs ⟨s.val, hs⟩) (lots.sleeves ⟨s.val, hs⟩).shards.length :=
    inheritingUnits_eq st hs
  have hU' : inheritingUnits (lots.withSleeve ⟨s.val, hs⟩ index' shards') s.val =
      sleeveTotal bm (lots.sleeves ⟨s.val, hs⟩).shards.length := by
    rw [inheritingUnits_eq st' hs, Function.update_self, hsl0]
    simp only
    rw [hlen]
  have hle := lotsSold_le full (sleeveTotal (bs ⟨s.val, hs⟩) (lots.sleeves ⟨s.val, hs⟩).shards.length)
    cents.val q.val
  refine ⟨paid, _, bm, sold, hcall, st', hsl, ?_, ?_, fun i => w.2.1 i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsl0]; exact hlen
  · rw [hsl0]; exact hpool
  · intro x hx
    exact (st0.ticketShard x.ticket (hheld x hx).1).1
  · rw [hsum, hU', hU, hrest]; omega
  · exact hproc
  · rw [hU]; exact hcash
  · rw [hU', hU, hrest]
  · intro t ht hne
    have : (⟨t, ht⟩ : Fin 2) ≠ ⟨s.val, hs⟩ := fun e => hne (by simpa using congrArg Fin.val e)
    simp only [inheritingUnits, ht, ↓reduceDIte]
    rw [hsl _ this]
  · exact fun i _ => htitle i

/-! ## The contract and the journal of the real sale -/

variable {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}

theorem flatMap_range_sum {α : Type} (g : ℕ → List α) (f : α → ℕ) (n : ℕ) :
    (((List.range n).flatMap g).map f).sum = ∑ i ∈ Finset.range n, ((g i).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- **`LotsContract.sell`, for the real sleeves**, from the sale's statement. -/
theorem inheriting_sell {T : Type} {TI : books.lots.Terms T} {terms : T}
    {gains0 : Array (Array I64 3#usize) 2#usize}
    (hlong : ∀ day, ∃ b, TI.long terms day = Result.ok b)
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ) :
    ∀ lots, (inheritingSpec (W := W) (Z := Z) R pool).LInv lots → ∀ (s : Usize) (cents q : U64) (full : Bool),
      s.val < 2 → ∃ paid lots', inheritingSell TI terms gains0 lots s cents q full = Result.ok (paid, lots') ∧
        (inheritingSpec (W := W) (Z := Z) R pool).LInv lots' ∧
        paid.val = lotsWorth (lotsSold full (inheritingUnits lots s.val) cents.val q.val) q.val ∧
        inheritingUnits lots' s.val =
          inheritingUnits lots s.val - lotsSold full (inheritingUnits lots s.val) cents.val q.val ∧
        ∀ t, t < 2 → t ≠ s.val → inheritingUnits lots' t = inheritingUnits lots t := by
  intro lots ⟨bs, st, hpool⟩ s cents q full hs
  obtain ⟨paid, lots', bm, sold, hc, st', hsl, -, hpl, -, -, -, -, hw, hu, hother, -⟩ :=
    inheritingSell_outcome hlong lots bs st s hs cents q full
  refine ⟨paid, lots', hc, ⟨_, st', fun t => ?_⟩, hw, hu, hother⟩
  by_cases ht : t = ⟨s.val, hs⟩
  · subst ht; rw [hpl]; exact hpool _
  · rw [hsl t ht]; exact hpool t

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
    (hbound : ∀ x ∈ sold, x.ticket.pool.val / 8 < (lots.sleeves s').shards.length) :
    ∃ (pieces : List Piece) (b' : Books J P (Fin N) Sec W) (k : _),
      (pieces.map (·.shares)).sum = (sold.map (·.shares)).sum ∧
      (pieces.map (·.proceeds)).sum = (sold.map (·.proceeds)).sum ∧
      b.run (sellOps R.taxable pieces) = some (b', k) ∧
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
    (pairsOf sold i).map (SalePair.piece slotOf s' i), b', k', ?_, ?_, hrun, ?_, ?_, ?_⟩
  · rw [flatMap_range_sum, ← hsumP (·.shares)]
    exact Finset.sum_congr rfl fun i _ => by
      simp [pairsOf, List.map_map, Function.comp_def, SalePair.piece, Sold.toPair]
  · rw [flatMap_range_sum, ← hsumP (·.proceeds)]
    exact Finset.sum_congr rfl fun i _ => by
      simp [pairsOf, List.map_map, Function.comp_def, SalePair.piece, Sold.toPair]
  · refine ⟨Function.update bs s' bm, slotOf, st', ?_, ?_⟩
    · rw [hcnt]; exact ag'
    · intro t
      rw [hholds]
      by_cases ht : t = s'
      · rw [ht, Function.update_self, htit' _ (hpl8 s')]
        exact own _
      · rw [Function.update_of_ne ht]
        exact own t
  · rw [hcash, Function.update_self, hpaid]
  · intro a ha
    rw [hcash, Function.update_of_ne ha]

/-- **`LotsJournal.sell_entries`, for the real sleeves**, from the sale's statement and the reading
(`sold_entries`): the taxable account's cash rises by what the sale paid and the lots' units fall by
what it sold. -/
theorem inheriting_sell_entries {T : Type} {TI : books.lots.Terms T} {terms : T}
    {gains0 : Array (Array I64 3#usize) 2#usize}
    (hlong : ∀ day, ∃ b, TI.long terms day = Result.ok b)
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ) :
    ∀ lots, (inheritingSpec (W := W) (Z := Z) R pool).LInv lots → ∀ (s : Usize) (cents q : U64) (full : Bool),
      s.val < 2 → ∀ (paid : U64) (lots' : Inheriting),
      inheritingSell TI terms gains0 lots s cents q full = Result.ok (paid, lots') →
      ∀ b : Books J P (Fin N) Sec W, (inheritingSpec (W := W) (Z := Z) R pool).Rep lots b →
        ∃ (pieces : List Piece) (b' : Books J P (Fin N) Sec W) (k : _),
          (pieces.map (·.shares)).sum = inheritingUnits lots s.val - inheritingUnits lots' s.val ∧
          (pieces.map (·.proceeds)).sum = paid.val ∧
          b.run (sellOps R.taxable pieces) = some (b', k) ∧ (inheritingSpec (W := W) (Z := Z) R pool).Rep lots' b' ∧
          b'.holdings.cash R.taxable = b.holdings.cash R.taxable + paid.val ∧
          ∀ a, a ≠ R.taxable → b'.holdings.cash a = b.holdings.cash a := by
  intro lots ⟨_, _, hpool⟩ s cents q full hs paid lots' hsell b ⟨bs, slotOf, st, ag, own⟩
  obtain ⟨paid1, lots1, bm, sold, hc, st', hsl, hlen, -, hrunS, hbound, hsh, hpr, -, -, -, -⟩ :=
    inheritingSell_outcome hlong lots bs st s hs cents q full
  rw [hc] at hsell
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsell)
  obtain ⟨pieces, b', k, shares, proceeds, run, rep, cash, others⟩ :=
    sold_entries R pool st ag own hpool ⟨s.val, hs⟩ st' hsl hlen hrunS hbound
  exact ⟨pieces, b', k, shares.trans hsh, proceeds.trans hpr, run, rep, by rw [cash, hpr], others⟩

/-- **The real lots' journal contract, from the sale's statement alone.** The sale's statement
is discharged by `sell_spec`; the one sale hypothesis is `hlong`, a fact about the constant `terms`; everything
else (`bound`, `worth`, the purchase, the sale's contract and entries) is proved. -/
theorem inheritingJournal_real {T : Type} {TI : books.lots.Terms T} {terms : T}
    {gains0 : Array (Array I64 3#usize) 2#usize}
    (hlong : ∀ day, ∃ b, TI.long terms day = Result.ok b)
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ) (listed) :
    LotsJournal (inheritingLots (inheritingSell TI terms gains0) listed) inheritingUnits
      (inheritingSpec (W := W) (Z := Z) R pool) :=
  inheritingJournal R pool (inheritingSell TI terms gains0) listed
    (inheriting_sell hlong R pool) (inheriting_sell_entries hlong R pool)

end SaleLift

end Merrillfront.Simulator.Ledger.Lots
