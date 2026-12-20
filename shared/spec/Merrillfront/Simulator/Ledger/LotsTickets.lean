module

public import Merrillfront.Simulator.Ledger.LotsPassBooks

/-!
# The walk over a death's lots

`lots::pass` visits every ticket twice over (the code is generated with the same body in two
loops, and the pass-then-maybe-step-up tail twice in each). The pieces here restate that body once:
`passBranch` is what a ticket does when the decedent holds some of its pool, `tickBody` is one
visit. `body_eq_tickBody` and `body3_eq_tickBody` say, by `rfl`, that the generated loop bodies
are that, so one specification serves both loops.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

/-- What a ticket does when its pool has some of the decedent's units, or its holding is stepped. -/
def passBranch (died : Usize) (_steps : Array (Option books.lots.Step) 3#usize) (quote : U64)
    (heir : Usize) (v1 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (records : Slice books.Books)
    (i : Usize) (t : books.lots.Ticket books.lots.Scheduling) (step : Option books.lots.Step) :
    Result (alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) × Slice books.Books) := do
  let i3 ← books.lots.shard t.pool
  let (t1, index_mut_back) ← Slice.index_mut_usize records i3
  let t2 ← inheritBook.pass_lot t1 t.holding t.slot died heir
  match step with
  | none => let s := index_mut_back t2
            ok (v1, s)
  | some step1 =>
    let records2 := index_mut_back t2
    let t3 ← Slice.index_usize records2 i3
    let (q, cost) ← inheritBook.lot_entry t3 heir t.holding t.slot
    let o ← books.postings.worth q quote
    let value ←
      match o with
      | none => ok core.num.U64.MAX
      | some value1 => ok value1
    let o1 ← books.year.step_up cost value step1.share
    let basis ←
      match o1 with
      | none => ok core.num.U64.MAX
      | some basis1 => ok basis1
    let o2 ← books.year.step_up t.metadata.cost quote step1.share
    let cost1 ←
      match o2 with
      | none => ok core.num.U64.MAX
      | some cost2 => ok cost2
    let (t4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (books.lots.Ticket books.lots.Scheduling)) v1 i
    let i4 ← lift (UScalar.cast .U128 step1.share)
    let v3 ←
      if i4 >= books.postings.RATE
      then
        if step1.start_day < t.metadata.day
        then
          do
          let v4 :=
            index_mut_back1
              { t4 with metadata := { t4.metadata with cost := cost1 } }
          let (t5, index_mut_back2) ←
            alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexUsizeSlice (books.lots.Ticket
              books.lots.Scheduling)) v4 i
          ok (index_mut_back2
            {
              t5
                with
                metadata := { t5.metadata with day := step1.start_day }
            })
        else
          ok (index_mut_back1
            { t4 with metadata := { t4.metadata with cost := cost1 } })
      else
        ok (index_mut_back1
          { t4 with metadata := { t4.metadata with cost := cost1 } })
    let (t5, index_mut_back2) ← Slice.index_mut_usize records2 i3
    let t6 ← inheritBook.step_lot t5 heir t.holding t.slot q basis
    let s := index_mut_back2 t6
    ok (v3, s)

/-- One visit to the ticket `t` at position `i` of `v1`. -/
def tickBody (v : alloc.vec.Vec (Array (U64 × U64) 2#usize)) (died : Usize)
    (steps : Array (Option books.lots.Step) 3#usize) (quote : U64) (heir : Usize)
    (v1 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (records : Slice books.Books) (i : Usize)
    (t : books.lots.Ticket books.lots.Scheduling) :
    Result (alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) × Slice books.Books) := do
  let step ← Array.index_usize steps t.holding
  let unstepped ← match step with
                    | none => ok true
                    | some _ => ok false
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (U64 × U64) 2#usize)) v t.pool
  let (i2, _) ← Array.index_usize a died
  if i2 = 0#u64
  then
    if unstepped
    then ok (v1, records)
    else passBranch died steps quote heir v1 records i t step
  else passBranch died steps quote heir v1 records i t step

theorem body_eq_tickBody (v : alloc.vec.Vec (Array (U64 × U64) 2#usize)) (died : Usize)
    (steps : Array (Option books.lots.Step) 3#usize) (quote : U64) (heir : Usize)
    (v1 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (records : Slice books.Books) (i : Usize) :
    books.lots.pass_loop1.body inheritBook v died steps quote heir v1 records i = (do
      let i1 := alloc.vec.Vec.len v1
      if i < i1
      then
        let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (books.lots.Ticket
          books.lots.Scheduling)) v1 i
        let (v2, records1) ← tickBody v died steps quote heir v1 records i t
        let i3 ← i + 1#usize
        ok (ControlFlow.cont (v2, records1, i3))
      else ok (ControlFlow.done (v1, records))) := by
  unfold books.lots.pass_loop1.body tickBody passBranch
  simp only [Aeneas.Std.bind_assoc]
  rfl

theorem body3_eq_tickBody (died : Usize)
    (steps : Array (Option books.lots.Step) 3#usize) (quote : U64) (heir : Usize)
    (index : books.lots.Index) (records : Slice books.Books) (i : Usize) :
    books.lots.pass_loop3.body inheritBook died steps quote heir index records i = (do
      let i1 := alloc.vec.Vec.len index.lots
      if i < i1
      then
        let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (books.lots.Ticket
          books.lots.Scheduling)) index.lots i
        let (v, records1) ← tickBody index.pools died steps quote heir index.lots records i t
        let i3 ← i + 1#usize
        ok (ControlFlow.cont ({ index with lots := v }, records1, i3))
      else
        ok (ControlFlow.done (index.lots, index.pools, index.totals, index.purchase_pool,
          index.received, records))) := by
  unfold books.lots.pass_loop3.body tickBody passBranch
  simp only [Aeneas.Std.bind_assoc]
  rfl

/-! ## What stays true while the lots are passed -/

variable {W : Type} {D : ℕ → ℕ}

/-- The two owners' shares under a key. -/
def pairS (b : RustSpecBooks 2 W) (j : Fin 2) (heir died : ℕ) (key : Key Acct ℕ) : ℕ :=
  sharesIn ((b.records j heir).get key) + sharesIn ((b.records j died).get key)

/-- The two owners' cost under a key. -/
def pairC (b : RustSpecBooks 2 W) (j : Fin 2) (heir died : ℕ) (key : Key Acct ℕ) : ℕ :=
  basisIn ((b.records j heir).get key) + basisIn ((b.records j died).get key)

/-- **The walk's invariant**: the shard books `bm` stand for the real shards `recs`, reached from the
books `bs` before the death by the scripts `e`; no lot outside `T` has been passed; the lots have the
securities they had; the lots outside `T` are the books' own in the lot-keyed country; and the two
owners' shares and cost under a pool of the pooling country stay within the bound. -/
structure BooksInv (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W) (died heir poolCount : ℕ) (D : ℕ → ℕ)
    (T : Set (ℕ × Acct × ℕ)) (recs : Slice books.Books) (bm : ℕ → RustSpecBooks 2 W)
    (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)) (k : ℕ → Fin 2 → ℕ → Change) : Prop where
  walk : Walk Kind recs bs bm e k
  len : recs.length = shards.length
  frame : ∀ n, (bm n).holdings.cash = (bs n).holdings.cash ∧ (bm n).holdings.wrapper = (bs n).holdings.wrapper ∧
    (bm n).holdings.holding = (bs n).holdings.holding ∧ (bm n).pools = (bs n).pools ∧
    ∀ a, ((bm n).holdings.lots a).length = ((bs n).holdings.lots a).length
  same : ∀ (n : ℕ) (a : Acct) (s : ℕ), (n, a, s) ∉ T → ((bm n).holdings.lots a)[s]? = ((bs n).holdings.lots a)[s]?
  sec : ∀ (n : ℕ) (a : Acct) (s : ℕ) (blk' : Block ℕ ℕ), ((bm n).holdings.lots a)[s]? = some (some blk') →
    ∃ blk0 : Block ℕ ℕ, ((bs n).holdings.lots a)[s]? = some (some blk0) ∧ blk'.security = blk0.security
  sec' : ∀ (n : ℕ) (a : Acct) (s : ℕ) (blk0 : Block ℕ ℕ), ((bs n).holdings.lots a)[s]? = some (some blk0) →
    ∃ blk' : Block ℕ ℕ, ((bm n).holdings.lots a)[s]? = some (some blk') ∧ blk'.security = blk0.security
  us : ∀ (n : ℕ) (a : Acct) (s : ℕ), (n, a, s) ∉ T → ∀ m, ((bm n).records 0 m).get (.lot a s) = ((bs n).records 0 m).get (.lot a s)
  canada : ∀ n p, p < poolCount → p / 8 = n →
    pairS (bm n) 1 heir died (.pool p) = pairS (bs n) 1 heir died (.pool p) ∧
      pairC (bm n) 1 heir died (.pool p) ≤ pairC (bs n) 1 heir died (.pool p) + D p
  fit : ∀ p, p < poolCount → pairS (bs (p / 8)) 1 heir died (.pool p) ≤ passBound ∧
    pairC (bs (p / 8)) 1 heir died (.pool p) + D p ≤ passBound

theorem BooksInv.mono {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} {died heir pc : ℕ} {D : ℕ → ℕ}
    {T T' : Set (ℕ × Acct × ℕ)} {recs : Slice books.Books} {bm : ℕ → RustSpecBooks 2 W}
    {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (h : BooksInv shards bs died heir pc D T recs bm e k) (sub : T ⊆ T') :
    BooksInv shards bs died heir pc D T' recs bm e k :=
  { h with
    same := fun n a s hn => h.same n a s fun m => hn (sub m)
    us := fun n a s hn => h.us n a s fun m => hn (sub m) }

/-- With two people, the order of the pair does not matter. -/
theorem pair_swap (f : ℕ → ℕ) (heir died : ℕ) (hd : died < 2) (hh : heir < 2) (ne : heir ≠ died) :
    f heir + f died = f 0 + f 1 := by
  have : (heir = 0 ∧ died = 1) ∨ (heir = 1 ∧ died = 0) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Nat.add_comm _ _

theorem keyOf_lot (b : RustSpecBooks 2 W) (a : Acct) (s sec : ℕ) (j : Fin 2)
    (h : b.pools j (b.holdings.wrapper a) = false) : b.keyOf a s sec j = .lot a s := by
  simp [Books.keyOf, Key.of, h]

theorem keyOf_pool (b : RustSpecBooks 2 W) (a : Acct) (s sec : ℕ) (j : Fin 2)
    (h : b.pools j (b.holdings.wrapper a) = true) : b.keyOf a s sec j = .pool sec := by
  simp [Books.keyOf, Key.of, h]

/-- **A pass keeps the walk's invariant**, for the lot at slot `s` of account `a` in shard `n`, once the
real shard stands for the books after. -/
theorem BooksInv.pass {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} {died heir pc : ℕ} {D : ℕ → ℕ}
    {T : Set (ℕ × Acct × ℕ)} {recs recs' : Slice books.Books} {bm : ℕ → RustSpecBooks 2 W}
    {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (bi : BooksInv shards bs died heir pc D T recs bm e k) (hd : died < 2) (hh : heir < 2) (hne : heir ≠ died)
    (n : ℕ) (raw : books.Books) (hraw : recs.val[n]? = some raw) (a : Acct) (small : a.val < 3) (s : ℕ)
    (hT : (n, a, s) ∉ T) (held : Block ℕ ℕ) (found : ((bm n).holdings.lots a)[s]? = some (some held))
    (hsh : held.security / 8 = n) (hlen' : recs'.length = shards.length)
    (ok' : ∀ j raw', recs'.val[j]? = some raw' →
      ShardOk raw' (Function.update bm n ((bm n).pass a s died (sole heir) (fun _ => none)).1 j)) :
    BooksInv shards bs died heir pc D (insert (n, a, s) T) recs'
      (Function.update bm n ((bm n).pass a s died (sole heir) (fun _ => none)).1)
      (Function.update e n (e n ++ [.pass a s died (sole heir) (fun _ => none)]))
      (Function.update k n (k n + ((bm n).pass a s died (sole heir) (fun _ => none)).2)) := by
  have okn := bi.walk.1 n raw hraw
  have run : (bm n).run [.pass a s died (sole heir) (fun _ => none)] =
      some (((bm n).pass a s died (sole heir) (fun _ => none)).1,
        ((bm n).pass a s died (sole heir) (fun _ => none)).2) := by
    simp [Books.run, Books.step, change_add_zero]
  obtain ⟨fc, fw, fh, fp, fl, fs⟩ := pass_frame (bm n) a s died (sole heir) (fun _ => none)
  have usKey : (bm n).keyOf a s held.security 0 = .lot a s := keyOf_lot _ _ _ _ _ (okn.lotKeyed a small)
  have caKey : (bm n).keyOf a s held.security 1 = .pool held.security := keyOf_pool _ _ _ _ _ (okn.pooled a small)
  obtain ⟨u1, u2, u3, u4, u5⟩ := pass_records (bm n) a s died heir hne held found 0
  obtain ⟨c1, c2, c3, c4, c5⟩ := pass_records (bm n) a s died heir hne held found 1
  rw [usKey] at u1 u2 u3 u4
  rw [caKey] at c1 c2 c3 c4
  refine ⟨walk_step bi.walk n _ _ _ run ⟨heir, hd, hh, hne, rfl, rfl⟩ ok', hlen', fun n' => ?_, fun n' a' s' hn => ?_, fun n' a' s' blk' hb => ?_,
    fun n' a' s' blk0 hb => ?_, fun n' a' s' hn m => ?_, fun n' p hp h8 => ?_, bi.fit⟩
  · by_cases hn : n' = n
    · subst hn
      simp only [Function.update_self]
      have := bi.frame n'
      refine ⟨by rw [fc, this.1], by rw [fw, this.2.1], by rw [fh, this.2.2.1], by rw [fp, this.2.2.2.1], fun a' => ?_⟩
      rw [fl, this.2.2.2.2]
    · simp only [Function.update_of_ne hn]; exact bi.frame n'
  · by_cases hn' : n' = n
    · subst hn'
      simp only [Function.update_self]
      rcases fs a' s' with same | ⟨h', -, rfl, rfl, -⟩
      · rw [same]; exact bi.same n' a' s' fun m => hn (Set.mem_insert_of_mem _ m)
      · exact absurd (Set.mem_insert _ _) hn
    · simp only [Function.update_of_ne hn']
      exact bi.same n' a' s' fun m => hn (Set.mem_insert_of_mem _ m)
  · by_cases hn' : n' = n
    · subst hn'
      simp only [Function.update_self] at hb
      rcases fs a' s' with same | ⟨h', hf, rfl, rfl, new⟩
      · rw [same] at hb; exact bi.sec n' a' s' blk' hb
      · rw [new] at hb; cases hb
        rw [found] at hf; cases hf
        obtain ⟨blk0, h0, hs⟩ := bi.sec n' a' s' _ found
        exact ⟨blk0, h0, hs⟩
    · simp only [Function.update_of_ne hn'] at hb; exact bi.sec n' a' s' blk' hb
  · obtain ⟨blk'', h'', hs⟩ := bi.sec' n' a' s' blk0 hb
    by_cases hn' : n' = n
    · subst hn'
      simp only [Function.update_self]
      rcases fs a' s' with same | ⟨h', hf, rfl, rfl, new⟩
      · exact ⟨blk'', by rw [same]; exact h'', hs⟩
      · rw [h''] at hf; cases hf
        exact ⟨_, new, hs⟩
    · simp only [Function.update_of_ne hn']; exact ⟨blk'', h'', hs⟩
  · by_cases hn' : n' = n
    · subst hn'
      simp only [Function.update_self]
      have ne : Key.lot a' s' ≠ (Key.lot a s : Key Acct ℕ) := by
        intro h; injection h with h1 h2; subst h1; subst h2; exact hn (Set.mem_insert _ _)
      rw [u1 m _ ne]
      exact bi.us n' a' s' (fun mem => hn (Set.mem_insert_of_mem _ mem)) m
    · simp only [Function.update_of_ne hn']
      exact bi.us n' a' s' (fun mem => hn (Set.mem_insert_of_mem _ mem)) m
  · by_cases hn' : n' = n
    · subst hn'
      simp only [Function.update_self]
      by_cases hp' : p = held.security
      · subst hp'
        have hS := bi.canada n' _ hp hsh
        unfold pairS pairC at hS ⊢
        constructor <;> omega
      · have ne : Key.pool p ≠ (Key.pool held.security : Key Acct ℕ) := fun h => hp' (by injection h)
        have := bi.canada n' p hp h8
        unfold pairS pairC at this ⊢
        rw [c1 heir _ ne, c1 died _ ne]
        exact this
    · simp only [Function.update_of_ne hn']
      exact bi.canada n' p hp h8

theorem run_stepUp {b c : RustSpecBooks 2 W} {ch : Fin 2 → ℕ → Change} {j : Fin 2} {m : ℕ}
    {key : Key Acct ℕ} {q v : ℕ} (h : b.run [.stepUp j m key q v] = some (c, ch)) :
    ∃ cost, b.rebase j m key q v = some (c, cost) := by
  simp only [Books.run, Books.step, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨a, b1, ⟨c1, cost, hr, he⟩, a1, b2, he2, he3⟩ := h
  simp only [Prod.mk.injEq] at he he2 he3
  obtain ⟨rfl, -⟩ := he
  obtain ⟨rfl, -⟩ := he2
  obtain ⟨rfl, -⟩ := he3
  exact ⟨cost, hr⟩

/-- **A step-up of the heir's lot keeps the walk's invariant**: the lot-keyed country's entry of
that lot, and nothing else, is restated. -/
theorem BooksInv.step {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} {died heir pc : ℕ} {D : ℕ → ℕ}
    {T : Set (ℕ × Acct × ℕ)} {recs recs' : Slice books.Books} {bm : ℕ → RustSpecBooks 2 W}
    {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (bi : BooksInv shards bs died heir pc D T recs bm e k) (hh : heir < 2) (n : ℕ) (a : Acct) (s : ℕ) (hT : (n, a, s) ∈ T)
    (c : RustSpecBooks 2 W) (ch : Fin 2 → ℕ → Change) (q v : ℕ) (held : Lot)
    (found : ((bm n).records 0 heir).get (.lot a s) = some held) (pos : 0 < held.shares) (hq : q = held.shares)
    (hrun : (bm n).run [.stepUp 0 heir (.lot a s) q v] = some (c, ch))
    (hhold : c.holdings = (bm n).holdings) (hpools : c.pools = (bm n).pools)
    (hlen' : recs'.length = shards.length)
    (ok' : ∀ j raw', recs'.val[j]? = some raw' → ShardOk raw' (Function.update bm n c j)) :
    BooksInv shards bs died heir pc D T recs' (Function.update bm n c)
      (Function.update e n (e n ++ [.stepUp 0 heir (.lot a s) q v]))
      (Function.update k n (k n + ch)) := by
  obtain ⟨cost, hreb⟩ := run_stepUp hrun
  have hget := rebase_get hreb found pos hq
  refine ⟨walk_step bi.walk n _ c ch hrun ⟨rfl, hh⟩ ok', hlen', fun n' => ?_, fun n' a' s' hn => ?_,
    fun n' a' s' blk' hb => ?_, fun n' a' s' blk0 hb => ?_, fun n' a' s' hn m => ?_, fun n' p hp h8 => ?_, bi.fit⟩
  · by_cases hn : n' = n
    · subst hn
      simp only [Function.update_self, hhold, hpools]
      exact bi.frame n'
    · simp only [Function.update_of_ne hn]; exact bi.frame n'
  · by_cases hn' : n' = n
    · subst hn'; simp only [Function.update_self, hhold]; exact bi.same n' a' s' hn
    · simp only [Function.update_of_ne hn']; exact bi.same n' a' s' hn
  · by_cases hn' : n' = n
    · subst hn'; simp only [Function.update_self, hhold] at hb; exact bi.sec n' a' s' blk' hb
    · simp only [Function.update_of_ne hn'] at hb; exact bi.sec n' a' s' blk' hb
  · obtain ⟨blk', h', hs⟩ := bi.sec' n' a' s' blk0 hb
    by_cases hn' : n' = n
    · subst hn'; simp only [Function.update_self, hhold]; exact ⟨blk', h', hs⟩
    · simp only [Function.update_of_ne hn']; exact ⟨blk', h', hs⟩
  · by_cases hn' : n' = n
    · subst hn'
      simp only [Function.update_self]
      rw [hget 0 m (.lot a' s')]
      have : ¬ ((0 : Fin 2) = 0 ∧ m = heir ∧ (Key.lot a' s' : Key Acct ℕ) = Key.lot a s) := by
        rintro ⟨-, -, h⟩
        injection h with h1 h2
        subst h1; subst h2; exact hn hT
      split_ifs
      exact bi.us n' a' s' hn m
    · simp only [Function.update_of_ne hn']
      exact bi.us n' a' s' hn m
  · by_cases hn' : n' = n
    · subst hn'
      simp only [Function.update_self]
      have := bi.canada n' p hp h8
      unfold pairS pairC at this ⊢
      have e1 : (c.records 1 heir).get (.pool p) = ((bm n').records 1 heir).get (.pool p) := by
        rw [hget 1 heir _]; simp
      have e2 : (c.records 1 died).get (.pool p) = ((bm n').records 1 died).get (.pool p) := by
        rw [hget 1 died _]; simp
      rw [e1, e2]
      exact this
    · simp only [Function.update_of_ne hn']
      exact bi.canada n' p hp h8

theorem pass_gain_zero (b : RustSpecBooks 2 W) (a : Acct) (s died : ℕ) (heirs : Ownership ℕ) (j : Fin 2) (m : ℕ) :
    (((b.pass a s died heirs (fun _ => none)).2) j m).gain = 0 := by
  unfold Books.pass
  split
  · simp [Valued.report]
  · rfl

theorem gain_update_pass {k : ℕ → Fin 2 → ℕ → Change} (n : ℕ) (ch : Fin 2 → ℕ → Change)
    (z : ∀ j m, (ch j m).gain = 0) (died : ℕ) (n' : ℕ) :
    ((Function.update k n (k n + ch)) n' 1 died).gain = (k n' 1 died).gain := by
  by_cases h : n' = n
  · subst h; simp [z]
  · simp [Function.update_of_ne h]

/-- What one visit may do to the ticket vector: the ticket at `i` has its schedule rewritten, and no
other element changes. -/
def VecOk (v1 v1' : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (i : ℕ)
    (t : books.lots.Ticket books.lots.Scheduling) : Prop :=
  v1'.val.length = v1.val.length ∧ (∀ j, j ≠ i → v1'.val[j]? = v1.val[j]?) ∧
    ∃ t' : books.lots.Ticket books.lots.Scheduling, v1'.val[i]? = some t' ∧ t'.holding = t.holding ∧
      t'.slot = t.slot ∧ t'.pool = t.pool ∧ t'.metadata.entered = t.metadata.entered

/-- Putting a shard that stands for new books in place of one keeps every shard standing for its books. -/
theorem ok_set {recs : Slice books.Books} {bm : ℕ → RustSpecBooks 2 W}
    (okold : ∀ j raw', recs.val[j]? = some raw' → ShardOk raw' (bm j)) (i3 : Usize) (t2 : books.Books)
    (b1 : RustSpecBooks 2 W) (hnew : ShardOk t2 b1) (hlt : i3.val < recs.val.length) :
    ∀ j raw', (recs.set i3 t2).val[j]? = some raw' → ShardOk raw' (Function.update bm i3.val b1 j) := by
  intro j raw' hj
  rw [Slice.set_val_eq, List.getElem?_set] at hj
  by_cases hji : i3.val = j
  · simp only [hji, ↓reduceIte, show j < recs.val.length from by omega] at hj
    cases hj
    rw [← hji, Function.update_self]
    exact hnew
  · simp only [hji, ↓reduceIte] at hj
    rw [Function.update_of_ne (Ne.symm hji)]
    exact okold j raw' hj

theorem vecOk_set {v1 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)} {i : Usize}
    {t : books.lots.Ticket books.lots.Scheduling} (hv : v1.val[i.val]? = some t)
    (t' : books.lots.Ticket books.lots.Scheduling) (h1 : t'.holding = t.holding) (h2 : t'.slot = t.slot)
    (h3 : t'.pool = t.pool) (h4 : t'.metadata.entered = t.metadata.entered) :
    VecOk v1 (v1.set i t') i.val t := by
  have lt := (List.getElem?_eq_some_iff.mp hv).1
  refine ⟨by simp, fun j hj => ?_, t', by simp [List.getElem?_set_self lt], h1, h2, h3, h4⟩
  simp [List.getElem?_set_ne (Ne.symm hj)]

theorem vecOk_set_set {v1 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)} {i : Usize}
    {t : books.lots.Ticket books.lots.Scheduling} (hv : v1.val[i.val]? = some t)
    (t' t'' : books.lots.Ticket books.lots.Scheduling) (h1 : t''.holding = t.holding) (h2 : t''.slot = t.slot)
    (h3 : t''.pool = t.pool) (h4 : t''.metadata.entered = t.metadata.entered) :
    VecOk v1 ((v1.set i t').set i t'') i.val t := by
  have lt := (List.getElem?_eq_some_iff.mp hv).1
  refine ⟨by simp, fun j hj => ?_, t'', by simp [List.getElem?_set_self (by simpa using lt)], h1, h2, h3, h4⟩
  simp [List.getElem?_set_ne (Ne.symm hj)]

/-- **The pass of a lot has room**, whichever country: the lot-keyed country's entries under the lot
are still the books' own, and the pooling country's pair under the pool is within the bound. -/
theorem pass_rooms {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    {died heir quote fx : ℕ} (hd : died < 2) (hh : heir < 2) (hne : heir ≠ died)
    (fits : PassFits index bs died quote fx)
    {T : Set (ℕ × Acct × ℕ)} {recs : Slice books.Books} {bm : ℕ → RustSpecBooks 2 W}
    {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (bi : BooksInv shards bs died heir index.pools.val.length D T recs bm e k)
    (n : ℕ) (raw : books.Books) (hraw : recs.val[n]? = some raw) (a : Acct) (small : a.val < 3) (s : ℕ)
    (hT : (n, a, s) ∉ T) (blk : Block ℕ ℕ) (found : ((bm n).holdings.lots a)[s]? = some (some blk))
    (hsec : blk.security < index.pools.val.length) (hs8 : blk.security / 8 = n) :
    ∀ held, ((bm n).holdings.lots a)[s]? = some (some held) → ∀ (j : Fin 2) (member : ℕ),
      ((bm n).records j member).Room ((bm n).keyOf a s held.security j)
        (sharesIn (((bm n).records j died).get ((bm n).keyOf a s held.security j)))
        (basisIn (((bm n).records j died).get ((bm n).keyOf a s held.security j))) := by
  intro held hfound j member
  rw [found] at hfound
  cases hfound
  have okn := bi.walk.1 n raw hraw
  have slots : ∑ a', ((bm n).holdings.lots a').length < Usize.max := by
    have := fits.slots n
    simp only [(bi.frame n).2.2.2.2] at *
    exact this
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · have key : (bm n).keyOf a s blk.security 0 = .lot a s := keyOf_lot _ _ _ _ _ (okn.lotKeyed a small)
    rw [key]
    have us := bi.us n a s hT
    have hu := fits.usLot n (.lot a s)
    refine rooms_ok okn died heir hd hh hne slots 0 _ ?_ ?_ member
    · rw [us heir, us died]
      have := pair_swap (fun m => sharesIn (((bs n).records 0 m).get (.lot a s))) heir died hd hh hne
      omega
    · rw [us heir, us died]
      have := pair_swap (fun m => basisIn (((bs n).records 0 m).get (.lot a s))) heir died hd hh hne
      omega
  · have key : (bm n).keyOf a s blk.security 1 = .pool blk.security := keyOf_pool _ _ _ _ _ (okn.pooled a small)
    rw [key]
    have c := bi.canada n blk.security hsec hs8
    have f := bi.fit blk.security hsec
    rw [hs8] at f
    unfold pairS pairC at c f
    exact rooms_ok okn died heir hd hh hne slots 1 _ (by omega) (by omega) member

/-- **A visit to a ticket whose lot is passed** (with the step-up, if its holding has one). -/
theorem passBranch_spec {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {died heir : Usize} (hd : died.val < 2) (hheir : heir.val = 1 - died.val)
    {quote fx : U64} (fits : PassFits index bs died.val quote.val fx.val)
    (steps : Array (Option books.lots.Step) 3#usize)
    {T : Set (ℕ × Acct × ℕ)} {recs : Slice books.Books} {bm : ℕ → RustSpecBooks 2 W}
    {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (bi : BooksInv shards bs died.val heir.val index.pools.val.length D T recs bm e k)
    (v1 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (i : Usize)
    (t : books.lots.Ticket books.lots.Scheduling) (hv : v1.val[i.val]? = some t) (ht : t ∈ index.lots.val)
    (hT : (t.pool.val / 8, Acct.of t.holding, t.slot.val) ∉ T) (step : Option books.lots.Step) :
    passBranch died steps quote heir v1 recs i t step ⦃ out =>
      ∃ bm' e' k', BooksInv shards bs died.val heir.val index.pools.val.length D
          (insert (t.pool.val / 8, Acct.of t.holding, t.slot.val) T) out.2 bm' e' k' ∧
        (∀ n, (k' n 1 died.val).gain = (k n 1 died.val).gain) ∧ VecOk v1 out.1 i.val t ⦄ := by
  obtain ⟨tshard, thold⟩ := inv.ticketShard t ht
  obtain ⟨blk, hblk, hsec, hpool⟩ := inv.live t ht
  have hne : heir.val ≠ died.val := by omega
  have hh : heir.val < 2 := by omega
  have small : (Acct.of t.holding).val < 3 := by simpa [Acct.of] using thold
  have slen : t.pool.val / 8 < recs.length := by rw [bi.len]; exact tshard
  obtain ⟨raw, hraw⟩ : ∃ raw, recs.val[t.pool.val / 8]? = some raw :=
    ⟨_, List.getElem?_eq_getElem (by simpa using slen)⟩
  have okn := bi.walk.1 _ raw hraw
  have found : ((bm (t.pool.val / 8)).holdings.lots (Acct.of t.holding))[t.slot.val]? = some (some blk) := by
    rw [bi.same _ _ _ hT]; exact hblk
  unfold passBranch
  step with shard_spec t.pool as ⟨i3, hi3⟩
  step with Slice.index_mut_usize_spec recs i3 (by omega) as ⟨t1, back, hx, hy⟩
  have t1raw : t1 = raw := by
    have h := hraw
    rw [← hi3] at h
    obtain ⟨_, hq⟩ := List.getElem?_eq_some_iff.mp h
    rw [hx]; exact hq
  subst t1raw
  have rooms := pass_rooms hd hh hne fits bi _ _ hraw _ small _ hT blk found (by rw [hsec]; exact hpool) (by rw [hsec])
  simp only [inheritBook]
  step with pass_lot_spec okn.represents t.holding t.slot died heir
    (by have o := okn.opened; simp at o ⊢; omega) (by omega)
    (by simpa [Acct.of] using rooms) as ⟨t2, hacc, hrep2, hrun2⟩
  have okb1 : ShardOk t2 ((bm (t.pool.val / 8)).pass (Acct.of t.holding) t.slot.val died.val (sole heir.val)
      (fun _ => none)).1 :=
    shardOk_pass okn (Acct.of t.holding) small t.slot.val died.val (sole heir.val) _ (by simp [sole]; omega)
      hrep2 hacc
  have hlt : i3.val < recs.val.length := by have : recs.length = recs.val.length := rfl; omega
  have okrecs := ok_set bi.walk.1 i3 t2 _ okb1 hlt
  rw [hi3] at okrecs
  have bi1 := bi.pass hd (by omega) hne _ t1 hraw _ small _ hT blk found (by rw [hsec]) (by rw [Slice.set_length]; exact bi.len) okrecs
  rw [hy] at *
  have gz := gain_update_pass (k := k) (t.pool.val / 8) _ (pass_gain_zero (bm (t.pool.val / 8)) (Acct.of t.holding)
    t.slot.val died.val (sole heir.val)) died.val
  cases step with
  | none =>
    refine (WP.spec_ok _).mpr ⟨_, _, _, bi1, gz, ?_⟩
    exact ⟨rfl, fun _ _ => rfl, t, hv, rfl, rfl, rfl, rfl⟩
  | some step1 =>
    have ownedBlk := okn.blockOwned _ small _ blk found
    have posQ := heir_entry_pos (bm (t.pool.val / 8)) (Acct.of t.holding) t.slot.val died.val heir.val
      hd hh hne blk found ownedBlk 0
    have usKey : (bm (t.pool.val / 8)).keyOf (Acct.of t.holding) t.slot.val blk.security 0 =
        .lot (Acct.of t.holding) t.slot.val := keyOf_lot _ _ _ _ _ (okn.lotKeyed _ small)
    rw [usKey] at posQ
    obtain ⟨-, -, u3, u4, -⟩ := pass_records (bm (t.pool.val / 8)) (Acct.of t.holding) t.slot.val died.val heir.val
      hne blk found 0
    rw [usKey] at u3 u4
    have us := bi.us _ _ _ hT
    have hu := fits.usLot (t.pool.val / 8) (.lot (Acct.of t.holding) t.slot.val)
    have hw := fits.worth (t.pool.val / 8) (.lot (Acct.of t.holding) t.slot.val)
    have sw := pair_swap (fun m => sharesIn (((bs (t.pool.val / 8)).records 0 m).get (.lot (Acct.of t.holding) t.slot.val)))
      heir.val died.val hd hh hne
    have cw := pair_swap (fun m => basisIn (((bs (t.pool.val / 8)).records 0 m).get (.lot (Acct.of t.holding) t.slot.val)))
      heir.val died.val hd hh hne
    rw [us heir.val, us died.val] at u3 u4
    step with Slice.index_usize_spec (recs.set i3 t2) i3 (by rw [Slice.set_length]; omega) as ⟨t3, ht3⟩
    have t3eq : t3 = t2 := by
      rw [ht3]; simp [Slice.set_val_eq]
    subst t3eq
    step with lot_entry_spec hrep2 heir t.holding t.slot as ⟨q, cost, he1, he2⟩
    step with Merrillfront.Simulator.Ledger.worth_spec q quote as ⟨o, ho⟩
    have qle : q.val ≤ sharesIn (((bs (t.pool.val / 8)).records 0 0).get (.lot (Acct.of t.holding) t.slot.val)) +
        sharesIn (((bs (t.pool.val / 8)).records 0 1).get (.lot (Acct.of t.holding) t.slot.val)) := by
      omega
    have tg := top_gt_bound
    obtain ⟨w, hwS, hwB⟩ : ∃ w, worthV (sharesIn (((bs (t.pool.val / 8)).records 0 0).get
        (.lot (Acct.of t.holding) t.slot.val)) + sharesIn (((bs (t.pool.val / 8)).records 0 1).get
        (.lot (Acct.of t.holding) t.slot.val))) quote.val = some w ∧ w ≤ passBound := by
      unfold lotsWorth at hw
      cases hh : worthV (sharesIn (((bs (t.pool.val / 8)).records 0 0).get (.lot (Acct.of t.holding) t.slot.val)) +
          sharesIn (((bs (t.pool.val / 8)).records 0 1).get (.lot (Acct.of t.holding) t.slot.val))) quote.val with
      | none => rw [hh] at hw; simp at hw; omega
      | some w => rw [hh] at hw; exact ⟨w, rfl, by simpa using hw⟩
    obtain ⟨v, hv'⟩ := worth_defined_of_le qle le_rfl hwS
    have vle : v ≤ w := worth_mono qle le_rfl hv' hwS
    obtain ⟨value, rfl, hvalue⟩ : ∃ value, o = some value ∧ value.val = v := by
      cases o with
      | none => rw [hv'] at ho; simp at ho
      | some x => rw [hv'] at ho; simp at ho; exact ⟨x, rfl, ho⟩
    simp only []
    have hcost : cost.val = basisIn (((Books.pass (bm (t.pool.val / 8)) (Acct.of t.holding) t.slot.val died.val
        (sole heir.val) fun _ => none).1.records 0 heir.val).get (.lot (Acct.of t.holding) t.slot.val)) := he2
    step with Year.step_up_between cost value step1.share as ⟨o1, x, ho1, lo1, hi1⟩
    subst ho1
    simp only []
    step with Year.step_up_spec t.metadata.cost quote step1.share as ⟨o2, x2, ho2, hx2⟩
    subst ho2
    simp only []
    have hvi : i.val < v1.val.length := (List.getElem?_eq_some_iff.mp hv).1
    step with alloc.vec.Vec.index_mut_usize_spec v1 i (by simpa using hvi) as ⟨t4, back1, ht4, hback1⟩
    simp only [lift, bind_ok]
    refine WP.spec_bind (Pₘ := fun v3 => VecOk v1 v3 i.val t) ?_ fun v3 hv3 => ?_
    · have t4eq : t4 = t := by rw [ht4]; exact Option.some.inj ((List.getElem?_eq_getElem hvi).symm.trans hv)
      subst t4eq
      subst hback1
      split_ifs
      · step as ⟨t5, back2, ht5, hback2⟩
        subst hback2
        simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self] at ht5
        subst ht5
        exact vecOk_set_set hv _ _ rfl rfl rfl rfl
      · exact (WP.spec_ok _).mpr (vecOk_set hv _ rfl rfl rfl rfl)
      · exact (WP.spec_ok _).mpr (vecOk_set hv _ rfl rfl rfl rfl)
    · step with Slice.index_mut_usize_spec (recs.set i3 t3) i3 (by rw [Slice.set_length]; omega) as ⟨t5, back2, ht5, hback2⟩
      have t5eq : t5 = t3 := by rw [ht5]; simp [Slice.set_val_eq]
      subst t5eq
      subst hback2
      obtain ⟨held, hheld⟩ : ∃ held, (((Books.pass (bm (t.pool.val / 8)) (Acct.of t.holding) t.slot.val died.val
          (sole heir.val) fun _ => none).1.records 0 heir.val).get (.lot (Acct.of t.holding) t.slot.val)) = some held := by
        cases hg : ((Books.pass (bm (t.pool.val / 8)) (Acct.of t.holding) t.slot.val died.val
          (sole heir.val) fun _ => none).1.records 0 heir.val).get (.lot (Acct.of t.holding) t.slot.val) with
        | none => rw [hg] at posQ; simp [sharesIn] at posQ
        | some held => exact ⟨held, rfl⟩
      have hqs : q.val = held.shares := by rw [he1, hheld]; rfl
      have hcb : cost.val = held.basis := by rw [hcost, hheld]; rfl
      have room := bound_room
      have hmax : x.val ≤ max cost.val value.val := hi1
      have hfit : held.basis + x.val ≤ U64.max := by
        rw [hheld] at posQ
        have h1 := hu.2
        omega
      step with step_lot_spec hrep2 heir t.holding t.slot q x held
        (by rw [← hheld]) (by omega) (by omega) hfit as ⟨t6, closing, hrep6, hacc6, hhold6, hpools6, hrun6⟩
      have okb2 : ShardOk t6 closing := shardOk_rebase okb1 hrep6 hhold6 hpools6 hacc6
      have okrecs2 := ok_set (bi1.walk.1) i3 t6 closing okb2 (by rw [Slice.set_val_eq, List.length_set]; omega)
      rw [hi3] at okrecs2
      have bi2 := BooksInv.step bi1 (by omega) (t.pool.val / 8) (Acct.of t.holding) t.slot.val (Set.mem_insert _ _) closing _
        q.val x.val held (by simpa using hheld) (by rw [← hqs]; omega) hqs (by simpa using hrun6)
        (by simpa using hhold6) (by simpa using hpools6) (by rw [Slice.set_length, Slice.set_length]; exact bi.len) okrecs2
      refine ⟨_, _, _, bi2, ?_, hv3⟩
      intro n'
      refine (gain_update_pass (t.pool.val / 8) _ ?_ died.val n').trans (gz n')
      intro j m
      simp only [Books.only]
      split_ifs <;> rfl

/-- **One visit to a ticket.** -/
theorem tickBody_spec {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {died heir : Usize} (hd : died.val < 2) (hheir : heir.val = 1 - died.val)
    {quote fx : U64} (fits : PassFits index bs died.val quote.val fx.val)
    (steps : Array (Option books.lots.Step) 3#usize)
    {T : Set (ℕ × Acct × ℕ)} {recs : Slice books.Books} {bm : ℕ → RustSpecBooks 2 W}
    {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (bi : BooksInv shards bs died.val heir.val index.pools.val.length D T recs bm e k)
    (v1 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (i : Usize)
    (t : books.lots.Ticket books.lots.Scheduling) (hv : v1.val[i.val]? = some t) (ht : t ∈ index.lots.val)
    (hT : (t.pool.val / 8, Acct.of t.holding, t.slot.val) ∉ T) :
    tickBody index.pools died steps quote heir v1 recs i t ⦃ out =>
      ∃ bm' e' k', BooksInv shards bs died.val heir.val index.pools.val.length D
          (insert (t.pool.val / 8, Acct.of t.holding, t.slot.val) T) out.2 bm' e' k' ∧
        (∀ n, (k' n 1 died.val).gain = (k n 1 died.val).gain) ∧ VecOk v1 out.1 i.val t ⦄ := by
  obtain ⟨tshard, thold⟩ := inv.ticketShard t ht
  obtain ⟨blk, hblk, hsec, hpool⟩ := inv.live t ht
  unfold tickBody
  step with Array.index_usize_spec steps t.holding (by simpa using thold) as ⟨step, hstep⟩
  have hpass := passBranch_spec inv hd hheir fits steps bi v1 i t hv ht hT step
  cases step with
  | none =>
    simp only [bind_ok]
    step with alloc.vec.Vec.index_usize_spec index.pools t.pool (by simpa using hpool) as ⟨a, ha⟩
    step with Array.index_usize_spec a died (by simpa using hd) as ⟨i2, c2, hi2⟩
    by_cases h0 : i2 = 0#u64
    · simp only [h0, ↓reduceIte]
      exact (WP.spec_ok _).mpr ⟨bm, e, k, bi.mono (Set.subset_insert _ _), fun _ => rfl,
        rfl, fun _ _ => rfl, t, hv, rfl, rfl, rfl, rfl⟩
    · simp only [h0, ↓reduceIte]
      exact hpass
  | some s =>
    simp only [bind_ok]
    step with alloc.vec.Vec.index_usize_spec index.pools t.pool (by simpa using hpool) as ⟨a, ha⟩
    step with Array.index_usize_spec a died (by simpa using hd) as ⟨i2, c2, hi2⟩
    by_cases h0 : i2 = 0#u64
    · simp only [h0, ↓reduceIte, Bool.false_eq_true]
      exact hpass
    · simp only [h0, ↓reduceIte]
      exact hpass

end Merrillfront.Simulator.Ledger.Lots
