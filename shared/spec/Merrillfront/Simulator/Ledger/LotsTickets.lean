module

public import Merrillfront.Simulator.Ledger.LotsPassBooks

/-!
# The walk over a death's lots

`lots::pass` visits every ticket, and passes every lot (the code is generated with the same body
in two loops). The pieces here restate that body once: `passBranch` is the pass of a ticket's lot
and the step-up its holding may have, `tickBody` is one visit. `body_eq_tickBody` and
`body3_eq_tickBody` say that the generated loop bodies are that, so one specification serves both
loops.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

/-- What a ticket does: its lot is passed, and stepped up if its holding is. -/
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
def tickBody (died : Usize)
    (steps : Array (Option books.lots.Step) 3#usize) (quote : U64) (heir : Usize)
    (v1 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (records : Slice books.Books) (i : Usize)
    (t : books.lots.Ticket books.lots.Scheduling) :
    Result (alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) × Slice books.Books) := do
  let step ← Array.index_usize steps t.holding
  passBranch died steps quote heir v1 records i t step

theorem body_eq_tickBody (died : Usize)
    (steps : Array (Option books.lots.Step) 3#usize) (quote : U64) (heir : Usize)
    (v1 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (records : Slice books.Books) (i : Usize) :
    books.lots.pass_loop1.body inheritBook died steps quote heir v1 records i = (do
      let i1 := alloc.vec.Vec.len v1
      if i < i1
      then
        let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (books.lots.Ticket
          books.lots.Scheduling)) v1 i
        let (v2, records1) ← tickBody died steps quote heir v1 records i t
        let i3 ← i + 1#usize
        ok (ControlFlow.cont (v2, records1, i3))
      else ok (ControlFlow.done (v1, records))) := by
  unfold books.lots.pass_loop1.body tickBody passBranch
  simp only [Aeneas.Std.bind_assoc]
  congr 1
  congr 1; funext t
  congr 1; funext step
  congr 1; funext i2
  congr 1; funext x
  obtain ⟨t1, back⟩ := x
  exact (Aeneas.Std.bind_assoc ..).symm

theorem body3_eq_tickBody (died : Usize)
    (steps : Array (Option books.lots.Step) 3#usize) (quote : U64) (heir : Usize)
    (index : books.lots.Index) (records : Slice books.Books) (i : Usize) :
    books.lots.pass_loop3.body inheritBook died steps quote heir index records i = (do
      let i1 := alloc.vec.Vec.len index.lots
      if i < i1
      then
        let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (books.lots.Ticket
          books.lots.Scheduling)) index.lots i
        let (v, records1) ← tickBody died steps quote heir index.lots records i t
        let i3 ← i + 1#usize
        ok (ControlFlow.cont ({ index with lots := v }, records1, i3))
      else
        ok (ControlFlow.done (index.lots, index.pools, index.totals, index.purchase_pool,
          index.received, records))) := by
  unfold books.lots.pass_loop3.body tickBody passBranch
  simp only [Aeneas.Std.bind_assoc]
  congr 1
  congr 1; funext t
  congr 1; funext step
  congr 1; funext i2
  congr 1; funext x
  obtain ⟨t1, back⟩ := x
  exact (Aeneas.Std.bind_assoc ..).symm

/-! ## What stays true while the lots are passed -/

variable {W : Type}

/-- The two owners' shares under a key. -/
def pairS (b : RustSpecBooks 2 W) (j : Fin 2) (heir died : ℕ) (key : Key Acct ℕ) : ℕ :=
  sharesIn ((b.records j heir).get key) + sharesIn ((b.records j died).get key)

/-- The two owners' cost under a key. -/
def pairC (b : RustSpecBooks 2 W) (j : Fin 2) (heir died : ℕ) (key : Key Acct ℕ) : ℕ :=
  basisIn ((b.records j heir).get key) + basisIn ((b.records j died).get key)

/-- **Where the walk leaves the costs**: the two owners' Canadian cost of each pool, and the heir's US
cost of the lot in each slot of each holding of each shard once it is visited. -/
structure Target where
  pool : ℕ → ℕ
  lot : ℕ → Acct → ℕ → ℕ

/-- The target with the cost of one lot set. -/
def Target.setLot (D : Target) (n : ℕ) (a : Acct) (s v : ℕ) : Target :=
  { D with lot := fun n' a' s' => if n' = n ∧ a' = a ∧ s' = s then v else D.lot n' a' s' }

@[simp] theorem Target.setLot_pool (D : Target) (n : ℕ) (a : Acct) (s v : ℕ) : (D.setLot n a s v).pool = D.pool := rfl

@[simp] theorem Target.setLot_self (D : Target) (n : ℕ) (a : Acct) (s v : ℕ) : (D.setLot n a s v).lot n a s = v := by
  simp [Target.setLot]

theorem Target.setLot_ne (D : Target) {n n' : ℕ} {a a' : Acct} {s s' : ℕ} (v : ℕ) (h : (n', a', s') ≠ (n, a, s)) :
    (D.setLot n a s v).lot n' a' s' = D.lot n' a' s' := by
  simp only [Target.setLot]
  split_ifs with c
  · obtain ⟨rfl, rfl, rfl⟩ := c
    exact absurd rfl h
  · rfl

theorem Target.setLot_setLot (D : Target) (n : ℕ) (a : Acct) (s v w : ℕ) :
    (D.setLot n a s v).setLot n a s w = D.setLot n a s w := by
  simp only [Target.setLot, Target.mk.injEq, true_and]
  funext n' a' s'
  split_ifs <;> rfl

theorem Target.setLot_eq (D : Target) (n : ℕ) (a : Acct) (s v : ℕ) (h : D.lot n a s = v) : D.setLot n a s v = D := by
  obtain ⟨pool, lot⟩ := D
  simp only [Target.setLot, Target.mk.injEq, true_and]
  funext n' a' s'
  split_ifs with c
  · obtain ⟨rfl, rfl, rfl⟩ := c
    exact h.symm
  · rfl

variable {D : Target}

/-- **The walk's invariant**: the shard books `bm` stand for the real shards `recs`, reached from the
books `bs` before the death by the scripts `e`; no lot outside `T` has been passed, and every lot in `T`
has, the heir holding the two owners' shares of it at the cost `D` says; the lots have the securities
they had; the lots outside `T` are the books' own in the lot-keyed country; and the two owners' shares
under a pool of the pooling country are what they were, and their cost what `D` says, within the
bound. -/
structure BooksInv (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W) (died heir poolCount : ℕ) (D : Target)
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
  canada : ∀ n p, p / 8 = n →
    pairS (bm n) 1 heir died (.pool p) = pairS (bs n) 1 heir died (.pool p) ∧
      pairC (bm n) 1 heir died (.pool p) = D.pool p
  fit : ∀ p, p < poolCount → pairS (bs (p / 8)) 1 heir died (.pool p) ≤ passBound ∧ D.pool p ≤ passBound
  passed : ∀ (n : ℕ) (a : Acct) (s : ℕ), (n, a, s) ∈ T → ∀ blk : Block ℕ ℕ,
    ((bs n).holdings.lots a)[s]? = some (some blk) →
      ((bm n).holdings.lots a)[s]? = some (some (blk.pass died (sole heir)))
  usDone : ∀ (n : ℕ) (a : Acct) (s : ℕ), (n, a, s) ∈ T →
    sharesIn (((bm n).records 0 heir).get (.lot a s)) = pairS (bs n) 0 heir died (.lot a s) ∧
      basisIn (((bm n).records 0 heir).get (.lot a s)) = D.lot n a s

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
real shard stands for the books after: the heir holds the two owners' shares of the lot, at their cost. -/
theorem BooksInv.pass {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} {died heir pc : ℕ} {D : Target}
    {T : Set (ℕ × Acct × ℕ)} {recs recs' : Slice books.Books} {bm : ℕ → RustSpecBooks 2 W}
    {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (bi : BooksInv shards bs died heir pc D T recs bm e k) (hd : died < 2) (hh : heir < 2) (hne : heir ≠ died)
    (n : ℕ) (raw : books.Books) (hraw : recs.val[n]? = some raw) (a : Acct) (small : a.val < 3) (s : ℕ)
    (hT : (n, a, s) ∉ T) (held : Block ℕ ℕ) (found : ((bm n).holdings.lots a)[s]? = some (some held))
    (hsh : held.security / 8 = n) (hlen' : recs'.length = shards.length)
    (ok' : ∀ j raw', recs'.val[j]? = some raw' →
      ShardOk raw' (Function.update bm n ((bm n).pass a s died (sole heir) (fun _ => none)).1 j)) :
    BooksInv shards bs died heir pc (D.setLot n a s (pairC (bs n) 0 heir died (.lot a s))) (insert (n, a, s) T) recs'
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
    fun n' a' s' blk0 hb => ?_, fun n' a' s' hn m => ?_, fun n' p h8 => ?_, bi.fit,
    fun n' a' s' hmem blk0 hb0 => ?_, fun n' a' s' hmem => ?_⟩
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
  · rw [Target.setLot_pool]
    by_cases hn' : n' = n
    · subst hn'
      simp only [Function.update_self]
      by_cases hp' : p = held.security
      · subst hp'
        have hS := bi.canada n' _ hsh
        unfold pairS pairC at hS ⊢
        constructor <;> omega
      · have ne : Key.pool p ≠ (Key.pool held.security : Key Acct ℕ) := fun h => hp' (by injection h)
        have := bi.canada n' p h8
        unfold pairS pairC at this ⊢
        rw [c1 heir _ ne, c1 died _ ne]
        exact this
    · simp only [Function.update_of_ne hn']
      exact bi.canada n' p h8
  · by_cases hn' : n' = n
    · subst hn'
      simp only [Function.update_self]
      rcases Set.mem_insert_iff.mp hmem with heq | hold
      · obtain ⟨rfl, rfl⟩ : a' = a ∧ s' = s := by simpa using heq
        have hb := found
        rw [bi.same _ _ _ hT, hb0] at hb
        cases hb
        exact pass_found (bm n') a' s' died (sole heir) (fun _ => none) held found
      · rcases fs a' s' with same | ⟨h', -, rfl, rfl, -⟩
        · rw [same]; exact bi.passed n' a' s' hold blk0 hb0
        · exact absurd hold hT
    · simp only [Function.update_of_ne hn']
      rcases Set.mem_insert_iff.mp hmem with heq | hold
      · exact absurd (congrArg Prod.fst heq) hn'
      · exact bi.passed n' a' s' hold blk0 hb0
  · by_cases heq : (n', a', s') = (n, a, s)
    · obtain ⟨rfl, rfl, rfl⟩ : n' = n ∧ a' = a ∧ s' = s := by simpa using heq
      simp only [Function.update_self, Target.setLot_self]
      have gone := pass_died_gone (bm n') a' s' died heir hne held found
      have us := bi.us n' a' s' hT
      have z1 : sharesIn (none : Option Lot) = 0 := rfl
      have z2 : basisIn (none : Option Lot) = 0 := rfl
      rw [gone, z1, us heir, us died] at u3
      rw [gone, z2, us heir, us died] at u4
      exact ⟨u3, u4⟩
    · have hold : (n', a', s') ∈ T := (Set.mem_insert_iff.mp hmem).resolve_left heq
      rw [Target.setLot_ne _ _ heq]
      by_cases hn' : n' = n
      · subst hn'
        simp only [Function.update_self]
        have ne : Key.lot a' s' ≠ (Key.lot a s : Key Acct ℕ) := by
          intro h; injection h with h1 h2; subst h1; subst h2; exact heq rfl
        rw [u1 heir _ ne]
        exact bi.usDone n' a' s' hold
      · simp only [Function.update_of_ne hn']
        exact bi.usDone n' a' s' hold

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
that lot, and nothing else, is restated, at the cost given. -/
theorem BooksInv.step {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W} {died heir pc : ℕ} {D : Target}
    {T : Set (ℕ × Acct × ℕ)} {recs recs' : Slice books.Books} {bm : ℕ → RustSpecBooks 2 W}
    {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (bi : BooksInv shards bs died heir pc D T recs bm e k) (hh : heir < 2) (n : ℕ) (a : Acct) (s : ℕ) (hT : (n, a, s) ∈ T)
    (c : RustSpecBooks 2 W) (ch : Fin 2 → ℕ → Change) (q v : ℕ) (held : Lot)
    (found : ((bm n).records 0 heir).get (.lot a s) = some held) (pos : 0 < held.shares) (hq : q = held.shares)
    (hrun : (bm n).run [.stepUp 0 heir (.lot a s) q v] = some (c, ch))
    (hhold : c.holdings = (bm n).holdings) (hpools : c.pools = (bm n).pools)
    (hlen' : recs'.length = shards.length)
    (ok' : ∀ j raw', recs'.val[j]? = some raw' → ShardOk raw' (Function.update bm n c j)) :
    BooksInv shards bs died heir pc (D.setLot n a s v) T recs' (Function.update bm n c)
      (Function.update e n (e n ++ [.stepUp 0 heir (.lot a s) q v]))
      (Function.update k n (k n + ch)) := by
  obtain ⟨cost, hreb⟩ := run_stepUp hrun
  have hget := rebase_get hreb found pos hq
  refine ⟨walk_step bi.walk n _ c ch hrun ⟨rfl, hh⟩ ok', hlen', fun n' => ?_, fun n' a' s' hn => ?_,
    fun n' a' s' blk' hb => ?_, fun n' a' s' blk0 hb => ?_, fun n' a' s' hn m => ?_, fun n' p h8 => ?_, bi.fit,
    fun n' a' s' hmem blk0 hb0 => ?_, fun n' a' s' hmem => ?_⟩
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
  · rw [Target.setLot_pool]
    by_cases hn' : n' = n
    · subst hn'
      simp only [Function.update_self]
      have := bi.canada n' p h8
      unfold pairS pairC at this ⊢
      have e1 : (c.records 1 heir).get (.pool p) = ((bm n').records 1 heir).get (.pool p) := by
        rw [hget 1 heir _]; simp
      have e2 : (c.records 1 died).get (.pool p) = ((bm n').records 1 died).get (.pool p) := by
        rw [hget 1 died _]; simp
      rw [e1, e2]
      exact this
    · simp only [Function.update_of_ne hn']
      exact bi.canada n' p h8
  · by_cases hn' : n' = n
    · subst hn'; simp only [Function.update_self, hhold]; exact bi.passed n' a' s' hmem blk0 hb0
    · simp only [Function.update_of_ne hn']; exact bi.passed n' a' s' hmem blk0 hb0
  · by_cases heq : (n', a', s') = (n, a, s)
    · obtain ⟨rfl, rfl, rfl⟩ : n' = n ∧ a' = a ∧ s' = s := by simpa using heq
      simp only [Function.update_self, Target.setLot_self]
      rw [hget 0 heir (.lot a' s')]
      simp only [and_self, ↓reduceIte]
      have old := (bi.usDone n' a' s' hT).1
      rw [found] at old
      exact ⟨by rw [← old]; exact hq, rfl⟩
    · rw [Target.setLot_ne _ _ heq]
      by_cases hn' : n' = n
      · subst hn'
        simp only [Function.update_self]
        rw [hget 0 heir (.lot a' s')]
        have hk : (Key.lot a' s' : Key Acct ℕ) ≠ Key.lot a s := by
          intro h
          injection h with h1 h2
          subst h1; subst h2; exact heq rfl
        simp only [hk, and_false, ↓reduceIte]
        exact bi.usDone n' a' s' hmem
      · simp only [Function.update_of_ne hn']
        exact bi.usDone n' a' s' hmem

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

/-- **A lot's day after a death**: a whole step-up (a share of at least `RATE`) restarts its holding
period at the step's start day when that is earlier (IRC §1223(9)); otherwise the lot keeps its day. -/
def restarted (step : Option books.lots.Step) (day : ℕ) : ℕ :=
  match step with
  | some st => if books.postings.RATE.val ≤ st.share.val ∧ st.start_day.val < day then st.start_day.val else day
  | none => day

/-- What one visit may do to the ticket vector: the ticket at `i` has its schedule rewritten, its day
to `day`, and no other element changes. -/
def VecOk (v1 v1' : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (i : ℕ)
    (t : books.lots.Ticket books.lots.Scheduling) (day : ℕ) : Prop :=
  v1'.val.length = v1.val.length ∧ (∀ j, j ≠ i → v1'.val[j]? = v1.val[j]?) ∧
    ∃ t' : books.lots.Ticket books.lots.Scheduling, v1'.val[i]? = some t' ∧ t'.holding = t.holding ∧
      t'.slot = t.slot ∧ t'.pool = t.pool ∧ t'.metadata.entered = t.metadata.entered ∧
      t'.metadata.day.val = day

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
    (h3 : t'.pool = t.pool) (h4 : t'.metadata.entered = t.metadata.entered) {day : ℕ}
    (h5 : t'.metadata.day.val = day) :
    VecOk v1 (v1.set i t') i.val t day := by
  have lt := (List.getElem?_eq_some_iff.mp hv).1
  refine ⟨by simp, fun j hj => ?_, t', by simp [List.getElem?_set_self lt], h1, h2, h3, h4, h5⟩
  simp [List.getElem?_set_ne (Ne.symm hj)]

theorem vecOk_set_set {v1 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)} {i : Usize}
    {t : books.lots.Ticket books.lots.Scheduling} (hv : v1.val[i.val]? = some t)
    (t' t'' : books.lots.Ticket books.lots.Scheduling) (h1 : t''.holding = t.holding) (h2 : t''.slot = t.slot)
    (h3 : t''.pool = t.pool) (h4 : t''.metadata.entered = t.metadata.entered) {day : ℕ}
    (h5 : t''.metadata.day.val = day) :
    VecOk v1 ((v1.set i t').set i t'') i.val t day := by
  have lt := (List.getElem?_eq_some_iff.mp hv).1
  refine ⟨by simp, fun j hj => ?_, t'', by simp [List.getElem?_set_self (by simpa using lt)], h1, h2, h3, h4, h5⟩
  simp [List.getElem?_set_ne (Ne.symm hj)]

/-- **The pass of a lot has room**, whichever country: the lot-keyed country's entries under the lot
are still the books' own, and the pooling country's pair under the pool is within the bound. -/
theorem pass_rooms {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    {died heir quote fx : ℕ} (hd : died < 2) (hh : heir < 2) (hne : heir ≠ died)
    (fits : PassFits index shards.length bs died quote fx)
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
  have hn : n < shards.length := by
    rw [← bi.len]; simpa [Slice.length] using (List.getElem?_eq_some_iff.mp hraw).1
  have slots : ∑ a', ((bm n).holdings.lots a').length < Usize.max := by
    have := fits.slots n hn
    simp only [(bi.frame n).2.2.2.2] at *
    exact this
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · have key : (bm n).keyOf a s blk.security 0 = .lot a s := keyOf_lot _ _ _ _ _ (okn.lotKeyed a small)
    rw [key]
    have us := bi.us n a s hT
    have hu := fits.usLot n hn (.lot a s)
    refine rooms_ok okn died heir hd hh hne slots 0 _ ?_ ?_ member
    · rw [us heir, us died]
      have := pair_swap (fun m => sharesIn (((bs n).records 0 m).get (.lot a s))) heir died hd hh hne
      omega
    · rw [us heir, us died]
      have := pair_swap (fun m => basisIn (((bs n).records 0 m).get (.lot a s))) heir died hd hh hne
      omega
  · have key : (bm n).keyOf a s blk.security 1 = .pool blk.security := keyOf_pool _ _ _ _ _ (okn.pooled a small)
    rw [key]
    have c := bi.canada n blk.security hs8
    have f := bi.fit blk.security hsec
    rw [hs8] at f
    unfold pairS pairC at c
    unfold pairS at f
    exact rooms_ok okn died heir hd hh hne slots 1 _ (by omega) (by omega) member

/-- The share of a holding's lots the US steps up, in parts of the rate, if it steps any. -/
def stepShare (steps : Array (Option books.lots.Step) 3#usize) (a : Acct) : Option ℕ :=
  (steps.val[a.val]?).bind fun step => step.map (·.share.val)

/-- The step a holding's lots are given at a death, if any. -/
def stepOf (steps : Array (Option books.lots.Step) 3#usize) (a : Acct) : Option books.lots.Step :=
  (steps.val[a.val]?).join

/-- **The US cost of the heir's lot after the death**: the two owners' cost of the lot, moved toward
the worth of their shares at the quote by the share the holding's step gives (`Year.stepUp`), if its
holding has a step. The worth is the largest amount when it does not fit. -/
def lotCost (b : RustSpecBooks 2 W) (heir died quote : ℕ) (a : Acct) (s : ℕ) (share : Option ℕ) : ℕ :=
  match share with
  | none => pairC b 0 heir died (.lot a s)
  | some sh => Year.stepUp (pairC b 0 heir died (.lot a s))
      ((worthV (pairS b 0 heir died (.lot a s)) quote).getD top) sh

/-- **A visit to a ticket**: its lot is passed, with the step-up, if its holding has one. -/
theorem passBranch_spec {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {died heir : Usize} (hd : died.val < 2) (hheir : heir.val = 1 - died.val)
    {quote fx : U64} (fits : PassFits index shards.length bs died.val quote.val fx.val)
    (steps : Array (Option books.lots.Step) 3#usize)
    {T : Set (ℕ × Acct × ℕ)} {recs : Slice books.Books} {bm : ℕ → RustSpecBooks 2 W}
    {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (bi : BooksInv shards bs died.val heir.val index.pools.val.length D T recs bm e k)
    (v1 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (i : Usize)
    (t : books.lots.Ticket books.lots.Scheduling) (hv : v1.val[i.val]? = some t) (ht : t ∈ index.lots.val)
    (hT : (t.pool.val / 8, Acct.of t.holding, t.slot.val) ∉ T) (step : Option books.lots.Step)
    (hU : D.lot (t.pool.val / 8) (Acct.of t.holding) t.slot.val = lotCost (bs (t.pool.val / 8)) heir.val died.val
      quote.val (Acct.of t.holding) t.slot.val (step.map (·.share.val))) :
    passBranch died steps quote heir v1 recs i t step ⦃ out =>
      ∃ bm' e' k', BooksInv shards bs died.val heir.val index.pools.val.length D
          (insert (t.pool.val / 8, Acct.of t.holding, t.slot.val) T) out.2 bm' e' k' ∧
        (∀ n, (k' n 1 died.val).gain = (k n 1 died.val).gain) ∧
        VecOk v1 out.1 i.val t (restarted step t.metadata.day.val) ⦄ := by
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
    have hU' : D.lot (t.pool.val / 8) (Acct.of t.holding) t.slot.val =
        pairC (bs (t.pool.val / 8)) 0 heir.val died.val (.lot (Acct.of t.holding) t.slot.val) := hU
    rw [Target.setLot_eq D _ _ _ _ hU'] at bi1
    refine (WP.spec_ok _).mpr ⟨_, _, _, bi1, gz, ?_⟩
    exact ⟨rfl, fun _ _ => rfl, t, hv, rfl, rfl, rfl, rfl, rfl⟩
  | some step1 =>
    obtain ⟨hq1, hc1⟩ := bi1.usDone _ _ _ (Set.mem_insert _ _)
    simp only [Function.update_self, Target.setLot_self] at hq1 hc1
    have hu := fits.usLot (t.pool.val / 8) tshard (.lot (Acct.of t.holding) t.slot.val)
    have hw := fits.worth (t.pool.val / 8) tshard (.lot (Acct.of t.holding) t.slot.val)
    have sw := pair_swap (fun m => sharesIn (((bs (t.pool.val / 8)).records 0 m).get (.lot (Acct.of t.holding) t.slot.val)))
      heir.val died.val hd hh hne
    have cw := pair_swap (fun m => basisIn (((bs (t.pool.val / 8)).records 0 m).get (.lot (Acct.of t.holding) t.slot.val)))
      heir.val died.val hd hh hne
    have sw' : pairS (bs (t.pool.val / 8)) 0 heir.val died.val (.lot (Acct.of t.holding) t.slot.val) =
        sharesIn (((bs (t.pool.val / 8)).records 0 0).get (.lot (Acct.of t.holding) t.slot.val)) +
          sharesIn (((bs (t.pool.val / 8)).records 0 1).get (.lot (Acct.of t.holding) t.slot.val)) := sw
    have cw' : pairC (bs (t.pool.val / 8)) 0 heir.val died.val (.lot (Acct.of t.holding) t.slot.val) =
        basisIn (((bs (t.pool.val / 8)).records 0 0).get (.lot (Acct.of t.holding) t.slot.val)) +
          basisIn (((bs (t.pool.val / 8)).records 0 1).get (.lot (Acct.of t.holding) t.slot.val)) := cw
    have ownedBlk := okn.blockOwned _ small _ blk found
    have posQ := heir_entry_pos (bm (t.pool.val / 8)) (Acct.of t.holding) t.slot.val died.val heir.val
      hd hh hne blk found ownedBlk 0
    have usKey : (bm (t.pool.val / 8)).keyOf (Acct.of t.holding) t.slot.val blk.security 0 =
        .lot (Acct.of t.holding) t.slot.val := keyOf_lot _ _ _ _ _ (okn.lotKeyed _ small)
    rw [usKey] at posQ
    step with Slice.index_usize_spec (recs.set i3 t2) i3 (by rw [Slice.set_length]; omega) as ⟨t3, ht3⟩
    have t3eq : t3 = t2 := by
      rw [ht3]; simp [Slice.set_val_eq]
    subst t3eq
    step with lot_entry_spec hrep2 heir t.holding t.slot as ⟨q, cost, he1, he2⟩
    step with Merrillfront.Simulator.Ledger.worth_spec q quote as ⟨o, ho⟩
    have hqv : q.val = pairS (bs (t.pool.val / 8)) 0 heir.val died.val (.lot (Acct.of t.holding) t.slot.val) :=
      he1.trans hq1
    have hcv : cost.val = pairC (bs (t.pool.val / 8)) 0 heir.val died.val (.lot (Acct.of t.holding) t.slot.val) :=
      he2.trans hc1
    have tg := top_gt_bound
    obtain ⟨w, hwS, hwB⟩ : ∃ w, worthV (pairS (bs (t.pool.val / 8)) 0 heir.val died.val
        (.lot (Acct.of t.holding) t.slot.val)) quote.val = some w ∧ w ≤ passBound := by
      unfold lotsWorth at hw
      rw [← sw'] at hw
      cases hh : worthV (pairS (bs (t.pool.val / 8)) 0 heir.val died.val
          (.lot (Acct.of t.holding) t.slot.val)) quote.val with
      | none => rw [hh] at hw; simp at hw; omega
      | some w => rw [hh] at hw; exact ⟨w, rfl, by simpa using hw⟩
    obtain ⟨value, rfl, hvalue⟩ : ∃ value, o = some value ∧ value.val = w := by
      rw [hqv, hwS] at ho
      cases o with
      | none => simp at ho
      | some x => simp at ho; exact ⟨x, rfl, ho⟩
    simp only []
    step with Year.step_up_spec cost value step1.share as ⟨o1, x, ho1, hx⟩
    subst ho1
    simp only []
    have hxU : x.val = D.lot (t.pool.val / 8) (Acct.of t.holding) t.slot.val := by
      rw [hU, hx, hcv, hvalue]
      simp [lotCost, hwS]
    step with Year.step_up_spec t.metadata.cost quote step1.share as ⟨o2, x2, ho2, hx2⟩
    subst ho2
    simp only []
    have hvi : i.val < v1.val.length := (List.getElem?_eq_some_iff.mp hv).1
    step with alloc.vec.Vec.index_mut_usize_spec v1 i (by simpa using hvi) as ⟨t4, back1, ht4, hback1⟩
    simp only [lift, bind_ok]
    refine WP.spec_bind (Pₘ := fun v3 => VecOk v1 v3 i.val t (restarted (some step1) t.metadata.day.val))
      ?_ fun v3 hv3 => ?_
    · have t4eq : t4 = t := by rw [ht4]; exact Option.some.inj ((List.getElem?_eq_getElem hvi).symm.trans hv)
      subst t4eq
      subst hback1
      have share : (UScalar.cast .U128 step1.share).val = step1.share.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := step1.share.hBounds; simp at this ⊢; omega)
      split_ifs with whole earlier
      · step as ⟨t5, back2, ht5, hback2⟩
        subst hback2
        simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self] at ht5
        subst ht5
        refine vecOk_set_set hv _ _ ?_ ?_ ?_ ?_ ?_ <;> try rfl
        have w : books.postings.RATE.val ≤ step1.share.val := by rw [← share]; exact whole
        have e : step1.start_day.val < t4.metadata.day.val := earlier
        simp [restarted, w, e]
      · refine (WP.spec_ok _).mpr (vecOk_set hv _ ?_ ?_ ?_ ?_ ?_) <;> try rfl
        have e : ¬ step1.start_day.val < t4.metadata.day.val := earlier
        simp [restarted, e]
      · refine (WP.spec_ok _).mpr (vecOk_set hv _ ?_ ?_ ?_ ?_ ?_) <;> try rfl
        have w : ¬ books.postings.RATE.val ≤ step1.share.val := by rw [← share]; exact whole
        simp [restarted, w]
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
      have hcb : cost.val = held.basis := by rw [he2, hheld]; rfl
      have room := bound_room
      have hmax : x.val ≤ max cost.val value.val := by rw [hx]; exact (Year.stepUp_between _ _ _).2
      have hfit : held.basis + x.val ≤ U64.max := by
        have h1 := hu.2
        omega
      step with step_lot_spec hrep2 heir t.holding t.slot q x held
        (by rw [← hheld]) (by rw [hqs]; exact held.held) (by omega) hfit as
        ⟨t6, closing, hrep6, hacc6, hhold6, hpools6, hrun6⟩
      have okb2 : ShardOk t6 closing := shardOk_rebase okb1 hrep6 hhold6 hpools6 hacc6
      have okrecs2 := ok_set (bi1.walk.1) i3 t6 closing okb2 (by rw [Slice.set_val_eq, List.length_set]; omega)
      rw [hi3] at okrecs2
      have bi2 := BooksInv.step bi1 (by omega) (t.pool.val / 8) (Acct.of t.holding) t.slot.val (Set.mem_insert _ _) closing _
        q.val x.val held (by simpa using hheld) held.held hqs (by simpa using hrun6)
        (by simpa using hhold6) (by simpa using hpools6) (by rw [Slice.set_length, Slice.set_length]; exact bi.len) okrecs2
      rw [Target.setLot_setLot, Target.setLot_eq D _ _ _ _ hxU.symm] at bi2
      refine ⟨_, _, _, bi2, ?_, hv3⟩
      intro n'
      refine (gain_update_pass (t.pool.val / 8) _ ?_ died.val n').trans (gz n')
      intro j m
      simp only [Books.only]
      split_ifs <;> rfl

/-- **One visit to a ticket.** -/
theorem tickBody_spec {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {died heir : Usize} (hd : died.val < 2) (hheir : heir.val = 1 - died.val)
    {quote fx : U64} (fits : PassFits index shards.length bs died.val quote.val fx.val)
    (steps : Array (Option books.lots.Step) 3#usize)
    (hU : ∀ n a s, D.lot n a s = lotCost (bs n) heir.val died.val quote.val a s (stepShare steps a))
    {T : Set (ℕ × Acct × ℕ)} {recs : Slice books.Books} {bm : ℕ → RustSpecBooks 2 W}
    {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (bi : BooksInv shards bs died.val heir.val index.pools.val.length D T recs bm e k)
    (v1 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (i : Usize)
    (t : books.lots.Ticket books.lots.Scheduling) (hv : v1.val[i.val]? = some t) (ht : t ∈ index.lots.val)
    (hT : (t.pool.val / 8, Acct.of t.holding, t.slot.val) ∉ T) :
    tickBody died steps quote heir v1 recs i t ⦃ out =>
      ∃ bm' e' k', BooksInv shards bs died.val heir.val index.pools.val.length D
          (insert (t.pool.val / 8, Acct.of t.holding, t.slot.val) T) out.2 bm' e' k' ∧
        (∀ n, (k' n 1 died.val).gain = (k n 1 died.val).gain) ∧
        VecOk v1 out.1 i.val t (restarted (stepOf steps (Acct.of t.holding)) t.metadata.day.val) ⦄ := by
  obtain ⟨-, thold⟩ := inv.ticketShard t ht
  unfold tickBody
  step with Array.index_usize_spec steps t.holding (by simpa using thold) as ⟨step, hstep⟩
  have hso : stepOf steps (Acct.of t.holding) = step := by
    have lt : t.holding.val < steps.val.length := by simpa using thold
    simp [stepOf, Acct.of, List.getElem?_eq_getElem lt, hstep]
  rw [hso]
  refine passBranch_spec inv hd hheir fits steps bi v1 i t hv ht hT step ?_
  rw [hU]
  have : stepShare steps (Acct.of t.holding) = step.map (·.share.val) := by
    have lt : t.holding.val < steps.val.length := by simpa using thold
    simp [stepShare, Acct.of, List.getElem?_eq_getElem lt, hstep]
  rw [this]

end Merrillfront.Simulator.Ledger.Lots
