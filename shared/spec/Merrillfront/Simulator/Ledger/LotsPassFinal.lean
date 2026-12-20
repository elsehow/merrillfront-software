module

public import Merrillfront.Simulator.Ledger.LotsLoops

/-!
# What is left of the death's passing once the tickets are visited

The sums the refresh needs to fit a `u64`: the two owners' units and cost in a pool are conserved by
the passing (the cost up to what the deemed sale adds), so every sum the refresh forms is below the
bound `PassFits` states.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Aeneas.Std.Result Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type}

theorem bound_u64 : passBound ≤ U64.max := by
  have := bound_room
  omega

/-- **The sums the refresh forms fit**, from the pools' pair bounds. -/
theorem pairs_fit (pc : ℕ) (N0 N1 O0 O1 NC0 NC1 OC0 OC1 D : ℕ → ℕ)
    (hs : ∀ p, p < pc → N0 p + N1 p = O0 p + O1 p)
    (hc : ∀ p, p < pc → NC0 p + NC1 p ≤ OC0 p + OC1 p + D p)
    (tot : ∑ p : Fin pc, O0 p + ∑ p : Fin pc, O1 p ≤ passBound)
    (totc : ∑ p : Fin pc, OC0 p + ∑ p : Fin pc, OC1 p + ∑ p ∈ Finset.range pc, D p ≤ passBound) :
    (∑ p : Fin pc, N0 p + ∑ p : Fin pc, N1 p ≤ passBound ∧
      ∑ p : Fin pc, NC0 p + ∑ p : Fin pc, NC1 p ≤ passBound ∧
      ∀ (X XC : ℕ → ℕ),
        (∀ p, p < pc → X p ≤ O0 p + O1 p) →
        (∀ p, p < pc → XC p ≤ OC0 p + OC1 p + D p) →
        ∑ p : Fin pc, X p ≤ passBound ∧ ∑ p : Fin pc, XC p ≤ passBound) := by
  have sumD : ∑ p ∈ Finset.range pc, D p = ∑ p : Fin pc, D p := Finset.sum_range D
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_add_distrib]
    calc ∑ p : Fin pc, (N0 p + N1 p) = ∑ p : Fin pc, (O0 p + O1 p) :=
          Finset.sum_congr rfl fun p _ => hs p p.2
      _ = _ := Finset.sum_add_distrib
      _ ≤ passBound := tot
  · rw [← Finset.sum_add_distrib]
    calc ∑ p : Fin pc, (NC0 p + NC1 p) ≤ ∑ p : Fin pc, (OC0 p + OC1 p + D p) :=
          Finset.sum_le_sum fun p _ => hc p p.2
      _ = ∑ p : Fin pc, OC0 p + ∑ p : Fin pc, OC1 p + ∑ p : Fin pc, D p := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ passBound := by rw [← sumD]; exact totc
  · intro X XC hX hXC
    constructor
    · calc ∑ p : Fin pc, X p ≤ ∑ p : Fin pc, (O0 p + O1 p) := Finset.sum_le_sum fun p _ => hX p p.2
        _ = ∑ p : Fin pc, O0 p + ∑ p : Fin pc, O1 p := Finset.sum_add_distrib
        _ ≤ passBound := tot
    · calc ∑ p : Fin pc, XC p ≤ ∑ p : Fin pc, (OC0 p + OC1 p + D p) := Finset.sum_le_sum fun p _ => hXC p p.2
        _ = ∑ p : Fin pc, OC0 p + ∑ p : Fin pc, OC1 p + ∑ p : Fin pc, D p := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ passBound := by rw [← sumD]; exact totc

/-- **Every sum the refresh and the totals form fits a `u64`**, given the per-pool bounds the walk
keeps: the two owners' units in a pool as before the death, their cost as before, up to `D p`. -/
theorem final_sums {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {died heir quote fx : ℕ} (hd : died < 2) (hh : heir < 2) (hne : heir ≠ died)
    (fits : PassFits index bs died quote fx) (D : ℕ → ℕ)
    (hD : ∑ p ∈ Finset.range index.pools.val.length, D p ≤
      ∑ p ∈ Finset.range index.pools.val.length, deemedAt index died quote fx p)
    (bm : ℕ → RustSpecBooks 2 W)
    (hcan : ∀ p, p < index.pools.val.length →
      pairS (bm (p / 8)) 1 heir died (.pool p) = pairS (bs (p / 8)) 1 heir died (.pool p) ∧
        pairC (bm (p / 8)) 1 heir died (.pool p) ≤ pairC (bs (p / 8)) 1 heir died (.pool p) + D p) :
    (∀ k, k ≤ index.pools.val.length → ∀ o, o < 2 →
      ∑ p : Fin index.pools.val.length, sharesIn (entriesUpTo bm (poolEntry bs) k p o) ≤ U64.max ∧
      ∑ p : Fin index.pools.val.length, basisIn (entriesUpTo bm (poolEntry bs) k p o) ≤ U64.max) ∧
    (∑ p : Fin index.pools.val.length, sharesIn (poolEntry bm p 0) +
        ∑ p : Fin index.pools.val.length, sharesIn (poolEntry bm p 1) ≤ U64.max ∧
      ∑ p : Fin index.pools.val.length, basisIn (poolEntry bm p 0) +
        ∑ p : Fin index.pools.val.length, basisIn (poolEntry bm p 1) ≤ U64.max) := by
  have u0 := inv.cache.units 0 (by omega)
  have u1 := inv.cache.units 1 (by omega)
  have c0 := inv.cache.cost 0 (by omega)
  have c1 := inv.cache.cost 1 (by omega)
  have fu := fits.units
  have fd := fits.deemed
  have mx := bound_u64
  obtain ⟨A, B, C⟩ := pairs_fit index.pools.val.length
    (fun p => sharesIn (poolEntry bm p 0)) (fun p => sharesIn (poolEntry bm p 1))
    (fun p => sharesIn (poolEntry bs p 0)) (fun p => sharesIn (poolEntry bs p 1))
    (fun p => basisIn (poolEntry bm p 0)) (fun p => basisIn (poolEntry bm p 1))
    (fun p => basisIn (poolEntry bs p 0)) (fun p => basisIn (poolEntry bs p 1)) D
    (fun p hp => by
      have h := (hcan p hp).1
      have s1 := pair_swap (fun o => sharesIn (poolEntry bm p o)) heir died hd hh hne
      have s2 := pair_swap (fun o => sharesIn (poolEntry bs p o)) heir died hd hh hne
      unfold pairS at h
      simp only [poolEntry] at s1 s2 ⊢
      omega)
    (fun p hp => by
      have h := (hcan p hp).2
      have s1 := pair_swap (fun o => basisIn (poolEntry bm p o)) heir died hd hh hne
      have s2 := pair_swap (fun o => basisIn (poolEntry bs p o)) heir died hd hh hne
      unfold pairC at h
      simp only [poolEntry] at s1 s2 ⊢
      omega)
    (by rw [← u0, ← u1]; omega)
    (by have := hD; rw [← c0, ← c1]; omega)
  refine ⟨fun k _ o ho => ?_, ⟨by omega, by omega⟩⟩
  have hs : ∀ p, p < index.pools.val.length →
      sharesIn (poolEntry bm p 0) + sharesIn (poolEntry bm p 1) =
        sharesIn (poolEntry bs p 0) + sharesIn (poolEntry bs p 1) := fun p hp => by
    have h := (hcan p hp).1
    have s1 := pair_swap (fun o => sharesIn (poolEntry bm p o)) heir died hd hh hne
    have s2 := pair_swap (fun o => sharesIn (poolEntry bs p o)) heir died hd hh hne
    unfold pairS at h
    simp only [poolEntry] at s1 s2 ⊢
    omega
  have hc : ∀ p, p < index.pools.val.length →
      basisIn (poolEntry bm p 0) + basisIn (poolEntry bm p 1) ≤
        basisIn (poolEntry bs p 0) + basisIn (poolEntry bs p 1) + D p := fun p hp => by
    have h := (hcan p hp).2
    have s1 := pair_swap (fun o => basisIn (poolEntry bm p o)) heir died hd hh hne
    have s2 := pair_swap (fun o => basisIn (poolEntry bs p o)) heir died hd hh hne
    unfold pairC at h
    simp only [poolEntry] at s1 s2 ⊢
    omega
  have cases : o = 0 ∨ o = 1 := by omega
  obtain ⟨X1, X2⟩ := C (fun p => sharesIn (entriesUpTo bm (poolEntry bs) k p o))
    (fun p => basisIn (entriesUpTo bm (poolEntry bs) k p o))
    (fun p hp => by
      have := hs p hp
      simp only [entriesUpTo]
      split_ifs <;> rcases cases with rfl | rfl <;> omega)
    (fun p hp => by
      have := hc p hp
      simp only [entriesUpTo]
      split_ifs <;> rcases cases with rfl | rfl <;> omega)
  exact ⟨by omega, by omega⟩

/-- **The pools' pair bounds**: in every pool the two owners' units are within the bound, and their
cost, with what a deemed sale of the pool adds, is too. -/
theorem pool_pair_fit {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {died heir quote fx : ℕ} (hd : died < 2) (hh : heir < 2) (hne : heir ≠ died)
    (fits : PassFits index bs died quote fx) :
    ∀ p, p < index.pools.val.length → pairS (bs (p / 8)) 1 heir died (.pool p) ≤ passBound ∧
      pairC (bs (p / 8)) 1 heir died (.pool p) + deemedAt index died quote fx p ≤ passBound := by
  intro p hp
  have u0 := inv.cache.units 0 (by omega)
  have u1 := inv.cache.units 1 (by omega)
  have c0 := inv.cache.cost 0 (by omega)
  have c1 := inv.cache.cost 1 (by omega)
  have fu := fits.units
  have fd := fits.deemed
  have sumD : ∑ q ∈ Finset.range index.pools.val.length, deemedAt index died quote fx q =
      ∑ q : Fin index.pools.val.length, deemedAt index died quote fx q := Finset.sum_range _
  have pS := pair_swap (fun o => sharesIn (poolEntry bs p o)) heir died hd hh hne
  have pC := pair_swap (fun o => basisIn (poolEntry bs p o)) heir died hd hh hne
  let q : Fin index.pools.val.length := ⟨p, hp⟩
  have a0 : sharesIn (poolEntry bs p 0) ≤ ∑ r : Fin index.pools.val.length, sharesIn (poolEntry bs r 0) :=
    Finset.single_le_sum (f := fun r : Fin index.pools.val.length => sharesIn (poolEntry bs r 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  have a1 : sharesIn (poolEntry bs p 1) ≤ ∑ r : Fin index.pools.val.length, sharesIn (poolEntry bs r 1) :=
    Finset.single_le_sum (f := fun r : Fin index.pools.val.length => sharesIn (poolEntry bs r 1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  have b : basisIn (poolEntry bs p 0) + basisIn (poolEntry bs p 1) + deemedAt index died quote fx p ≤
      ∑ r : Fin index.pools.val.length, (basisIn (poolEntry bs r 0) + basisIn (poolEntry bs r 1) +
        deemedAt index died quote fx r) :=
    Finset.single_le_sum (f := fun r : Fin index.pools.val.length =>
      basisIn (poolEntry bs r 0) + basisIn (poolEntry bs r 1) + deemedAt index died quote fx r)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at b
  unfold pairS pairC
  simp only [poolEntry] at pS pC a0 a1 b u0 u1 c0 c1 ⊢
  constructor <;> omega

/-- **Before any lot is passed, with no deemed sale**: the books are the books before. -/
theorem BooksInv.start_plain {index : books.lots.Index} {shards : Slice books.Books}
    {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs) {died heir quote fx : ℕ}
    (hd : died < 2) (hh : heir < 2) (hne : heir ≠ died) (fits : PassFits index bs died quote fx) :
    BooksInv shards bs died heir index.pools.val.length (fun _ => 0) ∅ shards bs (fun _ => [])
      (fun _ => 0) :=
  ⟨walk_start shards bs inv.shard, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, fun _ _ _ _ => rfl,
    fun _ _ _ blk h => ⟨blk, h, rfl⟩, fun _ _ _ blk h => ⟨blk, h, rfl⟩, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ => ⟨rfl, Nat.le_add_right _ _⟩,
    fun p hp => ⟨(pool_pair_fit inv hd hh hne fits p hp).1,
      by have := (pool_pair_fit inv hd hh hne fits p hp).2; omega⟩⟩

/-- **After the deemed sale, before any lot is passed**. -/
theorem BooksInv.start_deemed {index : books.lots.Index} {shards : Slice books.Books}
    {bs : ℕ → RustSpecBooks 2 W} (inv : LotsInv index shards bs) {died heir quote fx : ℕ}
    (hd : died < 2) (hh : heir < 2) (hne : heir ≠ died) (fits : PassFits index bs died quote fx)
    {recs : Slice books.Books} {bk : ℕ → RustSpecBooks 2 W} {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)}
    {k : ℕ → Fin 2 → ℕ → Change} (wk : Walk Kind recs bs bk e k) (hlen : recs.length = shards.length)
    (hhold : ∀ i, (bk i).holdings = (bs i).holdings ∧ (bk i).pools = (bs i).pools)
    (same : ∀ i j m key, ¬ (j = 1 ∧ m = died ∧ ∃ p, p < index.pools.val.length ∧
        0 < cacheQ index p died ∧ i = p / 8 ∧ key = Key.pool p) →
      ((bk i).records j m).get key = ((bs i).records j m).get key)
    (dm : ∀ p, p < index.pools.val.length → 0 < cacheQ index p died →
      sharesIn (((bk (p / 8)).records 1 died).get (.pool p)) = cacheQ index p died ∧
      basisIn (((bk (p / 8)).records 1 died).get (.pool p)) = deemValue index died quote fx p) :
    BooksInv shards bs died heir index.pools.val.length (deemedAt index died quote fx) ∅ recs bk e k := by
  refine ⟨wk, hlen, fun n => ?_, fun n a s _ => ?_, fun n a s blk h => ?_, fun n a s blk h => ?_,
    fun n a s _ m => ?_, fun n p hp h8 => ?_, pool_pair_fit inv hd hh hne fits⟩
  · obtain ⟨h1, h2⟩ := hhold n
    simp [h1, h2]
  · rw [(hhold n).1]
  · rw [(hhold n).1] at h; exact ⟨blk, h, rfl⟩
  · exact ⟨blk, by rw [(hhold n).1]; exact h, rfl⟩
  · exact same n 0 m _ (by rintro ⟨h, -⟩; exact absurd h (by decide))
  · subst h8
    have ent := inv.cache.entries p heir hp (by omega)
    have entd := inv.cache.entries p died hp (by omega)
    have sh : ((bk (p / 8)).records 1 heir).get (.pool p) = ((bs (p / 8)).records 1 heir).get (.pool p) :=
      same _ 1 heir _ (by rintro ⟨-, h, -⟩; exact hne h)
    unfold pairS pairC
    rw [sh]
    by_cases pos : 0 < cacheQ index p died
    · obtain ⟨d1, d2⟩ := dm p hp pos
      have hq : cacheQ index p died = sharesIn (poolEntry bs p died) := entd.1
      have hv : deemValue index died quote fx p = deemedAt index died quote fx p := by
        simp [deemValue, deemedAt, pos]
      simp only [poolEntry] at hq
      rw [d1, d2, hv]
      omega
    · have sd : ((bk (p / 8)).records 1 died).get (.pool p) = ((bs (p / 8)).records 1 died).get (.pool p) :=
        same _ 1 died _ (by rintro ⟨-, -, p', hp', hq', h8', hk⟩; injection hk with hk; subst hk; exact pos hq')
      rw [sd]
      exact ⟨rfl, Nat.le_add_right _ _⟩

/-! ## The tickets after the walk and the sort -/

/-- Two tickets of the same lot, and entered at one place: only cost and day differ. -/
def SameT (t u : books.lots.Ticket books.lots.Scheduling) : Prop :=
  t.holding = u.holding ∧ t.slot = u.slot ∧ t.pool = u.pool ∧ t.metadata.entered = u.metadata.entered

theorem origin_of {L v2 : List (books.lots.Ticket books.lots.Scheduling)} (len : v2.length = L.length)
    (fields : ∀ (j : ℕ) (u : books.lots.Ticket books.lots.Scheduling), L[j]? = some u →
      ∃ t', v2[j]? = some t' ∧ SameT t' u) :
    (∀ t ∈ v2, ∃ u ∈ L, SameT t u) ∧ (∀ u ∈ L, ∃ t ∈ v2, SameT t u) := by
  refine ⟨fun t ht => ?_, fun u hu => ?_⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ht
    have jl : j < v2.length := (List.getElem?_eq_some_iff.mp hj).1
    have hu : L[j]? = some L[j] := List.getElem?_eq_getElem (by omega)
    obtain ⟨t', ht', r⟩ := fields j _ hu
    rw [hj] at ht'
    cases ht'
    exact ⟨_, List.mem_of_getElem? hu, r⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hu
    obtain ⟨t', ht', r⟩ := fields j u hj
    exact ⟨t', List.mem_of_getElem? ht', r⟩

theorem entered_map {L v2 : List (books.lots.Ticket books.lots.Scheduling)} (len : v2.length = L.length)
    (fields : ∀ (j : ℕ) (u : books.lots.Ticket books.lots.Scheduling), L[j]? = some u →
      ∃ t', v2[j]? = some t' ∧ SameT t' u) :
    v2.map (·.metadata.entered.val) = L.map (·.metadata.entered.val) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map]
  by_cases hj : j < L.length
  · obtain ⟨t', ht', r⟩ := fields j _ (List.getElem?_eq_getElem hj)
    rw [ht', List.getElem?_eq_getElem hj]
    simp [r.2.2.2]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem pairwise_transfer {L v2 : List (books.lots.Ticket books.lots.Scheduling)} (len : v2.length = L.length)
    (fields : ∀ (j : ℕ) (u : books.lots.Ticket books.lots.Scheduling), L[j]? = some u →
      ∃ t', v2[j]? = some t' ∧ SameT t' u)
    {R : books.lots.Ticket books.lots.Scheduling → books.lots.Ticket books.lots.Scheduling → Prop}
    (hR : ∀ t u t' u', SameT t t' → SameT u u' → R t' u' → R t u) (h : L.Pairwise R) : v2.Pairwise R := by
  rw [List.pairwise_iff_getElem] at h ⊢
  intro i j hi hj hij
  have hi' : i < L.length := by omega
  have hj' : j < L.length := by omega
  obtain ⟨t, ht, rt⟩ := fields i _ (List.getElem?_eq_getElem hi')
  obtain ⟨u, hu, ru⟩ := fields j _ (List.getElem?_eq_getElem hj')
  rw [List.getElem?_eq_getElem hi] at ht
  rw [List.getElem?_eq_getElem hj] at hu
  cases ht
  cases hu
  exact hR _ _ _ _ rt ru (h i j hi' hj' hij)

/-- **The invariant of the sleeve after the passing**: the tickets visited, sorted, the books after
the walk and the retitle, the refreshed cache. -/
theorem lotsInv_final {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 W}
    (inv : LotsInv index shards bs) {died heir : Usize} (hd : died.val < 2) (hheir : heir.val = 1 - died.val)
    {quote fx : U64} (fits : PassFits index bs died.val quote.val fx.val) {D : ℕ → ℕ}
    (hD : ∑ p ∈ Finset.range index.pools.val.length, D p ≤
      ∑ p ∈ Finset.range index.pools.val.length, deemedAt index died.val quote.val fx.val p)
    {v2 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)} {recs : Slice books.Books}
    {bm : ℕ → RustSpecBooks 2 W} {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k k0 : ℕ → Fin 2 → ℕ → Change}
    (st : TickState index shards bs died heir D v2 recs index.lots.val.length k0 bm e k)
    (bm' : ℕ → RustSpecBooks 2 W)
    (hbm' : ∀ n, (bm' n).holdings.lots = (bm n).holdings.lots ∧ (bm' n).records = (bm n).records)
    {recs' : Slice books.Books} (hrecs' : recs'.length = shards.length)
    (ok' : ∀ i raw, recs'.val[i]? = some raw → ShardOk raw (bm' i))
    (v3 : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (perm : v3.val.Perm v2.val)
    (sorted : TicketsSorted v3.val)
    (pools' : alloc.vec.Vec (Array (U64 × U64) 2#usize)) (totals' : Array (U64 × U64) 2#usize)
    (hpl : pools'.val.length = index.pools.val.length)
    (cache' : CacheAt { index with lots := v3, pools := pools', totals := totals' } (poolEntry bm')) :
    LotsInv { index with lots := v3, pools := pools', totals := totals' } recs' bm' := by
  have hne : heir.val ≠ died.val := by omega
  have hh : heir.val < 2 := by omega
  obtain ⟨orig, back⟩ := origin_of st.len st.fields
  have origin3 : ∀ t ∈ v3.val, ∃ u ∈ index.lots.val, SameT t u := fun t ht => orig t (perm.subset ht)
  have back3 : ∀ u ∈ index.lots.val, ∃ t ∈ v3.val, SameT t u := fun u hu => by
    obtain ⟨t, ht, r⟩ := back u hu
    exact ⟨t, perm.symm.subset ht, r⟩
  have fsums := final_sums inv hd hh hne fits D hD bm' (fun p hp => by
    have c := st.bi.canada (p / 8) p hp rfl
    unfold pairS pairC at c ⊢
    rw [(hbm' (p / 8)).2]
    exact c)
  obtain ⟨-, fs, fc⟩ := fsums
  have sumR : ∀ (f : ℕ → ℕ), ∑ p ∈ Finset.range index.pools.val.length, f p =
      ∑ p : Fin index.pools.val.length, f p := fun f => Finset.sum_range f
  have tot : ∀ (f : ℕ → ℕ) (o : ℕ), (∑ p : Fin pools'.val.length, f p) =
      ∑ p ∈ Finset.range index.pools.val.length, f p := fun f o => by
    rw [← hpl, Finset.sum_range]
  have u0 := cache'.units 0 (by omega)
  have u1 := cache'.units 1 (by omega)
  have c0 := cache'.cost 0 (by omega)
  have c1 := cache'.cost 1 (by omega)
  simp only [] at u0 u1 c0 c1
  rw [tot (fun p => sharesIn (poolEntry bm' p 0)) 0, sumR] at u0
  rw [tot (fun p => sharesIn (poolEntry bm' p 1)) 0, sumR] at u1
  rw [tot (fun p => basisIn (poolEntry bm' p 0)) 0, sumR] at c0
  rw [tot (fun p => basisIn (poolEntry bm' p 1)) 0, sumR] at c1
  have symR : ∀ {t u : books.lots.Ticket books.lots.Scheduling},
      (t.holding.val ≠ u.holding.val ∨ t.slot.val ≠ u.slot.val ∨ t.pool.val / 8 ≠ u.pool.val / 8) →
      (u.holding.val ≠ t.holding.val ∨ u.slot.val ≠ t.slot.val ∨ u.pool.val / 8 ≠ t.pool.val / 8) := by
    intro t u h
    rcases h with h | h | h
    · exact Or.inl (Ne.symm h)
    · exact Or.inr (Or.inl (Ne.symm h))
    · exact Or.inr (Or.inr (Ne.symm h))
  have dist2 := pairwise_transfer (R := fun t u : books.lots.Ticket books.lots.Scheduling =>
      t.holding.val ≠ u.holding.val ∨ t.slot.val ≠ u.slot.val ∨ t.pool.val / 8 ≠ u.pool.val / 8)
    st.len st.fields (fun t u t' u' ⟨a, b, c, _⟩ ⟨a', b', c', _⟩ h => by
      rw [a, a', b, b', c, c']; exact h) inv.distinct
  refine ⟨ok', fun p hp => ?_, ?_, cacheOk_of cache', ⟨?_, ?_⟩, fun t ht => ?_, fun t ht => ?_,
    (perm.pairwise_iff symR).mpr dist2, fun i raw hraw a slot blk small hb => ?_, sorted,
    ⟨?_, fun t ht => ?_⟩, fun i raw hraw => ?_⟩
  · have hp' : p < index.pools.val.length := by
      have : p < pools'.val.length := hp
      omega
    rw [hrecs']; exact inv.routed p hp'
  · show index.purchase_pool.val < pools'.val.length
    rw [hpl]; exact inv.purchase
  · show (totals'.val[0]!).1.val + (totals'.val[1]!).1.val ≤ U64.max
    rw [u0, u1]; exact fs
  · show (totals'.val[0]!).2.val + (totals'.val[1]!).2.val ≤ U64.max
    rw [c0, c1]; exact fc
  · obtain ⟨u, hu, r⟩ := origin3 t ht
    have := inv.ticketShard u hu
    exact ⟨by rw [hrecs', r.2.2.1]; exact this.1, by rw [r.1]; exact this.2⟩
  · obtain ⟨u, hu, r⟩ := origin3 t ht
    obtain ⟨blk, hb, hs, hp⟩ := inv.live u hu
    obtain ⟨blk', hb', hs'⟩ := st.bi.sec' (u.pool.val / 8) (Acct.of u.holding) u.slot.val blk hb
    refine ⟨blk', ?_, ?_, ?_⟩
    · rw [(hbm' _).1, r.1, r.2.1, r.2.2.1]; exact hb'
    · rw [hs', hs, r.2.2.1]
    · show t.pool.val < pools'.val.length
      rw [hpl, r.2.2.1]; exact hp
  · have hi : i < shards.length := by
      have := (List.getElem?_eq_some_iff.mp hraw).1
      rw [← hrecs']; exact this
    rw [(hbm' i).1] at hb
    obtain ⟨blk0, h0, -⟩ := st.bi.sec i a slot blk hb
    obtain ⟨u, hu, e1, e2, e3⟩ := inv.complete i _ (List.getElem?_eq_getElem hi) a slot blk0 small h0
    obtain ⟨t, ht, r⟩ := back3 u hu
    exact ⟨t, ht, by rw [r.2.2.1]; exact e1, by rw [r.1]; exact e2, by rw [r.2.1]; exact e3⟩
  · exact ((perm.map _).nodup_iff).mpr (by rw [entered_map st.len st.fields]; exact inv.entered.1)
  · obtain ⟨u, hu, r⟩ := origin3 t ht
    rw [r.2.2.2]; exact inv.entered.2 u hu
  · have hi : i < shards.length := by
      have := (List.getElem?_eq_some_iff.mp hraw).1
      rw [← hrecs']; exact this
    have := inv.slots i _ (List.getElem?_eq_getElem hi)
    calc ∑ a, ((bm' i).holdings.lots a).length = ∑ a, ((bs i).holdings.lots a).length :=
          Finset.sum_congr rfl fun a _ => by rw [(hbm' i).1]; exact (st.bi.frame i).2.2.2.2 a
      _ ≤ _ := this

end Merrillfront.Simulator.Ledger.Lots
