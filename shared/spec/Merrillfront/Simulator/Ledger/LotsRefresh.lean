module

public import Merrillfront.Simulator.Ledger.Lots

/-!
# Refreshing the cache after many pools changed

`refresh_spec` handles one changed pool. A death changes many, then refreshes every pool in turn.
The cache is read against a function of the entries (`CacheAt`), which the refresh of one pool
moves at that pool alone.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type}

/-- The cache of the index and its totals read a function of the entries `e p o` of pool `p` for
owner `o`. -/
structure CacheAt (index : books.lots.Index) (e : ℕ → ℕ → Option Lot) : Prop where
  entries : ∀ p o, p < index.pools.val.length → o < 2 →
    (index.pools.val[p]!.val[o]!).1.val = sharesIn (e p o) ∧
    (index.pools.val[p]!.val[o]!).2.val = basisIn (e p o)
  units : ∀ o, o < 2 → (index.totals.val[o]!).1.val = ∑ p : Fin index.pools.val.length, sharesIn (e p o)
  cost : ∀ o, o < 2 → (index.totals.val[o]!).2.val = ∑ p : Fin index.pools.val.length, basisIn (e p o)

theorem cacheAt_of {index : books.lots.Index} {bs : ℕ → RustSpecBooks 2 W} (h : CacheOk index bs) :
    CacheAt index (poolEntry bs) := ⟨h.entries, h.units, h.cost⟩

theorem cacheOk_of {index : books.lots.Index} {bs : ℕ → RustSpecBooks 2 W} (h : CacheAt index (poolEntry bs)) :
    CacheOk index bs := ⟨h.entries, h.units, h.cost⟩

/-- One owner's refresh: the new cached entry is what the books hold, and the total moves by the
difference, to the sum over the pools of the books' entries. -/
theorem refresh_one_at (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W) (e0 e : ℕ → ℕ → Option Lot) (pool owner : Usize)
    (n : ℕ) (inside : pool.val < n) (routed : pool.val / 8 < shards.length)
    (ok : ∀ i raw, shards.val[i]? = some raw → ShardOk raw (bs i))
    (same : ∀ p, p ≠ pool.val → e p owner.val = e0 p owner.val)
    (new : e pool.val owner.val = poolEntry bs pool.val owner.val)
    (total cached : U64 × U64)
    (cachedEq : cached.1.val = sharesIn (e0 pool.val owner.val) ∧
      cached.2.val = basisIn (e0 pool.val owner.val))
    (totalEq : total.1.val = ∑ p : Fin n, sharesIn (e0 p owner.val) ∧
      total.2.val = ∑ p : Fin n, basisIn (e0 p owner.val))
    (fitsU : ∑ p : Fin n, sharesIn (e p owner.val) ≤ U64.max)
    (fitsC : ∑ p : Fin n, basisIn (e p owner.val) ≤ U64.max) :
    books.lots.refresh_pool_entry poolBook shards total cached pool owner ⦃ out =>
      out.2.1.val = sharesIn (e pool.val owner.val) ∧
      out.2.2.val = basisIn (e pool.val owner.val) ∧
      out.1.1.val = ∑ p : Fin n, sharesIn (e p owner.val) ∧
      out.1.2.val = ∑ p : Fin n, basisIn (e p owner.val) ⦄ := by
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
  have q : ∀ (f : Option Lot → ℕ), Function.update (fun k : Fin n => f (e0 k owner.val))
      ⟨pool.val, inside⟩ (f ((((bs (pool.val / 8)).records 1 owner.val).get (.pool pool.val)))) =
      fun k : Fin n => f (e k owner.val) := by
    intro f
    funext k
    by_cases hk : k = ⟨pool.val, inside⟩
    · subst hk; simp [new, poolEntry]
    · have : k.val ≠ pool.val := fun h => hk (Fin.ext h)
      simp [Function.update_of_ne hk, same k.val this]
  have := refresh_pool_entry_spec (W := W) shards pool owner i inside iEq bound (bs (pool.val / 8))
    (by rw [getRaw]; exact rep) total cached (fun k => sharesIn (e0 k owner.val))
    (fun k => basisIn (e0 k owner.val)) cachedEq totalEq
  have qs := q sharesIn
  have qc := q basisIn
  have h := this (by rw [qs]; exact fitsU) (by rw [qc]; exact fitsC)
  refine WP.spec_mono h fun out ⟨a, b, c, d⟩ => ⟨?_, ?_, ?_, ?_⟩
  · rw [new]; simpa [poolEntry] using a
  · rw [new]; simpa [poolEntry] using b
  · rw [qs] at c; exact c
  · rw [qc] at d; exact d

theorem refresh_spec_at (index : books.lots.Index) (shards : Slice books.Books)
    (bs : ℕ → RustSpecBooks 2 W) (e0 e : ℕ → ℕ → Option Lot) (pool : Usize)
    (old : CacheAt index e0) (ok : ∀ i raw, shards.val[i]? = some raw → ShardOk raw (bs i))
    (routed : ∀ p, p < index.pools.val.length → p / 8 < shards.length)
    (inside : pool.val < index.pools.val.length)
    (same : ∀ p o, p ≠ pool.val → e p o = e0 p o) (new : ∀ o, e pool.val o = poolEntry bs pool.val o)
    (fitsU : ∀ o, o < 2 → ∑ p : Fin index.pools.val.length, sharesIn (e p o) ≤ U64.max)
    (fitsC : ∀ o, o < 2 → ∑ p : Fin index.pools.val.length, basisIn (e p o) ≤ U64.max) :
    books.lots.refresh poolBook index shards pool ⦃ out =>
      out.lots = index.lots ∧ out.purchase_pool = index.purchase_pool ∧ out.received = index.received ∧
        out.pools.val.length = index.pools.val.length ∧ CacheAt out e ⦄ := by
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
  have sameE : ∀ o, ∀ p, p ≠ pool.val → e p o = e0 p o := fun o p h => same p o h
  -- owner 0
  have c0 := old.entries pool.val 0 inside (by omega)
  rw [pool_get, getElem!_pos a.val 0 (by omega), ← hp1] at c0
  have u0 := old.units 0 (by omega)
  have k0 := old.cost 0 (by omega)
  rw [getElem!_pos index.totals.val 0 (by omega), ← hp] at u0 k0
  step with refresh_one_at shards bs e0 e pool 0#usize index.pools.val.length inside (routed _ inside) ok
    (sameE 0) (new 0) p p1 c0 ⟨u0, k0⟩ (fitsU 0 (by omega)) (fitsC 0 (by omega)) as ⟨pq, e1, e2, e3, e4⟩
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
  step with refresh_one_at shards bs e0 e pool 1#usize index.pools.val.length inside (routed _ inside) ok
    (sameE 1) (new 1) t1 a1 c1 ⟨u1, k1⟩ (fitsU 1 (by omega)) (fitsC 1 (by omega)) as ⟨pq2, f1, f2, f3, f4⟩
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
    rw [conv (fun p => sharesIn (e p o)), tot']
    rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl
    · simpa using e3
    · simpa using f3
  · intro o ho
    dsimp only
    rw [conv (fun p => basisIn (e p o)), tot']
    rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl
    · simpa using e4
    · simpa using f4
/-- The entries once the pools below `k` are read from the books `bs` and the rest from `e0`. -/
def entriesUpTo (bs : ℕ → RustSpecBooks 2 W) (e0 : ℕ → ℕ → Option Lot) (k : ℕ) : ℕ → ℕ → Option Lot :=
  fun p o => if p < k then poolEntry bs p o else e0 p o

/-- **Refreshing every pool in turn** puts the cache to the books' entries, when the cache read
`e0` before, every pool is routed to a shard, and no sum overflows on the way (each partial state
fits a `u64`). -/
theorem refresh_all_spec (index : books.lots.Index) (shards : Slice books.Books)
    (bs : ℕ → RustSpecBooks 2 W) (e0 : ℕ → ℕ → Option Lot) (old : CacheAt index e0)
    (ok : ∀ i raw, shards.val[i]? = some raw → ShardOk raw (bs i))
    (routed : ∀ p, p < index.pools.val.length → p / 8 < shards.length)
    (fits : ∀ k, k ≤ index.pools.val.length → ∀ o, o < 2 →
      ∑ p : Fin index.pools.val.length, sharesIn (entriesUpTo bs e0 k p o) ≤ U64.max ∧
      ∑ p : Fin index.pools.val.length, basisIn (entriesUpTo bs e0 k p o) ≤ U64.max) :
    books.lots.pass_loop2 poolBook index shards 0#usize ⦃ out =>
      out.1 = index.lots ∧ out.2.2.2.1 = index.purchase_pool ∧ out.2.2.2.2 = index.received ∧
        out.2.1.val.length = index.pools.val.length ∧
        CacheAt { index with pools := out.2.1, totals := out.2.2.1 } (poolEntry bs) ⦄ := by
  unfold books.lots.pass_loop2
  apply loop.spec_decr_nat
    (measure := fun (x : books.lots.Index × Usize) => index.pools.val.length - x.2.val)
    (inv := fun (x : books.lots.Index × Usize) =>
      x.1.lots = index.lots ∧ x.1.purchase_pool = index.purchase_pool ∧ x.1.received = index.received ∧
        x.1.pools.val.length = index.pools.val.length ∧ x.2.val ≤ index.pools.val.length ∧
        CacheAt x.1 (entriesUpTo bs e0 x.2.val))
  · rintro ⟨cur, k⟩ ⟨hl, hp, hr, hn, hk, cache⟩
    dsimp only at hl hp hr hn hk cache ⊢
    unfold books.lots.pass_loop2.body
    dsimp only
    split
    · rename_i lt
      have lt' : k.val < cur.pools.val.length := by
        simpa [alloc.vec.Vec.len] using (UScalar.lt_equiv _ _).mp lt
      have lt'' : k.val < index.pools.val.length := hn ▸ lt'
      have fitsK := fits (k.val + 1) (by omega)
      have spec := refresh_spec_at cur shards bs (entriesUpTo bs e0 k.val) (entriesUpTo bs e0 (k.val + 1)) k
        cache ok (fun p hp => routed p (hn ▸ hp)) lt'
        (fun p o hne => by simp only [entriesUpTo]; split <;> split <;> first | rfl | omega)
        (fun o => by simp [entriesUpTo])
        (fun o ho => by have := (fitsK o ho).1; rw [hn]; exact this)
        (fun o ho => by have := (fitsK o ho).2; rw [hn]; exact this)
      refine WP.spec_bind spec ?_
      intro idx hidx
      obtain ⟨l1, p1, r1, n1, c1⟩ := hidx
      step as ⟨k1, hk1⟩
      refine ⟨l1.trans hl, p1.trans hp, r1.trans hr, n1.trans hn, by omega, ?_, by omega⟩
      rw [hk1]; exact c1
    · rename_i nlt
      have : ¬ k.val < cur.pools.val.length := by
        simpa [alloc.vec.Vec.len] using fun h => nlt ((UScalar.lt_equiv _ _).mpr h)
      have kk : k.val = index.pools.val.length := by omega
      refine (WP.spec_ok _).mpr ⟨hl, hp, hr, hn, ?_⟩
      refine ⟨fun p o hp ho => ?_, fun o ho => ?_, fun o ho => ?_⟩
      · have := cache.entries p o (hn ▸ hp) ho
        simpa [entriesUpTo, kk, hn ▸ hp] using this
      · have := cache.units o ho
        rw [this]
        refine Finset.sum_congr rfl fun p _ => ?_
        have pp : p.val < index.pools.val.length := hn ▸ p.2
        simp [entriesUpTo, kk, pp]
      · have := cache.cost o ho
        rw [this]
        refine Finset.sum_congr rfl fun p _ => ?_
        have pp : p.val < index.pools.val.length := hn ▸ p.2
        simp [entriesUpTo, kk, pp]
  · refine ⟨rfl, rfl, rfl, rfl, by simp, ?_⟩
    have : entriesUpTo bs e0 0 = e0 := by funext p o; simp [entriesUpTo]
    simpa [this] using old

/-- The refresh loop of the branch without a deemed sale is the same loop. -/
theorem pass_loop4_eq : @books.lots.pass_loop4 = @books.lots.pass_loop2 := rfl

end Merrillfront.Simulator.Ledger.Lots
