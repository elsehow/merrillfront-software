module

public import Merrillfront.Simulator.Ledger.LotsPass
public import Merrillfront.Simulator.Ledger.LotsRefresh
public import Merrillfront.Simulator.Ledger.LotsSort
public import Merrillfront.Simulator.Ledger.Year

/-!
# The death's passing, loop by loop

The walks of `lots::pass`: the deemed sale of the decedent's pools, then the lots. Each walk keeps
a per-shard ledger: the script of specification operations that carries the books before the death
to the books now, and what it did to each record.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type}

/-- The real shard operations the death uses. -/
def inheritBook : books.lots.Inherit books.Books where
  deem := books.Books.Insts.BooksLotsInherit.deem
  pass_lot := books.Books.Insts.BooksLotsInherit.pass_lot
  lot_entry := books.Books.Insts.BooksLotsInherit.lot_entry
  step_lot := books.Books.Insts.BooksLotsInherit.step_lot
  retitle_to := books.Books.Insts.BooksLotsInherit.retitle_to

/-- The ledger of a walk: the books `bk i` of each shard stand for the real shards, and the
script `e i` carries the books `bs i` before the walk to them, with the changes `k i`. -/
def Walk (shards : Slice books.Books) (bs bk : ℕ → RustSpecBooks 2 W)
    (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)) (k : ℕ → Fin 2 → ℕ → Change) : Prop :=
  (∀ i raw, shards.val[i]? = some raw → ShardOk raw (bk i)) ∧
    ∀ i, (bs i).run (e i) = some (bk i, k i)

theorem walk_start (shards : Slice books.Books) (bs : ℕ → RustSpecBooks 2 W)
    (ok : ∀ i raw, shards.val[i]? = some raw → ShardOk raw (bs i)) :
    Walk shards bs bs (fun _ => []) (fun _ => 0) := ⟨ok, fun _ => rfl⟩

/-- One more operation in shard `i`: the real shard moves to books `c` that the operation reaches. -/
theorem walk_step {shards shards' : Slice books.Books} {bs bk : ℕ → RustSpecBooks 2 W}
    {e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)} {k : ℕ → Fin 2 → ℕ → Change}
    (w : Walk shards bs bk e k) (i : ℕ) (op : Books.Op (Fin 2) ℕ Acct ℕ) (c : RustSpecBooks 2 W)
    (ch : Fin 2 → ℕ → Change) (ran : (bk i).run [op] = some (c, ch))
    (ok' : ∀ j raw, shards'.val[j]? = some raw → ShardOk raw (Function.update bk i c j)) :
    Walk shards' bs (Function.update bk i c) (Function.update e i (e i ++ [op]))
      (Function.update k i (k i + ch)) := by
  refine ⟨ok', fun j => ?_⟩
  by_cases h : j = i
  · subst h
    simp only [Function.update_self]
    rw [Books.run_append, w.2 j]
    simp [ran]
  · simp only [Function.update_of_ne h]
    exact w.2 j

/-- A rebase changes only the record it names, and there only the entry it names. -/
theorem rebase_records {b b' : RustSpecBooks 2 W} {j : Fin 2} {m : ℕ} {key : Key Acct ℕ} {s v c : ℕ}
    (h : b.rebase j m key s v = some (b', c)) :
    ∃ r, (b.records j m).rebase key s v = some (r, c) ∧
      b'.records = Function.update b.records j (Function.update (b.records j) m r) := by
  unfold Books.rebase at h
  split at h
  · cases h
  · rename_i r c' rebased
    cases h
    exact ⟨r, rebased, rfl⟩

theorem record_rebase_ne {r r' : Record (Key Acct ℕ)} {key k : Key Acct ℕ} {s v c : ℕ}
    (h : r.rebase key s v = some (r', c)) (ne : k ≠ key) : r'.get k = r.get k := by
  simp only [Record.rebase] at h
  split at h
  · rename_i pos
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨taken, c', took, rfl, -⟩ := h
    obtain ⟨held, -, -, -, -, rfl⟩ := Record.take_accepted _ _ _ _ _ took
    simp [Record.put, Record.get_set, ne]
  · cases h

theorem record_rebase_full {r r' : Record (Key Acct ℕ)} {key : Key Acct ℕ} {held : Lot} {v c : ℕ}
    (found : r.get key = some held) (pos : 0 < held.shares)
    (h : r.rebase key held.shares v = some (r', c)) :
    r'.get key = some ⟨held.shares, v, pos⟩ := by
  simp only [Record.rebase, pos, ↓reduceDIte, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨taken, c', took, rfl, -⟩ := h
  obtain ⟨held', found', -, -, -, rfl⟩ := Record.take_accepted _ _ _ _ _ took
  rw [found] at found'
  cases found'
  simp [Record.put, Record.get_set, Lot.less]

theorem run_deem {b c : RustSpecBooks 2 W} {ch : Fin 2 → ℕ → Change} {j : Fin 2} {m : ℕ}
    {key : Key Acct ℕ} {q v : ℕ} (h : b.run [.deemSale j m key q v] = some (c, ch)) :
    ∃ cost, b.rebase j m key q v = some (c, cost) := by
  simp only [Books.run, Books.step, Option.map_eq_some_iff, Option.bind_eq_some_iff,
    Prod.exists] at h
  obtain ⟨a, b1, ⟨c1, cost, hr, he⟩, a1, b2, he2, he3⟩ := h
  simp only [Prod.mk.injEq] at he he2 he3
  obtain ⟨rfl, -⟩ := he
  obtain ⟨rfl, -⟩ := he2
  obtain ⟨rfl, -⟩ := he3
  exact ⟨cost, hr⟩

theorem rebase_get {b c : RustSpecBooks 2 W} {j : Fin 2} {m : ℕ} {key : Key Acct ℕ} {s v cost : ℕ}
    {held : Lot} (h : b.rebase j m key s v = some (c, cost)) (found : (b.records j m).get key = some held)
    (pos : 0 < held.shares) (hs : s = held.shares) (j' : Fin 2) (m' : ℕ) (key' : Key Acct ℕ) :
    (c.records j' m').get key' =
      if j' = j ∧ m' = m ∧ key' = key then some ⟨s, v, hs ▸ pos⟩ else (b.records j' m').get key' := by
  obtain ⟨r, hr, hrec⟩ := rebase_records h
  rw [hrec]
  by_cases hj : j' = j
  · subst hj
    by_cases hm : m' = m
    · subst hm
      simp only [Function.update_self]
      by_cases hk : key' = key
      · subst hk
        simp only [true_and, ↓reduceIte]
        subst hs
        rw [record_rebase_full found pos hr]
      · simp only [hk, and_false, ↓reduceIte]
        exact record_rebase_ne hr hk
    · simp [hm]
  · simp [hj]

theorem sum_gain_update (n i1 : ℕ) (hi : i1 < n) (kk : ℕ → Fin 2 → ℕ → Change) (ch : Fin 2 → ℕ → Change)
    (m : ℕ) :
    ∑ i ∈ Finset.range n, ((Function.update kk i1 (kk i1 + ch) i) 1 m).gain =
      ∑ i ∈ Finset.range n, (kk i 1 m).gain + (ch 1 m).gain := by
  have : ∀ i, ((Function.update kk i1 (kk i1 + ch) i) 1 m).gain =
      (kk i 1 m).gain + if i = i1 then (ch 1 m).gain else 0 := by
    intro i
    by_cases h : i = i1
    · subst h; simp
    · simp [h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hi, ↓reduceIte]

/-! ## The deemed sale of the decedent's pools -/

/-- The cached units of pool `p` for owner `o`. -/
def cacheQ (index : books.lots.Index) (p o : ℕ) : ℕ := (index.pools.val[p]!.val[o]!).1.val

/-- The cached Canadian cost of pool `p` for owner `o`. -/
def cacheC (index : books.lots.Index) (p o : ℕ) : ℕ := (index.pools.val[p]!.val[o]!).2.val

/-- What the deemed sale of pool `p` adds to the gain: its value less the cost it carried, when the
decedent holds any of it. -/
def deemDelta (index : books.lots.Index) (died : ℕ) (V : ℕ → ℕ) (p : ℕ) : ℤ :=
  if 0 < cacheQ index p died then (V p : ℤ) - cacheC index p died else 0

/-- **The deemed sale of the decedent's pools.** Each pool the decedent holds a part of is
restated, in its shard, at the value `V p`; the gain adds up, exactly, the values less the costs.
The books after differ from those before in those entries only. -/
theorem deem_loop_spec (index : books.lots.Index) (shards : Slice books.Books)
    (bs : ℕ → RustSpecBooks 2 W) (inv : LotsInv index shards bs) (died : Usize) (hd : died.val < 2)
    (quote fx : U64) (V : ℕ → ℕ)
    (hV : ∀ p, p < index.pools.val.length → 0 < cacheQ index p died.val →
      Year.deemed (cacheQ index p died.val) quote.val fx.val = some (V p))
    (hfit : ∀ p, p < index.pools.val.length → 0 < cacheQ index p died.val →
      cacheC index p died.val + V p ≤ U64.max)
    (hrange : ∀ p, p < index.pools.val.length →
      -(2 ^ 62 : ℤ) ≤ deemDelta index died.val V p ∧ deemDelta index died.val V p ≤ 2 ^ 62)
    (hsum : ∀ k, k ≤ index.pools.val.length →
      -(2 ^ 62 : ℤ) ≤ ∑ p ∈ Finset.range k, deemDelta index died.val V p ∧
        ∑ p ∈ Finset.range k, deemDelta index died.val V p ≤ 2 ^ 62) :
    books.lots.pass_loop0 inheritBook index shards died quote fx 0#i64 0#usize ⦃ out =>
      ∃ (bk : ℕ → RustSpecBooks 2 W) (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ))
        (k : ℕ → Fin 2 → ℕ → Change), Walk out.2.2.2.2.2.1 bs bk e k ∧
        (out.2.2.2.2.2.1).length = shards.length ∧
        (∀ i, (bk i).holdings = (bs i).holdings ∧ (bk i).pools = (bs i).pools) ∧
        (∀ i j m key, ¬ (j = 1 ∧ m = died.val ∧ ∃ p, p < index.pools.val.length ∧
            0 < cacheQ index p died.val ∧ i = p / 8 ∧ key = Key.pool p) →
          ((bk i).records j m).get key = ((bs i).records j m).get key) ∧
        (∀ p, p < index.pools.val.length → 0 < cacheQ index p died.val →
          sharesIn (((bk (p / 8)).records 1 died.val).get (.pool p)) = cacheQ index p died.val ∧
          basisIn (((bk (p / 8)).records 1 died.val).get (.pool p)) = V p) ∧
        (out.2.2.2.2.2.2).val = ∑ p ∈ Finset.range index.pools.val.length, deemDelta index died.val V p ∧
        ∑ i ∈ Finset.range shards.length, (k i 1 died.val).gain =
          ∑ p ∈ Finset.range index.pools.val.length, deemDelta index died.val V p ⦄ := by
  unfold books.lots.pass_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : Slice books.Books × I64 × Usize) => index.pools.val.length - x.2.2.val)
    (inv := fun (x : Slice books.Books × I64 × Usize) =>
      ∃ (bk : ℕ → RustSpecBooks 2 W) (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ))
        (kk : ℕ → Fin 2 → ℕ → Change), Walk x.1 bs bk e kk ∧ x.1.length = shards.length ∧
        x.2.2.val ≤ index.pools.val.length ∧
        (∀ i, (bk i).holdings = (bs i).holdings ∧ (bk i).pools = (bs i).pools) ∧
        (∀ i j m key, ¬ (j = 1 ∧ m = died.val ∧ ∃ p, p < x.2.2.val ∧
            0 < cacheQ index p died.val ∧ i = p / 8 ∧ key = Key.pool p) →
          ((bk i).records j m).get key = ((bs i).records j m).get key) ∧
        (∀ p, p < x.2.2.val → 0 < cacheQ index p died.val →
          sharesIn (((bk (p / 8)).records 1 died.val).get (.pool p)) = cacheQ index p died.val ∧
          basisIn (((bk (p / 8)).records 1 died.val).get (.pool p)) = V p) ∧
        x.2.1.val = ∑ p ∈ Finset.range x.2.2.val, deemDelta index died.val V p ∧
        ∑ i ∈ Finset.range shards.length, (kk i 1 died.val).gain =
          ∑ p ∈ Finset.range x.2.2.val, deemDelta index died.val V p)
  · rintro ⟨records, gain, k⟩ ⟨bk, e, kk, wk, hlen, hk, frame, same, dm, hgain, hsumg⟩
    dsimp only at *
    unfold books.lots.pass_loop0.body
    dsimp only
    split
    · rename_i lt
      have lt' : k.val < index.pools.val.length := by
        simpa [alloc.vec.Vec.len] using (UScalar.lt_equiv _ _).mp lt
      step with alloc.vec.Vec.index_usize_spec _ _ (by simpa using lt') as ⟨a, ha⟩
      step with Array.index_usize_spec a died (by simp; omega) as ⟨qc, hqc⟩
      have hqc' : qc.val = cacheQ index k.val died.val := by
        have e1 : index.pools.val[k.val]! = a := by
          rw [getElem!_pos index.pools.val k.val lt', ha]
        have e2 : a.val[died.val]! = (qc, hqc) := by
          rw [getElem!_pos a.val died.val (by simp; omega), ‹(qc, hqc) = _›]
        simp only [cacheQ, e1, e2]
      have hδ := hrange k.val lt'
      have hsum1 := hsum (k.val + 1) (by omega)
      have hsum0 := hsum k.val (by omega)
      have δk : deemDelta index died.val V k.val = if 0 < qc.val then (V k.val : ℤ) - cacheC index k.val died.val else 0 := by
        simp [deemDelta, hqc']
      by_cases pos : 0 < qc.val
      · have gt : qc > 0#u64 := by simpa using (UScalar.lt_equiv 0#u64 qc).mpr (by simpa using pos)
        simp only [gt, ↓reduceIte]
        have hVk := hV k.val lt' (by rw [← hqc']; exact pos)
        rw [← hqc'] at hVk
        step with Year.deemed_spec qc quote fx as ⟨o, ho⟩
        rw [hVk] at ho
        obtain ⟨v, rfl, hv⟩ : ∃ v, o = some v ∧ v.val = V k.val := by
          cases o with
          | none => simp [Year.Same] at ho
          | some v => exact ⟨v, rfl, by simpa [Year.Same] using ho⟩
        simp only []
        step with shard_spec k as ⟨i1, hi1⟩
        have routed := inv.routed k.val lt'
        have rb : i1.val < records.length := by rw [hlen]; omega
        step with Slice.index_mut_usize_spec records i1 rb as ⟨pp, ht, hback⟩
        obtain ⟨t, back⟩ := pp
        dsimp only at ht hback ⊢
        -- the shard and the entry
        have recs : i1.val < records.val.length := rb
        have rawAt : records.val[i1.val]? = some t := by
          rw [List.getElem?_eq_getElem recs, ht]
        have okt := (wk.1 i1.val t rawAt)
        have entry : ((bk i1.val).records 1 died.val).get (.pool k.val) =
            ((bs i1.val).records 1 died.val).get (.pool k.val) :=
          same i1.val 1 died.val (.pool k.val) (by
            rintro ⟨-, -, p, hp, -, -, hkey⟩
            have : k.val = p := by injection hkey
            omega)
        have centry := inv.cache.entries k.val died.val lt' (by omega)
        have bsEntry : ((bs i1.val).records 1 died.val).get (.pool k.val) = poolEntry bs k.val died.val := by
          simp [poolEntry, hi1]
        have c1 : cacheQ index k.val died.val = sharesIn (poolEntry bs k.val died.val) := centry.1
        have c2 : cacheC index k.val died.val = basisIn (poolEntry bs k.val died.val) := centry.2
        obtain ⟨held, hheld⟩ : ∃ held, ((bk i1.val).records 1 died.val).get (.pool k.val) = some held := by
          rw [entry, bsEntry]
          cases h : poolEntry bs k.val died.val with
          | none => rw [h] at c1; simp [sharesIn] at c1; omega
          | some held => exact ⟨held, rfl⟩
        rw [entry, bsEntry] at hheld
        have hsh : held.shares = qc.val := by rw [hheld] at c1; simp [sharesIn] at c1; omega
        have hbs : held.basis = cacheC index k.val died.val := by rw [hheld] at c2; simpa [basisIn] using c2.symm
        have hfitk := hfit k.val lt' (by rw [← hqc']; exact pos)
        have posL : 0 < qc.val := pos
        have hfound : ((bk i1.val).records 1 died.val).get (.pool k.val) = some held := by rw [entry, bsEntry, hheld]
        simp only [inheritBook]
        step with deem_spec okt.represents died k qc v held hfound posL (by omega) (by omega) as ⟨out, closing, hcost, hrep, hacc, hhold, hpools, hrun⟩
        obtain ⟨cost, t1⟩ := out
        dsimp only at hcost hrep hacc
        have hcv : cost.val = cacheC index k.val died.val := by
          rw [hcost]; simp only [Lot.basisOf, hsh, ← hbs]; exact Nat.mul_div_cancel _ posL
        simp only [lift, bind_ok]
        step with Year.deemed_gain_spec v cost as ⟨i3, h3⟩
        have dpos : deemDelta index died.val V k.val = (V k.val : ℤ) - cacheC index k.val died.val := by
          rw [δk]; simp [pos]
        have i3v : i3.val = (V k.val : ℤ) - cacheC index k.val died.val := by
          rw [h3, Year.gainOf, hv, hcv, clampV, Ledger.lo, Ledger.hi]
          rw [dpos] at hδ
          omega
        have hg := Year.i128_of_i64 gain
        have h3' := Year.i128_of_i64 i3
        step with IScalar.add_spec (x := IScalar.cast .I128 gain) (y := IScalar.cast .I128 i3)
          (by rw [hg, h3']; scalar_tac) (by rw [hg, h3']; scalar_tac) as ⟨i5, hi5⟩
        step with Year.clamp_spec i5 as ⟨g2, hg2⟩
        step as ⟨k1, hk1⟩
        have g2v : g2.val = ∑ p ∈ Finset.range (k.val + 1), deemDelta index died.val V p := by
          rw [hg2, hi5, hg, h3', i3v, Finset.sum_range_succ, ← dpos, ← hgain]
          rw [Finset.sum_range_succ] at hsum1
          rw [← hgain, dpos] at hsum1
          rw [clampV, Ledger.lo, Ledger.hi]
          rw [dpos] at hδ
          omega
        have ok' : ∀ j raw, (records.set i1 t1).val[j]? = some raw →
            ShardOk raw (Function.update bk i1.val closing j) := by
          intro j raw hj
          rw [Slice.set_val_eq, List.getElem?_set] at hj
          by_cases hji : i1.val = j
          · simp only [hji, ↓reduceIte, show j < records.val.length from by omega] at hj
            cases hj
            rw [← hji, Function.update_self]
            exact shardOk_rebase okt hrep hhold hpools hacc
          · simp only [hji, ↓reduceIte] at hj
            rw [Function.update_of_ne (Ne.symm hji)]
            exact wk.1 j raw hj
        have w' := walk_step wk i1.val (.deemSale 1 died.val (.pool k.val) qc.val v.val) closing _ hrun
          ok'
        obtain ⟨rcost, hreb⟩ := run_deem hrun
        have hgetk := rebase_get hreb hfound (by omega) (by omega)
        have hi1' : i1.val = k.val / 8 := hi1
        have hsl : (records.set i1 t1).length = shards.length := by rw [Slice.set_length]; exact hlen
        rw [hback]
        refine ⟨⟨Function.update bk i1.val closing, _, _, w', hsl, by omega, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
        · intro i
          by_cases hi : i = i1.val
          · subst hi; simp only [Function.update_self]; rw [hhold, hpools]; exact frame _
          · simp only [Function.update_of_ne hi]; exact frame i
        · intro i j m key h
          by_cases hi : i = i1.val
          · subst hi
            simp only [Function.update_self]
            rw [hgetk]
            split_ifs with hc
            · exfalso
              obtain ⟨rfl, rfl, rfl⟩ := hc
              exact h ⟨rfl, rfl, k.val, by omega, by omega, hi1', rfl⟩
            · exact same _ j m key fun ⟨hj, hm, p, hp, hq, hi', hkey⟩ =>
                h ⟨hj, hm, p, by omega, hq, hi', hkey⟩
          · simp only [Function.update_of_ne hi]
            exact same i j m key fun ⟨hj, hm, p, hp, hq, hi', hkey⟩ =>
              h ⟨hj, hm, p, by omega, hq, hi', hkey⟩
        · intro p hp hq
          by_cases hpk : p = k.val
          · subst hpk
            rw [← hi1', Function.update_self, hgetk]
            simp [sharesIn, basisIn, hqc', hv]
          · have hpk' : p < k.val := by omega
            by_cases hi : p / 8 = i1.val
            · rw [hi, Function.update_self, hgetk]
              have : ¬ (1 = (1 : Fin 2) ∧ died.val = died.val ∧ (Key.pool p : Key Acct ℕ) = Key.pool k.val) := by
                rintro ⟨-, -, h⟩
                exact hpk (by injection h)
              rw [← hi] at hgetk ⊢
              split_ifs
              exact dm p hpk' hq
            · rw [Function.update_of_ne hi]
              exact dm p hpk' hq
        · rw [g2v, hk1]
        · rw [sum_gain_update _ _ (by omega) kk, hsumg, hk1, Finset.sum_range_succ, dpos]
          simp [hv, hcv]
      · have notgt : ¬ qc > 0#u64 := fun h => pos (by simpa using (UScalar.lt_equiv _ _).mp h)
        simp only [notgt, ↓reduceIte, bind_ok]
        step as ⟨k1, hk1⟩
        have z : deemDelta index died.val V k.val = 0 := by rw [δk]; simp [pos]
        refine ⟨⟨bk, e, kk, wk, hlen, by omega, frame, ?_, ?_, ?_, ?_⟩, by omega⟩
        · intro i j m key h
          refine same i j m key fun ⟨hj, hm, p, hp, hq, hi, hkey⟩ => h ⟨hj, hm, p, ?_, hq, hi, hkey⟩
          rw [hk1]
          have : p ≠ k.val := fun e => pos (by rw [hqc', ← e]; exact hq)
          omega
        · intro p hp hq
          rw [hk1] at hp
          have : p ≠ k.val := fun e => pos (by rw [hqc', ← e]; exact hq)
          exact dm p (by omega) hq
        · rw [hk1, Finset.sum_range_succ, z, add_zero]; exact hgain
        · rw [hk1, Finset.sum_range_succ, z, add_zero]; exact hsumg
    · rename_i nlt
      have : ¬ k.val < index.pools.val.length := by
        simpa [alloc.vec.Vec.len] using fun h => nlt ((UScalar.lt_equiv _ _).mpr h)
      have kk' : k.val = index.pools.val.length := by omega
      refine (WP.spec_ok _).mpr ⟨bk, e, kk, wk, hlen, frame, ?_, ?_, ?_, ?_⟩
      · intro i j m key h; exact same i j m key (by rwa [kk'])
      · intro p hp; exact dm p (by omega)
      · rw [hgain, kk']
      · rw [hsumg, kk']
  · refine ⟨bs, fun _ => [], fun _ => 0, walk_start shards bs inv.shard, rfl, by simp, fun _ => ⟨rfl, rfl⟩,
      fun i j m key _ => rfl, fun p hp => absurd hp (by simp), by simp, by simp⟩

end Merrillfront.Simulator.Ledger.Lots
