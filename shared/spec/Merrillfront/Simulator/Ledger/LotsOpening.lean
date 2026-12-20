module

public import Merrillfront.Simulator.Ledger.Lots

/-!
# The opening of one shard

A shard starts as `Books::new(2)` and three `open_account` calls, one per holding, each pooled
`[false, true]` (the US keeps lots, Canada pools) with the owners' weights. What the real crate
proves of those calls makes the shard `ShardOk` and empty; only what the owners' weights are is
left to the hand-written shell that builds them (`OwnersOk`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks

/-- What the shell must give of one account's list of weights: each person is one of the two, no
person twice, some weight, and the total fits in a `u64`. -/
def OwnersOk (v : alloc.vec.Vec books.Part) : Prop :=
  ((parts v).map (·.1)).Nodup ∧ 0 < ((parts v).map (·.2)).sum ∧ ((parts v).map (·.2)).sum ≤ U64.max ∧
    ∀ x ∈ parts v, x.1 < 2

/-- The ownership a list of weights stands for. -/
def OwnersOk.ownership {v : alloc.vec.Vec books.Part} (g : OwnersOk v) : Ownership ℕ :=
  ⟨parts v, g.1, g.2.1⟩

/-- Where the opening has got to: `n` accounts opened, no blocks, no cash, Canada pooled and the US
not, and the owners of every opened holding among the two. -/
structure Opened (r : books.Books) (b : RustSpecBooks 2 Acct) (n : ℕ) : Prop where
  represents : Represents 2 r b
  length : r.accounts.length = n
  lots : b.holdings.lots = fun _ => []
  cash : b.holdings.cash = fun _ => 0
  pools : ∀ j w, b.pools j w = decide (j.val = 1)
  owned : ∀ a : Acct, a.val < n → ∀ x ∈ (b.holdings.holding a).ownership.owners, x.1 < 2

theorem pooled_flags (pooled : alloc.vec.Vec Bool) (hp : pooled.val = [false, true]) (b : RustSpecBooks 2 Acct)
    (pools : ∀ j w, b.pools j w = decide (j.val = 1)) (w : Acct) :
    pooled.val = List.ofFn (fun j => b.pools j w) := by
  rw [hp]
  simp [List.ofFn_succ, pools]

theorem open_next {r : books.Books} {b : RustSpecBooks 2 Acct} {n : ℕ} (st : Opened r b n)
    (pooled : alloc.vec.Vec Bool) (hp : pooled.val = [false, true]) (v : alloc.vec.Vec books.Part)
    (g : OwnersOk v) (hn : n < 3) :
    books.Books.open_account r pooled v ⦃ _ out => ∃ b', Opened out b' (n + 1) ⦄ := by
  have room : r.accounts.length < Usize.max := by
    have := st.length
    have : 3 < Usize.max := by scalar_tac
    simp only [alloc.vec.Vec.length] at *
    omega
  have small : g.ownership.Small := by
    refine ⟨by simpa [OwnersOk.ownership, amounts] using g.2.2.1, fun x hx => ?_⟩
    have := g.2.2.2 x hx
    have : 3 < Usize.max := by scalar_tac
    omega
  have := openAccount_spec (J := 2) (W := Acct) st.represents room pooled v (Acct.of 0#usize)
    (Holding.inCommon g.ownership) (pooled_flags pooled hp b st.pools _) rfl small
  refine WP.spec_mono this fun ⟨a, out⟩ ⟨ha, hlen, empty, rep⟩ => ?_
  refine ⟨_, rep, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [st.length] using hlen
  · simp [Books.open, st.lots]
  · simp [Books.open, st.cash]
  · intro j w; simp [Books.open, st.pools]
  · intro a' lt x hx
    by_cases same : a' = Acct.of a
    · subst same
      simp only [Books.open, Function.update_self, Holding.ownership] at hx
      exact g.2.2.2 x hx
    · have lt' : a'.val < n := by
        have : a'.val ≠ a.val := fun e => same (Fin.ext e)
        have := st.length
        simp only [alloc.vec.Vec.length] at *
        omega
      simp only [Books.open, Function.update_of_ne same] at hx
      exact st.owned a' lt' x hx

/-- **The opened shard.** `Books::new(2)` and three `open_account` calls pooled `[false, true]`, with
weights the shell gives that are `OwnersOk`, make books that stand for empty, cash-free specification
books and satisfy `ShardOk`. -/
theorem opening_shard (pooled : alloc.vec.Vec Bool) (hp : pooled.val = [false, true])
    (v0 v1 v2 : alloc.vec.Vec books.Part) (g0 : OwnersOk v0) (g1 : OwnersOk v1) (g2 : OwnersOk v2) :
    (do
      let r ← books.Books.new 2#usize
      let (_, r1) ← books.Books.open_account r pooled v0
      let (_, r2) ← books.Books.open_account r1 pooled v1
      let (_, r3) ← books.Books.open_account r2 pooled v2
      Result.ok r3) ⦃ raw => ∃ b : RustSpecBooks 2 Acct, ShardOk raw b ∧ ∀ a, b.holdings.lots a = [] ⦄ := by
  let dummy : Holding ℕ := Holding.inCommon g0.ownership
  have start := new_spec (J := 2) (W := Acct) 2#usize rfl id (fun _ => dummy)
    (fun j _ => decide (j.val = 1))
  refine WP.spec_bind start fun r ⟨len, rep⟩ => ?_
  have st0 : Opened r (Books.opening id (fun _ => dummy) (fun _ => 0) (fun j _ => decide (j.val = 1))) 0 :=
    ⟨rep, len, rfl, rfl, fun _ _ => rfl, fun a lt => absurd lt (Nat.not_lt_zero _)⟩
  refine WP.spec_bind (open_next st0 pooled hp v0 g0 (by omega)) fun ⟨_, r1⟩ ⟨b1, st1⟩ => ?_
  refine WP.spec_bind (open_next st1 pooled hp v1 g1 (by omega)) fun ⟨_, r2⟩ ⟨b2, st2⟩ => ?_
  refine WP.spec_bind (open_next st2 pooled hp v2 g2 (by omega)) fun ⟨_, r3⟩ ⟨b3, st3⟩ => ?_
  refine (WP.spec_ok _).mpr ⟨b3, ⟨st3.represents, fun a => by simp [st3.cash], by simpa using st3.length, ?_, ?_,
    fun a small x hx => st3.owned a (by omega) x hx, fun a small slot blk found => ?_⟩,
    fun a => by simp [st3.lots]⟩
  · intro a small; simp [st3.pools]
  · intro a small; simp [st3.pools]
  · simp [st3.lots] at found

/-- **The opening state keeps the invariant**, from the opened shard: `k` copies of it (the shell's
`vec![shard; pools.div_ceil(8)]`) cover every pool, and the index starts empty with a zero cache. -/
theorem opening_state (index : books.lots.Index) (shards : Slice books.Books) (raw : books.Books)
    (b : RustSpecBooks 2 Acct) (ok : ShardOk raw b) (empty : ∀ a, b.holdings.lots a = []) (k : ℕ)
    (copies : shards.val = List.replicate k raw) (covers : index.pools.val.length ≤ 8 * k)
    (noLots : index.lots.val = [])
    (zeroCache : ∀ p o, p < index.pools.val.length → o < 2 →
      (index.pools.val[p]!.val[o]!).1.val = 0 ∧ (index.pools.val[p]!.val[o]!).2.val = 0)
    (zeroTotals : ∀ o, o < 2 → (index.totals.val[o]!).1.val = 0 ∧ (index.totals.val[o]!).2.val = 0)
    (purchase : index.purchase_pool.val < index.pools.val.length) :
    LotsInv index shards (fun _ => b) := by
  refine opening_inv index shards (fun _ => b) noLots zeroCache zeroTotals purchase (fun p hp => ?_)
    (fun i raw' h => ?_)
  · have : shards.length = k := by simp [Slice.length, copies]
    omega
  · rw [copies, List.getElem?_replicate] at h
    split at h
    · cases h; exact ⟨ok, empty⟩
    · cases h

end Merrillfront.Simulator.Ledger.Lots
