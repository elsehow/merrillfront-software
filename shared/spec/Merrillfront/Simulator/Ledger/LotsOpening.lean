module

public import Merrillfront.Simulator.Ledger.Lots

/-!
# The opening of one shard

A shard starts as `Books::new(2)` and three `open_account` calls, one per holding, each pooled
`[false, true]` (the US keeps lots, Canada pools) with the owners' weights, which must be `OwnersOk`.
Here are what an opening in progress keeps (`Opened`) and that an index with no lot and a zero cache,
over copies of a shard with no block, is in the invariant (`opening_state`). The constructor
`lots::open` builds all of it; its theorem is `open_spec` in `LotsOpen.lean`.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks

/-- What a holding's list of weights must be: each person is one of the two, no person twice, some
weight, and the total fits in a `u64`. -/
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

/-- **The opening state keeps the invariant**, from the opened shard: `k` copies of it (the shell's
`vec![Shard(..); shards]`) cover every pool, and the index starts empty with a zero cache. -/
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
