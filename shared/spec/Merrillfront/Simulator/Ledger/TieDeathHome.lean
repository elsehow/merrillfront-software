module

public import Merrillfront.Simulator.Ledger.TieDeathSpec

/-!
# Where a pool's blocks sit

The household's books read the sleeves' shards (`Reading.Agree`): the taxable account holds every
shard's blocks, and the Canadian record of each owner holds under a pool's security what the shard's
holds under the pool. Nothing in that says outright that no other account of the household holds the
pool's security. It follows by counting (`pool_home`): an owner's shares under the pool's key are the
shard's, the shard's blocks sit one to one among the taxable account's slots, so nothing is left for a
block anywhere else.

The counting is a re-indexing of a sum over one holdings' blocks into the slots of one account of
another (`sum_le_slots`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Merrillfront Merrillfront.RustBooks Merrillfront.Simulator.Ledger.Lots

section Sums

variable {Pn Ac Sc Wr Pn' Sc' : Type}

/-- **A sum over slots, slot by slot**: the amount at every index of the list, nothing where no block
is held. -/
theorem slotsSum_eq_sum (f : ℕ → Block Pn Sc → ℕ) :
    ∀ (first : ℕ) (slots : List (Option (Block Pn Sc))),
      Holdings.slotsSum f first slots =
        ∑ i ∈ Finset.range slots.length, ((slots[i]?).join).elim 0 (f (first + i))
  | _, [] => by simp [Holdings.slotsSum]
  | first, head :: rest => by
    rw [Holdings.slotsSum, slotsSum_eq_sum f (first + 1) rest, List.length_cons, Finset.sum_range_succ',
      Nat.add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [show first + 1 + i = first + (i + 1) by omega]
      simp

/-- **Amounts placed one to one among an account's slots are no more than the account's.** Every block
of the holdings `hold` has a slot of `slots` (`place`), two blocks two slots, holding a block whose
amount is no less: then the holdings' amounts sum to no more than the slots'. -/
theorem sum_le_slots [Fintype Ac] (hold : Holdings Pn Ac Sc Wr) (f : Ac → ℕ → Block Pn Sc → ℕ)
    (slots : List (Option (Block Pn' Sc'))) (g : ℕ → Block Pn' Sc' → ℕ) (place : Ac → ℕ → ℕ)
    (inj : ∀ a n a' n', n < (hold.lots a).length → n' < (hold.lots a').length → place a n = place a' n' →
      a = a' ∧ n = n')
    (lt : ∀ a n, n < (hold.lots a).length → place a n < slots.length)
    (le : ∀ a n blk, (hold.lots a)[n]? = some (some blk) →
      ∃ y, slots[place a n]? = some (some y) ∧ f a n blk ≤ g (place a n) y) :
    hold.sum f ≤ Holdings.slotsSum g 0 slots := by
  classical
  unfold Holdings.sum
  rw [slotsSum_eq_sum g 0 slots]
  simp only [slotsSum_eq_sum, Nat.zero_add]
  rw [Finset.sum_sigma' Finset.univ (fun a => Finset.range (hold.lots a).length)
    (fun a n => (((hold.lots a)[n]?).join).elim 0 (f a n))]
  have each : ∀ x ∈ Finset.univ.sigma (fun a => Finset.range (hold.lots a).length),
      (((hold.lots x.1)[x.2]?).join).elim 0 (f x.1 x.2) ≤
        ((slots[place x.1 x.2]?).join).elim 0 (g (place x.1 x.2)) := by
    rintro ⟨a, n⟩ -
    cases hf : (hold.lots a)[n]? with
    | none => simp
    | some o =>
      cases o with
      | none => simp
      | some blk =>
        obtain ⟨y, hy, hle⟩ := le a n blk hf
        simpa [hy] using hle
  refine (Finset.sum_le_sum each).trans ?_
  have inj' : Set.InjOn (fun x : (_ : Ac) × ℕ => place x.1 x.2)
      (Finset.univ.sigma (fun a => Finset.range (hold.lots a).length) : Finset ((_ : Ac) × ℕ)) := by
    rintro ⟨a, n⟩ hx ⟨a', n'⟩ hx' e
    simp only [Finset.coe_sigma, Finset.coe_univ, Set.mem_sigma_iff, Set.mem_univ, Finset.coe_range,
      Set.mem_Iio, true_and] at hx hx'
    obtain ⟨rfl, rfl⟩ := inj a n a' n' hx hx' e
    rfl
  rw [← Finset.sum_image (f := fun i => ((slots[i]?).join).elim 0 (g i)) inj']
  apply Finset.sum_le_sum_of_subset
  intro i hi
  obtain ⟨⟨a, n⟩, hx, rfl⟩ := Finset.mem_image.mp hi
  simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hx
  exact Finset.mem_range.mpr (lt a n hx)

end Sums

section Home

variable {J P Sec : Type} {N : ℕ} {R : Reading J P Sec N} [DecidableEq P] [DecidableEq Sec] {Z W : Type}
  {slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ} {cnt : Fin 2 → ℕ} {bs : Fin 2 → ℕ → RustSpecBooks 2 Z}
  {b : Books J P (Fin N) Sec W}

/-- An owner's shares under a pool's key in the shard are no more than the taxable account's blocks
hold for them under the pool's security in the household's Canadian record. -/
theorem pool_shard_le (ag : R.Agree slotOf cnt bs b) {s : Fin 2} {p : ℕ} (hp : p / 8 < cnt s) (m : Fin 2) :
    (bs s (p / 8)).holdings.sharesUnder ((bs s (p / 8)).pools 1) m.val (.pool p) ≤
      Holdings.slotsSum
        (Holdings.under (b.pools R.canada) b.holdings.wrapper (R.person m) (.pool (R.secOf s p)) R.taxable) 0
        (b.holdings.lots R.taxable) := by
  unfold Holdings.sharesUnder
  refine sum_le_slots _ _ _ _ (slotOf s (p / 8))
    (fun a n a' n' hn hn' e => (ag.slot_inj s _ a n s _ a' n' hp hp hn hn' e).2.2)
    (fun a n hn => ag.slot_lt s _ a n hp hn) ?_
  intro a n blk found
  have hn : n < ((bs s (p / 8)).holdings.lots a).length := (List.getElem?_eq_some_iff.mp found).1
  have rel := ag.blocks s _ a n hp hn
  rw [found] at rel
  obtain ⟨y, hy, hsec, maps⟩ := rel
  refine ⟨y, hy, ?_⟩
  rw [Holdings.under_eq, Holdings.under_eq]
  split
  · rename_i e
    have hsh := ag.shape s _ a n blk hp found
    simp only [Key.of, hsh.2, ↓reduceIte, Key.pool.injEq] at e
    have hw : y.owners.weightOf (R.person m) = blk.owners.weightOf m.val := by
      rw [← R.who_eq m.isLt]
      exact maps.weightOf (fun _ _ => R.who_inj) (ag.owned s _ a n blk hp found) m.isLt
    simp [Key.of, ag.ca_pool, hsec, e, hw]
  · exact Nat.zero_le _

/-- **A pool's blocks sit in the taxable account.** On books that read the shards, a block that falls
under the security of one of a sleeve's pools in the Canadian record, some of it an owner's, is a block
of the taxable account. -/
theorem pool_home (ag : R.Agree slotOf cnt bs b) {s : Fin 2} {p : ℕ} (hp : p / 8 < cnt s) (m : Fin 2)
    (acc : Fin N) (n : ℕ) (held : Block P Sec) (found : (b.holdings.lots acc)[n]? = some (some held))
    (under : b.keyOf acc n held.security R.canada = .pool (R.secOf s p))
    (pos : 0 < held.owners.weightOf (R.person m)) : acc = R.taxable := by
  by_contra far
  -- the household's shares under the key are the shard's
  have cov := ag.recs 1 s (p / 8) m hp (.pool p) ⟨rfl, rfl⟩
  have same : (b.records R.canada (R.person m)).sharesAt (.pool (R.secOf s p)) =
      ((bs s (p / 8)).records 1 m.val).sharesAt (.pool p) := by
    simp only [Record.sharesAt, cov, R.country_one, Reading.key]
  rw [b.agrees, (bs s (p / 8)).agrees] at same
  have shard := pool_shard_le ag hp m
  rw [← same] at shard
  -- and they are at least the taxable account's and the other block's
  have here := Holdings.slotsSum_le
    (Holdings.under (b.pools R.canada) b.holdings.wrapper (R.person m) (.pool (R.secOf s p)) acc) 0
    (b.holdings.lots acc) n held found
  rw [Nat.zero_add, Holdings.under_eq, show Key.of (b.pools R.canada) b.holdings.wrapper acc n held.security =
    .pool (R.secOf s p) from under] at here
  simp only [↓reduceIte] at here
  have two : Holdings.slotsSum
        (Holdings.under (b.pools R.canada) b.holdings.wrapper (R.person m) (.pool (R.secOf s p)) R.taxable) 0
        (b.holdings.lots R.taxable) +
      Holdings.slotsSum
        (Holdings.under (b.pools R.canada) b.holdings.wrapper (R.person m) (.pool (R.secOf s p)) acc) 0
        (b.holdings.lots acc) ≤
      b.holdings.sharesUnder (b.pools R.canada) (R.person m) (.pool (R.secOf s p)) := by
    unfold Holdings.sharesUnder Holdings.sum
    rw [← Finset.sum_pair (f := fun a => Holdings.slotsSum
      (Holdings.under (b.pools R.canada) b.holdings.wrapper (R.person m) (.pool (R.secOf s p)) a) 0
      (b.holdings.lots a)) (Ne.symm far)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

end Home

end Merrillfront.Simulator.Ledger.Tie
