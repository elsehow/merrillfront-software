module

public import Merrillfront.Simulator.Run.HoldingsJournal

/-! The selected scheduled lot is sold in its pool's shard, and only that
shard is written back. The proceeds callback supplies the rounded nominal
price. The cached Canadian totals are updated from the changed pool entry. -/

@[expose] public section

namespace Merrillfront.Monthly.Scheduled

open Aeneas Aeneas.Std RustBooks

/-- Pool identifiers use consecutive groups of eight. -/
theorem shard_spec (pool : Usize) :
    books.lots.shard pool ⦃ i => i.val = pool.val / 8 ⦄ := by
  unfold books.lots.shard books.lots.GROUP
  step
  simp_all

/-- Arc ownership is erased here. The production adapter reads the same
lot and mutates its own copy with the shared sale and sweep. -/
def saleBook : books.lots.SaleBook books.Books books.Sale where
  held := books.Books.shares
  sell := fun b a slot shares proceeds => do
    let (result, after) ← books.Books.sell_and_sweep b a slot shares proceeds
    match result with
    | none => .fail .panic
    | some receipt => .ok (receipt, after)

private theorem choose_shares (full : Bool) (left held : U64) :
    (if full then .ok held else if left >= held then .ok held else .ok left : Result U64)
      ⦃ qty => qty.val = if full then held.val else min left.val held.val ⦄ := by
  cases full
  · simp only [Bool.false_eq_true, ite_false]
    split <;> rename_i compare
    · simp [Nat.min_eq_right (show held.val ≤ left.val by scalar_tac)]
    · simp [Nat.min_eq_left (show left.val ≤ held.val by scalar_tac)]
  · simp

private theorem left_after (full : Bool) (left take : U64) (enough : full = false → take.val ≤ left.val) :
    (if full then .ok left else left - take : Result U64)
      ⦃ out => out.val = if full then left.val else left.val - take.val ⦄ := by
  cases full
  · simp only [Bool.false_eq_true, ite_false]
    step with U64.sub_spec (enough rfl) as ⟨_, value, _⟩
    exact value
  · simp

/-- The units a sale has sold once `take` follow `before`, as the liquidation counts them: at
most the largest count. -/
def soldThrough (before take : ℕ) : ℕ := min (before + take) U64.max

theorem through_spec (before take : U64) :
    books.lots.through before take ⦃ units => units.val = soldThrough before.val take.val ⦄ := by
  unfold books.lots.through
  simp only [lift, bind_ok]
  have added := U64.checked_add_bv_spec before take
  have largest : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits_eq]
  cases sum : U64.checked_add before take with
  | none =>
    rw [sum] at added
    simp only [WP.spec_ok, soldThrough]
    rw [Nat.min_eq_right (by omega), largest]
  | some units =>
    rw [sum] at added
    simp only [WP.spec_ok, soldThrough]
    rw [Nat.min_eq_left (by omega)]
    exact added.2.1

/-- Given the lot selected by policy, the production step clips the requested
quantity against the held shares. A zero take leaves the vector untouched.
A positive take records exactly one sale and sweep in the routed shard, paid
as the part of a sale that follows `before` units, with the units taken, an
exhaustion flag and the remaining request for the next lot. -/
theorem sell_lot_journal {W Q : Type} (pricing : books.lots.Proceeds Q) (quote : Q)
    (records : Slice books.Books) (selected : books.lots.Selection) (before left : U64) (full : Bool)
    (i : Usize) (route : i.val = selected.pool.val / 8) (bound : i.val < records.length)
    (b : RustSpecBooks 2 W) (rep : Represents 2 records.val[i.val] b)
    (account : selected.account.val < records.val[i.val].accounts.length)
    (rounded : U64 → U64) :
    let held := ((b.holdings.lots (Acct.of selected.account)).getD selected.slot.val none).elim 0 Block.shares
    let take := if full then held else min left.val held
    (∀ q : U64, q.val = take → pricing.cents quote before q = .ok (rounded q)) →
    (∀ q : U64, q.val = take →
      b.holdings.cash (Acct.of selected.account) + (rounded q).val ≤ U64.max) →
    books.lots.sell_lot saleBook pricing records selected before left full quote ⦃ out =>
      if take = 0 then out = (none, records) else
        ∃ sale : books.lots.Taken books.Sale, ∃ after, ∃ closing, ∃ changes, ∃ q : U64,
          out = (some sale, records.set i after) ∧ Represents 2 after closing ∧
          after.accounts.length = records.val[i.val].accounts.length ∧ q.val = take ∧ sale.take = q ∧
          sale.exhausted = decide (take = held) ∧ sale.left.val = (if full then left.val else left.val - take) ∧
          closing.holdings.cash = b.holdings.cash ∧
          b.run [.sell (Acct.of selected.account) selected.slot.val take (rounded q).val (fun _ => (rounded q).val),
            .withdraw (Acct.of selected.account) (rounded q).val] = some (closing, changes) ∧
          SaleReports (parts sale.receipt.proceeds) (sale.receipt.costs.val.map parts) changes ⦄ := by
  dsimp only
  intro price fits
  unfold books.lots.sell_lot
  step with shard_spec selected.pool as ⟨index, indexEq⟩
  have sameIndex : index = i := by scalar_tac
  subst index
  step with Slice.index_mut_usize_spec records i bound as ⟨opened, back, openedEq, backEq⟩
  subst opened back
  simp only [saleBook]
  step with shares_spec rep _ _ account as ⟨held, heldEq⟩
  step with choose_shares full left held as ⟨take, takeEq⟩
  rw [← heldEq, ← takeEq]
  by_cases zero : take = 0#u64
  · subst take
    have same : records.set i records.val[i.val] = records :=
      by simp [Slice.eq_iff, Slice.set_val_eq, List.set_getElem_self]
    simp [same]
  · have positive : 0 < take.val := by scalar_tac
    have leHeld : take.val ≤ held.val := by cases full <;> simp_all
    have enough : full = false → take.val ≤ left.val := by
      intro limited
      simp [limited] at takeEq
      omega
    have accepted : (b.sell (Acct.of selected.account) selected.slot.val take.val (rounded take).val fun _ => (rounded take).val).isSome := by
      apply (b.sell_isSome _ _ _ _ _).mpr
      rw [List.getD_eq_getElem?_getD] at heldEq
      cases found : (b.holdings.lots (Acct.of selected.account))[selected.slot.val]? with
      | none => simp [found] at heldEq; omega
      | some o =>
        cases o with
        | none => simp [found] at heldEq; omega
        | some lot =>
          exact ⟨lot, rfl, positive, by simpa [heldEq, found] using leHeld⟩
    have priced := price take (by rwa [← heldEq])
    have fit := fits take (by rwa [← heldEq])
    simp only [zero, ite_false, priced]
    step with sell_and_sweep_journal rep _ _ account take (rounded take) fit accepted
      as ⟨out, closing, changes, afterRep, accounts, cash, ran, receipt, reported, report⟩
    obtain ⟨response, after⟩ := out
    dsimp only at reported
    subst response
    step with left_after full left take enough as ⟨remaining, remainingEq⟩
    have nonzero : take.val ≠ 0 := by omega
    simp only [nonzero, ite_false]
    refine ⟨_, after, closing, changes, take, rfl, rfl, afterRep, accounts, rfl, rfl, ?_, remainingEq, cash, ran, report⟩
    simp
    constructor
    · rintro rfl; rfl
    · intro equal
      cases take; cases held
      congr
      exact BitVec.eq_of_toNat_eq equal

/-- The selected lot carries the pool identifier used to route the posting.
Every other Canadian pool in that same book keeps both shares and basis. -/
theorem sale_other_pool {W : Type} (b closing : RustSpecBooks 2 W) (account : Acct)
    (slot shares proceeds pool other owner : ℕ) (different : other ≠ pool)
    (held : Block ℕ ℕ) (found : (b.holdings.lots account)[slot]? = some (some held))
    (identity : held.security = pool) (changes : Fin 2 → ℕ → Change)
    (ran : b.run [.sell account slot shares proceeds (fun _ => proceeds), .withdraw account proceeds] =
      some (closing, changes)) :
    (closing.records 1 owner).get (.pool other) = (b.records 1 owner).get (.pool other) := by
  cases sold : b.sell account slot shares proceeds (fun _ => proceeds) with
  | none => simp [Books.run, Books.step, sold] at ran
  | some sale =>
    obtain ⟨after, saleChanges⟩ := sale
    cases swept : after.withdraw account proceeds with
    | none => simp [Books.run, Books.step, sold, swept] at ran
    | some final =>
      simp [Books.run, Books.step, sold, swept] at ran
      rw [← ran.1, (Books.withdraw_accepted _ _ _ _ swept).2.2]
      unfold Books.sell at sold
      split at sold
      · cases sold
      · rename_i h taken raw
        obtain ⟨taking, took, _⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ raw
        obtain ⟨lot, _, slotEq, _, rfl, _⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
        rw [found] at slotEq
        cases slotEq
        obtain ⟨rfl, _⟩ := Option.some.inj sold
        let key := b.keyOf account slot (held.taken shares ‹0 < shares›).security (1 : Fin 2)
        have otherKey : Key.pool other ≠ key := by
          simp only [key, Books.keyOf, Key.of, Block.taken, identity]
          split <;> simp [different]
        change (((b.records 1 owner).take key ((held.taken shares ‹0 < shares›).owners.weightOf owner)).getD
          (b.records 1 owner, 0)).1.get (.pool other) = _
        generalize h : (b.records 1 owner).take key ((held.taken shares ‹0 < shares›).owners.weightOf owner) = result
        cases result with
        | none => rfl
        | some entry =>
          obtain ⟨reduced, cost⟩ := entry
          obtain ⟨_, _, _, _, _, rfl⟩ := Record.take_accepted _ _ _ _ _ h
          simp [Record.get_set, otherKey]

/-- Replacing one cached pool entry preserves both aggregate components
when the old pool is included in the opening total and the new total fits. -/
theorem refresh_entry_spec (total cached current : U64 × U64)
    (included : cached.1.val ≤ total.1.val ∧ cached.2.val ≤ total.2.val)
    (fits : total.1.val - cached.1.val + current.1.val ≤ U64.max ∧
      total.2.val - cached.2.val + current.2.val ≤ U64.max) :
    books.lots.refresh_entry total cached current ⦃ out =>
      out.2 = current ∧
      out.1.1.val = total.1.val - cached.1.val + current.1.val ∧
      out.1.2.val = total.2.val - cached.2.val + current.2.val ⦄ := by
  obtain ⟨shares, basis⟩ := total
  obtain ⟨oldShares, oldBasis⟩ := cached
  obtain ⟨newShares, newBasis⟩ := current
  unfold books.lots.refresh_entry
  dsimp only at *
  step*

def poolBook : books.lots.PoolBook books.Books where
  pool_entry := fun b pool owner => books.Books.entry b 1#usize owner (.Pool pool)

private theorem update_sum {Pool : Type} [Fintype Pool] [DecidableEq Pool]
    (old : Pool → ℕ) (p : Pool) (now : ℕ) :
    (∑ k, Function.update old p now k) = (∑ k, old k) - old p + now := by
  classical
  have membership : p ∈ (Finset.univ : Finset Pool) := Finset.mem_univ _
  have others : ∑ k ∈ Finset.univ.erase p, Function.update old p now k =
      ∑ k ∈ Finset.univ.erase p, old k := by
    apply Finset.sum_congr rfl
    intro k hk
    exact Function.update_of_ne (Finset.ne_of_mem_erase hk) now old
  have before := Finset.sum_erase_add (s := Finset.univ) old membership
  have after := Finset.sum_erase_add (s := Finset.univ) (Function.update old p now) membership
  rw [others, Function.update_self] at after
  omega

/-- Production refresh reads Canadian shares and basis from the routed book.
When a posting changes one pool entry, the updated cache and totals give
the corresponding entry and sums of the new index. -/
theorem refresh_pool_entry_spec {W : Type} {n : ℕ}
    (records : Slice books.Books) (pool owner i : Usize) (poolBound : pool.val < n)
    (route : i.val = pool.val / 8) (bound : i.val < records.length)
    (b : RustSpecBooks 2 W) (rep : Represents 2 records.val[i.val] b)
    (total cached : U64 × U64) (quantities costs : Fin n → ℕ)
    (cachedEq : cached.1.val = quantities ⟨pool.val, poolBound⟩ ∧ cached.2.val = costs ⟨pool.val, poolBound⟩)
    (totalEq : total.1.val = ∑ k, quantities k ∧ total.2.val = ∑ k, costs k) :
    let p : Fin n := ⟨pool.val, poolBound⟩
    let entry := (b.records 1 owner.val).get (.pool pool.val)
    let updatedQuantities := Function.update quantities p (sharesIn entry)
    let updatedCosts := Function.update costs p (basisIn entry)
    (∑ k, updatedQuantities k) ≤ U64.max →
    (∑ k, updatedCosts k) ≤ U64.max →
    books.lots.refresh_pool_entry poolBook records total cached pool owner ⦃ out =>
      out.2.1.val = updatedQuantities p ∧ out.2.2.val = updatedCosts p ∧
      out.1.1.val = ∑ k, updatedQuantities k ∧ out.1.2.val = ∑ k, updatedCosts k ⦄ := by
  dsimp only
  intro sharesFit costFits
  unfold books.lots.refresh_pool_entry
  step with shard_spec pool as ⟨index, indexEq⟩
  have sameIndex : index = i := by scalar_tac
  subst index
  step with Slice.index_usize_spec records i bound as ⟨book, bookEq⟩
  subst book
  unfold poolBook
  dsimp only
  step with entry_spec rep (1 : Fin 2) 1#usize owner (by decide) (.Pool pool)
    as ⟨current, currentShares, currentBasis⟩
  have shares : current.1.val = sharesIn ((b.records 1 owner.val).get (.pool pool.val)) := currentShares
  have basis : current.2.val = basisIn ((b.records 1 owner.val).get (.pool pool.val)) := currentBasis
  simp only [update_sum, Function.update_self]
  simp only [update_sum] at sharesFit costFits
  have included : cached.1.val ≤ total.1.val ∧ cached.2.val ≤ total.2.val := by
    rw [cachedEq.1, cachedEq.2, totalEq.1, totalEq.2]
    exact ⟨Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _),
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)⟩
  step with refresh_entry_spec total cached current included
    ⟨by simpa [cachedEq.1, totalEq.1, shares] using sharesFit,
     by simpa [cachedEq.2, totalEq.2, basis] using costFits⟩
    as ⟨out, cachedOut, totalShares, totalBasis⟩
  simp [cachedOut, totalShares, totalBasis, cachedEq.1, cachedEq.2, totalEq.1, totalEq.2, shares, basis]

end Merrillfront.Monthly.Scheduled
