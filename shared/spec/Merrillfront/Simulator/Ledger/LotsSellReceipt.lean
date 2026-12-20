module

public import Merrillfront.Simulator.Ledger.LotsSale

/-!
# Who a sale's receipt names

A sale's receipt lists each owner's part of the proceeds and, for each country, each owner's cost.
Every one of these lists names people who own the block sold, each person once, and all the lists
name the same people in the same order. This is proved of the books' sale, of the sale with the
sweep of its cash, and of the sale of one lot. Two small tools about what is proved of a call come
first.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

/-! ## What is proved of a call -/

/-- What is proved of a call holds of the value it returned. -/
theorem spec_of_eq {α : Type} {f : Result α} {P : α → Prop} {x : α} (h : f ⦃ y => P y ⦄) (e : f = .ok x) :
    P x := by
  rw [e] at h
  exact (WP.spec_ok x).mp h

/-- A call with a proved statement returns, and the statement holds of what it returns. -/
theorem spec_with_result {α : Type} {f : Result α} {P : α → Prop} (h : f ⦃ y => P y ⦄) :
    f ⦃ out => f = .ok out ∧ P out ⦄ := by
  cases f <;> simp_all

/-! ## The books' sale -/

/-- **Who a sale's receipt names**: its proceeds list names each person once, only people who own
the block sold, and each country's costs list names the same people in the same order. -/
theorem sell_people {J : ℕ} {W : Type} {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b)
    (a slot : Usize) (lt : a.val < r.accounts.length) (shares proceeds : U64)
    (fits : b.holdings.cash (Acct.of a) + proceeds.val ≤ U64.max) :
    books.Books.sell r a slot shares proceeds ⦃ out => ∀ s, out.1 = some s →
      ∃ held, (b.holdings.lots (Acct.of a))[slot.val]? = some (some held) ∧
        ((parts s.proceeds).map (·.1)).Nodup ∧
        (∀ x ∈ parts s.proceeds, x.1 ∈ held.owners.members) ∧
        ∀ c ∈ s.costs.val, (parts c).map (·.1) = (parts s.proceeds).map (·.1) ⦄ := by
  obtain ⟨held_cash, -, pooled_len, pooled, -⟩ := account_at rep a lt
  unfold books.Books.sell
  step with take_out_spec rep a slot lt shares as ⟨res, mid, mid_rel⟩
  cases took : b.holdings.takeOut (Acct.of a) slot.val shares.val with
  | none =>
    rw [took] at mid_rel
    obtain ⟨rfl, rfl⟩ := mid_rel
    simp
  | some result =>
    obtain ⟨h', spec_taken⟩ := result
    rw [took] at mid_rel
    obtain ⟨taken, rfl, taken_rep, records_eq, left, accounts_eq, -⟩ := mid_rel
    obtain ⟨held, pos, found, -, rfl, -⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
    obtain ⟨t_pos, t_small, t_once, -⟩ := owners_small taken_rep.2.2
    simp only
    have lt' : a.val < mid.accounts.length := by rw [accounts_eq]; simpa using lt
    have acc_mid : mid.accounts.val[a.val]'lt' = { r.accounts.val[a.val] with lots := left } := by
      simp [accounts_eq]
    step with alloc.vec.Vec.index_mut_usize_spec _ _ lt' as ⟨acc, back, acc_eq, back_eq⟩
    subst acc_eq back_eq
    have : (mid.accounts.val[a.val]).cash.val + proceeds.val ≤ U64.max := by
      rw [acc_mid]; simpa [held_cash] using fits
    step as ⟨sum, _⟩
    have lt'' : a.val < (mid.accounts.set a { mid.accounts.val[a.val] with cash := sum }).length := by
      simpa using lt'
    have pooled' : PooledRep J
        ((mid.accounts.set a { mid.accounts.val[a.val] with cash := sum }).val[a.val]'lt'') b (Acct.of a) := by
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self, acc_mid]; exact ⟨pooled_len, pooled⟩
    step with sell_loop_spec { mid with accounts := mid.accounts.set a { mid.accounts.val[a.val] with cash := sum } }
      b a lt'' pooled' b.records (records_eq ▸ rep.2.2) slot taken t_once
      as ⟨accs, recs, taken1, costs, _, taken1_eq, _, costs_length, costs_eq⟩
    rw [taken1_eq]
    step with divide_spec taken.owners proceeds t_pos t_small as ⟨ps, ps_eq⟩
    have names : (parts ps).map (·.1) = (parts taken.owners).map (·.1) := by rw [ps_eq, divideList_fst]
    have owned : (parts taken.owners).map (·.1) = held.owners.members := by
      rw [taken_rep.2.2.1]; exact (held.owners.divide_whole shares.val).1
    have once : ((parts ps).map (·.1)).Nodup := by rw [names]; exact t_once
    have owners : ∀ x ∈ parts ps, x.1 ∈ held.owners.members := by
      intro x mem
      rw [← owned, ← names]
      exact List.mem_map_of_mem mem
    have costly : ∀ c ∈ costs.val, (parts c).map (·.1) = (parts ps).map (·.1) := by
      intro c mem
      obtain ⟨j, lt_j, rfl⟩ := List.getElem_of_mem mem
      rw [names, costs_eq ⟨j, by omega⟩ _ (List.getElem?_eq_getElem lt_j), List.map_map]
      rfl
    rintro s ⟨⟩
    exact ⟨held, found, once, owners, costly⟩

/-! ## The sale with the sweep of its cash -/

/-- **Who the receipt of a sale and its sweep names**: the receipt is the sale's, so its proceeds
list names each person once, only people who own the block sold, and each country's costs list
names the same people in the same order. -/
theorem sell_and_sweep_people {W : Type} {r : books.Books} {b : RustSpecBooks 2 W} (rep : Represents 2 r b)
    (a slot : Usize) (lt : a.val < r.accounts.length) (shares proceeds : U64)
    (fits : b.holdings.cash (Acct.of a) + proceeds.val ≤ U64.max) :
    books.Books.sell_and_sweep r a slot shares proceeds ⦃ out => ∀ s, out.1 = some s →
      ∃ held, (b.holdings.lots (Acct.of a))[slot.val]? = some (some held) ∧
        ((parts s.proceeds).map (·.1)).Nodup ∧
        (∀ x ∈ parts s.proceeds, x.1 ∈ held.owners.members) ∧
        ∀ c ∈ s.costs.val, (parts c).map (·.1) = (parts s.proceeds).map (·.1) ⦄ := by
  unfold books.Books.sell_and_sweep
  step with WP.spec_and (sell_spec rep a slot lt shares proceeds fits) (sell_people rep a slot lt shares proceeds fits)
    as ⟨result, mid, length, soldRep, people⟩
  cases soldEq : b.sell (Acct.of a) slot.val shares.val proceeds.val fun _ => proceeds.val with
  | none =>
    simp only [soldEq, InPlaceReporting] at soldRep
    obtain ⟨rfl, rfl⟩ := soldRep
    simp
  | some sale =>
    obtain ⟨sold, changes⟩ := sale
    obtain ⟨closing, sweptEq, -⟩ := sweep_cash _ _ _ _ soldEq
    simp only [soldEq, InPlaceReporting] at soldRep
    obtain ⟨⟨report, rfl, -⟩, midRep⟩ := soldRep
    simp only [Option.isSome_some, ite_true]
    step with withdraw_spec midRep a (length ▸ lt) proceeds as ⟨accepted, after, _, withdrew⟩
    simp only [sweptEq, InPlace] at withdrew
    obtain ⟨rfl, -⟩ := withdrew
    step with massert_spec True trivial
    exact people

/-! ## The sale of one lot -/

/-- **Who the receipt of the sale of one lot names**: the receipt is that of the sale and sweep in
the lot's books, so its proceeds list names each person once, only people who own the block sold,
and each country's costs list names the same people in the same order. -/
theorem sell_lot_people {W Q : Type} (pricing : books.lots.Proceeds Q) (quote : Q)
    (records : Slice books.Books) (selected : books.lots.Selection) (before left : U64) (full : Bool)
    (i : Usize) (route : i.val = selected.pool.val / 8) (bound : i.val < records.length)
    (b : RustSpecBooks 2 W) (rep : Represents 2 records.val[i.val] b)
    (account : selected.account.val < records.val[i.val].accounts.length)
    (rounded : U64 → U64) :
    let held := ((b.holdings.lots (Acct.of selected.account)).getD selected.slot.val none).elim 0 Block.shares
    let take := if full then held else min left.val held
    (∀ q : U64, q.val = take → pricing.cents quote before q = .ok (rounded q)) →
    (∀ q : U64, q.val = take → b.holdings.cash (Acct.of selected.account) + (rounded q).val ≤ U64.max) →
    books.lots.sell_lot saleBook pricing records selected before left full quote ⦃ out =>
      ∀ sale, out.1 = some sale →
        ∃ blk, (b.holdings.lots (Acct.of selected.account))[selected.slot.val]? = some (some blk) ∧
          ((parts sale.receipt.proceeds).map (·.1)).Nodup ∧
          (∀ x ∈ parts sale.receipt.proceeds, x.1 ∈ blk.owners.members) ∧
          ∀ c ∈ sale.receipt.costs.val, (parts c).map (·.1) = (parts sale.receipt.proceeds).map (·.1) ⦄ := by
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
  by_cases zero : take = 0#u64
  · simp [zero]
  · have positive : 0 < take.val := by scalar_tac
    have leHeld : take.val ≤ held.val := by rw [takeEq]; split <;> omega
    have enough : full = false → take.val ≤ left.val := by
      intro limited
      simp [limited] at takeEq
      omega
    have accepted : (b.sell (Acct.of selected.account) selected.slot.val take.val (rounded take).val
        fun _ => (rounded take).val).isSome := by
      apply (b.sell_isSome _ _ _ _ _).mpr
      rw [List.getD_eq_getElem?_getD] at heldEq
      cases found : (b.holdings.lots (Acct.of selected.account))[selected.slot.val]? with
      | none => simp [found] at heldEq; omega
      | some o =>
        cases o with
        | none => simp [found] at heldEq; omega
        | some lot => exact ⟨lot, rfl, positive, by simpa [heldEq, found] using leHeld⟩
    have priced := price take (by rwa [← heldEq])
    have fit := fits take (by rwa [← heldEq])
    simp only [zero, ite_false, priced]
    step with WP.spec_and (sell_and_sweep_journal rep _ _ account take (rounded take) fit accepted)
      (sell_and_sweep_people rep _ _ account take (rounded take) fit)
      as ⟨out, _, _, _, _, _, _, receipt, reported, _, people⟩
    obtain ⟨response, after⟩ := out
    dsimp only at reported
    subst response
    step with left_after full left take enough as ⟨remaining, _⟩
    rintro sale ⟨⟩
    exact people receipt rfl

end Merrillfront.Simulator.Ledger.Lots
