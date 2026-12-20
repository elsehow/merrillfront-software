module

public import Merrillfront.Simulator.Ledger.Posts
public import Merrillfront.Simulator.Ledger.Pay

/-!
# The payment, at the journal level

`draw`, `cashflow` and `pay` of `books::postings` and `books::ledger`, for every outcome they
return: the entries they post, and the books those leave. The books keep what the ledger's
accounts hold (cash, sheltered units) and the real lots; the tallies, the bill, the fee, the
withholding rows and the year's figures are outside the books by design.

The draw's pieces (`draw_cash`, `draw_units`, ... the sleeve and account steps and the two loops)
are stated for the outputs they return: `f args = ok y → Posted ...`. That the whole draw returns
is `draw_spec`, and `draw_posts` puts the two together; `cashflow_posts` and `pay_posts` are in
the weakest-precondition form of `Posts.lean`, calls returning included.

Where the cash goes. A draw takes `gross` from an account's cash: the ledger's cash drops by it,
and the books `withdraw` it (what is spent and what is withheld both leave the books). A sale in
a draw pays `paid` cents into the books' cash; the ledger's cash gets `paid - take`, so the books
`withdraw` `take`. A fault after a sale leaves the sale standing: the cents it paid are withdrawn
or credited exactly as far as the ledger's accounts went.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.PayPosts

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.Posts

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L : Type}

/-! ## 1. Small facts about the Rust steps -/

/-- A returned subtraction took the second from the first. -/
theorem sub_ok {ty : UScalarTy} {x y z : UScalar ty} (h : (x - y : Result (UScalar ty)) = Result.ok z) :
    z.val + y.val = x.val := by
  by_cases hle : y.val ≤ x.val
  · obtain ⟨z', hz, hp⟩ := spec_ok_val (UScalar.sub_spec hle)
    rw [hz] at h
    have := Result.ok_injective h
    subst this
    omega
  · exfalso
    have : (x - y : Result (UScalar ty)) = Result.fail Error.integerOverflow := by
      show UScalar.sub x y = _
      simp only [UScalar.sub]
      rw [ite_eq_left (by omega)]
    rw [this] at h
    simp at h

/-- A returned sum of cents is the sum. -/
theorem sum_ok {a b : U64} {v : U64} (h : books.postings.sum a b = .ok (.Ok v)) :
    v.val = a.val + b.val := by
  obtain ⟨y, hy, hp, -⟩ := spec_ok_val (sum_spec a b)
  rw [hy] at h
  have := Result.ok_injective h
  subst this
  simp only [cents] at hp
  exact (sumV_some hp.symm).1.symm ▸ rfl

/-- A returned indexing of a vector. -/
theorem idx_eq {T : Type} {v : alloc.vec.Vec T} {a : Usize} (ha : a.val < v.val.length) {x : T}
    (h : alloc.vec.Vec.index_usize v a = .ok x) : v.val[a.val]? = some x := by
  obtain ⟨y, hy, hp⟩ := spec_ok_val (alloc.vec.Vec.index_usize_spec v a ha)
  rw [hy] at h
  have := Result.ok_injective h
  subst this
  simp [hp, List.getElem?_eq_getElem ha]

/-- A returned indexing of a vector is in bounds. -/
theorem idx_lt {T : Type} {v : alloc.vec.Vec T} {a : Usize} {x : T}
    (h : alloc.vec.Vec.index_usize v a = .ok x) : a.val < v.val.length := by
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    exact (List.getElem?_eq_some_iff.mp (by simpa using hy)).1

/-- A returned mutable indexing of a vector. -/
theorem idxmut_eq {T : Type} {v : alloc.vec.Vec T} {a : Usize} (ha : a.val < v.val.length) {x : T}
    {back : T → alloc.vec.Vec T} (h : alloc.vec.Vec.index_mut_usize v a = .ok (x, back)) :
    v.val[a.val]? = some x ∧ ∀ y, (back y).val = v.val.set a.val y := by
  obtain ⟨⟨y, bk⟩, hy, hp1, hp2⟩ := spec_ok_val (alloc.vec.Vec.index_mut_usize_spec v a ha)
  rw [hy] at h
  have := Result.ok_injective h
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  refine ⟨by simp [hp1, List.getElem?_eq_getElem ha], fun z => ?_⟩
  rw [hp2]
  simp [alloc.vec.Vec.set_val_eq]

/-- A returned checked addition is the sum. -/
theorem checked_add_some {a b v : U64} (h : U64.checked_add a b = some v) : v.val = a.val + b.val := by
  have hh := U64.checked_add_bv_spec a b
  rw [h] at hh
  exact hh.2.1

/-! ## 2. Moving cash in and out of the books -/

section Posted

variable {M : Spec J P Sec W N L}

/-- An account's cash fell by `d` in the ledger and nothing else changed: one `withdraw` of `d`. -/
theorem withdraw_posted {b : Books J P (Fin N) Sec W} {accounts acc2 : alloc.vec.Vec books.postings.Account}
    {lots : L} {a : Usize} (hN : a.val < N) (hb : Ties M b accounts lots)
    {x : books.postings.Account} (hx : accounts.val[a.val]? = some x) {c : U64} {d : ℕ}
    (hd : c.val + d = x.cash.val) (hset : acc2.val = accounts.val.set a.val { x with cash := c }) :
    Posted M b accounts acc2 lots := by
  have ha : a.val < accounts.val.length := by
    by_contra h
    simp [List.getElem?_eq_none (by omega : accounts.val.length ≤ a.val)] at hx
  have hcash : b.holdings.cash ⟨a.val, hN⟩ = x.cash.val := by
    rw [hb.2.2]; simp [cashOf, hx]
  have hle : d ≤ b.holdings.cash ⟨a.val, hN⟩ := by omega
  refine ⟨[Books.Op.withdraw ⟨a.val, hN⟩ d],
    withCash b (Function.update b.holdings.cash ⟨a.val, hN⟩ (b.holdings.cash ⟨a.val, hN⟩ - d)), 0 + 0, ?_, ⟨hb.1, ?_, ?_⟩, by rw [hset]; simp⟩
  · exact run_snoc (e := []) (k1 := 0) (by simp [Books.run]) (withdraw_step b _ d hle)
  · rw [M.rep_cash]; exact hb.2.1
  · funext j
    simp only [withCash_cash]
    rw [hset, cashOf_set _ _ _ ha]
    by_cases hj : j.val = a.val
    · have : j = ⟨a.val, hN⟩ := Fin.ext hj
      subst this
      simp only [Function.update_self, hcash, ite_true]
      omega
    · have : j ≠ ⟨a.val, hN⟩ := fun e => hj (by simp [e])
      simp [hj, this, hb.2.2]

/-- An account's cash rose by `d` in the ledger and nothing else changed: one `deposit` of `d`. -/
theorem deposit_posted {b : Books J P (Fin N) Sec W} {accounts acc2 : alloc.vec.Vec books.postings.Account}
    {lots : L} {a : Usize} (hN : a.val < N) (hb : Ties M b accounts lots)
    {x : books.postings.Account} (hx : accounts.val[a.val]? = some x) {c : U64} {d : ℕ}
    (hd : c.val = x.cash.val + d) (hset : acc2.val = accounts.val.set a.val { x with cash := c }) :
    Posted M b accounts acc2 lots := by
  have ha : a.val < accounts.val.length := by
    by_contra h
    simp [List.getElem?_eq_none (by omega : accounts.val.length ≤ a.val)] at hx
  have hcash : b.holdings.cash ⟨a.val, hN⟩ = x.cash.val := by
    rw [hb.2.2]; simp [cashOf, hx]
  refine ⟨[Books.Op.deposit ⟨a.val, hN⟩ d],
    withCash b (Function.update b.holdings.cash ⟨a.val, hN⟩ (b.holdings.cash ⟨a.val, hN⟩ + d)), 0 + 0,
    ?_, ⟨hb.1, ?_, ?_⟩, by rw [hset]; simp⟩
  · have hstep : b.step (Books.Op.deposit ⟨a.val, hN⟩ d) =
        some (withCash b (Function.update b.holdings.cash ⟨a.val, hN⟩
          (b.holdings.cash ⟨a.val, hN⟩ + d)), 0) := rfl
    exact run_snoc (e := []) (k1 := 0) (by simp [Books.run]) hstep
  · rw [M.rep_cash]; exact hb.2.1
  · funext j
    simp only [withCash_cash]
    rw [hset, cashOf_set _ _ _ ha]
    by_cases hj : j.val = a.val
    · have : j = ⟨a.val, hN⟩ := Fin.ext hj
      subst this
      simp only [Function.update_self, hcash, ite_true]
      omega
    · have : j ≠ ⟨a.val, hN⟩ := fun e => hj (by simp [e])
      simp [hj, this, hb.2.2]

/-- A sale paid `d + w` cents into the books' cash; the ledger's account got `d` of them and the
books `withdraw` the other `w`. -/
theorem credit_withdraw_posted {b b1 : Books J P (Fin N) Sec W} {e k}
    {accounts accounts1 acc2 : alloc.vec.Vec books.postings.Account} {lots1 : L} {a : Usize}
    {hN : a.val < N} {d w : ℕ} {a2 : books.postings.Account} {v1 : U64}
    (hrun : b.run e = some (b1, k)) (hI : M.LInv lots1) (hrep : M.Rep lots1 b1)
    (hb : b.holdings.cash = fun j => cashOf accounts.val j.val)
    (hc1 : b1.holdings.cash = Function.update b.holdings.cash ⟨a.val, hN⟩
      (b.holdings.cash ⟨a.val, hN⟩ + (d + w)))
    (hlen : accounts1.val.length = accounts.val.length)
    (hcashOf : ∀ j, cashOf accounts1.val j = cashOf accounts.val j)
    (ha1 : a.val < accounts1.val.length) (hx : accounts1.val[a.val]? = some a2)
    (hv1 : v1.val = a2.cash.val + d)
    (hset : acc2.val = accounts1.val.set a.val { a2 with cash := v1 }) :
    Posted M b accounts acc2 lots1 := by
  have hle : w ≤ b1.holdings.cash ⟨a.val, hN⟩ := by rw [hc1]; simp; omega
  refine ⟨e ++ [Books.Op.withdraw ⟨a.val, hN⟩ w],
    withCash b1 (Function.update b1.holdings.cash ⟨a.val, hN⟩ (b1.holdings.cash ⟨a.val, hN⟩ - w)), k + 0, run_snoc hrun (withdraw_step b1 _ w hle),
    ⟨hI, ?_, ?_⟩, by rw [hset]; simp [hlen]⟩
  · rw [M.rep_cash]; exact hrep
  · funext j
    simp only [withCash_cash]
    rw [hset, cashOf_set _ _ _ ha1]
    by_cases hj : j.val = a.val
    · have : j = ⟨a.val, hN⟩ := Fin.ext hj
      subst this
      have hcx : cashOf accounts.val a.val = a2.cash.val := by rw [← hcashOf]; simp [cashOf, hx]
      have hbc : b.holdings.cash ⟨a.val, hN⟩ = a2.cash.val := by rw [hb]; exact hcx
      simp only [hc1, Function.update_self, hbc, ite_true, hv1]
      omega
    · have : j ≠ ⟨a.val, hN⟩ := fun e => hj (by simp [e])
      simp [hc1, hj, this, hb, hcashOf]

end Posted

/-! ## 3. Drawing cash -/

section Draw

variable {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}

/-- `draw_cash`, for every outcome it returns: the account's cash falls by what was taken (also
when the withholding then faults, since the cash had left), and the books `withdraw` it. -/
theorem draw_cash_posts {accounts : alloc.vec.Vec books.postings.Account} {a : Usize}
    {rate need : U64} (hN : a.val < N) (ha : a.val < accounts.val.length)
    {b : Books J P (Fin N) Sec W} {lots : L} (hb : Ties M b accounts lots) {r acc'}
    (h : books.postings.draw_cash accounts a rate need = Result.ok (r, acc')) :
    Posted M b accounts acc' lots := by
  unfold books.postings.draw_cash at h
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index] at h
  obtain ⟨x, hxi, h⟩ := bind_returned h
  have hx := idx_eq ha hxi
  split at h
  · have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl⟩ := this
    exact posted_refl hb
  · obtain ⟨gr, -, h⟩ := bind_returned h
    cases gr with
    | Err f =>
      simp only [branch_Err', bind_ok, from_residual_same] at h
      have := Result.ok_injective h
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl⟩ := this
      exact posted_refl hb
    | Ok val =>
      simp only [branch_Ok', bind_ok] at h
      obtain ⟨⟨a2, back⟩, hm, h2⟩ := bind_returned h
      obtain ⟨hx2, hback⟩ := idxmut_eq ha hm
      have hxa : a2 = x := Option.some.inj (hx2.symm.trans hx)
      obtain ⟨i, hi, h3⟩ := bind_returned h2
      obtain ⟨o, -, h4⟩ := bind_returned h3
      have hd := sub_ok hi
      rw [hxa] at hd hi
      cases o with
      | none =>
        have := Result.ok_injective h4
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl⟩ := this
        exact withdraw_posted hN hb hx hd (by rw [hback, hxa])
      | some v =>
        have := Result.ok_injective h4
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl⟩ := this
        exact withdraw_posted hN hb hx hd (by rw [hback, hxa])

/-- `draw_cash_sleeve`, for every outcome it returns. -/
theorem draw_cash_sleeve_posts {accounts : alloc.vec.Vec books.postings.Account} {a : Usize}
    {rate need : U64} {taken : alloc.vec.Vec (Array U64 2#usize)} (hN : a.val < N)
    (ha : a.val < accounts.val.length)
    {b : Books J P (Fin N) Sec W} {lots : L} (hb : Ties M b accounts lots) {r acc' need' taken'}
    (h : books.postings.draw_cash_sleeve accounts a rate need taken =
      Result.ok (r, acc', need', taken')) :
    Posted M b accounts acc' lots := by
  unfold books.postings.draw_cash_sleeve at h
  split at h
  · obtain ⟨⟨r0, acc1⟩, hdc, h⟩ := bind_returned h
    have hP := draw_cash_posts hN ha hb hdc
    cases r0 with
    | Err f =>
      simp [branch_Err', from_residual_same] at h
      obtain ⟨-, rfl, -, -⟩ := h
      exact hP
    | Ok st =>
      simp [branch_Ok'] at h
      obtain ⟨⟨r1, n1, t1⟩, -, h⟩ := bind_returned h
      cases r1 with
      | Err f =>
        simp [branch_Err', from_residual_same] at h
        obtain ⟨-, rfl, -, -⟩ := h
        exact hP
      | Ok u =>
        simp [branch_Ok'] at h
        obtain ⟨-, rfl, -, -⟩ := h
        exact hP
  · simp at h
    obtain ⟨-, rfl, -, -⟩ := h
    exact posted_refl hb

/-! ## 4. Drawing from the units of a sleeve -/

/-- `draw_units`, for every outcome it returns. The sale stands, whatever faults after it: the
books `withdraw` what the sale paid but the ledger's cash did not get (everything for a fault
before the credit, the `take` after it). -/
theorem draw_units_posts (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {accounts : alloc.vec.Vec books.postings.Account} {lots : L} {a : Usize} {rate quote : U64}
    {sleeve : Usize} {need traded : U64} (hN : a.val < N) (ha : a.val < accounts.val.length)
    (hs : sleeve.val < 2) {b : Books J P (Fin N) Sec W} (hb : Ties M b accounts lots) {r acc' lots'}
    (h : books.postings.draw_units I accounts taxable lots a rate quote sleeve need traded =
      Result.ok (r, acc', lots')) :
    Posted M b accounts acc' lots' := by
  unfold books.postings.draw_units at h
  obtain ⟨r0, -, h⟩ := bind_returned h
  cases r0 with
  | Err f =>
    simp [branch_Err', from_residual_same] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact posted_refl hb
  | Ok val =>
    simp [branch_Ok'] at h
    split at h
    · simp at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact posted_refl hb
    · obtain ⟨r1, -, h⟩ := bind_returned h
      cases r1 with
      | Err f =>
        simp [branch_Err', from_residual_same] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact posted_refl hb
      | Ok val1 =>
        simp [branch_Ok'] at h
        obtain ⟨⟨r2, acc1, lots1⟩, hsl, h⟩ := bind_returned h
        obtain ⟨y, hy, hpost⟩ := spec_ok_val (sell_sleeve_posts hj accounts taxable lots a sleeve
          val1 quote hb.1 htax hN ha hs b hb.2.1)
        rw [hy] at hsl
        have hy' := Result.ok_injective hsl
        subst hy'
        obtain ⟨e, b1, k, hrun, hinv, hrep1, hc1, hlen1, hcashOf, -⟩ := hpost
        simp only at hinv hrep1 hc1 hlen1 hcashOf
        have ha1 : a.val < acc1.val.length := by rw [hlen1]; exact ha
        have hrefund : ∀ d, b1.holdings.cash = Function.update b.holdings.cash ⟨a.val, hN⟩
            (b.holdings.cash ⟨a.val, hN⟩ + d) → Posted M b accounts acc1 lots1 := fun d hd =>
          refund_posted (a := ⟨a.val, hN⟩) (d := d) hrun hinv hrep1 hb.2.2 hd hlen1 hcashOf
        cases r2 with
        | Err f =>
          simp [branch_Err', from_residual_same] at h
          obtain ⟨-, rfl, rfl⟩ := h
          exact hrefund 0 (by simpa [paidOf] using hc1)
        | Ok val2 =>
          simp only [paidOf] at hc1
          simp [branch_Ok'] at h
          obtain ⟨r3, -, h⟩ := bind_returned h
          cases r3 with
          | Err f =>
            simp [branch_Err', from_residual_same] at h
            obtain ⟨-, rfl, rfl⟩ := h
            exact hrefund _ hc1
          | Ok val3 =>
            simp [branch_Ok'] at h
            obtain ⟨take1, -, h⟩ := bind_returned h
            obtain ⟨a1, hai, h⟩ := bind_returned h
            have hx1 := idx_eq ha1 hai
            obtain ⟨i, hi, h⟩ := bind_returned h
            have hd := sub_ok hi
            obtain ⟨r4, hr4, h⟩ := bind_returned h
            cases r4 with
            | Err f =>
              simp [branch_Err', from_residual_same] at h
              obtain ⟨-, rfl, rfl⟩ := h
              exact hrefund _ hc1
            | Ok val4 =>
              have hv4 := sum_ok hr4
              simp [branch_Ok'] at h
              obtain ⟨⟨a2, back⟩, hm, h⟩ := bind_returned h
              obtain ⟨hx2, hback⟩ := idxmut_eq ha1 hm
              have hxa : a2 = a1 := Option.some.inj (hx2.symm.trans hx1)
              obtain ⟨o, -, h⟩ := bind_returned h
              have hcw : Posted M b accounts (back { cash := val4, units := a2.units }) lots1 :=
                credit_withdraw_posted (a := a) (hN := hN) (d := i.val) (w := take1.val) hrun hinv hrep1
                  hb.2.2 (by rw [hc1]; congr 3; omega) hlen1 hcashOf ha1 hx2
                  (by rw [hv4, hxa]) (hback _)
              cases o with
              | none =>
                have := Result.ok_injective h
                simp only [Prod.mk.injEq] at this
                obtain ⟨-, rfl, rfl⟩ := this
                exact hcw
              | some v =>
                have := Result.ok_injective h
                simp only [Prod.mk.injEq] at this
                obtain ⟨-, rfl, rfl⟩ := this
                exact hcw

/-! ## 5. A sleeve, the sleeves of an account, an account -/

/-- A step posted after a step posted. -/
theorem Posted.trans {b : Books J P (Fin N) Sec W} {A A1 A2 : alloc.vec.Vec books.postings.Account}
    {lots1 lots2 : L} (h1 : Posted M b A A1 lots1)
    (h2 : ∀ b1, Ties M b1 A1 lots1 → Posted M b1 A1 A2 lots2) : Posted M b A A2 lots2 := by
  obtain ⟨e1, b1, k1, hr1, hT1, hl1⟩ := h1
  obtain ⟨e2, b2, k2, hr2, hT2, hl2⟩ := h2 b1 hT1
  exact ⟨e1 ++ e2, b2, k1 + k2, run_comp hr1 hr2, hT2, by rw [hl2, hl1]⟩

/-- A returned indexing of an array is one of its entries. -/
theorem arr_idx_mem {T : Type} {n : Usize} {v : Array T n} {j : Usize} {x : T}
    (h : Array.index_usize v j = Result.ok x) : x ∈ v.val := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    have := Result.ok_injective h
    subst this
    exact List.mem_of_getElem? (by simpa using hy)

/-- `draw_unit_sleeve`, for every outcome it returns. -/
theorem draw_unit_sleeve_posts (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {accounts : alloc.vec.Vec books.postings.Account} {lots : L} {a : Usize} {rate quote : U64}
    {sleeve : Usize} {need : U64} {traded : Array U64 2#usize}
    {taken : alloc.vec.Vec (Array U64 2#usize)} (hN : a.val < N) (ha : a.val < accounts.val.length)
    (hs : sleeve.val < 2) {b : Books J P (Fin N) Sec W} (hb : Ties M b accounts lots)
    {r acc' lots' need' traded' taken'}
    (h : books.postings.draw_unit_sleeve I accounts taxable lots a rate quote sleeve need traded taken =
      Result.ok (r, acc', lots', need', traded', taken')) :
    Posted M b accounts acc' lots' := by
  unfold books.postings.draw_unit_sleeve at h
  obtain ⟨i, -, h⟩ := bind_returned h
  obtain ⟨⟨r0, acc1, lots1⟩, hdu, h⟩ := bind_returned h
  have hP := draw_units_posts hj htax hN ha hs hb hdu
  cases r0 with
  | Err f =>
    simp [branch_Err', from_residual_same] at h
    obtain ⟨-, rfl, rfl, -⟩ := h
    exact hP
  | Ok st =>
    simp [branch_Ok'] at h
    obtain ⟨t1, -, h⟩ := bind_returned h
    obtain ⟨⟨r1, n1, tk1⟩, -, h⟩ := bind_returned h
    simp at h
    obtain ⟨-, rfl, rfl, -⟩ := h
    exact hP

/-- One step of the loop over a draw's sleeves (bonds, then stocks): it posts like its sleeve. -/
theorem draw_unit_sleeves_body_posts (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {sleeves : Array Usize 2#usize} (hsl : ∀ x ∈ sleeves.val, x.val < 2)
    {accounts : alloc.vec.Vec books.postings.Account} {lots : L} {a : Usize} {rate : U64}
    {quote : Array U64 2#usize} {need : U64} {traded : Array U64 2#usize}
    {taken : alloc.vec.Vec (Array U64 2#usize)} {j : Usize} (hN : a.val < N)
    (ha : a.val < accounts.val.length) {b : Books J P (Fin N) Sec W} (hb : Ties M b accounts lots) {r}
    (h : books.postings.draw_unit_sleeves_loop.body I taxable a rate quote sleeves accounts lots need
      traded taken j = Result.ok r) :
    match r with
    | .cont (acc1, lots1, _, _, _, j1) => j.val < 2 ∧ j1.val = j.val + 1 ∧ Posted M b accounts acc1 lots1
    | .done (acc1, lots1, _, _, _, _) => Posted M b accounts acc1 lots1 := by
  unfold books.postings.draw_unit_sleeves_loop.body at h
  split at h
  · rename_i hj2
    have hj2' : j.val < 2 := by simpa using hj2
    split at h
    · obtain ⟨sleeve, hsi, h⟩ := bind_returned h
      obtain ⟨qv, -, h⟩ := bind_returned h
      obtain ⟨⟨r0, acc1, lots1, need1, traded1, taken1⟩, hds, h⟩ := bind_returned h
      have hP := draw_unit_sleeve_posts hj htax hN ha (hsl _ (arr_idx_mem hsi)) hb hds
      cases r0 with
      | Ok u =>
        obtain ⟨j1, hj1, h⟩ := bind_returned h
        have := Result.ok_injective h
        subst this
        have hj1' := (UScalar.add_spec (x := j) (y := 1#usize) (by scalar_tac))
        obtain ⟨z, hz, hzp⟩ := spec_ok_val hj1'
        rw [hz] at hj1
        have := Result.ok_injective hj1
        subst this
        exact ⟨hj2', by simpa using hzp, hP⟩
      | Err f =>
        have := Result.ok_injective h
        subst this
        exact hP
    · have := Result.ok_injective h
      subst this
      exact posted_refl hb
  · have := Result.ok_injective h
    subst this
    exact posted_refl hb

/-- The loop over a draw's sleeves of one account, for every outcome it returns. -/
theorem draw_unit_sleeves_loop_posts (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {sleeves : Array Usize 2#usize} (hsl : ∀ x ∈ sleeves.val, x.val < 2) {a : Usize} {rate : U64}
    {quote : Array U64 2#usize} (hN : a.val < N) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (need : U64)
      (traded : Array U64 2#usize) (taken : alloc.vec.Vec (Array U64 2#usize)) (j : Usize)
      (b : Books J P (Fin N) Sec W) y, 2 - j.val = n → a.val < accounts.val.length →
      Ties M b accounts lots →
      books.postings.draw_unit_sleeves_loop I accounts taxable lots a rate quote need traded taken
        sleeves j = Result.ok y → Posted M b accounts y.1 y.2.1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts lots need traded taken j b y hn ha hb h
    unfold books.postings.draw_unit_sleeves_loop at h
    rw [loop] at h
    obtain ⟨r, hr, h⟩ := bind_returned h
    have hP := draw_unit_sleeves_body_posts hj htax hsl hN ha hb hr
    cases r with
    | cont x =>
      obtain ⟨acc1, lots1, need1, traded1, taken1, j1⟩ := x
      obtain ⟨hlt, hj1, hP1⟩ := hP
      have hlen : acc1.val.length = accounts.val.length := hP1.choose_spec.choose_spec.choose_spec.2.2
      refine Posted.trans hP1 (fun b1 hb1 => ?_)
      exact ih (2 - j1.val) (by omega) acc1 lots1 need1 traded1 taken1 j1 b1 y rfl
        (by rw [hlen]; exact ha) hb1 h
    | done z =>
      have := Result.ok_injective h
      subst this
      exact hP

/-- `draw_unit_sleeves`, for every outcome it returns. -/
theorem draw_unit_sleeves_posts (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {accounts : alloc.vec.Vec books.postings.Account} {lots : L} {a : Usize} {rate : U64}
    {quote : Array U64 2#usize} {need : U64} {traded : Array U64 2#usize}
    {taken : alloc.vec.Vec (Array U64 2#usize)} (hN : a.val < N) (ha : a.val < accounts.val.length)
    {b : Books J P (Fin N) Sec W} (hb : Ties M b accounts lots) {r acc' lots' need' traded' taken'}
    (h : books.postings.draw_unit_sleeves I accounts taxable lots a rate quote need traded taken =
      Result.ok (r, acc', lots', need', traded', taken')) :
    Posted M b accounts acc' lots' := by
  unfold books.postings.draw_unit_sleeves at h
  obtain ⟨⟨acc1, lots1, need1, traded1, taken1, fault⟩, hl, h⟩ := bind_returned h
  have hsl : ∀ x ∈ (Array.make 2#usize [books.postings.BOND, books.postings.STOCK] (by simp)).val,
      x.val < 2 := by
    intro x hx
    have hv : (Array.make 2#usize [books.postings.BOND, books.postings.STOCK] (by simp)).val =
        [books.postings.BOND, books.postings.STOCK] := rfl
    rw [hv] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [bond_val]
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp [stock_val]
      · simp at hx
  have hP := draw_unit_sleeves_loop_posts hj htax hsl hN (2 - (0#usize).val) accounts lots need
    traded taken 0#usize b _ rfl ha hb hl
  cases fault with
  | none =>
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl, rfl, -⟩ := this
    exact hP
  | some f =>
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl, rfl, -⟩ := this
    exact hP

/-- `draw_account`, for every outcome it returns: its cash, then its bonds, then its stocks. -/
theorem draw_account_posts (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {accounts : alloc.vec.Vec books.postings.Account} {lots : L} {a : Usize} {rate : U64}
    {quote : Array U64 2#usize} {need : U64} {traded : Array U64 2#usize}
    {taken : alloc.vec.Vec (Array U64 2#usize)} (hN : a.val < N) (ha : a.val < accounts.val.length)
    {b : Books J P (Fin N) Sec W} (hb : Ties M b accounts lots) {r acc' lots' need' traded' taken'}
    (h : books.postings.draw_account I accounts taxable lots a rate quote need traded taken =
      Result.ok (r, acc', lots', need', traded', taken')) :
    Posted M b accounts acc' lots' := by
  unfold books.postings.draw_account at h
  obtain ⟨⟨r0, acc1, need1, taken1⟩, hcs, h⟩ := bind_returned h
  have hP := draw_cash_sleeve_posts hN ha hb hcs
  cases r0 with
  | Err f =>
    simp [branch_Err', from_residual_same] at h
    obtain ⟨-, rfl, rfl, -⟩ := h
    exact hP
  | Ok u =>
    simp [branch_Ok'] at h
    have hlen : acc1.val.length = accounts.val.length := hP.choose_spec.choose_spec.choose_spec.2.2
    exact Posted.trans hP (fun b1 hb1 =>
      draw_unit_sleeves_posts hj htax hN (by rw [hlen]; exact ha) hb1 h)

/-! ## 6. The draw -/

/-- One account of the draw's loop over the order: it posts like the account it names. -/
theorem draw_loop1_body_posts (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {order : alloc.vec.Vec Usize} {pretax : alloc.vec.Vec Bool} {withhold : U64}
    {quote : Array U64 2#usize} {len : ℕ} (hord : ∀ x ∈ order.val, x.val < len) (hlN : len ≤ N)
    {accounts : alloc.vec.Vec books.postings.Account} {lots : L} {need : U64}
    {traded : Array U64 2#usize} {taken : alloc.vec.Vec (Array U64 2#usize)} {i : Usize}
    (hlen : accounts.val.length = len) {b : Books J P (Fin N) Sec W} (hb : Ties M b accounts lots) {r}
    (h : books.postings.draw_loop1.body I taxable order pretax withhold quote accounts lots need traded
      taken i = Result.ok r) :
    match r with
    | .cont (acc1, lots1, _, _, _, i1) => i.val < order.val.length ∧ i1.val = i.val + 1 ∧
        Posted M b accounts acc1 lots1
    | .done (acc1, lots1, _, _, _, _) => Posted M b accounts acc1 lots1 := by
  unfold books.postings.draw_loop1.body at h
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : i.val < order.val.length := by simpa using hlt
    simp only [alloc.vec.Vec.index_slice_index] at h
    obtain ⟨a, hai, h⟩ := bind_returned h
    have hal : a.val < len := hord a (List.mem_of_getElem? (idx_eq hlt' hai))
    obtain ⟨rate, -, h⟩ := bind_returned h
    obtain ⟨⟨r0, acc1, lots1, need1, traded1, taken1⟩, hda, h⟩ := bind_returned h
    have hP := draw_account_posts hj htax (by omega) (by omega) hb hda
    cases r0 with
    | Ok u =>
      obtain ⟨i2, hi2, h⟩ := bind_returned h
      have := Result.ok_injective h
      subst this
      obtain ⟨z, hz, hzp⟩ := spec_ok_val (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [hz] at hi2
      have := Result.ok_injective hi2
      subst this
      exact ⟨hlt', by simpa using hzp, hP⟩
    | Err f =>
      have := Result.ok_injective h
      subst this
      exact hP
  · have := Result.ok_injective h
    subst this
    exact posted_refl hb

/-- The loop over the draw's order, for every outcome it returns. -/
theorem draw_loop1_posts (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {order : alloc.vec.Vec Usize} {pretax : alloc.vec.Vec Bool} {withhold : U64}
    {quote : Array U64 2#usize} {len : ℕ} (hord : ∀ x ∈ order.val, x.val < len) (hlN : len ≤ N)
    (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (need : U64)
      (traded : Array U64 2#usize) (taken : alloc.vec.Vec (Array U64 2#usize)) (i : Usize)
      (b : Books J P (Fin N) Sec W) y, order.val.length - i.val = n → accounts.val.length = len →
      Ties M b accounts lots →
      books.postings.draw_loop1 I accounts taxable lots order pretax withhold quote need traded taken
        i = Result.ok y → Posted M b accounts y.1 y.2.1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts lots need traded taken i b y hn hlen hb h
    unfold books.postings.draw_loop1 at h
    rw [loop] at h
    obtain ⟨r, hr, h⟩ := bind_returned h
    have hP := draw_loop1_body_posts hj htax hord hlN hlen hb hr
    cases r with
    | cont x =>
      obtain ⟨acc1, lots1, need1, traded1, taken1, i1⟩ := x
      obtain ⟨hlt, hi1, hP1⟩ := hP
      have hl1 : acc1.val.length = accounts.val.length := hP1.choose_spec.choose_spec.choose_spec.2.2
      refine Posted.trans hP1 (fun b1 hb1 => ?_)
      exact ih (order.val.length - i1.val) (by omega) acc1 lots1 need1 traded1 taken1 i1 b1 y rfl
        (by rw [hl1]; exact hlen) hb1 h
    | done z =>
      have := Result.ok_injective h
      subst this
      exact hP

/-- `draw`, for every outcome it returns (`draw_spec` says that it returns): the accounts it
leaves and the real lots it leaves are posted, whatever fault stopped it. -/
theorem draw_posted (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {accounts : alloc.vec.Vec books.postings.Account} {lots : L} {order : alloc.vec.Vec Usize}
    {pretax : alloc.vec.Vec Bool} {withhold : U64} {quote : Array U64 2#usize} {need : U64}
    (hord : ∀ x ∈ order.val, x.val < accounts.val.length) (hlN : accounts.val.length ≤ N)
    {b : Books J P (Fin N) Sec W} (hb : Ties M b accounts lots) {r acc' lots'}
    (h : books.postings.draw I accounts taxable lots order pretax withhold quote need =
      Result.ok (r, acc', lots')) :
    Posted M b accounts acc' lots' := by
  unfold books.postings.draw at h
  obtain ⟨tk, -, h⟩ := bind_returned h
  obtain ⟨⟨acc1, lots1, need1, traded1, taken1, fault⟩, hl, h⟩ := bind_returned h
  have hP := draw_loop1_posts hj htax hord hlN (order.val.length - (0#usize).val) accounts lots
    need _ tk 0#usize b _ rfl rfl hb hl
  cases fault with
  | none =>
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl, rfl⟩ := this
    exact hP
  | some f =>
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl, rfl⟩ := this
    exact hP

/-- `draw`, for every outcome it returns, with that it returns (`draw_spec`). -/
theorem draw_posts (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {accounts : alloc.vec.Vec books.postings.Account} {lots : L} {order : alloc.vec.Vec Usize}
    {pretax : alloc.vec.Vec Bool} {withhold : U64} {quote : Array U64 2#usize} {need : U64}
    (hord : ∀ x ∈ order.val, x.val < accounts.val.length ∧ x.val < pretax.val.length)
    (hlN : accounts.val.length ≤ N) {b : Books J P (Fin N) Sec W} (hb : Ties M b accounts lots) :
    books.postings.draw I accounts taxable lots order pretax withhold quote need ⦃ p =>
      Posted M b accounts p.2.1 p.2.2 ⦄ := by
  obtain ⟨y, hy, -⟩ := spec_ok_val (draw_spec I U hj.toLotsContract accounts taxable lots hb.1 order pretax
    withhold quote need (fun s => quote.val[s]!.val) (fun s _ => rfl) hord)
  rw [hy]
  apply (WP.spec_ok _).mpr
  obtain ⟨r, acc', lots'⟩ := y
  exact draw_posted hj htax (fun x hx => (hord x hx).1) hlN hb hy

/-! ## 7. The cash flow -/

/-- `cashflow`, for every outcome it returns. A surplus is one `deposit` into the taxable account;
a need is the draw; the withholding rows, the year's figures (`distribute`), the fee and the bill
are not in the books. Each failure leaves what was accepted before it. -/
theorem cashflow_posted (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {cash : books.ledger.Cash} {who : books.ledger.Who} {annual : books.ledger.Annual} {lots : L}
    {month : Usize} {need : I128} {order : alloc.vec.Vec Usize} {pretax : alloc.vec.Vec Bool}
    {withhold : U64} {quote : Array U64 2#usize} {level : U64}
    {people : alloc.vec.Vec (Option Usize)} {fee_rate : U64}
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length) (hlN : cash.accounts.val.length ≤ N)
    {b : Books J P (Fin N) Sec W} (hb : Ties M b cash.accounts lots) {r cash' who' annual' lots'}
    (h : books.ledger.cashflow I cash who annual lots taxable month need order pretax withhold quote
      level people fee_rate = Result.ok (r, cash', who', annual', lots')) :
    Posted M b cash.accounts cash'.accounts lots' := by
  unfold books.ledger.cashflow at h
  simp only [lift, bind_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index] at h
  split at h
  · obtain ⟨surplus, -, h⟩ := bind_returned h
    split at h
    · simp at h
      obtain ⟨-, rfl, -, -, rfl⟩ := h
      exact posted_refl hb
    · obtain ⟨x, hxi, h⟩ := bind_returned h
      have hta := idx_lt hxi
      have hx := idx_eq hta hxi
      have hN : taxable.val < N := by omega
      split at h
      · rename_i hnone
        simp at h
        obtain ⟨-, rfl, -, -, rfl⟩ := h
        exact posted_refl hb
      · rename_i v hv
        obtain ⟨⟨a1, back⟩, hm, h⟩ := bind_returned h
        obtain ⟨hx2, hback⟩ := idxmut_eq hta hm
        have hxa : a1 = x := Option.some.inj (hx2.symm.trans hx)
        subst hxa
        have hsome := checked_add_some hv
        have := Result.ok_injective h
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl, -, -, rfl⟩ := this
        exact deposit_posted hN hb hx hsome (hback _)
  · rename_i hpos
    split at h
    · simp at h
      obtain ⟨-, rfl, -, -, rfl⟩ := h
      exact posted_refl hb
    · obtain ⟨⟨r0, v, lots1⟩, hdr, h⟩ := bind_returned h
      have hP := draw_posted hj htax hord hlN hb hdr
      cases r0 with
      | Err f =>
        simp at h
        obtain ⟨-, rfl, -, -, rfl⟩ := h
        exact hP
      | Ok d =>
        obtain ⟨⟨annual1, i2, a, withheld, failure⟩, -, h⟩ := bind_returned h
        cases failure with
        | none =>
          obtain ⟨r1, -, h⟩ := bind_returned h
          cases r1 with
          | Ok c =>
            obtain ⟨i4, -, h⟩ := bind_returned h
            have := Result.ok_injective h
            simp only [Prod.mk.injEq] at this
            obtain ⟨-, rfl, -, -, rfl⟩ := this
            exact hP
          | Err f =>
            have := Result.ok_injective h
            simp only [Prod.mk.injEq] at this
            obtain ⟨-, rfl, -, -, rfl⟩ := this
            exact hP
        | some f =>
          have := Result.ok_injective h
          simp only [Prod.mk.injEq] at this
          obtain ⟨-, rfl, -, -, rfl⟩ := this
          exact hP

/-- `cashflow`, for every outcome it returns, with that it returns (`cashflow_spec`). -/
theorem cashflow_posts (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {cash : books.ledger.Cash} {who : books.ledger.Who} {annual : books.ledger.Annual} {lots : L}
    {month : Usize} {need : I128} {order : alloc.vec.Vec Usize} {pretax : alloc.vec.Vec Bool}
    {withhold : U64} {quote : Array U64 2#usize} {level : U64}
    {people : alloc.vec.Vec (Option Usize)} {fee_rate : U64}
    (hneed : I128.min < need.val)
    (hsur : need.val ≤ 0 → -need.val ≤ (top : ℤ) → taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length)
    (hpre : cash.accounts.val.length ≤ pretax.val.length)
    (hpe : annual.on = true → ∀ b, b < cash.accounts.val.length → pretax.val[b]! = true →
      b < people.val.length)
    (hq : ∀ (b : ℕ) (q : Usize), annual.on = true → people.val[b]! = some q → q.val < 2)
    (hlN : cash.accounts.val.length ≤ N) {b : Books J P (Fin N) Sec W}
    (hb : Ties M b cash.accounts lots) :
    books.ledger.cashflow I cash who annual lots taxable month need order pretax withhold quote level
      people fee_rate ⦃ p => Posted M b cash.accounts p.2.1.accounts p.2.2.2.2 ⦄ := by
  obtain ⟨y, hy, -⟩ := spec_ok_val (cashflow_spec I U hj.toLotsContract cash who annual lots hb.1 taxable
    month need order pretax withhold quote level people fee_rate hneed hsur hord hpre hpe hq)
  rw [hy]
  apply (WP.spec_ok _).mpr
  obtain ⟨r, cash', who', annual', lots'⟩ := y
  exact cashflow_posted hj htax (fun x hx => (hord x hx).1) hlN hb hy

/-! ## 8. The payment -/

/-- `pay`, for every outcome it returns: the bill taken for settlement, the payments and the
arrears post nothing; what the cash flow posted is all there is. -/
theorem pay_posted (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {cash : books.ledger.Cash} {who : books.ledger.Who} {annual : books.ledger.Annual} {lots : L}
    {month : Usize} {income : I64} {asked : Array U64 3#usize} {order : alloc.vec.Vec Usize}
    {pretax : alloc.vec.Vec Bool} {withhold : U64} {quote : Array U64 2#usize} {level : U64}
    {people : alloc.vec.Vec (Option Usize)} {fee_rate : U64}
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length) (hlN : cash.accounts.val.length ≤ N)
    {b : Books J P (Fin N) Sec W} (hb : Ties M b cash.accounts lots) {r cash' who' annual' lots'}
    (h : books.ledger.pay I cash who annual lots taxable month income asked order pretax withhold quote
      level people fee_rate = Result.ok (r, cash', who', annual', lots')) :
    Posted M b cash.accounts cash'.accounts lots' := by
  unfold books.ledger.pay at h
  obtain ⟨i, -, h⟩ := bind_returned h
  obtain ⟨i1, -, h⟩ := bind_returned h
  obtain ⟨i2, -, h⟩ := bind_returned h
  obtain ⟨i3, -, h⟩ := bind_returned h
  obtain ⟨r0, -, h⟩ := bind_returned h
  cases r0 with
  | Err f =>
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl, -, -, rfl⟩ := this
    exact posted_refl hb
  | Ok v =>
    obtain ⟨i4, -, h⟩ := bind_returned h
    obtain ⟨i5, -, h⟩ := bind_returned h
    obtain ⟨i6, -, h⟩ := bind_returned h
    obtain ⟨paid, -, h⟩ := bind_returned h
    obtain ⟨⟨r1, cash1, who1, annual1, lots1⟩, hcf, h⟩ := bind_returned h
    have hP : Posted M b cash.accounts cash1.accounts lots1 :=
      cashflow_posted (cash := { cash with bill := 0#i64 }) hj htax hord hlN hb hcf
    cases r1 with
    | Err f =>
      simp [branch_Err', from_residual_same] at h
      obtain ⟨-, rfl, -, -, rfl⟩ := h
      exact hP
    | Ok val =>
      simp [branch_Ok'] at h
      obtain ⟨⟨r2, i7, i8⟩, -, h⟩ := bind_returned h
      cases r2 with
      | Ok v1 =>
        have := Result.ok_injective h
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl, -, -, rfl⟩ := this
        exact hP
      | Err f =>
        have := Result.ok_injective h
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl, -, -, rfl⟩ := this
        exact hP

/-- `pay`, for every outcome it returns, with that it returns (`ledger_pay_spec`): the books end in
step with the accounts and the real lots it leaves. -/
theorem pay_posts (hj : LotsJournal I U M) {taxable : Usize} (htax : taxable.val = M.taxable.val)
    {cash : books.ledger.Cash} {who : books.ledger.Who} {annual : books.ledger.Annual} {lots : L}
    {month : Usize} {income : I64} {asked : Array U64 3#usize} {order : alloc.vec.Vec Usize}
    {pretax : alloc.vec.Vec Bool} {withhold : U64} {quote : Array U64 2#usize} {level : U64}
    {people : alloc.vec.Vec (Option Usize)} {fee_rate : U64}
    (htl : taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length)
    (hpre : cash.accounts.val.length ≤ pretax.val.length)
    (hpe : annual.on = true → ∀ b, b < cash.accounts.val.length → pretax.val[b]! = true →
      b < people.val.length)
    (hq : ∀ (b : ℕ) (q : Usize), annual.on = true → people.val[b]! = some q → q.val < 2)
    (hlN : cash.accounts.val.length ≤ N) {b : Books J P (Fin N) Sec W}
    (hb : Ties M b cash.accounts lots) :
    books.ledger.pay I cash who annual lots taxable month income asked order pretax withhold quote level
      people fee_rate ⦃ p => M.LInv p.2.2.2.2 ∧ Posted M b cash.accounts p.2.1.accounts p.2.2.2.2 ⦄ := by
  obtain ⟨y, hy, -⟩ := spec_ok_val (ledger_pay_spec I U hj.toLotsContract cash who annual lots hb.1 taxable
    month income asked order pretax withhold quote level people fee_rate htl hord hpre hpe hq)
  rw [hy]
  apply (WP.spec_ok _).mpr
  obtain ⟨r, cash', who', annual', lots'⟩ := y
  have hP := pay_posted hj htax (fun x hx => (hord x hx).1) hlN hb hy
  exact ⟨hP.choose_spec.choose_spec.choose_spec.2.1.1, hP⟩

end Draw

/-! ## 9. The payment phase -/

section Phase

variable {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}

/-- What the payment needs of its arguments, besides the lots' contract: the taxable index is the
books' taxable account and one of the ledger's accounts; the spending order names accounts of the
ledger, and `pretax` has an entry for each of them (both are built from the opening's account
list: `open_book` demands that the spending order names every account once, and `pretax` is that
list's `Treatment::Pretax` flags); when the year's figures are on, every pretax account has a
person among the filers' two (`use_annual_tax` names the plan owners, one entry for each account,
and `withdrawal_people` reads `1 - owner` for a survivor, still `< 2`); and the ledger has no more
accounts than the books. -/
def PayPre (M : Spec J P Sec W N L) {S : Type} (s : MState M S) (a : PayArgs) : Prop :=
  a.taxable.val = M.taxable.val ∧ a.taxable.val < s.g.cash.accounts.val.length ∧
  (∀ x ∈ a.order.val, x.val < s.g.cash.accounts.val.length ∧ x.val < a.pretax.val.length) ∧
  s.g.cash.accounts.val.length ≤ a.pretax.val.length ∧
  (s.g.annual.on = true → ∀ b, b < s.g.cash.accounts.val.length → a.pretax.val[b]! = true →
    b < a.people.val.length) ∧
  (∀ (b : ℕ) (q : Usize), s.g.annual.on = true → a.people.val[b]! = some q → q.val < 2) ∧
  s.g.cash.accounts.val.length ≤ N

/-- The payment phase returns whenever the integer payment does, and under the contracts it does:
the new real lots keep the invariant and the entries of the draw land. A `Failure::Unfit`
(a pretax withdrawal that does not fit the year's figures) is returned like any other failure: the
shell turns it into a panic (`failed` in `account_ledger.rs`) and the model book into `fail`
(`modelBook.pay`), after this phase has returned. -/
theorem payPhase_returns (hj : LotsJournal I U M) {S : Type} (s : MState M S) (a : PayArgs)
    (hpre : PayPre M s a) :
    ∃ r s', payPhase I s a = Result.ok (r, s') ∧ (mjournal (M := M) (S := S)).appends s s' := by
  unfold payPhase
  obtain ⟨htx, htl, hord, hp, hpe, hq, hlN⟩ := hpre
  obtain ⟨out, hout, hpost⟩ := spec_ok_val (pay_posts hj htx htl hord hp hpe hq hlN
    (b := journal.books s.g) ⟨s.inv, s.rep, rfl⟩)
  rw [hout]
  obtain ⟨r, cash', who', annual', lots'⟩ := out
  obtain ⟨hinv, e, b', k, hrun, ⟨-, hrep, hcash⟩, -⟩ := hpost
  simp only at hinv hrep hcash hrun
  obtain ⟨s', hs'⟩ := finish_returns s { s.g with cash := cash', who := who', annual := annual' } lots' hinv
    (e, b') ⟨⟨k, hrun⟩, withCash_eq_self _ _ hcash, hrep⟩
  refine ⟨r, s', ?_, finish_appends hs'⟩
  simp only [bind_ok]
  simp [hs']

end Phase

end Merrillfront.Simulator.Ledger.PayPosts
