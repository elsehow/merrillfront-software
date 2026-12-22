module

public import Merrillfront.Simulator.Ledger.Month

/-!
# Selling and buying a sleeve, at the journal level

`sell_sleeve` and `buy_sleeve` of `books::postings`, each for every outcome it returns: the entries
they post, the books they leave, and what the books keep in step with the ledger's accounts. A trade
moves only an account's cash in the books; its units are ledger state outside them.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Posts

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Month

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L : Type}

/-! ## 1. Running one entry -/

theorem add_zero' {α β : Type} (c : α → β → Change) : c + 0 = c := by
  funext x y
  show c x y + 0 = c x y
  ext <;> simp

theorem run_snoc {b b1 b' : Books J P (Fin N) Sec W} {op : Books.Op J P (Fin N) Sec} {e : List _} {k1 k2}
    (h1 : b.run e = some (b1, k1)) (h2 : b1.step op = some (b', k2)) :
    b.run (e ++ [op]) = some (b', k1 + k2) := by
  simp [Books.run_append, h1, Books.run, h2, add_zero']

theorem run_comp {b b1 b' : Books J P (Fin N) Sec W} {e1 e2 : List (Books.Op J P (Fin N) Sec)} {k1 k2}
    (h1 : b.run e1 = some (b1, k1)) (h2 : b1.run e2 = some (b', k2)) :
    b.run (e1 ++ e2) = some (b', k1 + k2) := by
  simp [Books.run_append, h1, h2]

/-- A deposit changes the account's cash and nothing else. -/
theorem deposit_step (b : Books J P (Fin N) Sec W) (a : Fin N) (n : ℕ) :
    b.step (Books.Op.deposit a n) =
      some (withCash b (Function.update b.holdings.cash a (b.holdings.cash a + n)), 0) := rfl

/-- A withdrawal of what the account holds changes its cash and nothing else. -/
theorem withdraw_step (b : Books J P (Fin N) Sec W) (a : Fin N) (n : ℕ) (h : n ≤ b.holdings.cash a) :
    b.step (Books.Op.withdraw a n) =
      some (withCash b (Function.update b.holdings.cash a (b.holdings.cash a - n)), 0) := by
  have hsome : (b.withdraw a n).isSome := by rw [Books.withdraw_isSome]; exact h
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hd, hp, hr⟩ := Books.withdraw_accepted b b' a n hb'
  obtain ⟨-, hh⟩ := Holdings.withdraw_accepted _ _ _ _ hd
  have : b' = withCash b (Function.update b.holdings.cash a (b.holdings.cash a - n)) :=
    books_ext (by rw [hh]; rfl) hp hr
  simp [Books.step, hb', this]

/-- The entries of a sheltered sale that paid `n`: a deposit of it, and nothing for nothing. -/
def depositOps (a : Fin N) (n : ℕ) : List (Books.Op J P (Fin N) Sec) :=
  if n = 0 then [] else [Books.Op.deposit a n]

theorem run_depositOps (b : Books J P (Fin N) Sec W) (a : Fin N) (n : ℕ) :
    b.run (depositOps (Sec := Sec) a n) =
      some (withCash b (Function.update b.holdings.cash a (b.holdings.cash a + n)), 0) := by
  unfold depositOps
  by_cases h : n = 0
  · subst h
    have : withCash b (Function.update b.holdings.cash a (b.holdings.cash a + 0)) = b :=
      withCash_eq_self _ _ (by simp)
    rw [this]
    simp [Books.run]
  · simp only [h, ite_false]
    have h2 := run_snoc (e := []) (k1 := 0) (b := b) (by simp [Books.run]) (deposit_step b a n)
    simp only [List.nil_append, add_zero'] at h2
    exact h2

/-! ## 3. Selling a sleeve -/

/-- What `sell_sleeve` credits the account: the cents of the sale it paid; nothing for a fault. -/
def paidOf : core.result.Result U64 books.postings.Fault → ℕ
  | .Ok v => v.val
  | .Err _ => 0

theorem cashOf_set (A : List books.postings.Account) (a : ℕ) (x : books.postings.Account)
    (ha : a < A.length) (j : ℕ) :
    cashOf (A.set a x) j = if j = a then x.cash.val else cashOf A j := by
  unfold cashOf
  by_cases h : j = a
  · subst h; simp [ha]
  · simp [h, Ne.symm h]

/-- `sell_sleeve`, for every outcome it returns. For books `b` that read the lots, the call returns,
and one deposit of what it paid replays on `b` to books `b'` that still read the lots and hold the
cash the call left in the account (cash up by what it paid, not yet in the ledger's accounts, which
the caller credits). The units it took are ledger state outside the books. A fault (only `Range`)
posts no cash. -/
theorem sell_sleeve_posts {M : Spec J P Sec W N L} (lots : L)
    (accounts : alloc.vec.Vec books.postings.Account)
    (a s : Usize) (c quote : U64)
    (hN : a.val < N) (ha : a.val < accounts.val.length) (hs : s.val < 2)
    (b : Books J P (Fin N) Sec W) (hrep : M.Rep lots b) :
    books.postings.sell_sleeve accounts a s c quote ⦃ p =>
      ∃ (e : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k : _),
        b.run e = some (b', k) ∧ M.Rep lots b' ∧
        b'.holdings.cash = Function.update b.holdings.cash ⟨a.val, hN⟩
          (b.holdings.cash ⟨a.val, hN⟩ + paidOf p.1) ∧
        p.2.val.length = accounts.val.length ∧
        (∀ j, cashOf p.2.val j = cashOf accounts.val j) ∧
        (∀ f, p.1 = .Err f → f = .Range) ⦄ := by
  obtain ⟨acct, hacct⟩ : ∃ x, accounts.val[a.val]? = some x := ⟨_, List.getElem?_eq_getElem ha⟩
  apply WP.spec_mono (sell_sleeve_spec accounts a s c quote acct hacct hs)
  rintro ⟨r, acc1⟩ ⟨after, h2, h3, -, -, -, -, h8⟩
  simp only at h2 h3 h8
  refine ⟨_, _, _, run_depositOps (Sec := Sec) b ⟨a.val, hN⟩ (paidOf r), ?_, rfl, ?_, ?_, h8⟩
  · rw [M.rep_cash]; exact hrep
  · rw [h2]; simp
  · intro j
    rw [h2, cashOf_set _ _ _ ha]
    by_cases hja : j = a.val
    · subst hja; simp [h3, cashOf, hacct]
    · simp [hja]

/-! ## 4. Buying a sleeve -/

/-- The books agree with the ledger's accounts and the real lots: the lots are in the invariant, the
books read them and hold the accounts' cash. -/
def Ties (M : Spec J P Sec W N L) (b : Books J P (Fin N) Sec W)
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L) : Prop :=
  M.LInv lots ∧ M.Rep lots b ∧ b.holdings.cash = (fun j => cashOf accounts.val j.val)

/-- What a step of the ledger leaves, from accounts `accounts` to `accounts'` and the real lots
`lots'`: entries that replay on `b` to books that agree with the accounts and lots after. -/
def Posted (M : Spec J P Sec W N L) (b : Books J P (Fin N) Sec W)
    (accounts accounts' : alloc.vec.Vec books.postings.Account) (lots' : L) : Prop :=
  ∃ (e : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k : _),
    b.run e = some (b', k) ∧ Ties M b' accounts' lots' ∧ accounts'.val.length = accounts.val.length

theorem posted_refl {M : Spec J P Sec W N L} {b : Books J P (Fin N) Sec W}
    {accounts : alloc.vec.Vec books.postings.Account} {lots : L} (h : Ties M b accounts lots) :
    Posted M b accounts accounts lots :=
  ⟨[], b, 0, by simp [Books.run], h, rfl⟩

/-- A step posted after a step posted. -/
theorem Posted.trans {M : Spec J P Sec W N L} {b : Books J P (Fin N) Sec W}
    {A A1 A2 : alloc.vec.Vec books.postings.Account} {lots1 lots2 : L} (h1 : Posted M b A A1 lots1)
    (h2 : ∀ b1, Ties M b1 A1 lots1 → Posted M b1 A1 A2 lots2) : Posted M b A A2 lots2 := by
  obtain ⟨e1, b1, k1, hr1, hT1, hl1⟩ := h1
  obtain ⟨e2, b2, k2, hr2, hT2, hl2⟩ := h2 b1 hT1
  exact ⟨e1 ++ e2, b2, k1 + k2, run_comp hr1 hr2, hT2, by rw [hl2, hl1]⟩

/-- `buy_sleeve`, for every outcome it returns: it returns, and entries replay on `b` to books
that read the lots and hold the ledger's cash after. A refusal posts nothing; a purchase posts one
`withdraw` of exactly its cents (its units are ledger state outside the books). -/
theorem buy_sleeve_posts {M : Spec J P Sec W N L} (lots : L)
    (accounts : alloc.vec.Vec books.postings.Account)
    (a s : Usize) (cents quote : U64) (hI : M.LInv lots)
    (hN : a.val < N) (ha : a.val < accounts.val.length) (hs : s.val < 2)
    (b : Books J P (Fin N) Sec W) (hrep : M.Rep lots b)
    (hcash : b.holdings.cash = fun j => cashOf accounts.val j.val) :
    books.postings.buy_sleeve accounts a s cents quote ⦃ p =>
      Posted M b accounts p.2 lots ⦄ := by
  unfold books.postings.buy_sleeve
  split
  · apply (WP.spec_ok _).mpr
    exact posted_refl ⟨hI, hrep, hcash⟩
  · rename_i hz
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step with alloc.vec.Vec.index_usize_spec accounts a ha as ⟨a1, ha1⟩
    have hx : accounts.val[a.val]? = some a1 := by rw [ha1]; simp [List.getElem?_eq_getElem ha]
    have hcm : a1.cash.val = cashOf accounts.val a.val := by simp [cashOf, hx]
    split
    · apply (WP.spec_ok _).mpr
      exact posted_refl ⟨hI, hrep, hcash⟩
    · rename_i hle
      have hle' : cents.val ≤ a1.cash.val := by
        by_contra h; exact hle ((UScalar.lt_equiv _ _).2 (by omega))
      apply WP.spec_bind (units_for_spec cents quote)
      intro o ho
      cases o with
      | none =>
        apply (WP.spec_ok _).mpr
        exact posted_refl ⟨hI, hrep, hcash⟩
      | some u =>
        dsimp only
        split
        · apply (WP.spec_ok _).mpr
          exact posted_refl ⟨hI, hrep, hcash⟩
        · rename_i hu0
          step with Array.index_usize_spec a1.units s (by simp; omega) as ⟨i, hi⟩
          simp only [lift, bind_ok]
          have h := U64.checked_add_bv_spec i u
          cases eq : i.checked_add u with
          | none =>
            apply (WP.spec_ok _).mpr
            exact posted_refl ⟨hI, hrep, hcash⟩
          | some u1 =>
            apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts a ha)
            rintro ⟨a2, back⟩ ⟨ha2, hback⟩
            have ha2' : a2 = a1 := by rw [ha2]; simpa [List.getElem?_eq_getElem ha] using hx
            subst ha2'
            step as ⟨a3, ha3⟩
            have hlen1 : (back { a2 with units := a3 }).val =
                accounts.val.set a.val { a2 with units := a3 } := by
              rw [hback]; simp [alloc.vec.Vec.set_val_eq]
            have hl1 : a.val < (back { a2 with units := a3 }).val.length := by
              rw [hlen1]; simpa using ha
            apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec (back { a2 with units := a3 }) a hl1)
            rintro ⟨a4, back1⟩ ⟨ha4, hback1⟩
            have ha4' : a4 = { a2 with units := a3 } := by simp [ha4, hlen1]
            subst ha4'
            step as ⟨i1, hi1⟩
            have hfin : (back1 { cash := i1, units := a3 }).val =
                accounts.val.set a.val { cash := i1, units := a3 } := by
              rw [hback1]; simp [alloc.vec.Vec.set_val_eq, hlen1, List.set_set]
            have hcl : cents.val ≤ b.holdings.cash ⟨a.val, hN⟩ := by
              rw [hcash]; simpa [hcm] using hle'
            refine ⟨[Books.Op.withdraw ⟨a.val, hN⟩ cents.val],
              withCash b (Function.update b.holdings.cash ⟨a.val, hN⟩
                (b.holdings.cash ⟨a.val, hN⟩ - cents.val)), 0 + 0,
              run_snoc (e := []) (k1 := 0) (by simp [Books.run]) (withdraw_step b _ _ hcl),
              ⟨hI, ?_, ?_⟩, ?_⟩
            · rw [M.rep_cash]; exact hrep
            · funext j
              simp only [withCash_cash, hfin, cashOf_set _ _ _ ha]
              by_cases hja : j = ⟨a.val, hN⟩
              · subst hja; simp [hcash, hi1, hcm]
              · have : j.val ≠ a.val := fun e => hja (Fin.ext e)
                simp [this, hja, hcash]
            · simp [hfin]

/-! ## 5. Trading an account -/

/-- A sale that paid `d` cents and was not credited to the ledger's cash (a fault) is posted with
a withdrawal of the cents. -/
theorem refund_posted {M : Spec J P Sec W N L} {b b1 : Books J P (Fin N) Sec W} {e k}
    {accounts accounts1 : alloc.vec.Vec books.postings.Account} {lots1 : L} {a : Fin N} {d : ℕ}
    (hrun : b.run e = some (b1, k)) (hI : M.LInv lots1) (hrep : M.Rep lots1 b1)
    (hb : b.holdings.cash = fun j => cashOf accounts.val j.val)
    (hc1 : b1.holdings.cash = Function.update b.holdings.cash a (b.holdings.cash a + d))
    (hlen : accounts1.val.length = accounts.val.length)
    (hcashOf : ∀ j, cashOf accounts1.val j = cashOf accounts.val j) :
    Posted M b accounts accounts1 lots1 := by
  have hle : d ≤ b1.holdings.cash a := by rw [hc1]; simp
  refine ⟨e ++ [Books.Op.withdraw a d], _, k + 0, run_snoc hrun (withdraw_step b1 a d hle), ⟨hI, ?_, ?_⟩, hlen⟩
  · rw [M.rep_cash]; exact hrep
  · funext j
    simp only [withCash_cash]
    by_cases hj : j = a
    · subst hj; simp [hc1, hb, hcashOf]
    · simp [hc1, hj, hb, hcashOf]

omit [DecidableEq J] in
/-- The books after a sale credited to the account's cash agree with the ledger after it. -/
theorem credit_ties {M : Spec J P Sec W N L} {b b1 : Books J P (Fin N) Sec W}
    {accounts accounts1 acc2 : alloc.vec.Vec books.postings.Account} {lots1 : L} {a : Usize}
    {hN : a.val < N} {d : ℕ} {a2 : books.postings.Account} {v1 : U64}
    (hI : M.LInv lots1) (hrep : M.Rep lots1 b1)
    (hb : b.holdings.cash = fun j => cashOf accounts.val j.val)
    (hc1 : b1.holdings.cash = Function.update b.holdings.cash ⟨a.val, hN⟩
      (b.holdings.cash ⟨a.val, hN⟩ + d))
    (hcashOf : ∀ j, cashOf accounts1.val j = cashOf accounts.val j)
    (ha1 : a.val < accounts1.val.length) (hx : accounts1.val[a.val]? = some a2)
    (hv1 : v1.val = a2.cash.val + d)
    (hset : acc2.val = accounts1.val.set a.val { a2 with cash := v1 }) :
    Ties M b1 acc2 lots1 := by
  refine ⟨hI, hrep, ?_⟩
  · funext j
    rw [hset, cashOf_set _ _ _ ha1]
    by_cases hj : j.val = a.val
    · have : j = ⟨a.val, hN⟩ := Fin.ext hj
      subst this
      have hcx : cashOf accounts.val a.val = a2.cash.val := by rw [← hcashOf]; simp [cashOf, hx]
      simp [hc1, hb, hv1, hcx]
    · have : j ≠ ⟨a.val, hN⟩ := fun e => hj (by simp [e])
      simp [hc1, hj, this, hb, hcashOf]

/-- A sale that paid `d` cents, credited to the account's cash in the ledger. -/
theorem credit_posted {M : Spec J P Sec W N L} {b b1 : Books J P (Fin N) Sec W} {e k}
    {accounts accounts1 acc2 : alloc.vec.Vec books.postings.Account} {lots1 : L} {a : Usize}
    {hN : a.val < N} {d : ℕ} {a2 : books.postings.Account} {v1 : U64}
    (hrun : b.run e = some (b1, k)) (hI : M.LInv lots1) (hrep : M.Rep lots1 b1)
    (hb : b.holdings.cash = fun j => cashOf accounts.val j.val)
    (hc1 : b1.holdings.cash = Function.update b.holdings.cash ⟨a.val, hN⟩
      (b.holdings.cash ⟨a.val, hN⟩ + d))
    (hlen : accounts1.val.length = accounts.val.length)
    (hcashOf : ∀ j, cashOf accounts1.val j = cashOf accounts.val j)
    (ha1 : a.val < accounts1.val.length) (hx : accounts1.val[a.val]? = some a2)
    (hv1 : v1.val = a2.cash.val + d)
    (hset : acc2.val = accounts1.val.set a.val { a2 with cash := v1 }) :
    Posted M b accounts acc2 lots1 :=
  ⟨e, b1, k, hrun, credit_ties hI hrep hb hc1 hcashOf ha1 hx hv1 hset, by rw [hset]; simp [hlen]⟩

section Trade

variable {M : Spec J P Sec W N L}

theorem loop0_body_posts (lots : L)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize)
    (hap : a.val < plan.val.length) (hN : a.val < N)
    (accounts : alloc.vec.Vec books.postings.Account)
    (s : Usize) (ha : a.val < accounts.val.length) (b : Books J P (Fin N) Sec W)
    (hb : Ties M b accounts lots) :
    books.postings.trade_account_loop0.body quote plan a accounts s ⦃ r =>
      match r with
      | .cont (acc1, s1) => s.val < 2 ∧ s1.val = s.val + 1 ∧ Posted M b accounts acc1 lots
      | .done (acc1, _) => Posted M b accounts acc1 lots ⦄ := by
  unfold books.postings.trade_account_loop0.body
  split
  · rename_i hs
    have hs' : s.val < 2 := by simpa using hs
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step with alloc.vec.Vec.index_usize_spec plan a hap as ⟨a1, ha1⟩
    step with Array.index_usize_spec a1 s (by simp; omega) as ⟨i, hi⟩
    split
    · step with Array.index_usize_spec a1 s (by simp; omega) as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨cents, hcents⟩
      step with Array.index_usize_spec quote s (by simp; omega) as ⟨i4, hi4⟩
      apply WP.spec_bind (sell_sleeve_posts (M := M) lots accounts a s cents i4 hN ha hs' b hb.2.1)
      rintro ⟨r, acc1⟩ ⟨e, b1, k, hrun, hrep1, hc1, hlen1, hcashOf, -⟩
      simp only at hrep1 hc1 hlen1 hcashOf
      have ha1' : a.val < acc1.val.length := by rw [hlen1]; exact ha
      cases r with
      | Err f =>
        apply (WP.spec_ok _).mpr
        exact refund_posted (a := ⟨a.val, hN⟩) (d := 0) hrun hb.1 hrep1 hb.2.2 (by simpa [paidOf] using hc1)
          hlen1 hcashOf
      | Ok v =>
        simp only [paidOf] at hc1
        apply WP.spec_bind (alloc.vec.Vec.index_usize_spec acc1 a ha1')
        intro a2 ha2
        have hx : acc1.val[a.val]? = some a2 := by rw [ha2]; simp [List.getElem?_eq_getElem ha1']
        apply WP.spec_bind (sum_spec a2.cash v)
        rintro r1 ⟨hr1, hr1f⟩
        cases r1 with
        | Err f =>
          dsimp only
          apply (WP.spec_ok _).mpr
          exact refund_posted (a := ⟨a.val, hN⟩) (d := v.val) hrun hb.1 hrep1 hb.2.2 hc1 hlen1 hcashOf
        | Ok v1 =>
          simp only [Ledger.cents, sumV] at hr1
          have hv1 : v1.val = a2.cash.val + v.val := by
            split_ifs at hr1
            · exact (Option.some.inj hr1)
          dsimp only
          apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec acc1 a ha1')
          rintro ⟨a3, back⟩ ⟨ha3, hback⟩
          have ha3' : a3 = a2 := by rw [ha3]; exact Option.some.inj (by rw [← hx]; simp [List.getElem?_eq_getElem ha1'])
          subst ha3'
          have hset : (back { cash := v1, units := a3.units }).val =
              acc1.val.set a.val { a3 with cash := v1 } := by
            rw [hback]; simp [alloc.vec.Vec.set_val_eq]
          have hpost : Posted M b accounts (back { cash := v1, units := a3.units }) lots :=
            credit_posted hrun hb.1 hrep1 hb.2.2 hc1 hlen1 hcashOf ha1' hx hv1 hset
          step as ⟨s1, hs1⟩
          exact ⟨hs', by simp [hs1], hpost⟩
    · step as ⟨s1, hs1⟩
      exact ⟨hs', by simp [hs1], posted_refl hb⟩
  · apply (WP.spec_ok _).mpr
    exact posted_refl hb

theorem loop0_posts (lots : L)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize)
    (hap : a.val < plan.val.length) (hN : a.val < N) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account)
      (s : Usize) (b : Books J P (Fin N) Sec W), 2 - s.val = n → a.val < accounts.val.length →
      Ties M b accounts lots →
      books.postings.trade_account_loop0 accounts quote plan a s ⦃ res =>
        Posted M b accounts res.1 lots ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts s b hn ha hb
    unfold books.postings.trade_account_loop0
    rw [loop]
    apply WP.spec_bind (loop0_body_posts lots quote plan a hap hN accounts s ha b hb)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, s1⟩ := x
      obtain ⟨hs, hs1, e1, b1, k1, hr1, hT1, hl1⟩ := hr
      have ha1 : a.val < acc1.val.length := by rw [hl1]; exact ha
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) acc1 s1 b1 (by omega) ha1 hT1)
      rintro res ⟨e2, b2, k2, hr2, hT2, hl2⟩
      exact ⟨e1 ++ e2, b2, k1 + k2, run_comp hr1 hr2, hT2, by rw [hl2, hl1]⟩
    | done y =>
      obtain ⟨acc1, f⟩ := y
      apply (WP.spec_ok _).mpr
      exact hr

theorem loop1_body_posts (lots : L)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize)
    (hap : a.val < plan.val.length) (hN : a.val < N)
    (accounts : alloc.vec.Vec books.postings.Account)
    (s : Usize) (ha : a.val < accounts.val.length) (b : Books J P (Fin N) Sec W)
    (hb : Ties M b accounts lots) :
    books.postings.trade_account_loop1.body quote plan a accounts s ⦃ r =>
      match r with
      | .cont (acc1, s1) => s.val < 2 ∧ s1.val = s.val + 1 ∧ Posted M b accounts acc1 lots
      | .done (acc1, _) => Posted M b accounts acc1 lots ⦄ := by
  unfold books.postings.trade_account_loop1.body
  split
  · rename_i hs
    have hs' : s.val < 2 := by simpa using hs
    simp only [alloc.vec.Vec.index_slice_index]
    step with alloc.vec.Vec.index_usize_spec plan a hap as ⟨a1, ha1⟩
    step with Array.index_usize_spec a1 s (by simp; omega) as ⟨i, hi⟩
    split
    · step with Array.index_usize_spec a1 s (by simp; omega) as ⟨i1, hi1⟩
      step as ⟨planned, hplanned⟩
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec accounts a ha)
      intro a2 ha2
      obtain ⟨cents, hcents⟩ : ∃ cents : U64,
          (if planned < a2.cash then Result.ok planned else Result.ok a2.cash : Result U64) = Result.ok cents := by
        split <;> exact ⟨_, rfl⟩
      rw [hcents]
      step with Array.index_usize_spec quote s (by simp; omega) as ⟨i2, hi2⟩
      apply WP.spec_bind (buy_sleeve_posts (M := M) lots accounts a s cents i2 hb.1
        hN ha hs' b hb.2.1 hb.2.2)
      rintro ⟨r, acc1⟩ hpost
      change Posted M b accounts acc1 lots at hpost
      cases r with
      | Err f =>
        apply (WP.spec_ok _).mpr
        exact hpost
      | Ok u0 =>
        step as ⟨s1, hs1⟩
        exact ⟨hs', by simp [hs1], hpost⟩
    · step as ⟨s1, hs1⟩
      exact ⟨hs', by simp [hs1], posted_refl hb⟩
  · apply (WP.spec_ok _).mpr
    exact posted_refl hb

theorem loop1_posts (lots : L)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize)
    (hap : a.val < plan.val.length) (hN : a.val < N) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account)
      (s : Usize) (b : Books J P (Fin N) Sec W), 2 - s.val = n → a.val < accounts.val.length →
      Ties M b accounts lots →
      books.postings.trade_account_loop1 accounts quote plan a s ⦃ res =>
        Posted M b accounts res.1 lots ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts s b hn ha hb
    unfold books.postings.trade_account_loop1
    rw [loop]
    apply WP.spec_bind (loop1_body_posts lots quote plan a hap hN accounts s ha b hb)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, s1⟩ := x
      obtain ⟨hs, hs1, e1, b1, k1, hr1, hT1, hl1⟩ := hr
      have ha1 : a.val < acc1.val.length := by rw [hl1]; exact ha
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) acc1 s1 b1 (by omega) ha1 hT1)
      rintro res ⟨e2, b2, k2, hr2, hT2, hl2⟩
      exact ⟨e1 ++ e2, b2, k1 + k2, run_comp hr1 hr2, hT2, by rw [hl2, hl1]⟩
    | done y =>
      obtain ⟨acc1, f⟩ := y
      apply (WP.spec_ok _).mpr
      exact hr

theorem trade_account_posts (lots : L)
    (accounts : alloc.vec.Vec books.postings.Account)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize)
    (hap : a.val < plan.val.length) (hN : a.val < N)
    (ha : a.val < accounts.val.length) (b : Books J P (Fin N) Sec W) (hb : Ties M b accounts lots) :
    books.postings.trade_account accounts quote plan a ⦃ p =>
      Posted M b accounts p.2 lots ⦄ := by
  unfold books.postings.trade_account
  apply WP.spec_bind (loop0_posts lots quote plan a hap hN (2 - 0#usize.val)
    accounts 0#usize b rfl ha hb)
  rintro ⟨acc1, fault⟩ hP
  change Posted M b accounts acc1 lots at hP
  cases fault with
  | none =>
    obtain ⟨e1, b1, k1, hr1, hT1, hl1⟩ := hP
    have ha1 : a.val < acc1.val.length := by rw [hl1]; exact ha
    apply WP.spec_bind (loop1_posts lots quote plan a hap hN (2 - 0#usize.val)
      acc1 0#usize b1 rfl ha1 hT1)
    rintro ⟨acc2, fault1⟩ ⟨e2, b2, k2, hr2, hT2, hl2⟩
    have hP2 : Posted M b accounts acc2 lots :=
      ⟨e1 ++ e2, b2, k1 + k2, run_comp hr1 hr2, hT2, by rw [hl2, hl1]⟩
    cases fault1 with
    | none => apply (WP.spec_ok _).mpr; exact hP2
    | some f => apply (WP.spec_ok _).mpr; exact hP2
  | some f => apply (WP.spec_ok _).mpr; exact hP

theorem trade_loop_body_posts (lots : L)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize))
    (hle : plan.val.length ≤ N) (accounts : alloc.vec.Vec books.postings.Account)
    (a : Usize) (hlen : plan.val.length ≤ accounts.val.length)
    (b : Books J P (Fin N) Sec W) (hb : Ties M b accounts lots) :
    books.postings.trade_loop.body quote plan accounts a ⦃ r =>
      match r with
      | .cont (acc1, a1) => a.val < plan.val.length ∧ a1.val = a.val + 1 ∧
          Posted M b accounts acc1 lots
      | .done (acc1, _) => Posted M b accounts acc1 lots ⦄ := by
  unfold books.postings.trade_loop.body
  simp only [alloc.vec.Vec.len]
  split
  · rename_i hlt
    have hap : a.val < plan.val.length := by simpa [alloc.vec.Vec.len] using hlt
    apply WP.spec_bind (trade_account_posts lots accounts quote plan a hap (by omega) (by omega) b hb)
    rintro ⟨r, acc1⟩ hP
    change Posted M b accounts acc1 lots at hP
    cases r with
    | Ok u =>
      step as ⟨a1, ha1⟩
      exact ⟨hap, by simp [ha1], hP⟩
    | Err f =>
      apply (WP.spec_ok _).mpr
      exact hP
  · apply (WP.spec_ok _).mpr
    exact posted_refl hb

theorem trade_loop_posts (lots : L)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize))
    (hle : plan.val.length ≤ N) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account)
      (a : Usize) (b : Books J P (Fin N) Sec W), plan.val.length - a.val = n →
      plan.val.length ≤ accounts.val.length → Ties M b accounts lots →
      books.postings.trade_loop accounts quote plan a ⦃ res =>
        Posted M b accounts res.1 lots ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts a b hn hlen hb
    unfold books.postings.trade_loop
    rw [loop]
    apply WP.spec_bind (trade_loop_body_posts lots quote plan hle accounts a hlen b hb)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, a1⟩ := x
      obtain ⟨hlt, ha1, e1, b1, k1, hr1, hT1, hl1⟩ := hr
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) acc1 a1 b1 (by omega) (by rw [hl1]; exact hlen) hT1)
      rintro res ⟨e2, b2, k2, hr2, hT2, hl2⟩
      exact ⟨e1 ++ e2, b2, k1 + k2, run_comp hr1 hr2, hT2, by rw [hl2, hl1]⟩
    | done y =>
      obtain ⟨acc1, f⟩ := y
      apply (WP.spec_ok _).mpr
      exact hr

/-- `trade`, for every outcome it returns: entries replay on `b` to books that agree with the
accounts it leaves and the lots, which it does not touch. The first fault stops the trades and what
was done stands. -/
theorem trade_posts (lots : L)
    (accounts : alloc.vec.Vec books.postings.Account)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize))
    (hle : plan.val.length ≤ accounts.val.length) (hlN : accounts.val.length ≤ N)
    (b : Books J P (Fin N) Sec W) (hb : Ties M b accounts lots) :
    books.postings.trade accounts quote plan ⦃ p =>
      Posted M b accounts p.2 lots ⦄ := by
  unfold books.postings.trade
  apply WP.spec_bind (trade_loop_posts lots quote plan (by omega)
    (plan.val.length - (0#usize).val) accounts 0#usize b rfl hle hb)
  rintro ⟨acc1, fault⟩ hP
  change Posted M b accounts acc1 lots at hP
  cases fault with
  | none => apply (WP.spec_ok _).mpr; exact hP
  | some f => apply (WP.spec_ok _).mpr; exact hP

end Trade

end Merrillfront.Simulator.Ledger.Posts
