module

public import Merrillfront.Simulator.Ledger.Sleeves
public import Merrillfront.Simulator.Ledger.Review

/-!
# A plan's trades

`postings.trade` posts a plan of cents to move between each account's stock sleeve (0) and bond
sleeve (1) (the month's order carries the sheltered accounts' plan out by it): the sales of the
negative entries first, each joining the account's cash, then the purchases of the positive
entries, each spending the planned cents or the cash there is. The steps are written below on the
state `MS` of `Sleeves.lean` (cash and units of each account, `pay` the cents each account's sleeve
sales paid), with one more reading: in a trade `tk j` is the pair of cents account `j` spent on
purchases of stocks and of bonds. `trade_returns` says when the trades return: each account's row of
the plan fits (`RowFits`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger

/-- The result a fault stands for: no fault is `Ok`. -/
def FRes (f : Option books.postings.Fault) : core.result.Result Unit books.postings.Fault :=
  match f with
  | none => .Ok ()
  | some g => .Err g

/-- Cents spent on purchases of stocks (`s = 0`) and bonds, added to account `a`'s row. -/
def MS.addSpent (m : MS) (a s c : ℕ) : MS :=
  { m with tk := Function.update m.tk a (if s = 0 then ((m.tk a).1 + c, (m.tk a).2)
      else ((m.tk a).1, (m.tk a).2 + c)) }

/-- What a purchase of `u` units for `cents` leaves: the sleeve holds `u` more, the account's
cash `cents` less, the row of what was spent `cents` more. -/
def MS.bought (m : MS) (a s cents u : ℕ) : MS :=
  (((m.setUnits a s (m.units a s + u)).setCash a (m.cash a - cents)).addSpent a s cents)

/-- What `buy_sleeve` does of `cents` in sleeve `s` of account `a`: nothing for no cents; a
`Range` fault when the cash is short; else `Quantity` when the cents buy no units, the count does
not fit or the sleeve would overflow. A fault changes nothing. -/
def BuyR (q : ℕ → ℕ) (a s cents : ℕ) (m m' : MS) (f : Option books.postings.Fault) : Prop :=
  (cents = 0 ∧ m' = m ∧ f = none) ∨
  (cents ≠ 0 ∧ m.cash a < cents ∧ m' = m ∧ f = some .Range) ∨
  (cents ≠ 0 ∧ cents ≤ m.cash a ∧
    ((unitsForV cents (q s) = none ∧ m' = m ∧ f = some .Quantity) ∨
     (unitsForV cents (q s) = some 0 ∧ m' = m ∧ f = some .Quantity) ∨
     (∃ u, unitsForV cents (q s) = some u ∧ 0 < u ∧ top < m.units a s + u ∧ m' = m ∧
        f = some .Quantity) ∨
     (∃ u, unitsForV cents (q s) = some u ∧ 0 < u ∧ m.units a s + u ≤ top ∧
        m' = m.bought a s cents u ∧ f = none)))

@[simp] theorem addSpent_cash (m : MS) (a s c : ℕ) : (m.addSpent a s c).cash = m.cash := rfl
@[simp] theorem addSpent_units (m : MS) (a s c : ℕ) : (m.addSpent a s c).units = m.units := rfl
@[simp] theorem addSpent_pay (m : MS) (a s c : ℕ) : (m.addSpent a s c).pay = m.pay := rfl

theorem bought_units (m : MS) (a s cents u j t : ℕ) :
    (m.bought a s cents u).units j t =
      if j = a ∧ t = s then m.units a s + u else m.units j t := rfl

theorem bought_cash (m : MS) (a s cents u j : ℕ) :
    (m.bought a s cents u).cash j = if j = a then m.cash a - cents else m.cash j := by
  simp [MS.bought, setCash_cash]

@[simp] theorem bought_pay (m : MS) (a s cents u : ℕ) :
    (m.bought a s cents u).pay = m.pay := rfl

theorem buy_sleeve_spec (accounts : alloc.vec.Vec books.postings.Account)
    (a sleeve : Usize) (cents quote : U64) (m : MS) (q : ℕ → ℕ)
    (hq : quote.val = q sleeve.val) (ha : a.val < accounts.val.length) (hs : sleeve.val < 2)
    (hA : AccRep accounts.val m) :
    books.postings.buy_sleeve accounts a sleeve cents quote ⦃ p =>
      ∃ m1 f, BuyR q a.val sleeve.val cents.val m m1 f ∧ p.1 = FRes f ∧
        AccRep p.2.val m1 ∧ p.2.val.length = accounts.val.length ∧ m1.pay = m.pay ⦄ := by
  unfold books.postings.buy_sleeve
  split
  · rename_i hz
    have hz' : cents.val = 0 := by simp [hz]
    apply (WP.spec_ok _).mpr
    exact ⟨m, none, Or.inl ⟨hz', rfl, rfl⟩, rfl, hA, rfl, rfl⟩
  · rename_i hz
    have hz' : cents.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by simpa using h))
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step with alloc.vec.Vec.index_usize_spec accounts a ha as ⟨a1, ha1⟩
    obtain ⟨x, hx, hcx, hux⟩ := accRep_get hA ha
    rw [hx] at ha1
    subst ha1
    have hcm : a1.cash.val = m.cash a.val := hcx
    split
    · rename_i hlt
      have hlt' : a1.cash.val < cents.val := (UScalar.lt_equiv _ _).1 hlt
      apply (WP.spec_ok _).mpr
      exact ⟨m, some .Range, Or.inr (Or.inl ⟨hz', by rw [← hcm]; exact hlt', rfl, rfl⟩), rfl, hA, rfl,
        rfl⟩
    · rename_i hle
      have hle' : cents.val ≤ m.cash a.val := by
        rw [← hcm]; by_contra h; exact hle ((UScalar.lt_equiv _ _).2 (by omega))
      apply WP.spec_bind (units_for_spec cents quote)
      intro o ho
      rw [hq] at ho
      cases o with
      | none =>
        apply (WP.spec_ok _).mpr
        simp only [Option.map_none] at ho
        exact ⟨m, some .Quantity, Or.inr (Or.inr ⟨hz', hle', Or.inl ⟨ho.symm, rfl, rfl⟩⟩),
          rfl, hA, rfl, rfl⟩
      | some u =>
        simp only [Option.map_some] at ho
        dsimp only
        split
        · rename_i hu0
          have hu0' : u.val = 0 := by simp [hu0]
          apply (WP.spec_ok _).mpr
          exact ⟨m, some .Quantity, Or.inr (Or.inr ⟨hz', hle', Or.inr (Or.inl
            ⟨by rw [← ho, hu0'], rfl, rfl⟩)⟩), rfl, hA, rfl, rfl⟩
        · rename_i hu0
          have hu0' : 0 < u.val := by
            rcases Nat.eq_zero_or_pos u.val with h | h
            · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hu0
            · exact h
          step with Array.index_usize_spec a1.units sleeve (by simp; omega) as ⟨i, hi⟩
          have hi' : i.val = m.units a.val sleeve.val := by
            rw [← hux sleeve.val hs, hi]
            simp [unitsAt, List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem (show sleeve.val < a1.units.val.length by simp; omega)]
          simp only [lift, bind_ok]
          have h := U64.checked_add_bv_spec i u
          cases eq : i.checked_add u with
          | none =>
            rw [eq] at h
            apply (WP.spec_ok _).mpr
            have : top < m.units a.val sleeve.val + u.val := by
              rw [top_eq, ← hi']; simp at h; omega
            exact ⟨m, some .Quantity, Or.inr (Or.inr ⟨hz', hle', Or.inr (Or.inr
              (Or.inl ⟨u.val, ho.symm, hu0', this, rfl, rfl⟩))⟩), rfl, hA, rfl, rfl⟩
          | some u1 =>
            rw [eq] at h
            have h2 := h.2.1
            have hfit : m.units a.val sleeve.val + u.val ≤ top := by
              rw [top_eq, ← hi']; have := u1.hBounds; scalar_tac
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
            have hcle : cents.val ≤ a2.cash.val := by rw [hcm]; exact hle'
            step as ⟨i1, hi1⟩
            have hfin : (back1 { cash := i1, units := a3 }).val =
                accounts.val.set a.val { cash := i1, units := a3 } := by
              rw [hback1]; simp [alloc.vec.Vec.set_val_eq, hlen1, List.set_set]
            refine ⟨m.bought a.val sleeve.val cents.val u.val, none,
              Or.inr (Or.inr ⟨hz', hle', Or.inr (Or.inr (Or.inr
                ⟨u.val, ho.symm, hu0', hfit, rfl, rfl⟩))⟩), rfl, ?_, ?_, by simp⟩
            · rw [hfin]
              apply hA.set ha
              · intro j hj; rw [bought_cash, ite_eq_right hj]
              · intro j hj; funext t; simp [bought_units, hj]
              · rw [bought_cash, ite_eq_left rfl, hi1, hcm]
              · intro t ht
                have := unitsAt_set a2 sleeve u1 hs t
                rw [← ha3] at this
                show unitsAt { a2 with units := a3 } t = _
                rw [this]
                by_cases hts : t = sleeve.val
                · subst hts
                  simp [bought_units, h2, hi']
                · simp [bought_units, hts, hux t ht]
            · rw [hfin]; simp

/-! ## Selling a sleeve, with every fault -/

/-- What `sell_sleeve` of `c` cents does to sleeve `s` of account `a` and what it pays: the units
that raise the cents (a `Range` fault if the worth or the count does not fit; the units stay as they
were), then, with the units gone, a `Range` fault if their worth does not fit. -/
def sellM (q : ℕ → ℕ) (a s c : ℕ) (m : MS) : MS × Option ℕ :=
  match soldV (m.units a s) c (q s) with
  | none => (m, none)
  | some n =>
    match worthV n (q s) with
    | none => (m.setUnits a s (m.units a s - n), none)
    | some p => ((m.setUnits a s (m.units a s - n)).addPay a s p, some p)

theorem sell_sleeve_gen (accounts : alloc.vec.Vec books.postings.Account)
    (a s : Usize) (c quote : U64) (m : MS) (q : ℕ → ℕ) (hq : quote.val = q s.val)
    (ha : a.val < accounts.val.length) (hs : s.val < 2) (hA : AccRep accounts.val m) :
    books.postings.sell_sleeve accounts a s c quote ⦃ p =>
      ∃ m1 r', sellM q a.val s.val c.val m = (m1, r') ∧
        AccRep p.2.val m1 ∧ p.2.val.length = accounts.val.length ∧
        m1.cash = m.cash ∧ m1.tk = m.tk ∧
        Corr p.1 r' (fun x y => x.val = y) ⦄ := by
  obtain ⟨x, hx, hcx, hux⟩ := accRep_get hA ha
  have hx' : accounts.val[a.val]? = some x := by rw [List.getElem?_eq_getElem ha, hx]
  apply WP.spec_mono (sell_sleeve_spec accounts a s c quote x hx' hs)
  rintro ⟨r, acc1⟩ ⟨after, h2, h3, h4, h5, h6, h7, h8⟩
  simp only at h2 h3 h4 h5 h6 h7 h8
  rw [hq] at h5 h6 h7
  have hu : unitsAt x s.val = m.units a.val s.val := hux s.val hs
  have hrep : ∀ m1 : MS, m1.cash = m.cash →
      (∀ j, j ≠ a.val → m1.units j = m.units j) → (∀ t, t < 2 → unitsAt after t = m1.units a.val t) →
      AccRep acc1.val m1 ∧ acc1.val.length = accounts.val.length := by
    intro m1 e1 e3 e4
    refine ⟨?_, by rw [h2]; simp⟩
    rw [h2]
    exact hA.set ha after (fun j _ => by rw [e1]) e3 (by rw [e1, ← hcx, h3]) e4
  rw [hu] at h5 h6 h7
  cases hsv : soldV (m.units a.val s.val) c.val (q s.val) with
  | none =>
    rw [hsv] at h6
    simp only [saleV, hsv, Option.bind_none, Option.map_none] at h7
    have h6' := h6 rfl
    obtain ⟨r1, r2⟩ := hrep m rfl (fun _ _ => rfl) (fun t ht => by
      by_cases hts : t = s.val
      · subst hts; exact h6'
      · rw [h4 t ht hts, hux t ht])
    refine ⟨m, none, by unfold sellM; simp [hsv], r1, r2, rfl, rfl, ?_, ?_⟩
    · intro y hy
      cases r with
      | Ok y' => simp [Ledger.cents] at h7
      | Err f => cases hy
    · intro f hf; exact ⟨h8 f hf, rfl⟩
  | some n =>
    rw [hsv] at h5
    have h5' := h5 n rfl
    have hm1u : ∀ (m1 : MS), m1.units = (m.setUnits a.val s.val (m.units a.val s.val - n)).units →
        ∀ t, t < 2 → unitsAt after t = m1.units a.val t := by
      intro m1 e t ht
      rw [e]
      by_cases hts : t = s.val
      · subst hts; simp [setUnits_units, h5']
      · simp [setUnits_units, hts, h4 t ht hts, hux t ht]
    have hm1o : ∀ (m1 : MS), m1.units = (m.setUnits a.val s.val (m.units a.val s.val - n)).units →
        ∀ j, j ≠ a.val → m1.units j = m.units j := by
      intro m1 e j hj
      rw [e]; funext t; simp [setUnits_units, hj]
    cases hwn : worthV n (q s.val) with
    | none =>
      obtain ⟨r1, r2⟩ := hrep (m.setUnits a.val s.val (m.units a.val s.val - n))
        (by simp) (hm1o _ rfl) (hm1u _ rfl)
      refine ⟨_, none, by unfold sellM; simp [hsv, hwn], r1, r2, by simp, by simp, ?_, ?_⟩
      · intro y hy
        cases r with
        | Ok y' => simp [saleV, hsv, hwn, Ledger.cents] at h7
        | Err f => cases hy
      · intro f hf; exact ⟨h8 f hf, rfl⟩
    | some p =>
      obtain ⟨r1, r2⟩ := hrep ((m.setUnits a.val s.val (m.units a.val s.val - n)).addPay a.val s.val p)
        (by simp) (hm1o _ (by simp)) (hm1u _ (by simp))
      refine ⟨_, some p, by unfold sellM; simp [hsv, hwn], r1, r2, by simp, by simp, ?_, ?_⟩
      · intro y hy
        cases r with
        | Ok y' =>
          simp [saleV, hsv, hwn, Ledger.cents] at h7
          injection hy with hy; subst hy
          exact ⟨p, rfl, h7⟩
        | Err f => cases hy
      · intro f hf; cases r with
        | Ok y' => cases hf
        | Err f' => simp [saleV, hsv, hwn, Ledger.cents] at h7

/-! ## One account's trades -/

/-- One iteration of the sales: sleeve `s` of account `a` is sold if the plan's entry is
negative (the cents are its size); the sale's pay joins the account's cash. The fault, if any, is
always `Range`; `none` goes on to the next sleeve. -/
def saleStep (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (a s : ℕ) (m : MS) : MS × Option books.postings.Fault :=
  if pl a s < 0 then
    match sellM q a s (-(pl a s)).toNat m with
    | (m1, none) => (m1, some .Range)
    | (m1, some p) =>
      match sumV (m1.cash a) p with
      | none => (m1, some .Range)
      | some cs => (m1.setCash a cs, none)
  else (m, none)

/-- The sales of sleeves `s`, `s + 1`, ... below two, with `n` the number left; the first fault
stops them. -/
def salesN (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (a : ℕ) : ℕ → ℕ → MS → MS × Option books.postings.Fault
  | 0, _, m => (m, none)
  | n + 1, s, m =>
    if s < 2 then
      match saleStep q pl a s m with
      | (m1, none) => salesN q pl a n (s + 1) m1
      | (m1, some f) => (m1, some f)
    else (m, none)

theorem accRep_cash_update {A : List books.postings.Account} {m : MS} (hA : AccRep A m) {a : ℕ}
    (ha : a < A.length) (x : books.postings.Account) (hx : A[a] = x) (v : U64) :
    AccRep (A.set a { x with cash := v }) (m.setCash a v.val) := by
  obtain ⟨x', hx', -, hux⟩ := accRep_get hA ha
  have : x' = x := by rw [← hx', hx]
  subst this
  apply hA.set ha
  · intro j hj; rw [setCash_cash, ite_eq_right hj]
  · intro j _; rfl
  · rw [setCash_cash, ite_eq_left rfl]
  · intro t ht; exact hux t ht

theorem trade_account_loop0_body_spec (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ s, s < 2 → plan.val[a.val]!.val[s]!.val = pl a.val s)
    (hap : a.val < plan.val.length)
    (accounts : alloc.vec.Vec books.postings.Account)
    (s : Usize) (m : MS) (ha : a.val < accounts.val.length)
    (hrep : AccRep accounts.val m) :
    books.postings.trade_account_loop0.body quote plan a accounts s ⦃ r =>
      match r with
      | .cont (acc1, s1) =>
          ∃ m1, s.val < 2 ∧ saleStep q pl a.val s.val m = (m1, none) ∧
            s1.val = s.val + 1 ∧ AccRep acc1.val m1 ∧ acc1.val.length = accounts.val.length
      | .done (acc1, f) =>
          ∃ m1, ((s.val < 2 ∧ ∃ g, saleStep q pl a.val s.val m = (m1, some g) ∧
              f = some g) ∨ (¬ s.val < 2 ∧ m1 = m ∧ f = none)) ∧
            AccRep acc1.val m1 ∧ acc1.val.length = accounts.val.length ⦄ := by
  unfold books.postings.trade_account_loop0.body
  split
  · rename_i hs
    have hs' : s.val < 2 := by simpa using hs
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step with alloc.vec.Vec.index_usize_spec plan a hap as ⟨a1, ha1⟩
    have hpl' := hpl s.val hs'
    step with Array.index_usize_spec a1 s (by simp; omega) as ⟨i, hi⟩
    have hpa : plan.val[a.val]! = a1 := by
      rw [ha1]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hap]
    have hi' : i.val = pl a.val s.val := by
      rw [← hpl', hpa, hi]
      have hl : s.val < a1.val.length := by simp; omega
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    split
    · rename_i hneg
      have hneg' : pl a.val s.val < 0 := by rw [← hi']; simpa using hneg
      step with Array.index_usize_spec a1 s (by simp; omega) as ⟨i1, hi1⟩
      have hi1' : i1.val = pl a.val s.val := by rw [← hi', hi1, hi]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨cents, hcents⟩
      have hc64 : cents.val = (-(pl a.val s.val)).toNat := by
        have := i1.hBounds
        have h2 : i2.val = i1.val := by scalar_tac
        have h3 : i3.val = -(pl a.val s.val) := by omega
        scalar_tac
      step with Array.index_usize_spec quote s (by simp; omega) as ⟨i4, hi4⟩
      have hi4' : i4.val = q s.val := by
        have hl : s.val < quote.val.length := by simp; omega
        rw [hi4]; have := hq s.val hs'
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl] using this
      apply WP.spec_bind (sell_sleeve_gen accounts a s cents i4 m q hi4' ha hs' hrep)
      rintro ⟨r, acc1⟩ ⟨m1, r', hm1, hA1, hlen1, hc1, hk1, hcr⟩
      rw [hc64] at hm1
      have ha1' : a.val < acc1.val.length := by rw [hlen1]; exact ha
      cases r with
      | Err f =>
        obtain ⟨hf, hr'⟩ := hcr.2 f rfl
        subst hf
        apply (WP.spec_ok _).mpr
        exact ⟨m1, Or.inl ⟨hs', .Range, by simp [saleStep, hneg', hm1, hr'], rfl⟩, hA1, hlen1⟩
      | Ok v =>
        obtain ⟨y, hy, hyv⟩ := hcr.1 v rfl
        apply WP.spec_bind (alloc.vec.Vec.index_usize_spec acc1 a ha1')
        intro a2 ha2
        obtain ⟨x, hx, hcx, hux⟩ := accRep_get hA1 ha1'
        rw [hx] at ha2
        subst ha2
        apply WP.spec_bind (sum_spec a2.cash v)
        rintro r1 ⟨hr1, hr1f⟩
        rw [hcx, hyv] at hr1
        cases r1 with
        | Err f =>
          have hf := hr1f f rfl
          subst hf
          dsimp only
          apply (WP.spec_ok _).mpr
          simp only [Ledger.cents] at hr1
          exact ⟨m1, Or.inl ⟨hs', .Range, by simp [saleStep, hneg', hm1, hy, ← hr1], rfl⟩,
            hA1, hlen1⟩
        | Ok v1 =>
          simp only [Ledger.cents] at hr1
          dsimp only
          apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec acc1 a ha1')
          rintro ⟨a3, back⟩ ⟨ha3, hback⟩
          have ha3' : a3 = a2 := by rw [ha3]; exact hx
          subst ha3'
          have hset : (back { cash := v1, units := a3.units }).val =
              acc1.val.set a.val { a3 with cash := v1 } := by
            rw [hback]; simp [alloc.vec.Vec.set_val_eq]
          have hA2 := accRep_cash_update hA1 ha1' a3 hx v1
          have hlen2 : (back { cash := v1, units := a3.units }).val.length = accounts.val.length := by
            rw [hset]; simp [hlen1]
          step as ⟨s1, hs1⟩
          refine ⟨m1.setCash a.val v1.val, hs', ?_, by simp [hs1], ?_, hlen2⟩
          · simp [saleStep, hneg', hm1, hy, ← hr1]
          · rw [hset]; exact hA2
    · rename_i hneg
      have hneg' : ¬ pl a.val s.val < 0 := by rw [← hi']; simpa using hneg
      step as ⟨s1, hs1⟩
      refine ⟨m, hs', by simp [saleStep, hneg'], by simp [hs1], hrep⟩
  · rename_i hs
    have hs' : ¬ s.val < 2 := by simpa using hs
    apply (WP.spec_ok _).mpr
    exact ⟨m, Or.inr ⟨hs', rfl, rfl⟩, hrep, rfl⟩

theorem trade_account_loop0_spec (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ s, s < 2 → plan.val[a.val]!.val[s]!.val = pl a.val s)
    (hap : a.val < plan.val.length) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (s : Usize) (m : MS),
      2 - s.val = n → a.val < accounts.val.length → AccRep accounts.val m →
      books.postings.trade_account_loop0 accounts quote plan a s ⦃ res =>
        ∃ m1, salesN q pl a.val n s.val m = (m1, res.2) ∧
          AccRep res.1.val m1 ∧ res.1.val.length = accounts.val.length ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts s m hn ha hrep
    unfold books.postings.trade_account_loop0
    rw [loop]
    apply WP.spec_bind (trade_account_loop0_body_spec quote plan a q pl hq hpl hap accounts s m ha hrep)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, s1⟩ := x
      obtain ⟨m1, hs, hst, hs1, hrep1, hlen1⟩ := hr
      have ha1 : a.val < acc1.val.length := by rw [hlen1]; exact ha
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) acc1 s1 m1 (by omega) ha1 hrep1)
      rintro res ⟨m2, hm, hrep2, hlen2⟩
      refine ⟨m2, ?_, hrep2, by rw [hlen2, hlen1]⟩
      rw [salesN, ite_eq_left hs, hst]; dsimp only; rw [← hs1]; exact hm
    | done y =>
      obtain ⟨acc1, f⟩ := y
      obtain ⟨m1, hd, hrep1, hlen1⟩ := hr
      dsimp only
      apply (WP.spec_ok _).mpr
      refine ⟨m1, ?_, hrep1, hlen1⟩
      rcases hd with ⟨hs, g, hst, rfl⟩ | ⟨hs, rfl, rfl⟩
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [salesN, ite_eq_left hs, hst]
      · have : n = 0 := by omega
        subst this; rfl

/-! ## Purchases -/

/-- One iteration of the purchases: sleeve `s` of account `a` is bought if the plan's entry is
positive, for the entry's cents or the account's cash at that moment, whichever is less. -/
def buyStepR (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (a s : ℕ) (m m' : MS)
    (f : Option books.postings.Fault) : Prop :=
  if 0 < pl a s then BuyR q a s (min (pl a s).toNat (m.cash a)) m m' f
  else m' = m ∧ f = none

/-- The purchases of sleeves `s`, `s + 1`, ... below two, with `n` the number left; the first
fault stops them. -/
def purchN (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (a : ℕ) :
    ℕ → ℕ → MS → MS → Option books.postings.Fault → Prop
  | 0, _, m, m', f => m' = m ∧ f = none
  | n + 1, s, m, m', f =>
    if s < 2 then
      ∃ m1 g, buyStepR q pl a s m m1 g ∧
        match g with
        | none => purchN q pl a n (s + 1) m1 m' f
        | some g' => m' = m1 ∧ f = some g'
    else m' = m ∧ f = none

theorem trade_account_loop1_body_spec (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ s, s < 2 → plan.val[a.val]!.val[s]!.val = pl a.val s)
    (hap : a.val < plan.val.length)
    (accounts : alloc.vec.Vec books.postings.Account)
    (s : Usize) (m : MS) (ha : a.val < accounts.val.length)
    (hrep : AccRep accounts.val m) :
    books.postings.trade_account_loop1.body quote plan a accounts s ⦃ r =>
      match r with
      | .cont (acc1, s1) =>
          ∃ m1, s.val < 2 ∧ buyStepR q pl a.val s.val m m1 none ∧
            s1.val = s.val + 1 ∧ AccRep acc1.val m1 ∧
            acc1.val.length = accounts.val.length ∧ m1.pay = m.pay
      | .done (acc1, f) =>
          ∃ m1, ((s.val < 2 ∧ ∃ g, buyStepR q pl a.val s.val m m1 (some g) ∧
              f = some g) ∨ (¬ s.val < 2 ∧ m1 = m ∧ f = none)) ∧
            AccRep acc1.val m1 ∧ acc1.val.length = accounts.val.length ∧ m1.pay = m.pay ⦄ := by
  unfold books.postings.trade_account_loop1.body
  split
  · rename_i hs
    have hs' : s.val < 2 := by simpa using hs
    simp only [alloc.vec.Vec.index_slice_index]
    step with alloc.vec.Vec.index_usize_spec plan a hap as ⟨a1, ha1⟩
    have hpl' := hpl s.val hs'
    step with Array.index_usize_spec a1 s (by simp; omega) as ⟨i, hi⟩
    have hpa : plan.val[a.val]! = a1 := by
      rw [ha1]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hap]
    have hi' : i.val = pl a.val s.val := by
      rw [← hpl', hpa, hi]
      have hl : s.val < a1.val.length := by simp; omega
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    split
    · rename_i hpos
      have hpos' : 0 < pl a.val s.val := by rw [← hi']; simpa using hpos
      step with Array.index_usize_spec a1 s (by simp; omega) as ⟨i1, hi1⟩
      have hi1' : i1.val = pl a.val s.val := by rw [← hi', hi1, hi]
      step as ⟨planned, hplanned⟩
      have hpv : planned.val = (pl a.val s.val).toNat := by
        have := i1.hBounds
        scalar_tac
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec accounts a ha)
      intro a2 ha2
      obtain ⟨x, hx, hcx, hux⟩ := accRep_get hrep ha
      have ha2x : a2 = x := by rw [ha2]; exact hx
      subst ha2x
      obtain ⟨cents, hcv, hceq⟩ : ∃ cents : U64, cents.val = min (pl a.val s.val).toNat (m.cash a.val) ∧
          (if planned < a2.cash then Result.ok planned else Result.ok a2.cash) = Result.ok cents := by
        by_cases hlt : planned < a2.cash
        · refine ⟨planned, ?_, by simp [hlt]⟩
          have : planned.val < a2.cash.val := (UScalar.lt_equiv _ _).1 hlt
          rw [hpv] at this ⊢; rw [← hcx]; omega
        · refine ⟨a2.cash, ?_, by simp [hlt]⟩
          have : ¬ planned.val < a2.cash.val := fun h => hlt ((UScalar.lt_equiv _ _).2 h)
          rw [hpv] at this; rw [hcx]; omega
      rw [hceq]
      simp only [bind_ok]
      have hl : s.val < quote.val.length := by simp; omega
      apply WP.spec_bind (Array.index_usize_spec quote s hl)
      intro i2 hi2
      have hi2' : i2.val = q s.val := by
        rw [hi2]; have := hq s.val hs'
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl] using this
      apply WP.spec_bind (buy_sleeve_spec accounts a s cents i2 m q hi2' ha hs' hrep)
      rintro ⟨r, acc1⟩ ⟨m1, g, hbuy, hr, hA1, hlen1, hp1⟩
      have hbuy' : BuyR q a.val s.val (min (pl a.val s.val).toNat (m.cash a.val)) m m1 g := by
        rw [← hcv]; exact hbuy
      have hstep : buyStepR q pl a.val s.val m m1 g := by
        unfold buyStepR; rw [ite_eq_left hpos']; exact hbuy'
      cases g with
      | some g' =>
        subst hr
        apply (WP.spec_ok _).mpr
        exact ⟨m1, Or.inl ⟨hs', g', hstep, rfl⟩, hA1, hlen1, hp1⟩
      | none =>
        subst hr
        simp only [FRes]
        step as ⟨s1, hs1⟩
        exact ⟨m1, hs', hstep, by simp [hs1], hA1, hlen1, hp1⟩
    · rename_i hpos
      have hpos' : ¬ 0 < pl a.val s.val := by rw [← hi']; simpa using hpos
      step as ⟨s1, hs1⟩
      refine ⟨m, hs', by simp [buyStepR, hpos'], by simp [hs1], hrep, rfl⟩
  · rename_i hs
    have hs' : ¬ s.val < 2 := by simpa using hs
    apply (WP.spec_ok _).mpr
    exact ⟨m, Or.inr ⟨hs', rfl, rfl⟩, hrep, rfl, rfl⟩

theorem trade_account_loop1_spec (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ s, s < 2 → plan.val[a.val]!.val[s]!.val = pl a.val s)
    (hap : a.val < plan.val.length) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (s : Usize) (m : MS),
      2 - s.val = n → a.val < accounts.val.length → AccRep accounts.val m →
      books.postings.trade_account_loop1 accounts quote plan a s ⦃ res =>
        ∃ m1, purchN q pl a.val n s.val m m1 res.2 ∧
          AccRep res.1.val m1 ∧ res.1.val.length = accounts.val.length ∧ m1.pay = m.pay ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts s m hn ha hrep
    unfold books.postings.trade_account_loop1
    rw [loop]
    apply WP.spec_bind (trade_account_loop1_body_spec quote plan a q pl hq hpl hap accounts s m ha hrep)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, s1⟩ := x
      obtain ⟨m1, hs, hst, hs1, hrep1, hlen1, hp1⟩ := hr
      have ha1 : a.val < acc1.val.length := by rw [hlen1]; exact ha
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) acc1 s1 m1 (by omega) ha1 hrep1)
      rintro res ⟨m2, hm, hrep2, hlen2, hp2⟩
      refine ⟨m2, ?_, hrep2, by rw [hlen2, hlen1], by rw [hp2, hp1]⟩
      rw [purchN, ite_eq_left hs]
      refine ⟨m1, none, hst, ?_⟩
      rw [← hs1]; exact hm
    | done y =>
      obtain ⟨acc1, f⟩ := y
      obtain ⟨m1, hd, hrep1, hlen1, hp1⟩ := hr
      apply (WP.spec_ok _).mpr
      refine ⟨m1, ?_, hrep1, hlen1, hp1⟩
      rcases hd with ⟨hs, g, hst, rfl⟩ | ⟨hs, rfl, rfl⟩
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [purchN, ite_eq_left hs]
        exact ⟨m1, some g, hst, rfl, rfl⟩
      · have : n = 0 := by omega
        subst this; exact ⟨rfl, rfl⟩

/-- One account's trades: the sales, and if none faulted the purchases. -/
def tradeAccR (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (a : ℕ) (m m' : MS)
    (f : Option books.postings.Fault) : Prop :=
  match salesN q pl a 2 0 m with
  | (m1, some g) => m' = m1 ∧ f = some g
  | (m1, none) => purchN q pl a 2 0 m1 m' f

theorem trade_account_spec (accounts : alloc.vec.Vec books.postings.Account)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize)
    (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (m : MS)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ s, s < 2 → plan.val[a.val]!.val[s]!.val = pl a.val s)
    (hap : a.val < plan.val.length) (ha : a.val < accounts.val.length)
    (hrep : AccRep accounts.val m) :
    books.postings.trade_account accounts quote plan a ⦃ p =>
      ∃ m1 f, tradeAccR q pl a.val m m1 f ∧ p.1 = FRes f ∧
        AccRep p.2.val m1 ∧ p.2.val.length = accounts.val.length ⦄ := by
  unfold books.postings.trade_account
  apply WP.spec_bind (trade_account_loop0_spec quote plan a q pl hq hpl hap (2 - 0#usize.val)
    accounts 0#usize m rfl ha hrep)
  rintro ⟨acc1, fault⟩ ⟨m1, hm, hrep1, hlen1⟩
  have ha1 : a.val < acc1.val.length := by rw [hlen1]; exact ha
  cases fault with
  | none =>
    simp only at hm
    apply WP.spec_bind (trade_account_loop1_spec quote plan a q pl hq hpl hap (2 - 0#usize.val)
      acc1 0#usize m1 rfl ha1 hrep1)
    rintro ⟨acc2, fault1⟩ ⟨m2, hm2, hrep2, hlen2, -⟩
    simp only at hm2 hrep2 hlen2
    cases fault1 with
    | none =>
      apply (WP.spec_ok _).mpr
      exact ⟨m2, none, by unfold tradeAccR; simp only [show (0#usize).val = 0 from rfl] at hm hm2; rw [hm]; exact hm2,
        rfl, hrep2, by rw [hlen2, hlen1]⟩
    | some f =>
      apply (WP.spec_ok _).mpr
      exact ⟨m2, some f, by unfold tradeAccR; simp only [show (0#usize).val = 0 from rfl] at hm hm2; rw [hm]; exact hm2,
        rfl, hrep2, by rw [hlen2, hlen1]⟩
  | some f =>
    simp only at hm
    apply (WP.spec_ok _).mpr
    exact ⟨m1, some f, by unfold tradeAccR; simp only [show (0#usize).val = 0 from rfl] at hm; rw [hm]; exact ⟨rfl, rfl⟩,
      rfl, hrep1, hlen1⟩

/-! ## The trades of all accounts -/

/-- The trades of accounts `a`, `a + 1`, ... of the plan, `n` of them left, in index order; the
first fault stops them. -/
def tradeFrom (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) :
    ℕ → ℕ → MS → MS → Option books.postings.Fault → Prop
  | 0, _, m, m', f => m' = m ∧ f = none
  | n + 1, a, m, m', f =>
    ∃ m1 g, tradeAccR q pl a m m1 g ∧
      match g with
      | none => tradeFrom q pl n (a + 1) m1 m' f
      | some g' => m' = m1 ∧ f = some g'

theorem trade_loop_body_spec (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ a s, a < plan.val.length → s < 2 → plan.val[a]!.val[s]!.val = pl a s)
    (accounts : alloc.vec.Vec books.postings.Account)
    (a : Usize) (m : MS) (hle : plan.val.length ≤ accounts.val.length)
    (hrep : AccRep accounts.val m) :
    books.postings.trade_loop.body quote plan accounts a ⦃ r =>
      match r with
      | .cont (acc1, a1) =>
          ∃ m1, a.val < plan.val.length ∧ tradeAccR q pl a.val m m1 none ∧
            a1.val = a.val + 1 ∧ AccRep acc1.val m1 ∧ acc1.val.length = accounts.val.length
      | .done (acc1, f) =>
          ∃ m1, ((a.val < plan.val.length ∧ ∃ g, tradeAccR q pl a.val m m1 (some g) ∧
              f = some g) ∨ (¬ a.val < plan.val.length ∧ m1 = m ∧ f = none)) ∧
            AccRep acc1.val m1 ∧ acc1.val.length = accounts.val.length ⦄ := by
  unfold books.postings.trade_loop.body
  simp only [alloc.vec.Vec.len]
  split
  · rename_i hlt
    have hlt' : a.val < plan.val.length := by simpa [alloc.vec.Vec.len] using hlt
    apply WP.spec_bind (trade_account_spec accounts quote plan a q pl m hq
      (fun s hs => hpl a.val s hlt' hs) hlt' (by omega) hrep)
    rintro ⟨r, acc1⟩ ⟨m1, f, hm, hr, hrep1, hlen1⟩
    cases f with
    | none =>
      simp only [FRes] at hr
      subst hr
      step as ⟨a1, ha1⟩
      exact ⟨m1, hlt', hm, by simp [ha1], hrep1, hlen1⟩
    | some g =>
      simp only [FRes] at hr
      subst hr
      apply (WP.spec_ok _).mpr
      exact ⟨m1, Or.inl ⟨hlt', g, hm, rfl⟩, hrep1, hlen1⟩
  · rename_i hlt
    have hlt' : ¬ a.val < plan.val.length := by simpa [alloc.vec.Vec.len] using hlt
    apply (WP.spec_ok _).mpr
    exact ⟨m, Or.inr ⟨hlt', rfl, rfl⟩, hrep, rfl⟩

theorem trade_loop_spec (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ a s, a < plan.val.length → s < 2 → plan.val[a]!.val[s]!.val = pl a s)
    (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (a : Usize) (m : MS),
      plan.val.length - a.val = n → plan.val.length ≤ accounts.val.length →
      AccRep accounts.val m →
      books.postings.trade_loop accounts quote plan a ⦃ res =>
        ∃ m1, tradeFrom q pl n a.val m m1 res.2 ∧
          AccRep res.1.val m1 ∧ res.1.val.length = accounts.val.length ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts a m hn hle hrep
    unfold books.postings.trade_loop
    rw [loop]
    apply WP.spec_bind (trade_loop_body_spec quote plan q pl hq hpl accounts a m hle hrep)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, a1⟩ := x
      obtain ⟨m1, hlt, hst, ha1, hrep1, hlen1⟩ := hr
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) acc1 a1 m1 (by omega) (by rw [hlen1]; exact hle) hrep1)
      rintro res ⟨m2, hm, hrep2, hlen2⟩
      refine ⟨m2, ?_, hrep2, by rw [hlen2, hlen1]⟩
      refine ⟨m1, none, hst, ?_⟩
      rw [← ha1]; exact hm
    | done y =>
      obtain ⟨acc1, f⟩ := y
      obtain ⟨m1, hd, hrep1, hlen1⟩ := hr
      apply (WP.spec_ok _).mpr
      refine ⟨m1, ?_, hrep1, hlen1⟩
      rcases hd with ⟨hlt, g, hst, rfl⟩ | ⟨hlt, rfl, rfl⟩
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        exact ⟨m1, some g, hst, rfl, rfl⟩
      · have : n = 0 := by omega
        subst this; exact ⟨rfl, rfl⟩

/-- The trades of a plan (`trade`): the accounts' trades in index order; the first fault stops
them and what was done stands. `hle` is what the Rust needs, the plan not longer than the
accounts. -/
theorem trade_spec (accounts : alloc.vec.Vec books.postings.Account)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize))
    (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (m : MS)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ a s, a < plan.val.length → s < 2 → plan.val[a]!.val[s]!.val = pl a s)
    (hle : plan.val.length ≤ accounts.val.length) (hA : AccRep accounts.val m) :
    books.postings.trade accounts quote plan ⦃ p =>
      ∃ m1 f, tradeFrom q pl plan.val.length 0 m m1 f ∧ p.1 = FRes f ∧
        AccRep p.2.val m1 ∧ p.2.val.length = accounts.val.length ⦄ := by
  unfold books.postings.trade
  apply WP.spec_bind (trade_loop_spec quote plan q pl hq hpl plan.val.length accounts
    0#usize m (by simp) hle hA)
  rintro ⟨acc1, fault⟩ ⟨m1, hm, hA1, hlen1⟩
  simp only at hm hA1 hlen1
  cases fault with
  | none =>
    apply (WP.spec_ok _).mpr
    exact ⟨m1, none, by simpa using hm, rfl, hA1, hlen1⟩
  | some f =>
    apply (WP.spec_ok _).mpr
    exact ⟨m1, some f, by simpa using hm, rfl, hA1, hlen1⟩

/-! ## What the trades do, step by step -/

/-- What a sale of the sleeve leaves, when it pays: some units no more than were held went for
`p`, their worth. -/
theorem sellM_some {q : ℕ → ℕ} {a s c : ℕ} {m m' : MS} {p : ℕ}
    (h : sellM q a s c m = (m', some p)) :
    ∃ n, n ≤ m.units a s ∧ worthV n (q s) = some p ∧
      m' = (m.setUnits a s (m.units a s - n)).addPay a s p := by
  unfold sellM at h
  cases hsv : soldV (m.units a s) c (q s) with
  | none => simp only [hsv] at h; simp at h
  | some n =>
    cases hw : worthV n (q s) with
    | none => simp only [hsv, hw] at h; simp at h
    | some p' =>
      simp only [hsv, hw] at h
      injection h with h1 h2
      injection h2 with h2
      subst h2
      refine ⟨n, ?_, hw, h1.symm⟩
      unfold soldV at hsv
      cases hv : worthV (m.units a s) (q s) with
      | none => rw [hv] at hsv; simp at hsv
      | some v => rw [hv] at hsv; exact unitsSoldV_le hsv

/-- What one sleeve's step leaves of the units held: nothing, or a sale of no more than were
held, paid their worth, or a purchase of the units that its cents buy. -/
def SleeveEff (qs h h' p c : ℕ) : Prop :=
  (h' = h ∧ p = 0 ∧ c = 0) ∨ (h' ≤ h ∧ worthV (h - h') qs = some p ∧ c = 0) ∨
    (h < h' ∧ p = 0 ∧ 0 < c ∧ unitsForV c qs = some (h' - h))

/-- A step on sleeve `s` of account `a`, that was paid `p` for a sale and spent `c` on a purchase:
the account's cash, the payments, the row of what was spent, and what stays. -/
structure Eff (a s : ℕ) (m m1 : MS) (p c : ℕ) : Prop where
  cash : ∀ j, m1.cash j = if j = a then m.cash a + p - c else m.cash j
  fit : c ≤ m.cash a + p
  pay : ∀ j t, m1.pay j t = if j = a ∧ t = s then m.pay j t + p else m.pay j t
  tk : ∀ j, m1.tk j = if j = a then (if s = 0 then ((m.tk a).1 + c, (m.tk a).2)
    else ((m.tk a).1, (m.tk a).2 + c)) else m.tk j
  held : ∀ j t, ¬ (j = a ∧ t = s) → m1.units j t = m.units j t
  units : ∀ j, j ≠ a → m1.units j = m.units j

theorem Eff.refl (a s : ℕ) (m : MS) : Eff a s m m 0 0 where
  cash j := by split <;> simp_all
  fit := by omega
  pay j t := by split <;> simp_all
  tk j := by split <;> simp_all
  held _ _ _ := rfl
  units _ _ := rfl

theorem saleStep_eff {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a s : ℕ} {m m1 : MS}
    (h : saleStep q pl a s m = (m1, none)) :
    (¬ pl a s < 0 ∧ m1 = m) ∨ (pl a s < 0 ∧ ∃ p, Eff a s m m1 p 0 ∧
      SleeveEff (q s) (m.units a s) (m1.units a s) p 0) := by
  unfold saleStep at h
  by_cases hneg : pl a s < 0
  · rw [ite_eq_left hneg] at h
    right
    refine ⟨hneg, ?_⟩
    generalize hr : sellM q a s (-(pl a s)).toNat m = r at h
    obtain ⟨m', r'⟩ := r
    cases r' with
    | none => simp at h
    | some p =>
      obtain ⟨n, hn, hpay, hm'⟩ := sellM_some hr
      dsimp only at h
      cases hsum : sumV (m'.cash a) p with
      | none => simp [hsum] at h
      | some cs =>
        obtain ⟨hcs, -⟩ := sumV_some hsum
        simp only [hsum] at h
        have hc' : m'.cash = m.cash := by rw [hm']; simp
        have hcs' : cs = m.cash a + p := by rw [hcs, hc']
        subst hm'
        have hsl : SleeveEff (q s) (m.units a s) (m.units a s - n) p 0 :=
          Or.inr (Or.inl ⟨Nat.sub_le _ _, by rwa [Nat.sub_sub_self hn], rfl⟩)
        injection h with h1
        subst h1
        refine ⟨p, ⟨?_, by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro j; simp only [setCash_cash, hcs']; simp [MS.addPay]
        · intro j t'; simp [MS.addPay, MS.setCash]
        · intro j; by_cases hj : j = a <;> simp [hj, MS.addPay, MS.setCash]
        · intro j t' hjt; simp [setUnits_units, hjt]
        · intro j hj; funext t'; simp [setUnits_units, hj]
        · simpa [setUnits_units] using hsl
  · rw [ite_eq_right hneg] at h
    left
    exact ⟨hneg, by injection h with h; exact h.symm⟩

/-- A purchase's own effect. -/
structure EffB (a s : ℕ) (m m1 : MS) (c : ℕ) : Prop where
  cash : ∀ j, m1.cash j = if j = a then m.cash a - c else m.cash j
  fit : c ≤ m.cash a
  pay : m1.pay = m.pay
  tk : ∀ j, m1.tk j = if j = a then (if s = 0 then ((m.tk a).1 + c, (m.tk a).2)
    else ((m.tk a).1, (m.tk a).2 + c)) else m.tk j
  held : ∀ j t, ¬ (j = a ∧ t = s) → m1.units j t = m.units j t
  units : ∀ j, j ≠ a → m1.units j = m.units j

theorem EffB.eff {a s : ℕ} {m m1 : MS} {c : ℕ} (h : EffB a s m m1 c) : Eff a s m m1 0 c where
  cash j := by rw [h.cash]; simp
  fit := by have := h.fit; omega
  pay j t := by rw [h.pay]; simp
  tk := h.tk
  held := h.held
  units := h.units

theorem EffB.refl (a s : ℕ) (m : MS) : EffB a s m m 0 where
  cash j := by split <;> simp_all
  fit := by omega
  pay := rfl
  tk j := by split <;> simp_all
  held _ _ _ := rfl
  units _ _ := rfl

theorem bought_effB {a s : ℕ} {m : MS} {c u : ℕ} (hc : c ≤ m.cash a) :
    EffB a s m (m.bought a s c u) c where
  cash j := by simp [bought_cash]
  fit := hc
  pay := by simp
  tk j := by
    by_cases hj : j = a <;> by_cases hs : s = 0 <;> simp [MS.bought, MS.addSpent, hj, hs]
  held j t hjt := by simp [bought_units, hjt]
  units j hj := by funext t; simp [bought_units, hj]

theorem buyStep_eff {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a s : ℕ} {m m1 : MS}
    (h : buyStepR q pl a s m m1 none) :
    (¬ 0 < pl a s ∧ m1 = m) ∨ (0 < pl a s ∧ ∃ c, Eff a s m m1 0 c ∧ c ≤ (pl a s).toNat ∧
      (c < (pl a s).toNat → c = m.cash a) ∧
      SleeveEff (q s) (m.units a s) (m1.units a s) 0 c ∧
      m.units a s ≤ m1.units a s) := by
  unfold buyStepR at h
  by_cases hpos : 0 < pl a s
  · rw [ite_eq_left hpos] at h
    right
    refine ⟨hpos, ?_⟩
    generalize hcc : min (pl a s).toNat (m.cash a) = c at h
    have hcle : c ≤ (pl a s).toNat := by rw [← hcc]; exact Nat.min_le_left _ _
    have hcex : c < (pl a s).toNat → c = m.cash a := by
      intro hlt; rw [← hcc] at hlt ⊢; omega
    rcases h with ⟨hz, rfl, -⟩ | ⟨-, -, -, hf⟩ |
        ⟨hz, hle, ⟨hn, -, hf⟩ | ⟨hn, -, hf⟩ | ⟨u, hu, hu0, htop, -, hf⟩ | ⟨u, hu, hu0, hfit, rfl, -⟩⟩
    · subst hz
      exact ⟨0, (EffB.refl _ _ _).eff, hcle, hcex, Or.inl ⟨rfl, rfl, rfl⟩, le_rfl⟩
    · cases hf
    · cases hf
    · cases hf
    · cases hf
    · refine ⟨c, (bought_effB hle).eff, hcle, hcex, Or.inr (Or.inr ⟨?_, rfl, Nat.pos_of_ne_zero hz, ?_⟩), ?_⟩
      · simpa [bought_units] using hu0
      · simpa [bought_units] using hu
      · simp [bought_units]
  · rw [ite_eq_right hpos] at h
    left
    exact ⟨hpos, h.1⟩

theorem saleStep_eff' {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a s : ℕ} {m m1 : MS}
    (h : saleStep q pl a s m = (m1, none)) :
    ∃ p, Eff a s m m1 p 0 ∧
      SleeveEff (q s) (m.units a s) (m1.units a s) p 0 ∧
      (¬ pl a s < 0 → p = 0 ∧ m1 = m) := by
  rcases saleStep_eff h with ⟨hn, rfl⟩ | ⟨hn, p, hE, hS⟩
  · exact ⟨0, Eff.refl _ _ _, Or.inl ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨p, hE, hS, fun h' => absurd hn h'⟩

theorem buyStep_eff' {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a s : ℕ} {m m1 : MS}
    (h : buyStepR q pl a s m m1 none) :
    ∃ c, Eff a s m m1 0 c ∧
      SleeveEff (q s) (m.units a s) (m1.units a s) 0 c ∧
      c ≤ (pl a s).toNat ∧ (c < (pl a s).toNat → c = m.cash a) ∧
      (¬ 0 < pl a s → c = 0 ∧ m1 = m) ∧ m.units a s ≤ m1.units a s := by
  rcases buyStep_eff h with ⟨hn, rfl⟩ | ⟨hn, c, hE, hc1, hc2, hS, hM⟩
  · exact ⟨0, Eff.refl _ _ _, Or.inl ⟨rfl, rfl, rfl⟩, Nat.zero_le _, fun h => absurd h (by omega),
      fun _ => ⟨rfl, rfl⟩, le_rfl⟩
  · exact ⟨c, hE, hS, hc1, hc2, fun h' => absurd hn h', hM⟩

/-- Everything one account's trades (with no fault) did, as numbers: what the sale of each
sleeve paid (`p0`, `p1`), what the purchase of each spent (`c0`, `c1`). -/
def AccEff (a : ℕ) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (m m' : MS) : Prop :=
  ∃ p0 p1 c0 c1 : ℕ,
    (∀ j, m'.cash j = if j = a then m.cash a + (p0 + p1) - (c0 + c1) else m.cash j) ∧
    c0 + c1 ≤ m.cash a + (p0 + p1) ∧
    (∀ j t, m'.pay j t = if j = a then m.pay j t + (if t = 0 then p0 else if t = 1 then p1 else 0)
      else m.pay j t) ∧
    (∀ j, m'.tk j = if j = a then ((m.tk a).1 + c0, (m.tk a).2 + c1) else m.tk j) ∧
    (∀ j, j ≠ a → m'.units j = m.units j) ∧
    (∀ s, s < 2 →
      SleeveEff (q s) (m.units a s) (m'.units a s)
        (if s = 0 then p0 else p1) (if s = 0 then c0 else c1) ∧
      (0 ≤ pl a s → (if s = 0 then p0 else p1) = 0 ∧ m.units a s ≤ m'.units a s) ∧
      (pl a s ≤ 0 → (if s = 0 then c0 else c1) = 0) ∧
      (if s = 0 then c0 else c1) ≤ (pl a s).toNat ∧
      ((if s = 0 then c0 else c1) < (pl a s).toNat → m'.cash a = 0))

theorem salesN_two {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a : ℕ} {m m' : MS}
    (h : salesN q pl a 2 0 m = (m', none)) :
    ∃ mA, saleStep q pl a 0 m = (mA, none) ∧ saleStep q pl a 1 mA = (m', none) := by
  simp only [salesN, show (0 : ℕ) < 2 from by omega, show (1 : ℕ) < 2 from by omega, ite_true] at h
  generalize hsa : saleStep q pl a 0 m = r at h
  obtain ⟨mA, f⟩ := r
  cases f with
  | some g => simp at h
  | none =>
    refine ⟨mA, rfl, ?_⟩
    dsimp only at h
    generalize hsb : saleStep q pl a 1 mA = r2 at h
    obtain ⟨mB, f2⟩ := r2
    cases f2 with
    | some g => simp at h
    | none =>
      dsimp only at h
      simp at h
      rw [← h]

theorem purchN_two {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a : ℕ} {m m' : MS}
    (h : purchN q pl a 2 0 m m' none) :
    ∃ mC, buyStepR q pl a 0 m mC none ∧ buyStepR q pl a 1 mC m' none := by
  simp only [purchN, show (0 : ℕ) < 2 from by omega, show (1 : ℕ) < 2 from by omega, ite_true] at h
  obtain ⟨mC, g, hb, h⟩ := h
  cases g with
  | some g' => simp at h
  | none =>
    refine ⟨mC, hb, ?_⟩
    dsimp only at h
    obtain ⟨mD, g2, hb2, h2⟩ := h
    cases g2 with
    | some g' => simp at h2
    | none =>
      dsimp only at h2
      simp at h2
      rw [h2]; exact hb2

theorem tradeAcc_eff {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a : ℕ} {m m' : MS}
    (h : tradeAccR q pl a m m' none) : AccEff a q pl m m' := by
  unfold tradeAccR at h
  generalize hsl : salesN q pl a 2 0 m = r at h
  obtain ⟨mB, f⟩ := r
  cases f with
  | some g => simp at h
  | none =>
    dsimp only at h
    obtain ⟨mA, hs0, hs1⟩ := salesN_two hsl
    obtain ⟨mC, hb0, hb1⟩ := purchN_two h
    obtain ⟨p0, E0, S0, g0⟩ := saleStep_eff' hs0
    obtain ⟨p1, E1, S1, g1⟩ := saleStep_eff' hs1
    obtain ⟨c0, E2, S2, k2, x2, z2, M2⟩ := buyStep_eff' hb0
    obtain ⟨c1, E3, S3, k3, x3, z3, M3⟩ := buyStep_eff' hb1
    have f2 := E2.fit
    have f3 := E3.fit
    simp only [E1.cash, E0.cash] at f2
    have cA : mA.cash a = m.cash a + p0 := by simp [E0.cash]
    have cB : mB.cash a = m.cash a + p0 + p1 := by simp [E1.cash, cA]
    have cC : mC.cash a = m.cash a + p0 + p1 - c0 := by simp [E2.cash, cB]
    have cD : m'.cash a = m.cash a + p0 + p1 - c0 - c1 := by simp [E3.cash, cC]
    have f3' : c1 ≤ m.cash a + p0 + p1 - c0 := by rw [← cC]; simpa using E3.fit
    have f2' : c0 ≤ m.cash a + p0 + p1 := by rw [← cB]; simpa using E2.fit
    refine ⟨p0, p1, c0, c1, ?_, by omega, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = a
      · subst hj; rw [cD]; simp; omega
      · simp [E3.cash, E2.cash, E1.cash, E0.cash, hj]
    · intro j t
      by_cases hj : j = a <;> by_cases ht0 : t = 0 <;> by_cases ht1 : t = 1 <;>
        simp [E3.pay, E2.pay, E1.pay, E0.pay, hj, ht0, ht1]
    · intro j
      by_cases hj : j = a
      · subst hj; simp [E3.tk, E2.tk, E1.tk, E0.tk]
      · simp [E3.tk, E2.tk, E1.tk, E0.tk, hj]
    · intro j hj
      rw [E3.units j hj, E2.units j hj, E1.units j hj, E0.units j hj]
    · intro s hs
      have hcase : s = 0 ∨ s = 1 := by omega
      rcases hcase with rfl | rfl
      · have hh : m'.units a 0 = mC.units a 0 := E3.held a 0 (by simp)
        have hh2 : mB.units a 0 = mA.units a 0 := E1.held a 0 (by simp)
        simp only [↓reduceIte]
        rcases lt_trichotomy (pl a 0) 0 with hl | hl | hl
        · obtain ⟨hc0, hCB⟩ := z2 (by omega)
          subst hCB hc0
          refine ⟨?_, fun h => by omega, fun _ => rfl, k2, fun hlt => by omega⟩
          rw [hh, hh2]; exact S0
        · obtain ⟨hp0, hAm⟩ := g0 (by omega)
          subst hAm
          obtain ⟨hc0, hCB⟩ := z2 (by omega)
          subst hCB hp0 hc0
          refine ⟨?_, fun _ => ⟨rfl, le_of_eq (by rw [hh, hh2])⟩, fun _ => rfl, k2, fun hlt => by omega⟩
          rw [hh, hh2]; exact Or.inl ⟨rfl, rfl, rfl⟩
        · obtain ⟨hp0, hAm⟩ := g0 (by omega)
          subst hAm hp0
          refine ⟨?_, fun _ => ⟨rfl, by rw [hh]; rw [hh2] at M2; exact M2⟩, fun h => by omega, k2, fun hlt => ?_⟩
          · rw [hh]; rw [hh2] at S2; exact S2
          · have := x2 hlt; omega
      · have hh2 : mC.units a 1 = mB.units a 1 := E2.held a 1 (by simp)
        have hh0 : mA.units a 1 = m.units a 1 := E0.held a 1 (by simp)
        have n10 : ¬ (1 : ℕ) = 0 := by omega
        simp only [n10, ↓reduceIte]
        rcases lt_trichotomy (pl a 1) 0 with hl | hl | hl
        · obtain ⟨hc1, hDC⟩ := z3 (by omega)
          subst hDC hc1
          refine ⟨?_, fun h => by omega, fun _ => rfl, k3, fun hlt => by omega⟩
          rw [hh2, ← hh0]; exact S1
        · obtain ⟨hp1, hBA⟩ := g1 (by omega)
          subst hBA
          obtain ⟨hc1, hDC⟩ := z3 (by omega)
          subst hDC hp1 hc1
          refine ⟨?_, fun _ => ⟨rfl, le_of_eq (by rw [hh2, hh0])⟩, fun _ => rfl, k3, fun hlt => by omega⟩
          rw [hh2, hh0]; exact Or.inl ⟨rfl, rfl, rfl⟩
        · obtain ⟨hp1, hBA⟩ := g1 (by omega)
          subst hBA hp1
          refine ⟨?_, fun _ => ⟨rfl, by rw [hh2, hh0] at M3; exact M3⟩, fun h => by omega, k3, fun hlt => ?_⟩
          · rw [hh2, hh0] at S3; exact S3
          · have := x3 hlt; omega

/-! ## Accounts one after another -/

/-- What account `j` did, from the start `m0` to `m`: the sales paid `p0`, `p1`, the purchases
spent `c0`, `c1`. -/
def RowL (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (m0 m : MS) (j : ℕ) : Prop :=
  ∃ p0 p1 c0 c1 : ℕ,
    m.cash j + (c0 + c1) = m0.cash j + (p0 + p1) ∧ c0 + c1 ≤ m0.cash j + (p0 + p1) ∧
    m.pay j 0 = p0 ∧ m.pay j 1 = p1 ∧ m.tk j = (c0, c1) ∧
    ∀ s, s < 2 →
      SleeveEff (q s) (m0.units j s) (m.units j s)
        (if s = 0 then p0 else p1) (if s = 0 then c0 else c1) ∧
      (0 ≤ pl j s → (if s = 0 then p0 else p1) = 0 ∧ m0.units j s ≤ m.units j s) ∧
      (pl j s ≤ 0 → (if s = 0 then c0 else c1) = 0) ∧
      (if s = 0 then c0 else c1) ≤ (pl j s).toNat ∧
      ((if s = 0 then c0 else c1) < (pl j s).toNat → m.cash j = 0)

/-- The state after the first `k` accounts' trades. -/
structure TI (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (m0 : MS) (k : ℕ) (m : MS) : Prop where
  rest : ∀ j, k ≤ j → m.cash j = m0.cash j ∧ m.units j = m0.units j ∧ m.pay j = m0.pay j ∧
    m.tk j = m0.tk j
  rows : ∀ j, j < k → RowL q pl m0 m j

theorem TI.start {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {m0 : MS} : TI q pl m0 0 m0 where
  rest _ _ := ⟨rfl, rfl, rfl, rfl⟩
  rows j hj := absurd hj (by omega)

theorem TI.step {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {m0 : MS} (hp : ∀ j t, m0.pay j t = 0)
    (hk : ∀ j, m0.tk j = (0, 0)) {k : ℕ} {m m' : MS} (hI : TI q pl m0 k m)
    (h : tradeAccR q pl k m m' none) : TI q pl m0 (k + 1) m' := by
  obtain ⟨p0, p1, c0, c1, hcash, hfit, hpay, htk, hunits, hsl⟩ := tradeAcc_eff h
  obtain ⟨r1, r2, r3, r4⟩ := hI.rest k le_rfl
  have hpk : ∀ t, m.pay k t = 0 := fun t => by rw [r3, hp]
  have htk0 : m.tk k = (0, 0) := by rw [r4, hk]
  have hcm : m.cash k = m0.cash k := r1
  have hheld0 : ∀ s, m.units k s = m0.units k s := fun s => by rw [r2]
  refine ⟨?_, ?_⟩
  · intro j hj
    have hjk : j ≠ k := by omega
    obtain ⟨e1, e2, e3, e4⟩ := hI.rest j (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcash j, ite_eq_right hjk, e1]
    · rw [hunits j hjk, e2]
    · funext t; rw [hpay j t, ite_eq_right hjk, e3]
    · rw [htk j, ite_eq_right hjk, e4]
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      refine ⟨p0, p1, c0, c1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcash j]; simp only [ite_true]; rw [← hcm]; omega
      · rw [← hcm]; exact hfit
      · rw [hpay j 0]; simp [hpk]
      · rw [hpay j 1]; simp [hpk]
      · rw [htk j]; simp [htk0]
      · intro s hs
        have := hsl s hs
        rw [hheld0 s] at this
        exact this
    · obtain ⟨q0, q1, d0, d1, g1, g2, g3, g4, g5, g6⟩ := hI.rows j (by omega)
      refine ⟨q0, q1, d0, d1, ?_, g2, ?_, ?_, ?_, ?_⟩
      · rw [hcash j, ite_eq_right hjk]; exact g1
      · rw [hpay j 0, ite_eq_right hjk]; exact g3
      · rw [hpay j 1, ite_eq_right hjk]; exact g4
      · rw [htk j, ite_eq_right hjk]; exact g5
      · intro s hs
        obtain ⟨u1, u2, u3, u4, u5⟩ := g6 s hs
        have hu : m'.units j s = m.units j s := by rw [hunits j hjk]
        refine ⟨?_, fun h0 => ⟨(u2 h0).1, by rw [hu]; exact (u2 h0).2⟩, u3, u4, ?_⟩
        · rw [hu]; exact u1
        · intro hlt; rw [hcash j, ite_eq_right hjk]; exact u5 hlt

theorem tradeFrom_ti {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {m0 : MS} (hp : ∀ j t, m0.pay j t = 0)
    (hk : ∀ j, m0.tk j = (0, 0)) :
    ∀ (n k : ℕ) (m m' : MS), TI q pl m0 k m → tradeFrom q pl n k m m' none →
      TI q pl m0 (k + n) m' := by
  intro n
  induction n with
  | zero =>
    intro k m m' hI h
    obtain ⟨rfl, -⟩ := h
    exact hI
  | succ n ih =>
    intro k m m' hI h
    obtain ⟨m1, g, hacc, hrest⟩ := h
    cases g with
    | some g' => simp at hrest
    | none =>
      have := ih (k + 1) m1 m' (hI.step hp hk hacc) hrest
      rwa [show k + 1 + n = k + (n + 1) by omega] at this

/-- The plan's entry for sleeve `s` of account `j`. -/
def planAt (plan : alloc.vec.Vec (Array I64 2#usize)) (j s : ℕ) : ℤ := plan.val[j]!.val[s]!.val

/-- What a successful `trade` does (see `trade_laws`), for the accounts `A'` it returned. -/
def TradeOkWith (accounts : alloc.vec.Vec books.postings.Account) (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (A' : alloc.vec.Vec books.postings.Account)
    (paid spent : ℕ → ℕ → ℕ) : Prop :=
  A'.val.length = accounts.val.length ∧
      (∀ j, plan.val.length ≤ j → j < accounts.val.length →
        cashAt A'.val j = cashAt accounts.val j ∧
        ∀ s < 2, unitsOf A'.val j s = unitsOf accounts.val j s) ∧
      (∀ j < plan.val.length, cashAt A'.val j + (spent j 0 + spent j 1) =
          cashAt accounts.val j + (paid j 0 + paid j 1)) ∧
        (∀ j < plan.val.length, ∀ s < 2,
          spent j s ≤ (planAt plan j s).toNat ∧
          (spent j s < (planAt plan j s).toNat → cashAt A'.val j = 0) ∧
          (planAt plan j s ≤ 0 → spent j s = 0) ∧ (0 ≤ planAt plan j s → paid j s = 0)) ∧
        (∀ j < plan.val.length, planAt plan j 0 ≤ 0 → planAt plan j 1 ≤ 0 →
          cashAt accounts.val j ≤ cashAt A'.val j) ∧
        (∀ j < plan.val.length, planAt plan j 0 = 0 → planAt plan j 1 = 0 →
          cashAt A'.val j = cashAt accounts.val j ∧ ∀ s < 2,
            unitsOf A'.val j s = unitsOf accounts.val j s) ∧
        (∀ j < plan.val.length, ∀ s < 2,
          (unitsOf A'.val j s = unitsOf accounts.val j s ∧ paid j s = 0 ∧ spent j s = 0) ∨
          (unitsOf A'.val j s ≤ unitsOf accounts.val j s ∧
              worthV (unitsOf accounts.val j s - unitsOf A'.val j s) (quoteAt quote s) =
                some (paid j s) ∧ spent j s = 0) ∨
          (unitsOf accounts.val j s < unitsOf A'.val j s ∧
              paid j s = 0 ∧ 0 < spent j s ∧
              unitsForV (spent j s) (quoteAt quote s) =
                some (unitsOf A'.val j s - unitsOf accounts.val j s)))

/-- `TradeOkWith` for some `paid` and `spent`. -/
def TradeOk (accounts : alloc.vec.Vec books.postings.Account) (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (A' : alloc.vec.Vec books.postings.Account) : Prop :=
  ∃ paid spent : ℕ → ℕ → ℕ, TradeOkWith accounts quote plan A' paid spent

/-- What a successful `trade` does, in plain terms. The accounts are indexed as the plan is; for
each account in the plan there are the cents `paid j s` its sale of sleeve `s` paid (nothing
unless the plan's entry is negative) and the cents `spent j s` its purchase spent (nothing unless
the entry is positive):
* (a) the cash after, plus what the purchases spent, is the cash before plus what the sales paid;
* (b) a purchase spends no more than its planned cents, and less only when no cash is left; with
  no purchase planned the cash does not fall;
* (c) an account whose row is zero is untouched, cash and units;
* (d) a sleeve's units are as they were; or fewer, by the units the sale paid the worth of; or
  more, by the units the purchase's cents buy.
The accounts beyond the plan are untouched. -/
theorem trade_laws (accounts : alloc.vec.Vec books.postings.Account)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize))
    (hle : plan.val.length ≤ accounts.val.length) :
    books.postings.trade accounts quote plan ⦃ p => p.1 = .Ok () →
      TradeOk accounts quote plan p.2 ⦄ := by
  unfold TradeOk TradeOkWith
  have hA0 := mStart_accRep accounts.val
  apply WP.spec_mono (trade_spec accounts quote plan (quoteAt quote) (planAt plan)
    (mStart accounts.val) (fun s _ => rfl) (fun a s _ _ => rfl) hle hA0)
  rintro ⟨r, A'⟩ ⟨m1, f, hm, hr, hA, hlen⟩ hok
  have hf : f = none := by
    simp only at hr hok
    rw [hr] at hok
    cases f with
    | none => rfl
    | some g => simp [FRes] at hok
  subst hf
  have hTI : TI (quoteAt quote) (planAt plan) (mStart accounts.val) (0 + plan.val.length) m1 :=
    tradeFrom_ti (fun _ _ => rfl) (fun _ => rfl) plan.val.length 0 _ m1 TI.start hm
  rw [Nat.zero_add] at hTI
  have hc1 : ∀ j, j < accounts.val.length → cashAt A'.val j = m1.cash j := fun j hj =>
    cashAt_rep hA (by rw [hlen]; exact hj)
  have hc0 : ∀ j, j < accounts.val.length → cashAt accounts.val j = (mStart accounts.val).cash j :=
    fun j hj => cashAt_rep hA0 hj
  have hh1 : ∀ j s, j < accounts.val.length → s < 2 → unitsOf A'.val j s = m1.units j s :=
    fun j s hj hs => unitsOf_rep hA (by rw [hlen]; exact hj) hs
  have hh0 : ∀ j s, j < accounts.val.length → s < 2 →
      unitsOf accounts.val j s = (mStart accounts.val).units j s :=
    fun j s hj hs => unitsOf_rep hA0 hj hs
  obtain ⟨paid, hpaid⟩ : ∃ paid : ℕ → ℕ → ℕ, ∀ j s, paid j s = if s = 0 then m1.pay j 0 else m1.pay j 1 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨spent, hspent⟩ : ∃ spent : ℕ → ℕ → ℕ,
      ∀ j s, spent j s = if s = 0 then (m1.tk j).1 else (m1.tk j).2 := ⟨_, fun _ _ => rfl⟩
  have hcash : ∀ j, j < plan.val.length →
      m1.cash j + (spent j 0 + spent j 1) = (mStart accounts.val).cash j + (paid j 0 + paid j 1) := by
    intro j hj
    obtain ⟨p0, p1, c0, c1, e1, e2, e3, e4, e5, e6⟩ := hTI.rows j hj
    simp only [hpaid, hspent, ↓reduceIte, e3, e4, e5, show (1 : ℕ) ≠ 0 from by omega]
    omega
  have row : ∀ j, j < plan.val.length → ∀ s, s < 2 →
      SleeveEff (quoteAt quote s) ((mStart accounts.val).units j s)
        (m1.units j s) (paid j s) (spent j s) ∧
      (0 ≤ planAt plan j s → paid j s = 0 ∧
        (mStart accounts.val).units j s ≤ m1.units j s) ∧
      (planAt plan j s ≤ 0 → spent j s = 0) ∧ spent j s ≤ (planAt plan j s).toNat ∧
      (spent j s < (planAt plan j s).toNat → m1.cash j = 0) := by
    intro j hj s hs
    obtain ⟨p0, p1, c0, c1, e1, e2, e3, e4, e5, e6⟩ := hTI.rows j hj
    have := e6 s hs
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · simpa [hpaid, hspent, e3, e4, e5] using this
    · simpa [hpaid, hspent, e3, e4, e5] using this
  refine ⟨paid, spent, hlen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hja
    obtain ⟨e1, e2, -, -⟩ := hTI.rest j hj
    refine ⟨by rw [hc1 j hja, hc0 j hja, e1], fun s hs => ?_⟩
    rw [hh1 j s hja hs, hh0 j s hja hs, e2]
  · intro j hj
    have hja : j < accounts.val.length := by omega
    rw [hc1 j hja, hc0 j hja]; exact hcash j hj
  · intro j hj s hs
    have hja : j < accounts.val.length := by omega
    obtain ⟨k1, k2, k3, k4, k5⟩ := row j hj s hs
    exact ⟨k4, fun h => by rw [hc1 j hja]; exact k5 h, k3, fun h => (k2 h).1⟩
  · intro j hj h0 h1
    have hja : j < accounts.val.length := by omega
    have a0 := (row j hj 0 (by omega)).2.2.1 h0
    have a1 := (row j hj 1 (by omega)).2.2.1 h1
    have := hcash j hj
    rw [hc1 j hja, hc0 j hja]
    omega
  · intro j hj h0 h1
    have hja : j < accounts.val.length := by omega
    have a0 := (row j hj 0 (by omega)).2.2.1 (le_of_eq h0)
    have a1 := (row j hj 1 (by omega)).2.2.1 (le_of_eq h1)
    have b0 := ((row j hj 0 (by omega)).2.1 (le_of_eq h0.symm)).1
    have b1 := ((row j hj 1 (by omega)).2.1 (le_of_eq h1.symm)).1
    have := hcash j hj
    refine ⟨by rw [hc1 j hja, hc0 j hja]; omega, fun s hs => ?_⟩
    rw [hh1 j s hja hs, hh0 j s hja hs]
    obtain ⟨k1, k2, k3, k4, k5⟩ := row j hj s hs
    have hz : planAt plan j s = 0 := by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> assumption
    obtain ⟨-, k2'⟩ := k2 (le_of_eq hz.symm)
    have k3' := k3 (le_of_eq hz)
    rcases k1 with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -, hc, -⟩
    · exact k
    · exact (le_antisymm k k2')
    · omega
  · intro j hj s hs
    have hja : j < accounts.val.length := by omega
    rw [hh1 j s hja hs, hh0 j s hja hs]
    exact (row j hj s hs).1

/-! ## What a run returns -/

theorem spec_ok_val {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ v, m = .ok v ∧ p v := by
  cases hm : m with
  | ret v => exact ⟨v, rfl, by rw [hm] at h; exact (WP.spec_ok _).mp h⟩
  | vis e k => rw [hm] at h; simp [WP.spec_vis] at h
  | div => rw [hm] at h; simp at h

theorem hcast128' (x : U64) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  simp only [UScalar.hcast_val_eq]
  have : (x.val : ℤ) < 2 ^ 64 := by scalar_tac
  rw [Int.bmod_eq_of_le] <;> norm_num; omega

theorem spec_eq {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    m ⦃ y => p y ∧ m = .ok y ⦄ := by
  obtain ⟨v, hv, hp⟩ := spec_ok_val h
  rw [hv]
  exact (WP.spec_ok _).mpr ⟨hp, rfl⟩

/-! ## When the trades return

The plan's trades return, with no fault, when each account's row fits: its sales are priced, its cash
with what they pay fits, that cash covers its purchases, and each purchase buys a unit that fits. The
condition is enough, not needed: a purchase the cash covers in part may also return. -/

/-- **One account's row of the plan fits**, at the quotes `q`, for the account's `cash` and `units`:
there are the cents `p s` each sleeve's sale pays (nothing for a sleeve the row does not sell), such
that each sale is priced (`saleV`: the units that raise its cents, and their worth, fit), the cash with
what the sales pay fits `u64`, the cash with what the sales pay covers what the row buys, and each
purchase buys at least one unit and the sleeve's units after fit `u64`. -/
def RowFits (q : ℕ → ℕ) (row : ℕ → ℤ) (cash : ℕ) (units : ℕ → ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ s, s < 2 →
      (row s < 0 → ∃ n, saleV (units s) (-(row s)).toNat (q s) = some (n, p s)) ∧ (0 ≤ row s → p s = 0) ∧
      (0 < row s → ∃ u, unitsForV (row s).toNat (q s) = some u ∧ 0 < u ∧ units s + u ≤ top)) ∧
    cash + (p 0 + p 1) ≤ top ∧ (row 0).toNat + (row 1).toNat ≤ cash + (p 0 + p 1)

/-- A sale step whose sale is priced and whose cash with its pay fits returns: the account's cash more by
the pay, every other sleeve as it was; a row that does not sell the sleeve leaves everything. -/
theorem saleStep_fits {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a s p : ℕ} {m : MS}
    (hs : pl a s < 0 → ∃ n, saleV (m.units a s) (-(pl a s)).toNat (q s) = some (n, p))
    (hz : 0 ≤ pl a s → p = 0) (hfit : m.cash a + p ≤ top) :
    ∃ m1, saleStep q pl a s m = (m1, none) ∧ m1.cash a = m.cash a + p ∧
      (∀ j, j ≠ a → m1.cash j = m.cash j) ∧ (∀ j t, (j ≠ a ∨ t ≠ s) → m1.units j t = m.units j t) ∧
      (0 ≤ pl a s → m1 = m) := by
  unfold saleStep
  by_cases hl : pl a s < 0
  · obtain ⟨n, hn⟩ := hs hl
    simp only [saleV, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hn
    obtain ⟨n', hsold, p', hw, rfl, rfl⟩ := hn
    have hsell : sellM q a s (-(pl a s)).toNat m =
        ((m.setUnits a s (m.units a s - n')).addPay a s p', some p') := by
      simp [sellM, hsold, hw]
    have hsum : sumV (((m.setUnits a s (m.units a s - n')).addPay a s p').cash a) p' = some (m.cash a + p') := by
      simp [sumV, hfit]
    refine ⟨((m.setUnits a s (m.units a s - n')).addPay a s p').setCash a (m.cash a + p'), ?_, ?_, ?_, ?_,
      fun h => absurd h (by omega)⟩
    · simp only [hl, ↓reduceIte, hsell, hsum]
    · simp [setCash_cash]
    · intro j hj; simp [setCash_cash, hj]
    · intro j t hjt
      simp only [setCash_units, addPay_units, setUnits_units, show ¬(j = a ∧ t = s) by tauto, ↓reduceIte]
  · have hp := hz (by omega)
    subst hp
    exact ⟨m, by simp [hl], by simp, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

/-- A purchase step whose cents the cash covers and whose units fit returns: the account's cash less by
the cents, every other sleeve as it was. -/
theorem buyStep_fits {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a s : ℕ} {m m1 : MS} {g : Option books.postings.Fault}
    (hb : 0 < pl a s → ∃ u, unitsForV (pl a s).toNat (q s) = some u ∧ 0 < u ∧ m.units a s + u ≤ top)
    (hc : (pl a s).toNat ≤ m.cash a) (h : buyStepR q pl a s m m1 g) :
    g = none ∧ m1.cash a = m.cash a - (pl a s).toNat ∧ (∀ j, j ≠ a → m1.cash j = m.cash j) ∧
      (∀ j t, (j ≠ a ∨ t ≠ s) → m1.units j t = m.units j t) := by
  unfold buyStepR at h
  by_cases hl : 0 < pl a s
  · simp only [hl, ↓reduceIte, min_eq_left hc] at h
    obtain ⟨u, hu, hu0, hfit⟩ := hb hl
    have hne : (pl a s).toNat ≠ 0 := by omega
    rcases h with ⟨h0, -⟩ | ⟨-, hlt, -⟩ | ⟨-, -, h⟩
    · exact absurd h0 hne
    · omega
    · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨u', h1, -, h2, -⟩ | ⟨u', h1, -, -, rfl, rfl⟩
      · rw [hu] at h1; cases h1
      · rw [hu] at h1; cases h1; omega
      · rw [hu] at h1; cases h1; omega
      · refine ⟨rfl, by simp [bought_cash], fun j hj => by simp [bought_cash, hj], fun j t hjt => ?_⟩
        simp only [bought_units, show ¬(j = a ∧ t = s) by tauto, ↓reduceIte]
  · simp only [hl, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := h
    have : (pl a s).toNat = 0 := by omega
    exact ⟨rfl, by omega, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- **One account's trades return when its row fits** (`RowFits`). -/
theorem tradeAcc_fits {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a : ℕ} {m m' : MS} {f : Option books.postings.Fault}
    (hfit : RowFits q (pl a) (m.cash a) (m.units a)) (h : tradeAccR q pl a m m' f) : f = none := by
  obtain ⟨p, hs, htop, hcov⟩ := hfit
  obtain ⟨s0, z0, b0⟩ := hs 0 (by omega)
  obtain ⟨s1, z1, b1⟩ := hs 1 (by omega)
  obtain ⟨mA, eA, cA, -, uA, kA⟩ := saleStep_fits (q := q) (pl := pl) (a := a) (s := 0) (m := m) s0 z0 (by omega)
  obtain ⟨mB, eB, cB, -, uB, kB⟩ := saleStep_fits (q := q) (pl := pl) (a := a) (s := 1) (m := mA)
    (by rw [uA a 1 (Or.inr (by omega))]; exact s1) z1 (by omega)
  have hsales : salesN q pl a 2 0 m = (mB, none) := by
    simp only [salesN, show (0 : ℕ) < 2 from by omega, show (1 : ℕ) < 2 from by omega, ite_true, eA]
    simp [eB]
  unfold tradeAccR at h
  rw [hsales] at h
  simp only [purchN, show (0 : ℕ) < 2 from by omega, show (1 : ℕ) < 2 from by omega, ite_true] at h
  obtain ⟨mC, g, hC, h⟩ := h
  have u0 : mB.units a 0 = m.units a 0 ∨ pl a 0 ≤ 0 := by
    by_cases hl : 0 < pl a 0
    · left; rw [uB a 0 (Or.inr (by omega)), kA (by omega)]
    · right; omega
  have bb0 : 0 < pl a 0 → ∃ u, unitsForV (pl a 0).toNat (q 0) = some u ∧ 0 < u ∧ mB.units a 0 + u ≤ top := by
    intro hl
    rcases u0 with e | e
    · rw [e]; exact b0 hl
    · exact absurd hl (not_lt.mpr e)
  have cc0 : (pl a 0).toNat ≤ mB.cash a := by
    rw [cB, cA, Nat.add_assoc]; exact le_trans (Nat.le_add_right _ _) hcov
  obtain ⟨rfl, cC, -, uC⟩ := buyStep_fits bb0 cc0 hC
  dsimp only at h
  obtain ⟨mD, g', hD, h⟩ := h
  have u1 : mC.units a 1 = m.units a 1 ∨ pl a 1 ≤ 0 := by
    by_cases hl : 0 < pl a 1
    · left; rw [uC a 1 (Or.inr (by omega)), kB (by omega), uA a 1 (Or.inr (by omega))]
    · right; omega
  have bb1 : 0 < pl a 1 → ∃ u, unitsForV (pl a 1).toNat (q 1) = some u ∧ 0 < u ∧ mC.units a 1 + u ≤ top := by
    intro hl
    rcases u1 with e | e
    · rw [e]; exact b1 hl
    · exact absurd hl (not_lt.mpr e)
  have cc1 : (pl a 1).toNat ≤ mC.cash a := by
    rw [cC]; exact Nat.le_sub_of_add_le (by rw [Nat.add_comm, cB, cA, Nat.add_assoc]; exact hcov)
  obtain ⟨rfl, -, -, -⟩ := buyStep_fits bb1 cc1 hD
  dsimp only at h
  exact h.2

/-- **The accounts' trades return when each account's row fits.** -/
theorem tradeFrom_fits {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} (n : ℕ) :
    ∀ (a : ℕ) (m m' : MS) (f : Option books.postings.Fault),
      (∀ j, a ≤ j → j < a + n → RowFits q (pl j) (m.cash j) (m.units j)) →
      tradeFrom q pl n a m m' f → f = none := by
  induction n with
  | zero => intro a m m' f _ h; exact h.2
  | succ n ih =>
    intro a m m' f hfit h
    obtain ⟨m1, g, hacc, h⟩ := h
    obtain rfl := tradeAcc_fits (hfit a le_rfl (by omega)) hacc
    obtain ⟨p0, p1, c0, c1, eC, -, -, -, eU, -⟩ := tradeAcc_eff hacc
    refine ih (a + 1) m1 m' f (fun j hj hjn => ?_) h
    have hne : j ≠ a := by omega
    have e1 : m1.cash j = m.cash j := by rw [eC j]; simp only [hne, ↓reduceIte]
    rw [e1, eU j hne]
    exact hfit j (by omega) (by omega)

/-- **Each account's row of the plan fits** (`RowFits`), at the plan's quotes, for the account's cash and
units. -/
def TradeFits (accounts : alloc.vec.Vec books.postings.Account) (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) : Prop :=
  ∀ j, j < plan.val.length →
    RowFits (quoteAt quote) (planAt plan j) (cashAt accounts.val j) (unitsOf accounts.val j)

/-- **`trade` returns when the plan fits** (`TradeFits`), and does as `trade_laws` says. -/
theorem trade_returns (accounts : alloc.vec.Vec books.postings.Account)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize))
    (hle : plan.val.length ≤ accounts.val.length) (hfit : TradeFits accounts quote plan) :
    books.postings.trade accounts quote plan ⦃ p => p.1 = .Ok () ∧ TradeOk accounts quote plan p.2 ⦄ := by
  obtain ⟨v, hv, m1, f, hm, hr, -, -⟩ := spec_ok_val (trade_spec accounts quote plan (quoteAt quote)
    (planAt plan) (mStart accounts.val) (fun s _ => rfl) (fun a s _ _ => rfl) hle (mStart_accRep accounts.val))
  obtain ⟨v', hv', hT⟩ := spec_ok_val (trade_laws accounts quote plan hle)
  rw [hv] at hv'
  obtain rfl := Result.ok_injective hv'
  rw [hv]
  have hfit' : ∀ j, 0 ≤ j → j < 0 + plan.val.length → RowFits (quoteAt quote) (planAt plan j)
      ((mStart accounts.val).cash j) ((mStart accounts.val).units j) := fun j _ hj => hfit j (by omega)
  have hf : f = none := tradeFrom_fits plan.val.length 0 _ m1 f hfit' hm
  subst hf
  exact (WP.spec_ok _).mpr ⟨hr, hT hr⟩

end Merrillfront.Simulator.Ledger
