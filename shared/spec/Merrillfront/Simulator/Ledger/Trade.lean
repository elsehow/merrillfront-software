module

public import Merrillfront.Simulator.Ledger.Draw
public import Merrillfront.Simulator.Ledger.Review

/-!
# The review's trades

A review posts a plan of cents to move between each account's stock sleeve (0) and bond sleeve
(1): the sales of the negative entries first, each joining the account's cash, then the
purchases of the positive entries, each spending the planned cents or the cash there is. The
steps are written below on the state `MS` of `Draw.lean` (cash and units of each account, the
lots' units, `trd` the cents the taxable lots traded by sleeve, `pay` the cents each account's
sleeve sales paid), with one more reading: in a trade `tk j` is the pair of cents account `j`
spent on purchases of stocks and of bonds. A taxable purchase is left to the lots, so a
purchase is a relation, not a function.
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
def MS.bought (tx : ℕ) (m : MS) (a s cents u : ℕ) : MS :=
  (((m.setHeld tx a s (m.held tx a s + u)).setCash a (m.cash a - cents)).addSpent a s cents)

/-- What `buy_sleeve` does of `cents` in sleeve `s` of account `a`: nothing for no cents; a
`Range` fault when the cash is short; for the taxable account the lots buy (and refuse with a
`Lots` fault, changing nothing, or add the units the cents buy); else `Quantity` when the
cents buy no units, the count does not fit or the sleeve would overflow. A fault changes
nothing. -/
def BuyR (tx : ℕ) (q : ℕ → ℕ) (a s cents : ℕ) (m m' : MS) (f : Option books.postings.Fault) : Prop :=
  (cents = 0 ∧ m' = m ∧ f = none) ∨
  (cents ≠ 0 ∧ m.cash a < cents ∧ m' = m ∧ f = some .Range) ∨
  (cents ≠ 0 ∧ cents ≤ m.cash a ∧ a = tx ∧
    ((∃ u, unitsForV cents (q s) = some u ∧ 0 < u ∧ m' = m.bought tx a s cents u ∧ f = none) ∨
     (∃ why, m' = m ∧ f = some (.Lots why)))) ∨
  (cents ≠ 0 ∧ cents ≤ m.cash a ∧ a ≠ tx ∧
    ((unitsForV cents (q s) = none ∧ m' = m ∧ f = some .Quantity) ∨
     (unitsForV cents (q s) = some 0 ∧ m' = m ∧ f = some .Quantity) ∨
     (∃ u, unitsForV cents (q s) = some u ∧ 0 < u ∧ top < m.units a s + u ∧ m' = m ∧
        f = some .Quantity) ∨
     (∃ u, unitsForV cents (q s) = some u ∧ 0 < u ∧ m.units a s + u ≤ top ∧
        m' = m.bought tx a s cents u ∧ f = none)))

@[simp] theorem addSpent_cash (m : MS) (a s c : ℕ) : (m.addSpent a s c).cash = m.cash := rfl
@[simp] theorem addSpent_units (m : MS) (a s c : ℕ) : (m.addSpent a s c).units = m.units := rfl
@[simp] theorem addSpent_lots (m : MS) (a s c : ℕ) : (m.addSpent a s c).lots = m.lots := rfl
@[simp] theorem addSpent_trd (m : MS) (a s c : ℕ) : (m.addSpent a s c).trd = m.trd := rfl
@[simp] theorem addSpent_need (m : MS) (a s c : ℕ) : (m.addSpent a s c).need = m.need := rfl
@[simp] theorem addSpent_pay (m : MS) (a s c : ℕ) : (m.addSpent a s c).pay = m.pay := rfl

@[simp] theorem held_addSpent (tx : ℕ) (m : MS) (a s c j t : ℕ) :
    (m.addSpent a s c).held tx j t = m.held tx j t := rfl

theorem held_bought (tx : ℕ) (m : MS) (a s cents u j t : ℕ) :
    (m.bought tx a s cents u).held tx j t =
      if j = a ∧ t = s then m.held tx a s + u else m.held tx j t := by
  simp [MS.bought, held_setHeld]

theorem bought_cash (tx : ℕ) (m : MS) (a s cents u j : ℕ) :
    (m.bought tx a s cents u).cash j = if j = a then m.cash a - cents else m.cash j := by
  simp [MS.bought, setCash_cash]

@[simp] theorem bought_trd (tx : ℕ) (m : MS) (a s cents u : ℕ) :
    (m.bought tx a s cents u).trd = m.trd := by simp [MS.bought]
@[simp] theorem bought_need (tx : ℕ) (m : MS) (a s cents u : ℕ) :
    (m.bought tx a s cents u).need = m.need := by simp [MS.bought]
@[simp] theorem bought_pay (tx : ℕ) (m : MS) (a s cents u : ℕ) :
    (m.bought tx a s cents u).pay = m.pay := by simp [MS.bought]

theorem buy_sleeve_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots : L) (a sleeve : Usize) (cents quote : U64) (m : MS) (q : ℕ → ℕ)
    (hq : quote.val = q sleeve.val) (ha : a.val < accounts.val.length) (hs : sleeve.val < 2)
    (hA : AccRep accounts.val m) (hL : LotsRep U LInv lots m) :
    books.postings.buy_sleeve I accounts taxable lots a sleeve cents quote ⦃ p =>
      ∃ m1 f, BuyR taxable.val q a.val sleeve.val cents.val m m1 f ∧ p.1 = FRes f ∧
        AccRep p.2.1.val m1 ∧ p.2.1.val.length = accounts.val.length ∧ LotsRep U LInv p.2.2 m1 ∧
        m1.trd = m.trd ∧ m1.need = m.need ∧ m1.pay = m.pay ⦄ := by
  unfold books.postings.buy_sleeve
  split
  · rename_i hz
    have hz' : cents.val = 0 := by simp [hz]
    apply (WP.spec_ok _).mpr
    exact ⟨m, none, Or.inl ⟨hz', rfl, rfl⟩, rfl, hA, rfl, hL, rfl, rfl, rfl⟩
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
        hL, rfl, rfl, rfl⟩
    · rename_i hle
      have hle' : cents.val ≤ m.cash a.val := by
        rw [← hcm]; by_contra h; exact hle ((UScalar.lt_equiv _ _).2 (by omega))
      split
      · rename_i hT
        have hT' : a.val = taxable.val := by simp [hT]
        obtain ⟨r, lots', hb, hinv, hOk, hErr⟩ := hc.buy lots hL.inv sleeve cents quote hs
        rw [hb]
        simp only [bind_ok]
        cases r with
        | Err why =>
          apply (WP.spec_ok _).mpr
          exact ⟨m, some (.Lots why), Or.inr (Or.inr (Or.inl ⟨hz', hle', hT', Or.inr ⟨why, rfl, rfl⟩⟩)),
            rfl, hA, rfl, ⟨hinv, fun t ht => by rw [hErr why rfl t ht]; exact hL t ht⟩, rfl, rfl, rfl⟩
        | Ok u0 =>
          rcases hOk rfl with ⟨hc0, -⟩ | ⟨u, hu, hu0, hup, hoth⟩
          · exact absurd hc0 hz'
          · rw [hq] at hu
            apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts a ha)
            rintro ⟨a2, back⟩ ⟨ha2, hback⟩
            have ha2' : a2 = a1 := by rw [ha2]; simpa [List.getElem?_eq_getElem ha] using hx
            subst ha2'
            have hcle : cents.val ≤ a2.cash.val := by rw [hcm]; exact hle'
            step as ⟨i, hi⟩
            have hset : (back { a2 with cash := i }).val =
                accounts.val.set a.val { a2 with cash := i } := by
              rw [hback]; simp [alloc.vec.Vec.set_val_eq]
            refine ⟨m.bought taxable.val a.val sleeve.val cents.val u, none,
              Or.inr (Or.inr (Or.inl ⟨hz', hle', hT', Or.inl ⟨u, hu, hu0, rfl, rfl⟩⟩)), rfl, ?_, ?_, ?_,
              by simp, by simp, by simp⟩
            · rw [hset]
              apply hA.set ha
              · intro j hj; rw [bought_cash, ite_eq_right hj]
              · intro j hj; simp [MS.bought, setHeld_units, hT']
              · rw [bought_cash, ite_eq_left rfl]; rw [hi, hcm]
              · intro t ht
                have := hux t ht
                rw [hT'] at this
                show unitsAt a2 t = _
                rw [this]; simp [MS.bought, setHeld_units, hT']
            · rw [hset]; simp
            · refine ⟨hinv, fun t ht => ?_⟩
              simp only [MS.bought, addSpent_lots, setCash_lots, setHeld_lots,
                MS.held, hT']
              by_cases hts : t = sleeve.val
              · subst hts
                simp [hup, hL _ ht]
              · simp [hts, hoth t ht hts, hL t ht]
      · rename_i hT
        have hT' : a.val ≠ taxable.val := fun h => hT (UScalar.eq_of_val_eq h)
        apply WP.spec_bind (units_for_spec cents quote)
        intro o ho
        rw [hq] at ho
        cases o with
        | none =>
          apply (WP.spec_ok _).mpr
          simp only [Option.map_none] at ho
          exact ⟨m, some .Quantity, Or.inr (Or.inr (Or.inr ⟨hz', hle', hT', Or.inl ⟨ho.symm, rfl, rfl⟩⟩)),
            rfl, hA, rfl, hL, rfl, rfl, rfl⟩
        | some u =>
          simp only [Option.map_some] at ho
          dsimp only
          split
          · rename_i hu0
            have hu0' : u.val = 0 := by simp [hu0]
            apply (WP.spec_ok _).mpr
            exact ⟨m, some .Quantity, Or.inr (Or.inr (Or.inr ⟨hz', hle', hT', Or.inr (Or.inl
              ⟨by rw [← ho, hu0'], rfl, rfl⟩)⟩)), rfl, hA, rfl, hL, rfl, rfl, rfl⟩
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
              exact ⟨m, some .Quantity, Or.inr (Or.inr (Or.inr ⟨hz', hle', hT', Or.inr (Or.inr
                (Or.inl ⟨u.val, ho.symm, hu0', this, rfl, rfl⟩))⟩)), rfl, hA, rfl, hL, rfl, rfl, rfl⟩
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
              refine ⟨m.bought taxable.val a.val sleeve.val cents.val u.val, none,
                Or.inr (Or.inr (Or.inr ⟨hz', hle', hT', Or.inr (Or.inr (Or.inr
                  ⟨u.val, ho.symm, hu0', hfit, rfl, rfl⟩))⟩)), rfl, ?_, ?_, ?_, by simp, by simp, by simp⟩
              · rw [hfin]
                apply hA.set ha
                · intro j hj; rw [bought_cash, ite_eq_right hj]
                · intro j hj; funext t; simp [MS.bought, setHeld_units, hT', hj]
                · rw [bought_cash, ite_eq_left rfl, hi1, hcm]
                · intro t ht
                  have := unitsAt_set a2 sleeve u1 hs t
                  rw [← ha3] at this
                  show unitsAt { a2 with units := a3 } t = _
                  rw [this]
                  by_cases hts : t = sleeve.val
                  · subst hts
                    simp [MS.bought, setHeld_units, hT', MS.held, h2, hi']
                  · simp [MS.bought, setHeld_units, hT', hts, hux t ht]
              · rw [hfin]; simp
              · refine ⟨hL.inv, fun t ht => ?_⟩
                simp [MS.bought, setHeld_lots, hT']
                exact hL t ht

/-! ## Selling a sleeve, with every fault -/

/-- What `sell_sleeve` of `c` cents does to sleeve `s` of account `a` and what it pays: for the
taxable account the lots' answer, never a fault; for another, the units that raise the cents
(a `Range` fault if the worth or the count does not fit; the units stay as they were), then,
with the units gone, a `Range` fault if their worth does not fit. -/
def sellM (tx : ℕ) (q : ℕ → ℕ) (a s c : ℕ) (m : MS) : MS × Option ℕ :=
  if a = tx then
    ((m.setHeld tx a s (m.held tx a s - soldT (m.held tx a s) c (q s))).addPay a s
      (lotsWorth (soldT (m.held tx a s) c (q s)) (q s)), some (lotsWorth (soldT (m.held tx a s) c (q s)) (q s)))
  else match soldV (m.units a s) c (q s) with
    | none => (m, none)
    | some n =>
      match worthV n (q s) with
      | none => (m.setHeld tx a s (m.units a s - n), none)
      | some p => ((m.setHeld tx a s (m.units a s - n)).addPay a s p, some p)

theorem sell_sleeve_gen {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots : L) (a s : Usize) (c quote : U64) (m : MS) (q : ℕ → ℕ) (hq : quote.val = q s.val)
    (ha : a.val < accounts.val.length) (hs : s.val < 2) (hA : AccRep accounts.val m)
    (hL : LotsRep U LInv lots m) :
    books.postings.sell_sleeve I accounts taxable lots a s c quote ⦃ p =>
      ∃ m1 r', sellM taxable.val q a.val s.val c.val m = (m1, r') ∧
        AccRep p.2.1.val m1 ∧ p.2.1.val.length = accounts.val.length ∧ LotsRep U LInv p.2.2 m1 ∧
        m1.cash = m.cash ∧ m1.trd = m.trd ∧ m1.need = m.need ∧ m1.tk = m.tk ∧
        Corr p.1 r' (fun x y => x.val = y) ⦄ := by
  obtain ⟨x, hx, hcx, hux⟩ := accRep_get hA ha
  by_cases hT : a.val = taxable.val
  · apply WP.spec_mono (sell_sleeve_taxable I U hc accounts taxable lots hL.inv a s c quote ha hs hT)
    rintro ⟨r, acc1, lots1⟩ ⟨h1, paid, lots', h2, h3, hinv, h4, h5, h6⟩
    simp only at h1 h2 h3 hinv h4 h5 h6
    subst h1 h2 h3
    have hh : m.held taxable.val a.val s.val = U lots s.val := by
      simp [MS.held, hT, hL s.val hs]
    rw [hq] at h4 h5
    have hsm : sellM taxable.val q a.val s.val c.val m =
        ((m.setHeld taxable.val a.val s.val (U lots s.val - soldT (U lots s.val) c.val (q s.val))).addPay
          a.val s.val (lotsWorth (soldT (U lots s.val) c.val (q s.val)) (q s.val)),
          some (lotsWorth (soldT (U lots s.val) c.val (q s.val)) (q s.val))) := by
      unfold sellM
      rw [ite_eq_left hT, hh]
    refine ⟨_, _, hsm, hA.congr (by simp) (by simp [setHeld_units, hT]), rfl, ?_,
      by simp, by simp, by simp, by simp, fun x hx => ?_, fun f hf => by cases hf⟩
    · refine ⟨hinv, fun t ht => ?_⟩
      simp only [setHeld_lots, ite_eq_left hT, addPay_lots]
      by_cases hts : t = s.val
      · subst hts; simp [Function.update, h5]
      · simp [Function.update, hts, h6 t ht hts, hL t ht]
    · injection hx with hx; subst hx; exact ⟨_, rfl, h4⟩
  · have hx' : accounts.val[a.val]? = some x := by rw [List.getElem?_eq_getElem ha, hx]
    apply WP.spec_mono (sell_sleeve_sheltered I accounts taxable lots a s c quote x hx' hs hT)
    rintro ⟨r, acc1, lots1⟩ ⟨h1, after, h2, h3, h4, h5, h6, h7, h8⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8
    subst h1
    rw [hq] at h5 h6 h7
    have hu : unitsAt x s.val = m.units a.val s.val := hux s.val hs
    have hheld : m.held taxable.val a.val s.val = m.units a.val s.val := by simp [MS.held, hT]
    have hrep : ∀ m1 : MS, m1.cash = m.cash → m1.lots = m.lots →
        (∀ j, j ≠ a.val → m1.units j = m.units j) → (∀ t, t < 2 → unitsAt after t = m1.units a.val t) →
        AccRep acc1.val m1 ∧ acc1.val.length = accounts.val.length ∧ LotsRep U LInv lots1 m1 := by
      intro m1 e1 e2 e3 e4
      refine ⟨?_, by rw [h2]; simp, ⟨hL.inv, fun t ht => by rw [e2]; exact hL t ht⟩⟩
      rw [h2]
      exact hA.set ha after (fun j _ => by rw [e1]) e3 (by rw [e1, ← hcx, h3]) e4
    rw [hu] at h5 h6 h7 
    cases hsv : soldV (m.units a.val s.val) c.val (q s.val) with
    | none =>
      rw [hsv] at h6
      simp only [saleV, hsv, Option.bind_none, Option.map_none] at h7
      have h6' := h6 rfl
      obtain ⟨r1, r2, r3⟩ := hrep m rfl rfl (fun _ _ => rfl) (fun t ht => by
        by_cases hts : t = s.val
        · subst hts; exact h6'
        · rw [h4 t ht hts, hux t ht])
      refine ⟨m, none, by unfold sellM; simp [hT, hsv], r1, r2, r3, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro y hy
        cases r with
        | Ok y' => simp [Ledger.cents] at h7
        | Err f => cases hy
      · intro f hf; exact ⟨h8 f hf, rfl⟩
    | some n =>
      rw [hsv] at h5
      have h5' := h5 n rfl
      have hm1u : ∀ (m1 : MS), m1.units = (m.setHeld taxable.val a.val s.val (m.units a.val s.val - n)).units →
          ∀ t, t < 2 → unitsAt after t = m1.units a.val t := by
        intro m1 e t ht
        rw [e]
        by_cases hts : t = s.val
        · subst hts; simp [setHeld_units, hT, h5']
        · simp [setHeld_units, hT, hts, h4 t ht hts, hux t ht]
      have hm1o : ∀ (m1 : MS), m1.units = (m.setHeld taxable.val a.val s.val (m.units a.val s.val - n)).units →
          ∀ j, j ≠ a.val → m1.units j = m.units j := by
        intro m1 e j hj
        rw [e]; funext t; simp [setHeld_units, hT, hj]
      cases hwn : worthV n (q s.val) with
      | none =>
        obtain ⟨r1, r2, r3⟩ := hrep (m.setHeld taxable.val a.val s.val (m.units a.val s.val - n))
          (by simp) (by simp [setHeld_lots, hT]) (hm1o _ rfl) (hm1u _ rfl)
        refine ⟨_, none, by unfold sellM; simp [hT, hsv, hwn], r1, r2, r3, by simp, by simp,
          by simp, by simp, ?_, ?_⟩
        · intro y hy
          cases r with
          | Ok y' => simp [saleV, hsv, hwn, Ledger.cents] at h7
          | Err f => cases hy
        · intro f hf; exact ⟨h8 f hf, rfl⟩
      | some p =>
        obtain ⟨r1, r2, r3⟩ := hrep ((m.setHeld taxable.val a.val s.val (m.units a.val s.val - n)).addPay a.val s.val p)
          (by simp) (by simp [setHeld_lots, hT]) (hm1o _ (by simp)) (hm1u _ (by simp))
        refine ⟨_, some p, by unfold sellM; simp [hT, hsv, hwn], r1, r2, r3, by simp, by simp,
          by simp, by simp, ?_, ?_⟩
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

/-- The cents the taxable lots traded in sleeve `s` become `t`. -/
def MS.setTrd (m : MS) (s t : ℕ) : MS := { m with trd := Function.update m.trd s t }

@[simp] theorem setTrd_cash (m : MS) (s t : ℕ) : (m.setTrd s t).cash = m.cash := rfl
@[simp] theorem setTrd_units (m : MS) (s t : ℕ) : (m.setTrd s t).units = m.units := rfl
@[simp] theorem setTrd_lots (m : MS) (s t : ℕ) : (m.setTrd s t).lots = m.lots := rfl
@[simp] theorem setTrd_tk (m : MS) (s t : ℕ) : (m.setTrd s t).tk = m.tk := rfl
@[simp] theorem setTrd_pay (m : MS) (s t : ℕ) : (m.setTrd s t).pay = m.pay := rfl
@[simp] theorem setTrd_need (m : MS) (s t : ℕ) : (m.setTrd s t).need = m.need := rfl
theorem setTrd_trd (m : MS) (s t j : ℕ) : (m.setTrd s t).trd j = if j = s then t else m.trd j := by
  simp [MS.setTrd, Function.update]

/-- One iteration of the sales: sleeve `s` of account `a` is sold if the plan's entry is
negative (the cents are its size); the sale's pay joins the account's cash and, for the taxable
account, the cents traded. The fault, if any, is always `Range`; `none` goes on to the next
sleeve. A fault after the sale leaves the sale standing. -/
def saleStep (tx : ℕ) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (a s : ℕ) (m : MS) : MS × Option books.postings.Fault :=
  if pl a s < 0 then
    match sellM tx q a s (-(pl a s)).toNat m with
    | (m1, none) => (m1, some .Range)
    | (m1, some p) =>
      match sumV (m1.cash a) p with
      | none => (m1, some .Range)
      | some cs =>
        if a = tx then
          match sumV (m1.trd s) p with
          | none => (m1.setCash a cs, some .Range)
          | some t => ((m1.setCash a cs).setTrd s t, none)
        else (m1.setCash a cs, none)
  else (m, none)

/-- The sales of sleeves `s`, `s + 1`, ... below two, with `n` the number left; the first fault
stops them. -/
def salesN (tx : ℕ) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (a : ℕ) : ℕ → ℕ → MS → MS × Option books.postings.Fault
  | 0, _, m => (m, none)
  | n + 1, s, m =>
    if s < 2 then
      match saleStep tx q pl a s m with
      | (m1, none) => salesN tx q pl a n (s + 1) m1
      | (m1, some f) => (m1, some f)
    else (m, none)

/-- What the Rust state of a trade says about the model's: the accounts, the lots and the cents
traded by sleeve. -/
def TRep {L : Type} (U : L → ℕ → ℕ) (LInv : L → Prop) (accts : List books.postings.Account) (lots : L)
    (traded : Array U64 2#usize) (m : MS) : Prop :=
  AccRep accts m ∧ LotsRep U LInv lots m ∧ TrRep traded m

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

theorem trade_account_loop0_body_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (taxable : Usize) (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ s, s < 2 → plan.val[a.val]!.val[s]!.val = pl a.val s)
    (hap : a.val < plan.val.length)
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (traded : Array U64 2#usize)
    (s : Usize) (m : MS) (ha : a.val < accounts.val.length)
    (hrep : TRep U LInv accounts.val lots traded m) :
    books.postings.trade_account_loop0.body I taxable quote plan a accounts lots traded s ⦃ r =>
      match r with
      | .cont (acc1, lots1, tr1, s1) =>
          ∃ m1, s.val < 2 ∧ saleStep taxable.val q pl a.val s.val m = (m1, none) ∧
            s1.val = s.val + 1 ∧ TRep U LInv acc1.val lots1 tr1 m1 ∧
            acc1.val.length = accounts.val.length
      | .done (acc1, lots1, tr1, f) =>
          ∃ m1, ((s.val < 2 ∧ ∃ g, saleStep taxable.val q pl a.val s.val m = (m1, some g) ∧
              f = some g) ∨ (¬ s.val < 2 ∧ m1 = m ∧ f = none)) ∧
            TRep U LInv acc1.val lots1 tr1 m1 ∧ acc1.val.length = accounts.val.length ⦄ := by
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
      apply WP.spec_bind (sell_sleeve_gen I U hc accounts taxable lots a s cents i4 m q hi4' ha hs' hrep.1 hrep.2.1)
      rintro ⟨r, acc1, lots1⟩ ⟨m1, r', hm1, hA1, hlen1, hL1, hc1, ht1, hn1, hk1, hcr⟩
      rw [hc64] at hm1
      have hTr1 : TrRep traded m1 := fun t ht => by rw [ht1]; exact hrep.2.2 t ht
      have ha1' : a.val < acc1.val.length := by rw [hlen1]; exact ha
      cases r with
      | Err f =>
        obtain ⟨hf, hr'⟩ := hcr.2 f rfl
        subst hf
        apply (WP.spec_ok _).mpr
        exact ⟨m1, Or.inl ⟨hs', .Range, by simp [saleStep, hneg', hm1, hr'], rfl⟩, ⟨hA1, hL1, hTr1⟩, hlen1⟩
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
            ⟨hA1, hL1, hTr1⟩, hlen1⟩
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
          split
          · rename_i hT
            have hT' : a.val = taxable.val := by simp [hT]
            have hl5 : s.val < traded.val.length := by simp; omega
            apply WP.spec_bind (Array.index_usize_spec traded s hl5)
            intro i5 hi5
            have hi5' : i5.val = m1.trd s.val := by
              rw [ht1, hi5]; have := hrep.2.2 s.val hs'
              simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl5] using this
            apply WP.spec_bind (sum_spec i5 v)
            rintro r2 ⟨hr2, hr2f⟩
            rw [hi5', hyv] at hr2
            cases r2 with
            | Err f =>
              have hf := hr2f f rfl
              subst hf
              simp only [Ledger.cents] at hr2
              apply (WP.spec_ok _).mpr
              refine ⟨m1.setCash a.val v1.val, Or.inl ⟨hs', .Range, ?_, rfl⟩, ⟨?_, ?_, ?_⟩, hlen2⟩
              · unfold saleStep; rw [ite_eq_left hneg', hm1, hy]; dsimp only; rw [← hr1]; dsimp only; rw [ite_eq_left hT', ← hr2]
              · rw [hset]; exact hA2
              · exact hL1.congr (by simp)
              · intro t ht; simpa using hTr1 t ht
            | Ok v2 =>
              simp only [Ledger.cents] at hr2
              step with Array.update_spec traded s v2 hl5 as ⟨a4, ha4⟩
              step as ⟨s1, hs1⟩
              refine ⟨(m1.setCash a.val v1.val).setTrd s.val v2.val, hs', ?_, by simp [hs1], ⟨?_, ?_, ?_⟩, hlen2⟩
              · unfold saleStep; rw [ite_eq_left hneg', hm1, hy]; dsimp only; rw [← hr1]; dsimp only; rw [ite_eq_left hT', ← hr2]
              · rw [hset]; exact hA2.congr (by simp) (by simp)
              · exact hL1.congr (by simp)
              · rw [ha4]; apply TrRep.set hTr1 s hs' v2
                · intro j _ hj; simp [setTrd_trd, hj]
                · simp [setTrd_trd]
          · rename_i hT
            have hT' : ¬ a.val = taxable.val := fun h => hT (UScalar.eq_of_val_eq h)
            step as ⟨s1, hs1⟩
            refine ⟨m1.setCash a.val v1.val, hs', ?_, by simp [hs1], ⟨?_, ?_, ?_⟩, hlen2⟩
            · simp [saleStep, hneg', hm1, hy, ← hr1, hT']
            · rw [hset]; exact hA2
            · exact hL1.congr (by simp)
            · intro t ht; simpa using hTr1 t ht
    · rename_i hneg
      have hneg' : ¬ pl a.val s.val < 0 := by rw [← hi']; simpa using hneg
      step as ⟨s1, hs1⟩
      refine ⟨m, hs', by simp [saleStep, hneg'], by simp [hs1], hrep⟩
  · rename_i hs
    have hs' : ¬ s.val < 2 := by simpa using hs
    apply (WP.spec_ok _).mpr
    exact ⟨m, Or.inr ⟨hs', rfl, rfl⟩, hrep, rfl⟩

theorem trade_account_loop0_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (taxable : Usize) (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ s, s < 2 → plan.val[a.val]!.val[s]!.val = pl a.val s)
    (hap : a.val < plan.val.length) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (traded : Array U64 2#usize)
      (s : Usize) (m : MS), 2 - s.val = n → a.val < accounts.val.length →
      TRep U LInv accounts.val lots traded m →
      books.postings.trade_account_loop0 I accounts taxable lots quote plan a traded s ⦃ res =>
        ∃ m1, salesN taxable.val q pl a.val n s.val m = (m1, res.2.2.2) ∧
          TRep U LInv res.1.val res.2.1 res.2.2.1 m1 ∧ res.1.val.length = accounts.val.length ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts lots traded s m hn ha hrep
    unfold books.postings.trade_account_loop0
    rw [loop]
    apply WP.spec_bind (trade_account_loop0_body_spec I U hc taxable quote plan a q pl hq hpl hap
      accounts lots traded s m ha hrep)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, lots1, tr1, s1⟩ := x
      obtain ⟨m1, hs, hst, hs1, hrep1, hlen1⟩ := hr
      have ha1 : a.val < acc1.val.length := by rw [hlen1]; exact ha
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) acc1 lots1 tr1 s1 m1 (by omega) ha1 hrep1)
      rintro res ⟨m2, hm, hrep2, hlen2⟩
      refine ⟨m2, ?_, hrep2, by rw [hlen2, hlen1]⟩
      rw [salesN, ite_eq_left hs, hst]; dsimp only; rw [← hs1]; exact hm
    | done y =>
      obtain ⟨acc1, lots1, tr1, f⟩ := y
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
positive, for the entry's cents or the account's cash at that moment, whichever is less; for
the taxable account the cents join the cents traded (a `Range` fault there leaves the purchase
standing). -/
def buyStepR (tx : ℕ) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (a s : ℕ) (m m' : MS)
    (f : Option books.postings.Fault) : Prop :=
  if 0 < pl a s then
    ∃ m1 g, BuyR tx q a s (min (pl a s).toNat (m.cash a)) m m1 g ∧
      match g with
      | some g' => m' = m1 ∧ f = some g'
      | none =>
        if a = tx then
          match sumV (m1.trd s) (min (pl a s).toNat (m.cash a)) with
          | none => m' = m1 ∧ f = some .Range
          | some t => m' = m1.setTrd s t ∧ f = none
        else m' = m1 ∧ f = none
  else m' = m ∧ f = none

/-- The purchases of sleeves `s`, `s + 1`, ... below two, with `n` the number left; the first
fault stops them. -/
def purchN (tx : ℕ) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (a : ℕ) :
    ℕ → ℕ → MS → MS → Option books.postings.Fault → Prop
  | 0, _, m, m', f => m' = m ∧ f = none
  | n + 1, s, m, m', f =>
    if s < 2 then
      ∃ m1 g, buyStepR tx q pl a s m m1 g ∧
        match g with
        | none => purchN tx q pl a n (s + 1) m1 m' f
        | some g' => m' = m1 ∧ f = some g'
    else m' = m ∧ f = none

theorem trade_account_loop1_body_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (taxable : Usize) (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ s, s < 2 → plan.val[a.val]!.val[s]!.val = pl a.val s)
    (hap : a.val < plan.val.length)
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (traded : Array U64 2#usize)
    (s : Usize) (m : MS) (ha : a.val < accounts.val.length)
    (hrep : TRep U LInv accounts.val lots traded m) :
    books.postings.trade_account_loop1.body I taxable quote plan a accounts lots traded s ⦃ r =>
      match r with
      | .cont (acc1, lots1, tr1, s1) =>
          ∃ m1, s.val < 2 ∧ buyStepR taxable.val q pl a.val s.val m m1 none ∧
            s1.val = s.val + 1 ∧ TRep U LInv acc1.val lots1 tr1 m1 ∧
            acc1.val.length = accounts.val.length ∧ m1.need = m.need ∧ m1.pay = m.pay
      | .done (acc1, lots1, tr1, f) =>
          ∃ m1, ((s.val < 2 ∧ ∃ g, buyStepR taxable.val q pl a.val s.val m m1 (some g) ∧
              f = some g) ∨ (¬ s.val < 2 ∧ m1 = m ∧ f = none)) ∧
            TRep U LInv acc1.val lots1 tr1 m1 ∧ acc1.val.length = accounts.val.length ∧
            m1.need = m.need ∧ m1.pay = m.pay ⦄ := by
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
      have ha' : a.val < accounts.val.length := ha
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec accounts a ha)
      intro a2 ha2
      obtain ⟨x, hx, hcx, hux⟩ := accRep_get hrep.1 ha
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
      apply WP.spec_bind (buy_sleeve_spec I U hc accounts taxable lots a s cents i2 m q hi2' ha hs' hrep.1 hrep.2.1)
      rintro ⟨r, acc1, lots1⟩ ⟨m1, g, hbuy, hr, hA1, hlen1, hL1, ht1, hn1, hp1⟩
      have hbuy' : BuyR taxable.val q a.val s.val (min (pl a.val s.val).toNat (m.cash a.val)) m m1 g := by
        rw [← hcv]; exact hbuy
      have hTr1 : TrRep traded m1 := fun t ht => by rw [ht1]; exact hrep.2.2 t ht
      cases g with
      | some g' =>
        subst hr
        apply (WP.spec_ok _).mpr
        refine ⟨m1, Or.inl ⟨hs', g', ?_, rfl⟩, ⟨hA1, hL1, hTr1⟩, hlen1, hn1, hp1⟩
        unfold buyStepR; rw [ite_eq_left hpos']
        exact ⟨m1, some g', hbuy', rfl, rfl⟩
      | none =>
        subst hr
        simp only [FRes]
        split
        · rename_i hT
          have hT' : a.val = taxable.val := by simp [hT]
          have hl5 : s.val < traded.val.length := by simp; omega
          apply WP.spec_bind (Array.index_usize_spec traded s hl5)
          intro i3 hi3
          have hi3' : i3.val = m1.trd s.val := by
            rw [ht1, hi3]; have := hrep.2.2 s.val hs'
            simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl5] using this
          apply WP.spec_bind (sum_spec i3 cents)
          rintro r1 ⟨hr1, hr1f⟩
          rw [hi3', hcv] at hr1
          cases r1 with
          | Err f =>
            have hf := hr1f f rfl
            subst hf
            simp only [Ledger.cents] at hr1
            apply (WP.spec_ok _).mpr
            refine ⟨m1, Or.inl ⟨hs', .Range, ?_, rfl⟩, ⟨hA1, hL1, hTr1⟩, hlen1, hn1, hp1⟩
            unfold buyStepR; rw [ite_eq_left hpos']
            refine ⟨m1, none, hbuy', ?_⟩
            dsimp only
            rw [ite_eq_left hT', ← hr1]
            exact ⟨rfl, rfl⟩
          | Ok v =>
            simp only [Ledger.cents] at hr1
            step with Array.update_spec traded s v hl5 as ⟨a4, ha4⟩
            step as ⟨s1, hs1⟩
            refine ⟨m1.setTrd s.val v.val, hs', ?_, by simp [hs1], ⟨?_, ?_, ?_⟩, hlen1, by simp [hn1], by simp [hp1]⟩
            · unfold buyStepR; rw [ite_eq_left hpos']
              refine ⟨m1, none, hbuy', ?_⟩
              dsimp only
              rw [ite_eq_left hT', ← hr1]
              exact ⟨rfl, rfl⟩
            · exact hA1.congr (by simp) (by simp)
            · exact hL1.congr (by simp)
            · rw [ha4]; apply TrRep.set hTr1 s hs' v
              · intro j _ hj; simp [setTrd_trd, hj]
              · simp [setTrd_trd]
        · rename_i hT
          have hT' : ¬ a.val = taxable.val := fun h => hT (UScalar.eq_of_val_eq h)
          step as ⟨s1, hs1⟩
          refine ⟨m1, hs', ?_, by simp [hs1], ⟨hA1, hL1, hTr1⟩, hlen1, hn1, hp1⟩
          unfold buyStepR; rw [ite_eq_left hpos']
          refine ⟨m1, none, hbuy', ?_⟩
          dsimp only
          rw [ite_eq_right hT']
          exact ⟨rfl, rfl⟩
    · rename_i hpos
      have hpos' : ¬ 0 < pl a.val s.val := by rw [← hi']; simpa using hpos
      step as ⟨s1, hs1⟩
      refine ⟨m, hs', by simp [buyStepR, hpos'], by simp [hs1], hrep, rfl, rfl⟩
  · rename_i hs
    have hs' : ¬ s.val < 2 := by simpa using hs
    apply (WP.spec_ok _).mpr
    exact ⟨m, Or.inr ⟨hs', rfl, rfl⟩, hrep, rfl, rfl, rfl⟩

theorem trade_account_loop1_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (taxable : Usize) (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ s, s < 2 → plan.val[a.val]!.val[s]!.val = pl a.val s)
    (hap : a.val < plan.val.length) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (traded : Array U64 2#usize)
      (s : Usize) (m : MS), 2 - s.val = n → a.val < accounts.val.length →
      TRep U LInv accounts.val lots traded m →
      books.postings.trade_account_loop1 I accounts taxable lots quote plan a traded s ⦃ res =>
        ∃ m1, purchN taxable.val q pl a.val n s.val m m1 res.2.2.2 ∧
          TRep U LInv res.1.val res.2.1 res.2.2.1 m1 ∧ res.1.val.length = accounts.val.length ∧
          m1.need = m.need ∧ m1.pay = m.pay ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts lots traded s m hn ha hrep
    unfold books.postings.trade_account_loop1
    rw [loop]
    apply WP.spec_bind (trade_account_loop1_body_spec I U hc taxable quote plan a q pl hq hpl hap
      accounts lots traded s m ha hrep)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, lots1, tr1, s1⟩ := x
      obtain ⟨m1, hs, hst, hs1, hrep1, hlen1, hn1, hp1⟩ := hr
      have ha1 : a.val < acc1.val.length := by rw [hlen1]; exact ha
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) acc1 lots1 tr1 s1 m1 (by omega) ha1 hrep1)
      rintro res ⟨m2, hm, hrep2, hlen2, hn2, hp2⟩
      refine ⟨m2, ?_, hrep2, by rw [hlen2, hlen1], by rw [hn2, hn1], by rw [hp2, hp1]⟩
      rw [purchN, ite_eq_left hs]
      refine ⟨m1, none, hst, ?_⟩
      rw [← hs1]; exact hm
    | done y =>
      obtain ⟨acc1, lots1, tr1, f⟩ := y
      obtain ⟨m1, hd, hrep1, hlen1, hn1, hp1⟩ := hr
      apply (WP.spec_ok _).mpr
      refine ⟨m1, ?_, hrep1, hlen1, hn1, hp1⟩
      rcases hd with ⟨hs, g, hst, rfl⟩ | ⟨hs, rfl, rfl⟩
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [purchN, ite_eq_left hs]
        exact ⟨m1, some g, hst, rfl, rfl⟩
      · have : n = 0 := by omega
        subst this; exact ⟨rfl, rfl⟩

/-- One account's trades: the sales, and if none faulted the purchases. -/
def tradeAccR (tx : ℕ) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (a : ℕ) (m m' : MS)
    (f : Option books.postings.Fault) : Prop :=
  match salesN tx q pl a 2 0 m with
  | (m1, some g) => m' = m1 ∧ f = some g
  | (m1, none) => purchN tx q pl a 2 0 m1 m' f

theorem trade_account_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots : L) (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize)) (a : Usize)
    (traded : Array U64 2#usize) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (m : MS)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ s, s < 2 → plan.val[a.val]!.val[s]!.val = pl a.val s)
    (hap : a.val < plan.val.length) (ha : a.val < accounts.val.length)
    (hrep : TRep U LInv accounts.val lots traded m) :
    books.postings.trade_account I accounts taxable lots quote plan a traded ⦃ p =>
      ∃ m1 f, tradeAccR taxable.val q pl a.val m m1 f ∧ p.1 = FRes f ∧
        TRep U LInv p.2.1.val p.2.2.1 p.2.2.2 m1 ∧ p.2.1.val.length = accounts.val.length ⦄ := by
  unfold books.postings.trade_account
  apply WP.spec_bind (trade_account_loop0_spec I U hc taxable quote plan a q pl hq hpl hap (2 - 0#usize.val)
    accounts lots traded 0#usize m rfl ha hrep)
  rintro ⟨acc1, lots1, tr1, fault⟩ ⟨m1, hm, hrep1, hlen1⟩
  have ha1 : a.val < acc1.val.length := by rw [hlen1]; exact ha
  cases fault with
  | none =>
    simp only at hm
    apply WP.spec_bind (trade_account_loop1_spec I U hc taxable quote plan a q pl hq hpl hap (2 - 0#usize.val)
      acc1 lots1 tr1 0#usize m1 rfl ha1 hrep1)
    rintro ⟨acc2, lots2, tr2, fault1⟩ ⟨m2, hm2, hrep2, hlen2, -, -⟩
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
def tradeFrom (tx : ℕ) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) :
    ℕ → ℕ → MS → MS → Option books.postings.Fault → Prop
  | 0, _, m, m', f => m' = m ∧ f = none
  | n + 1, a, m, m', f =>
    ∃ m1 g, tradeAccR tx q pl a m m1 g ∧
      match g with
      | none => tradeFrom tx q pl n (a + 1) m1 m' f
      | some g' => m' = m1 ∧ f = some g'

theorem trade_loop_body_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (taxable : Usize) (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ a s, a < plan.val.length → s < 2 → plan.val[a]!.val[s]!.val = pl a s)
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (traded : Array U64 2#usize)
    (a : Usize) (m : MS) (hle : plan.val.length ≤ accounts.val.length)
    (hrep : TRep U LInv accounts.val lots traded m) :
    books.postings.trade_loop.body I taxable quote plan accounts lots traded a ⦃ r =>
      match r with
      | .cont (acc1, lots1, tr1, a1) =>
          ∃ m1, a.val < plan.val.length ∧ tradeAccR taxable.val q pl a.val m m1 none ∧
            a1.val = a.val + 1 ∧ TRep U LInv acc1.val lots1 tr1 m1 ∧
            acc1.val.length = accounts.val.length
      | .done (acc1, lots1, tr1, f) =>
          ∃ m1, ((a.val < plan.val.length ∧ ∃ g, tradeAccR taxable.val q pl a.val m m1 (some g) ∧
              f = some g) ∨ (¬ a.val < plan.val.length ∧ m1 = m ∧ f = none)) ∧
            TRep U LInv acc1.val lots1 tr1 m1 ∧ acc1.val.length = accounts.val.length ⦄ := by
  unfold books.postings.trade_loop.body
  simp only [alloc.vec.Vec.len]
  split
  · rename_i hlt
    have hlt' : a.val < plan.val.length := by simpa [alloc.vec.Vec.len] using hlt
    apply WP.spec_bind (trade_account_spec I U hc accounts taxable lots quote plan a traded q pl m hq
      (fun s hs => hpl a.val s hlt' hs) hlt' (by omega) hrep)
    rintro ⟨r, acc1, lots1, tr1⟩ ⟨m1, f, hm, hr, hrep1, hlen1⟩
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

theorem trade_loop_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (taxable : Usize) (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ a s, a < plan.val.length → s < 2 → plan.val[a]!.val[s]!.val = pl a s)
    (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (traded : Array U64 2#usize)
      (a : Usize) (m : MS), plan.val.length - a.val = n → plan.val.length ≤ accounts.val.length →
      TRep U LInv accounts.val lots traded m →
      books.postings.trade_loop I accounts taxable lots quote plan traded a ⦃ res =>
        ∃ m1, tradeFrom taxable.val q pl n a.val m m1 res.2.2.2 ∧
          TRep U LInv res.1.val res.2.1 res.2.2.1 m1 ∧ res.1.val.length = accounts.val.length ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts lots traded a m hn hle hrep
    unfold books.postings.trade_loop
    rw [loop]
    apply WP.spec_bind (trade_loop_body_spec I U hc taxable quote plan q pl hq hpl accounts lots traded
      a m hle hrep)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, lots1, tr1, a1⟩ := x
      obtain ⟨m1, hlt, hst, ha1, hrep1, hlen1⟩ := hr
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) acc1 lots1 tr1 a1 m1 (by omega) (by rw [hlen1]; exact hle) hrep1)
      rintro res ⟨m2, hm, hrep2, hlen2⟩
      refine ⟨m2, ?_, hrep2, by rw [hlen2, hlen1]⟩
      refine ⟨m1, none, hst, ?_⟩
      rw [← ha1]; exact hm
    | done y =>
      obtain ⟨acc1, lots1, tr1, f⟩ := y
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
accounts. The cents traded start at nothing, so the model's `trd` starts at zero. -/
theorem trade_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots : L) (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize))
    (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (m : MS)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hpl : ∀ a s, a < plan.val.length → s < 2 → plan.val[a]!.val[s]!.val = pl a s)
    (hle : plan.val.length ≤ accounts.val.length) (hA : AccRep accounts.val m)
    (hL : LotsRep U LInv lots m) (h0 : ∀ s, s < 2 → m.trd s = 0) :
    books.postings.trade I accounts taxable lots quote plan ⦃ p =>
      ∃ m1 f, tradeFrom taxable.val q pl plan.val.length 0 m m1 f ∧
        (∀ t, p.1 = .Ok t → f = none ∧ TrRep t m1) ∧ (∀ g, p.1 = .Err g → f = some g) ∧
        AccRep p.2.1.val m1 ∧ p.2.1.val.length = accounts.val.length ∧ LotsRep U LInv p.2.2 m1 ⦄ := by
  unfold books.postings.trade
  have hz : TrRep (Array.repeat 2#usize 0#u64) m := by
    intro s hs
    rw [h0 s hs]
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> simp [Array.repeat_val]
  apply WP.spec_bind (trade_loop_spec I U hc taxable quote plan q pl hq hpl plan.val.length accounts
    lots (Array.repeat 2#usize 0#u64) 0#usize m (by simp) hle ⟨hA, hL, hz⟩)
  rintro ⟨acc1, lots1, tr1, fault⟩ ⟨m1, hm, ⟨hA1, hL1, hT1⟩, hlen1⟩
  simp only at hm hA1 hL1 hT1 hlen1
  cases fault with
  | none =>
    apply (WP.spec_ok _).mpr
    refine ⟨m1, none, by simpa using hm, ?_, fun g hg => (by cases hg), hA1, hlen1, hL1⟩
    intro t ht
    injection ht with ht; subst ht
    exact ⟨rfl, hT1⟩
  | some f =>
    apply (WP.spec_ok _).mpr
    refine ⟨m1, some f, by simpa using hm, fun t ht => (by cases ht), ?_, hA1, hlen1, hL1⟩
    intro g hg
    injection hg with hg; subst hg; rfl

/-! ## What the trades do, step by step -/

theorem soldT_le (h c q : ℕ) : soldT h c q ≤ h := by
  unfold soldT lotsSold
  split
  · exact le_rfl
  · exact Nat.min_le_left _ _

/-- What a sale of the sleeve leaves, when it pays: some units no more than were held went for
`p`, paid as the account is paid. -/
theorem sellM_some {tx : ℕ} {q : ℕ → ℕ} {a s c : ℕ} {m m' : MS} {p : ℕ}
    (h : sellM tx q a s c m = (m', some p)) :
    ∃ n, n ≤ m.held tx a s ∧ PayP (decide (a = tx)) n (q s) p ∧
      m' = (m.setHeld tx a s (m.held tx a s - n)).addPay a s p := by
  unfold sellM at h
  by_cases hT : a = tx
  · rw [ite_eq_left hT] at h
    injection h with h1 h2
    injection h2 with h2
    subst h2
    refine ⟨soldT (m.held tx a s) c (q s), soldT_le _ _ _, ?_, h1.symm⟩
    simp [PayP, hT]
  · rw [ite_eq_right hT] at h
    have hh : m.held tx a s = m.units a s := by simp [MS.held, hT]
    rw [hh]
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
        refine ⟨n, ?_, ?_, ?_⟩
        · unfold soldV at hsv
          cases hv : worthV (m.units a s) (q s) with
          | none => rw [hv] at hsv; simp at hsv
          | some v => rw [hv] at hsv; exact unitsSoldV_le hsv
        · simp [PayP, hT, hw]
        · exact h1.symm

@[simp] theorem held_setTrd (tx : ℕ) (m : MS) (s t j u : ℕ) : (m.setTrd s t).held tx j u = m.held tx j u := rfl

/-- What one sleeve's step leaves of the units held: nothing, or a sale of no more than were
held, paid as the account is paid, or a purchase of the units that its cents buy. -/
def SleeveEff (taxed : Bool) (qs h h' p c : ℕ) : Prop :=
  (h' = h ∧ p = 0 ∧ c = 0) ∨ (h' ≤ h ∧ PayP taxed (h - h') qs p ∧ c = 0) ∨
    (h < h' ∧ p = 0 ∧ 0 < c ∧ unitsForV c qs = some (h' - h))

/-- A step on sleeve `s` of account `a`, that was paid `p` for a sale and spent `c` on a purchase:
the account's cash, the payments, the row of what was spent, the cents traded, and what stays. -/
structure Eff (tx a s : ℕ) (m m1 : MS) (p c : ℕ) : Prop where
  cash : ∀ j, m1.cash j = if j = a then m.cash a + p - c else m.cash j
  fit : c ≤ m.cash a + p
  pay : ∀ j t, m1.pay j t = if j = a ∧ t = s then m.pay j t + p else m.pay j t
  tk : ∀ j, m1.tk j = if j = a then (if s = 0 then ((m.tk a).1 + c, (m.tk a).2)
    else ((m.tk a).1, (m.tk a).2 + c)) else m.tk j
  trd : ∀ t, m1.trd t = if a = tx ∧ t = s then m.trd t + p + c else m.trd t
  held : ∀ j t, ¬ (j = a ∧ t = s) → m1.held tx j t = m.held tx j t
  units : ∀ j, j ≠ a → m1.units j = m.units j
  lots : a ≠ tx → m1.lots = m.lots
  need : m1.need = m.need

theorem Eff.refl (tx a s : ℕ) (m : MS) : Eff tx a s m m 0 0 where
  cash j := by split <;> simp_all
  fit := by omega
  pay j t := by split <;> simp_all
  tk j := by split <;> simp_all
  trd t := by split <;> simp_all
  held _ _ _ := rfl
  units _ _ := rfl
  lots _ := rfl
  need := rfl

theorem saleStep_eff {tx : ℕ} {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a s : ℕ} {m m1 : MS}
    (h : saleStep tx q pl a s m = (m1, none)) :
    (¬ pl a s < 0 ∧ m1 = m) ∨ (pl a s < 0 ∧ ∃ p, Eff tx a s m m1 p 0 ∧
      SleeveEff (decide (a = tx)) (q s) (m.held tx a s) (m1.held tx a s) p 0) := by
  unfold saleStep at h
  by_cases hneg : pl a s < 0
  · rw [ite_eq_left hneg] at h
    right
    refine ⟨hneg, ?_⟩
    generalize hr : sellM tx q a s (-(pl a s)).toNat m = r at h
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
        have hsl : SleeveEff (decide (a = tx)) (q s) (m.held tx a s) (m.held tx a s - n) p 0 :=
          Or.inr (Or.inl ⟨Nat.sub_le _ _, by rwa [Nat.sub_sub_self hn], rfl⟩)
        by_cases hT : a = tx
        · rw [ite_eq_left hT] at h
          have etrd : ((m.setHeld tx a s (m.held tx a s - n)).addPay a s p).trd = m.trd := by simp
          rw [etrd] at h
          cases hst : sumV (m.trd s) p with
          | none => simp [hst] at h
          | some t =>
            rw [hst] at h
            obtain ⟨ht, -⟩ := sumV_some hst
            injection h with h1
            subst h1
            refine ⟨p, ⟨?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
            · intro j; simp only [setTrd_cash, setCash_cash, hcs']; simp [MS.addPay]
            · intro j t'; simp [MS.addPay, MS.setCash, MS.setTrd]
            · intro j; by_cases hj : j = a <;> simp [hj, MS.addPay, MS.setCash, MS.setTrd]
            · intro t'
              by_cases hts : t' = s
              · subst hts; simp [setTrd_trd, hT, ht]
              · simp [setTrd_trd, hts]
            · intro j t' hjt; simp [held_setHeld, hjt]
            · intro j hj; simp [setHeld_units, hT]
            · intro hne; exact absurd hT hne
            · simp
            · simpa [held_setHeld] using hsl
        · rw [ite_eq_right hT] at h
          injection h with h1
          subst h1
          refine ⟨p, ⟨?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · intro j; simp only [setCash_cash, hcs']; simp [MS.addPay]
          · intro j t'; simp [MS.addPay, MS.setCash]
          · intro j; by_cases hj : j = a <;> simp [hj, MS.addPay, MS.setCash]
          · intro t'; simp [hT]
          · intro j t' hjt; simp [held_setHeld, hjt]
          · intro j hj; simp [setHeld_units, hT, hj]
          · intro _; simp [setHeld_lots, hT]
          · simp
          · simpa [held_setHeld] using hsl
  · rw [ite_eq_right hneg] at h
    left
    exact ⟨hneg, by injection h with h; exact h.symm⟩

/-- A purchase's own effect, before the taxable account's cents traded are counted. -/
structure EffB (tx a s : ℕ) (m m1 : MS) (c : ℕ) : Prop where
  cash : ∀ j, m1.cash j = if j = a then m.cash a - c else m.cash j
  fit : c ≤ m.cash a
  pay : m1.pay = m.pay
  tk : ∀ j, m1.tk j = if j = a then (if s = 0 then ((m.tk a).1 + c, (m.tk a).2)
    else ((m.tk a).1, (m.tk a).2 + c)) else m.tk j
  trd : m1.trd = m.trd
  held : ∀ j t, ¬ (j = a ∧ t = s) → m1.held tx j t = m.held tx j t
  units : ∀ j, j ≠ a → m1.units j = m.units j
  lots : a ≠ tx → m1.lots = m.lots
  need : m1.need = m.need

theorem EffB.eff_of_ne {tx a s : ℕ} {m m1 : MS} {c : ℕ} (h : EffB tx a s m m1 c) (hne : a ≠ tx) :
    Eff tx a s m m1 0 c where
  cash j := by rw [h.cash]; simp
  fit := by have := h.fit; omega
  pay j t := by rw [h.pay]; simp
  tk := h.tk
  trd t := by rw [h.trd]; simp [hne]
  held := h.held
  units := h.units
  lots := h.lots
  need := h.need

theorem EffB.eff_of_tx {tx a s : ℕ} {m m1 : MS} {c : ℕ} (h : EffB tx a s m m1 c) (hT : a = tx)
    {t : ℕ} (ht : t = m1.trd s + c) : Eff tx a s m (m1.setTrd s t) 0 c where
  cash j := by simp [h.cash]
  fit := by have := h.fit; omega
  pay j t := by simp [h.pay]
  tk j := by simp [h.tk]
  trd u := by
    by_cases hu : u = s
    · subst hu; simp [setTrd_trd, h.trd, hT, ht]
    · simp [setTrd_trd, h.trd, hu]
  held j u hju := by simp [h.held j u hju]
  units j hj := by simp [h.units j hj]
  lots hne := absurd hT hne
  need := by simp [h.need]

theorem EffB.refl (tx a s : ℕ) (m : MS) : EffB tx a s m m 0 where
  cash j := by split <;> simp_all
  fit := by omega
  pay := rfl
  tk j := by split <;> simp_all
  trd := rfl
  held _ _ _ := rfl
  units _ _ := rfl
  lots _ := rfl
  need := rfl

theorem bought_effB {tx a s : ℕ} {m : MS} {c u : ℕ} (hc : c ≤ m.cash a) :
    EffB tx a s m (m.bought tx a s c u) c where
  cash j := by simp [bought_cash]
  fit := hc
  pay := by simp
  tk j := by
    by_cases hj : j = a <;> by_cases hs : s = 0 <;> simp [MS.bought, MS.addSpent, hj, hs]
  trd := by simp
  held j t hjt := by simp [held_bought, hjt]
  units j hj := by
    simp only [MS.bought, addSpent_units, setCash_units, setHeld_units]
    split
    · rfl
    · simp [hj]
  lots hne := by simp [MS.bought, setHeld_lots, hne]
  need := by simp

theorem buyStep_eff {tx : ℕ} {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a s : ℕ} {m m1 : MS}
    (h : buyStepR tx q pl a s m m1 none) :
    (¬ 0 < pl a s ∧ m1 = m) ∨ (0 < pl a s ∧ ∃ c, Eff tx a s m m1 0 c ∧ c ≤ (pl a s).toNat ∧
      (c < (pl a s).toNat → c = m.cash a) ∧
      SleeveEff (decide (a = tx)) (q s) (m.held tx a s) (m1.held tx a s) 0 c ∧
      m.held tx a s ≤ m1.held tx a s) := by
  unfold buyStepR at h
  by_cases hpos : 0 < pl a s
  · rw [ite_eq_left hpos] at h
    right
    refine ⟨hpos, ?_⟩
    obtain ⟨m2, g, hbuy, hrest⟩ := h
    cases g with
    | some g' => simp at hrest
    | none =>
      dsimp only at hrest
      generalize hcc : min (pl a s).toNat (m.cash a) = c at hbuy hrest
      have hcle : c ≤ (pl a s).toNat := by rw [← hcc]; exact Nat.min_le_left _ _
      have hcle2 : c ≤ m.cash a := by rw [← hcc]; exact Nat.min_le_right _ _
      have hcex : c < (pl a s).toNat → c = m.cash a := by
        intro hlt; rw [← hcc] at hlt ⊢; omega
      -- the purchase itself
      have hB : EffB tx a s m m2 c ∧ SleeveEff (decide (a = tx)) (q s) (m.held tx a s)
          (m2.held tx a s) 0 c ∧ m.held tx a s ≤ m2.held tx a s := by
        rcases hbuy with ⟨hz, rfl, -⟩ | ⟨-, -, -, hf⟩ | ⟨hz, hle, hT, ⟨u, hu, hu0, rfl, -⟩ | ⟨why, -, hf⟩⟩ |
          ⟨hz, hle, hT, ⟨hn, -, hf⟩ | ⟨hn, -, hf⟩ | ⟨u, hu, hu0, htop, -, hf⟩ | ⟨u, hu, hu0, hfit, rfl, -⟩⟩
        · subst hz
          exact ⟨EffB.refl _ _ _ _, Or.inl ⟨rfl, rfl, rfl⟩, le_rfl⟩
        · cases hf
        · refine ⟨bought_effB hle, Or.inr (Or.inr ⟨?_, rfl, Nat.pos_of_ne_zero hz, ?_⟩), ?_⟩
          · simpa [held_bought] using hu0
          · simpa [held_bought] using hu
          · simp [held_bought]
        · cases hf
        · cases hf
        · cases hf
        · cases hf
        · refine ⟨bought_effB hle, Or.inr (Or.inr ⟨?_, rfl, Nat.pos_of_ne_zero hz, ?_⟩), ?_⟩
          · simpa [held_bought] using hu0
          · simpa [held_bought] using hu
          · simp [held_bought]
      obtain ⟨hB, hS, hM⟩ := hB
      by_cases hT : a = tx
      · rw [ite_eq_left hT] at hrest
        cases hst : sumV (m2.trd s) c with
        | none => rw [hst] at hrest; simp at hrest
        | some t =>
          rw [hst] at hrest
          obtain ⟨ht, -⟩ := sumV_some hst
          obtain ⟨rfl, -⟩ := hrest
          exact ⟨c, hB.eff_of_tx hT ht, hcle, hcex, by simpa using hS, by simpa using hM⟩
      · rw [ite_eq_right hT] at hrest
        obtain ⟨rfl, -⟩ := hrest
        exact ⟨c, hB.eff_of_ne hT, hcle, hcex, hS, hM⟩
  · rw [ite_eq_right hpos] at h
    left
    exact ⟨hpos, h.1⟩

theorem saleStep_eff' {tx : ℕ} {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a s : ℕ} {m m1 : MS}
    (h : saleStep tx q pl a s m = (m1, none)) :
    ∃ p, Eff tx a s m m1 p 0 ∧
      SleeveEff (decide (a = tx)) (q s) (m.held tx a s) (m1.held tx a s) p 0 ∧
      (¬ pl a s < 0 → p = 0 ∧ m1 = m) := by
  rcases saleStep_eff h with ⟨hn, rfl⟩ | ⟨hn, p, hE, hS⟩
  · exact ⟨0, Eff.refl _ _ _ _, Or.inl ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨p, hE, hS, fun h' => absurd hn h'⟩

theorem buyStep_eff' {tx : ℕ} {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a s : ℕ} {m m1 : MS}
    (h : buyStepR tx q pl a s m m1 none) :
    ∃ c, Eff tx a s m m1 0 c ∧
      SleeveEff (decide (a = tx)) (q s) (m.held tx a s) (m1.held tx a s) 0 c ∧
      c ≤ (pl a s).toNat ∧ (c < (pl a s).toNat → c = m.cash a) ∧
      (¬ 0 < pl a s → c = 0 ∧ m1 = m) ∧ m.held tx a s ≤ m1.held tx a s := by
  rcases buyStep_eff h with ⟨hn, rfl⟩ | ⟨hn, c, hE, hc1, hc2, hS, hM⟩
  · exact ⟨0, Eff.refl _ _ _ _, Or.inl ⟨rfl, rfl, rfl⟩, Nat.zero_le _, fun h => absurd h (by omega),
      fun _ => ⟨rfl, rfl⟩, le_rfl⟩
  · exact ⟨c, hE, hS, hc1, hc2, fun h' => absurd hn h', hM⟩

/-- Everything one account's trades (with no fault) did, as numbers: what the sale of each
sleeve paid (`p0`, `p1`), what the purchase of each spent (`c0`, `c1`). -/
def AccEff (tx a : ℕ) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (m m' : MS) : Prop :=
  ∃ p0 p1 c0 c1 : ℕ,
    (∀ j, m'.cash j = if j = a then m.cash a + (p0 + p1) - (c0 + c1) else m.cash j) ∧
    c0 + c1 ≤ m.cash a + (p0 + p1) ∧
    (∀ j t, m'.pay j t = if j = a then m.pay j t + (if t = 0 then p0 else if t = 1 then p1 else 0)
      else m.pay j t) ∧
    (∀ j, m'.tk j = if j = a then ((m.tk a).1 + c0, (m.tk a).2 + c1) else m.tk j) ∧
    (∀ t, m'.trd t = m.trd t + if a = tx then
      (if t = 0 then p0 + c0 else if t = 1 then p1 + c1 else 0) else 0) ∧
    (∀ j t, j ≠ a → m'.held tx j t = m.held tx j t) ∧
    (∀ j, j ≠ a → m'.units j = m.units j) ∧ (a ≠ tx → m'.lots = m.lots) ∧
    (∀ s, s < 2 →
      SleeveEff (decide (a = tx)) (q s) (m.held tx a s) (m'.held tx a s)
        (if s = 0 then p0 else p1) (if s = 0 then c0 else c1) ∧
      (0 ≤ pl a s → (if s = 0 then p0 else p1) = 0 ∧ m.held tx a s ≤ m'.held tx a s) ∧
      (pl a s ≤ 0 → (if s = 0 then c0 else c1) = 0) ∧
      (if s = 0 then c0 else c1) ≤ (pl a s).toNat ∧
      ((if s = 0 then c0 else c1) < (pl a s).toNat → m'.cash a = 0))

theorem salesN_two {tx : ℕ} {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a : ℕ} {m m' : MS}
    (h : salesN tx q pl a 2 0 m = (m', none)) :
    ∃ mA, saleStep tx q pl a 0 m = (mA, none) ∧ saleStep tx q pl a 1 mA = (m', none) := by
  simp only [salesN, show (0 : ℕ) < 2 from by omega, show (1 : ℕ) < 2 from by omega, ite_true] at h
  generalize hsa : saleStep tx q pl a 0 m = r at h
  obtain ⟨mA, f⟩ := r
  cases f with
  | some g => simp at h
  | none =>
    refine ⟨mA, rfl, ?_⟩
    dsimp only at h
    generalize hsb : saleStep tx q pl a 1 mA = r2 at h
    obtain ⟨mB, f2⟩ := r2
    cases f2 with
    | some g => simp at h
    | none =>
      dsimp only at h
      simp at h
      rw [← h]

theorem purchN_two {tx : ℕ} {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a : ℕ} {m m' : MS}
    (h : purchN tx q pl a 2 0 m m' none) :
    ∃ mC, buyStepR tx q pl a 0 m mC none ∧ buyStepR tx q pl a 1 mC m' none := by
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

theorem tradeAcc_eff {tx : ℕ} {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {a : ℕ} {m m' : MS}
    (h : tradeAccR tx q pl a m m' none) : AccEff tx a q pl m m' := by
  unfold tradeAccR at h
  generalize hsl : salesN tx q pl a 2 0 m = r at h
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
    refine ⟨p0, p1, c0, c1, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · intro t
      by_cases hT : a = tx <;> by_cases ht0 : t = 0 <;> by_cases ht1 : t = 1 <;>
        simp [E3.trd, E2.trd, E1.trd, E0.trd, hT, ht0, ht1] <;> omega
    · intro j t hj
      rw [E3.held j t (by simp [hj]), E2.held j t (by simp [hj]), E1.held j t (by simp [hj]),
        E0.held j t (by simp [hj])]
    · intro j hj
      rw [E3.units j hj, E2.units j hj, E1.units j hj, E0.units j hj]
    · intro hne
      rw [E3.lots hne, E2.lots hne, E1.lots hne, E0.lots hne]
    · intro s hs
      have hcase : s = 0 ∨ s = 1 := by omega
      rcases hcase with rfl | rfl
      · have hh : m'.held tx a 0 = mC.held tx a 0 := E3.held a 0 (by simp)
        have hh2 : mB.held tx a 0 = mA.held tx a 0 := E1.held a 0 (by simp)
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
      · have hh : m'.held tx a 1 = mC.held tx a 1 ∨ True := Or.inr trivial
        have hh2 : mC.held tx a 1 = mB.held tx a 1 := E2.held a 1 (by simp)
        have hh0 : mA.held tx a 1 = m.held tx a 1 := E0.held a 1 (by simp)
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
def RowL (tx : ℕ) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (m0 m : MS) (j : ℕ) : Prop :=
  ∃ p0 p1 c0 c1 : ℕ,
    m.cash j + (c0 + c1) = m0.cash j + (p0 + p1) ∧ c0 + c1 ≤ m0.cash j + (p0 + p1) ∧
    m.pay j 0 = p0 ∧ m.pay j 1 = p1 ∧ m.tk j = (c0, c1) ∧
    ∀ s, s < 2 →
      SleeveEff (decide (j = tx)) (q s) (m0.held tx j s) (m.held tx j s)
        (if s = 0 then p0 else p1) (if s = 0 then c0 else c1) ∧
      (0 ≤ pl j s → (if s = 0 then p0 else p1) = 0 ∧ m0.held tx j s ≤ m.held tx j s) ∧
      (pl j s ≤ 0 → (if s = 0 then c0 else c1) = 0) ∧
      (if s = 0 then c0 else c1) ≤ (pl j s).toNat ∧
      ((if s = 0 then c0 else c1) < (pl j s).toNat → m.cash j = 0)

/-- The state after the first `k` accounts' trades. -/
structure TI (tx : ℕ) (q : ℕ → ℕ) (pl : ℕ → ℕ → ℤ) (m0 : MS) (k : ℕ) (m : MS) : Prop where
  rest : ∀ j, k ≤ j → m.cash j = m0.cash j ∧ m.units j = m0.units j ∧ m.pay j = m0.pay j ∧
    m.tk j = m0.tk j
  rows : ∀ j, j < k → RowL tx q pl m0 m j
  lots : tx ≥ k → m.lots = m0.lots ∧ m.trd = m0.trd
  trd : ∀ t, t < 2 → m.trd t = m.pay tx t + (if t = 0 then (m.tk tx).1 else (m.tk tx).2)

theorem TI.start {tx : ℕ} {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {m0 : MS} (hp : ∀ j t, m0.pay j t = 0)
    (hk : ∀ j, m0.tk j = (0, 0)) (ht : ∀ t, m0.trd t = 0) : TI tx q pl m0 0 m0 where
  rest _ _ := ⟨rfl, rfl, rfl, rfl⟩
  rows j hj := absurd hj (by omega)
  lots _ := ⟨rfl, rfl⟩
  trd t _ := by rw [ht, hp, hk]; split <;> rfl

theorem TI.step {tx : ℕ} {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {m0 : MS} (hp : ∀ j t, m0.pay j t = 0)
    (hk : ∀ j, m0.tk j = (0, 0)) {k : ℕ} {m m' : MS} (hI : TI tx q pl m0 k m)
    (h : tradeAccR tx q pl k m m' none) : TI tx q pl m0 (k + 1) m' := by
  obtain ⟨p0, p1, c0, c1, hcash, hfit, hpay, htk, htrd, hheld, hunits, hlots, hsl⟩ := tradeAcc_eff h
  obtain ⟨r1, r2, r3, r4⟩ := hI.rest k le_rfl
  have hpk : ∀ t, m.pay k t = 0 := fun t => by rw [r3, hp]
  have htk0 : m.tk k = (0, 0) := by rw [r4, hk]
  have hcm : m.cash k = m0.cash k := r1
  have hheld0 : ∀ s, s < 2 → m.held tx k s = m0.held tx k s := by
    intro s hs
    unfold MS.held
    by_cases hT : k = tx
    · simp only [hT, ite_true]
      exact (hI.lots (by omega)).1 ▸ rfl
    · simp only [hT, ite_false]
      rw [r2]
  refine ⟨?_, ?_, ?_, ?_⟩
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
        rw [hheld0 s hs] at this
        exact this
    · obtain ⟨q0, q1, d0, d1, g1, g2, g3, g4, g5, g6⟩ := hI.rows j (by omega)
      refine ⟨q0, q1, d0, d1, ?_, g2, ?_, ?_, ?_, ?_⟩
      · rw [hcash j, ite_eq_right hjk]; exact g1
      · rw [hpay j 0, ite_eq_right hjk]; exact g3
      · rw [hpay j 1, ite_eq_right hjk]; exact g4
      · rw [htk j, ite_eq_right hjk]; exact g5
      · intro s hs
        obtain ⟨u1, u2, u3, u4, u5⟩ := g6 s hs
        refine ⟨?_, fun h0 => ⟨(u2 h0).1, by rw [hheld j s hjk]; exact (u2 h0).2⟩, u3, u4, ?_⟩
        · rw [hheld j s hjk]; exact u1
        · intro hlt; rw [hcash j, ite_eq_right hjk]; exact u5 hlt
  · intro hT
    have hne : k ≠ tx := by omega
    obtain ⟨l1, l2⟩ := hI.lots (by omega)
    refine ⟨?_, ?_⟩
    · rw [hlots hne, l1]
    · funext t; rw [htrd t, l2]; simp [hne]
  · intro t ht
    rw [htrd t, hpay tx t, htk tx]
    have := hI.trd t ht
    by_cases hT : k = tx
    · subst hT
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp at this ⊢; omega
      · simp at this ⊢; omega
    · have hT' : ¬ tx = k := fun h => hT h.symm
      simp only [hT', ite_false, hT]
      simpa using this

theorem tradeFrom_ti {tx : ℕ} {q : ℕ → ℕ} {pl : ℕ → ℕ → ℤ} {m0 : MS} (hp : ∀ j t, m0.pay j t = 0)
    (hk : ∀ j, m0.tk j = (0, 0)) :
    ∀ (n k : ℕ) (m m' : MS), TI tx q pl m0 k m → tradeFrom tx q pl n k m m' none →
      TI tx q pl m0 (k + n) m' := by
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

/-- What a successful `trade` does (see `trade_laws`), for the accounts `A'`, the lots `lots'` and the
cents traded `t` it returned. -/
def TradeOkWith {L : Type} (U : L → ℕ → ℕ) (taxable : Usize)
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (A' : alloc.vec.Vec books.postings.Account) (lots' : L)
    (t : Array U64 2#usize) (paid spent : ℕ → ℕ → ℕ) : Prop :=
  A'.val.length = accounts.val.length ∧
      (∀ j, plan.val.length ≤ j → j < accounts.val.length →
        cashAt A'.val j = cashAt accounts.val j ∧
        ∀ s < 2, unitsOf A'.val j s = unitsOf accounts.val j s) ∧
      (plan.val.length ≤ taxable.val → ∀ s < 2, U lots' s = U lots s) ∧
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
            heldAt U taxable.val A'.val lots' j s = heldAt U taxable.val accounts.val lots j s) ∧
        (∀ s < 2, t.val[s]!.val =
          if taxable.val < plan.val.length then paid taxable.val s + spent taxable.val s else 0) ∧
        (∀ j < plan.val.length, ∀ s < 2,
          (heldAt U taxable.val A'.val lots' j s = heldAt U taxable.val accounts.val lots j s ∧
              paid j s = 0 ∧ spent j s = 0) ∨
          (heldAt U taxable.val A'.val lots' j s ≤ heldAt U taxable.val accounts.val lots j s ∧
              PayP (decide (j = taxable.val))
                (heldAt U taxable.val accounts.val lots j s - heldAt U taxable.val A'.val lots' j s)
                (quoteAt quote s) (paid j s) ∧ spent j s = 0) ∨
          (heldAt U taxable.val accounts.val lots j s < heldAt U taxable.val A'.val lots' j s ∧
              paid j s = 0 ∧ 0 < spent j s ∧
              unitsForV (spent j s) (quoteAt quote s) =
                some (heldAt U taxable.val A'.val lots' j s -
                  heldAt U taxable.val accounts.val lots j s)))

/-- `TradeOkWith` for some `paid` and `spent`. -/
def TradeOk {L : Type} (U : L → ℕ → ℕ) (taxable : Usize)
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (quote : Array U64 2#usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (A' : alloc.vec.Vec books.postings.Account) (lots' : L)
    (t : Array U64 2#usize) : Prop :=
  ∃ paid spent : ℕ → ℕ → ℕ, TradeOkWith U taxable accounts lots quote plan A' lots' t paid spent

/-- What a successful `trade` does, in plain terms. The accounts are indexed as the plan is; for
each account in the plan there are the cents `paid j s` its sale of sleeve `s` paid (nothing
unless the plan's entry is negative) and the cents `spent j s` its purchase spent (nothing unless
the entry is positive):
* (a) the cash after, plus what the purchases spent, is the cash before plus what the sales paid;
* (b) a purchase spends no more than its planned cents, and less only when no cash is left; with
  no purchase planned the cash does not fall;
* (c) an account whose row is zero is untouched, cash and shares;
* (d) the cents traded are the taxable account's sales paid and purchases spent, sleeve by
  sleeve (none when the taxable account is not in the plan);
* (e) a sleeve's shares are as they were; or fewer, by the shares the sale paid for, as the
  account is paid for them; or more, by the shares the purchase's cents buy.
The accounts beyond the plan, and the lots when the taxable account is beyond it, are untouched. -/
theorem trade_laws {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop} (hc : LotsContract I U LInv)
    (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize) (lots : L) (hLI : LInv lots)
    (quote : Array U64 2#usize) (plan : alloc.vec.Vec (Array I64 2#usize))
    (hle : plan.val.length ≤ accounts.val.length) :
    books.postings.trade I accounts taxable lots quote plan ⦃ p => LInv p.2.2 ∧ ∀ t, p.1 = .Ok t →
      TradeOk U taxable accounts lots quote plan p.2.1 p.2.2 t ⦄ := by
  unfold TradeOk TradeOkWith
  have hA0 := mStart_accRep U accounts.val lots 0
  have hL0 := mStart_lotsRep U accounts.val lots hLI 0
  apply WP.spec_mono (trade_spec I U hc accounts taxable lots quote plan (quoteAt quote) (planAt plan)
    (mStart U accounts.val lots 0) (fun s _ => rfl) (fun a s _ _ => rfl) hle hA0 hL0 (fun s _ => rfl))
  rintro ⟨r, A', lots'⟩ ⟨m1, f, hm, hT, -, hA, hlen, hL⟩
  refine ⟨hL.inv, fun t ht => ?_⟩
  obtain ⟨hf, hTr⟩ := hT t ht
  subst hf
  have hTI : TI taxable.val (quoteAt quote) (planAt plan) (mStart U accounts.val lots 0)
      (0 + plan.val.length) m1 :=
    tradeFrom_ti (fun _ _ => rfl) (fun _ => rfl) plan.val.length 0 _ m1
      (TI.start (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)) hm
  rw [Nat.zero_add] at hTI
  have hc1 : ∀ j, j < accounts.val.length → cashAt A'.val j = m1.cash j := fun j hj =>
    cashAt_rep hA (by rw [hlen]; exact hj)
  have hc0 : ∀ j, j < accounts.val.length → cashAt accounts.val j = (mStart U accounts.val lots 0).cash j :=
    fun j hj => cashAt_rep hA0 hj
  have hh1 : ∀ j s, j < accounts.val.length → s < 2 →
      heldAt U taxable.val A'.val lots' j s = m1.held taxable.val j s := fun j s hj hs =>
    (heldAt_rep hA hL (by rw [hlen]; exact hj) hs).symm
  have hh0 : ∀ j s, j < accounts.val.length → s < 2 →
      heldAt U taxable.val accounts.val lots j s = (mStart U accounts.val lots 0).held taxable.val j s :=
    fun j s _ hs => (heldAt_start U _ _ _ _ _ _ hs).symm
  obtain ⟨paid, hpaid⟩ : ∃ paid : ℕ → ℕ → ℕ, ∀ j s, paid j s = if s = 0 then m1.pay j 0 else m1.pay j 1 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨spent, hspent⟩ : ∃ spent : ℕ → ℕ → ℕ,
      ∀ j s, spent j s = if s = 0 then (m1.tk j).1 else (m1.tk j).2 := ⟨_, fun _ _ => rfl⟩
  have hcash : ∀ j, j < plan.val.length →
      m1.cash j + (spent j 0 + spent j 1) = (mStart U accounts.val lots 0).cash j + (paid j 0 + paid j 1) := by
    intro j hj
    obtain ⟨p0, p1, c0, c1, e1, e2, e3, e4, e5, e6⟩ := hTI.rows j hj
    simp only [hpaid, hspent, ↓reduceIte, e3, e4, e5, show (1 : ℕ) ≠ 0 from by omega]
    omega
  have row : ∀ j, j < plan.val.length → ∀ s, s < 2 →
      SleeveEff (decide (j = taxable.val)) (quoteAt quote s) ((mStart U accounts.val lots 0).held taxable.val j s)
        (m1.held taxable.val j s) (paid j s) (spent j s) ∧
      (0 ≤ planAt plan j s → paid j s = 0 ∧
        (mStart U accounts.val lots 0).held taxable.val j s ≤ m1.held taxable.val j s) ∧
      (planAt plan j s ≤ 0 → spent j s = 0) ∧ spent j s ≤ (planAt plan j s).toNat ∧
      (spent j s < (planAt plan j s).toNat → m1.cash j = 0) := by
    intro j hj s hs
    obtain ⟨p0, p1, c0, c1, e1, e2, e3, e4, e5, e6⟩ := hTI.rows j hj
    have := e6 s hs
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · simpa [hpaid, hspent, e3, e4, e5] using this
    · simpa [hpaid, hspent, e3, e4, e5] using this
  refine ⟨paid, spent, hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hja
    obtain ⟨e1, e2, -, -⟩ := hTI.rest j hj
    refine ⟨by rw [hc1 j hja, hc0 j hja, e1], fun s hs => ?_⟩
    rw [unitsOf_rep hA (by rw [hlen]; exact hja) hs, unitsOf_rep hA0 hja hs, e2]
  · intro hj s hs
    obtain ⟨e1, e2⟩ := hTI.lots hj
    rw [hL s hs, e1]
    exact (hL0 s hs).symm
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
  · intro s hs
    by_cases hT : taxable.val < plan.val.length
    · simp only [hT, ite_true]
      rw [hTr s hs, hTI.trd s hs, hpaid, hspent]
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp
    · simp only [hT, ite_false]
      obtain ⟨e1, e2⟩ := hTI.lots (by omega)
      rw [hTr s hs, e2]; rfl
  · intro j hj s hs
    have hja : j < accounts.val.length := by omega
    rw [hh1 j s hja hs, hh0 j s hja hs]
    exact (row j hj s hs).1

/-! ## The review -/

theorem spec_ok_val {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ v, m = .ok v ∧ p v := by
  cases hm : m with
  | ret v => exact ⟨v, rfl, by rw [hm] at h; exact (WP.spec_ok _).mp h⟩
  | vis e k => rw [hm] at h; simp [WP.spec_vis] at h
  | div => rw [hm] at h; simp at h

/-- The plan the review's `review_plan` gives, when it gives one: from the worth `W` of the lots'
sleeves, the order of the accounts and the shift (see `review_plan_spec`). -/
def PlanOk (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (W quote : Array U64 2#usize) (floor : U64) (shift : I64) (buy sell : alloc.vec.Vec Usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) : Prop :=
  ∃ es rem, fillV shift.val ((ordNat (reviewOrder shift buy sell)).map
      (entryAt accounts.val taxable.val W quote (wOf accounts.val taxable.val floor.val))) =
      some (es, rem) ∧ plan.val.length = accounts.val.length ∧
    ∀ j < accounts.val.length, ∃ arr r0 r1, plan.val[j]? = some arr ∧
      arr.val = [r0, r1] ∧
      r0.val = exchangeFor j (ordNat (reviewOrder shift buy sell)) es ∧
      r1.val = wOf accounts.val taxable.val floor.val j -
        exchangeFor j (ordNat (reviewOrder shift buy sell)) es

/-- Why `review_plan` gives no plan: an account's spare cash is out of range, or the shift
cannot be filled. -/
def PlanFault (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (W quote : Array U64 2#usize) (floor : U64) (shift : I64) (buy sell : alloc.vec.Vec Usize) : Prop :=
  (∃ j < accounts.val.length, ∃ acct, accounts.val[j]? = some acct ∧
      hi < (spareAt floor.val taxable.val j acct : ℤ)) ∨
    fillV shift.val ((ordNat (reviewOrder shift buy sell)).map
      (entryAt accounts.val taxable.val W quote (wOf accounts.val taxable.val floor.val))) = none

theorem hcast128' (x : U64) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  simp only [UScalar.hcast_val_eq]
  have : (x.val : ℤ) < 2 ^ 64 := by scalar_tac
  rw [Int.bmod_eq_of_le] <;> norm_num; omega

theorem spec_eq {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    m ⦃ y => p y ∧ m = .ok y ⦄ := by
  obtain ⟨v, hv, hp⟩ := spec_ok_val h
  rw [hv]
  exact (WP.spec_ok _).mpr ⟨hp, rfl⟩

theorem ledger_review_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (cash : books.ledger.Cash) (who : books.ledger.Who)
    (lots : L) (hLI : LInv lots)
    (taxable month : Usize) (quote : Array U64 2#usize) (floor : U64) (shift : I64)
    (buy sell : alloc.vec.Vec Usize)
    (fee_rate : U64)
    (hord : ∀ a ∈ ordNat (reviewOrder shift buy sell), a < cash.accounts.val.length)
    (hnd : (ordNat (reviewOrder shift buy sell)).Nodup) :
    books.ledger.review I cash who lots taxable month quote floor shift buy sell fee_rate ⦃ p =>
      LInv p.2.2.2 ∧ p.2.2.1 = { who with tax_month := month } ∧
      ∃ W : Array U64 2#usize, (∀ s < 2, W.val[s]!.val = lotsWorth (U lots s) (quoteAt quote s)) ∧
        ((p.1 = .Err .Range ∧ p.2.1 = cash ∧ p.2.2.2 = lots ∧
            PlanFault cash.accounts taxable W quote floor shift buy sell) ∨
          ∃ plan, PlanOk cash.accounts taxable W quote floor shift buy sell plan ∧
            ((∃ g A' lots', books.postings.trade I cash.accounts taxable lots quote plan =
                .ok (.Err g, A', lots') ∧ p.1 = .Err g ∧ p.2.1 = { cash with accounts := A' } ∧
                p.2.2.2 = lots') ∨
             (∃ t A' lots', books.postings.trade I cash.accounts taxable lots quote plan =
                .ok (.Ok t, A', lots') ∧
                TradeOk U taxable cash.accounts lots quote plan A' lots' t ∧ p.2.2.2 = lots' ∧
                ((feeV t.val[0]!.val t.val[1]!.val fee_rate.val = none ∧ p.1 = .Err .Range ∧
                    p.2.1 = { cash with accounts := A' }) ∨
                  ∃ c : U64, feeV t.val[0]!.val t.val[1]!.val fee_rate.val = some c.val ∧
                    p.1 = .Ok c ∧ p.2.1.accounts = A' ∧ p.2.1.overdue = cash.overdue ∧
                    p.2.1.bill.val = clampV (cash.bill.val + c.val))))) ⦄ := by
  unfold books.ledger.review
  step with Array.index_usize_spec quote books.postings.STOCK (by simp [stock_val]) as ⟨i, hi⟩
  obtain ⟨i1, hi1, hi1v⟩ := hc.worth lots hLI books.postings.STOCK i (by simp [stock_val])
  rw [hi1]; simp only [bind_ok]
  step with Array.index_usize_spec quote books.postings.BOND (by simp [bond_val]) as ⟨i2, hi2⟩
  obtain ⟨i3, hi3, hi3v⟩ := hc.worth lots hLI books.postings.BOND i2 (by simp [bond_val])
  rw [hi3]; simp only [bind_ok]
  have hW : ∀ s < 2, (Array.make 2#usize [i1, i3]).val[s]!.val = lotsWorth (U lots s) (quoteAt quote s) := by
    intro s hs
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · simp [Array.make, hi1v, stock_val, hi, quoteAt]
    · simp [Array.make, hi3v, bond_val, hi2, quoteAt]
  apply WP.spec_bind (review_plan_spec cash.accounts taxable (Array.make 2#usize [i1, i3]) quote floor
    shift buy sell hord hnd)
  intro r hr
  rcases hr with ⟨plan, es, rem, rfl, hfill, hlen, rows⟩ | ⟨rfl, hflt⟩
  · simp only [branch_Ok', bind_ok]
    apply WP.spec_bind (spec_eq (trade_laws I U hc cash.accounts taxable lots hLI quote plan (by omega)))
    rintro ⟨r1, v, lots1⟩ ⟨hpost, heq⟩
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
    intro cf hcf
    cases r1 with
    | Err g =>
      dsimp only at hcf
      subst hcf
      dsimp only
      simp only [from_residual_same, bind_ok]
      apply (WP.spec_ok _).mpr
      exact ⟨hpost.1, rfl, Array.make 2#usize [i1, i3], hW, Or.inr ⟨plan, ⟨es, rem, hfill, hlen, rows⟩,
        Or.inl ⟨g, v, lots1, heq, rfl, rfl, rfl⟩⟩⟩
    | Ok t =>
      dsimp only at hcf
      subst hcf
      dsimp only
      have hT := hpost.2 t rfl
      apply WP.spec_bind (fee_spec t fee_rate)
      intro fo hfp
      apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
      intro cf2 hcf2
      cases fo with
      | Err f =>
        have hf := hfp.2 f rfl
        dsimp only at hcf2
        subst hf hcf2
        dsimp only
        simp only [from_residual_same, bind_ok]
        apply (WP.spec_ok _).mpr
        refine ⟨hpost.1, rfl, Array.make 2#usize [i1, i3], hW, Or.inr ⟨plan, ⟨es, rem, hfill, hlen, rows⟩,
          Or.inr ⟨t, v, lots1, heq, hT, rfl, Or.inl ⟨?_, rfl, rfl⟩⟩⟩⟩
        have := hfp.1
        simpa [Ledger.cents] using this.symm
      | Ok c =>
        dsimp only at hcf2
        subst hcf2
        dsimp only
        step as ⟨i4, hi4⟩
        have hcb := c.hBounds
        have hbb := cash.bill.hBounds
        have hi4' : i4.val = c.val := by rw [hi4]; exact hcast128' c
        step with owe_spec cash.bill i4 (by
          have := i4.hBounds
          constructor <;> scalar_tac) as ⟨b, hb⟩
        refine ⟨hpost.1, Array.make 2#usize [i1, i3], hW, Or.inr ⟨plan, ⟨es, rem, hfill, hlen, rows⟩,
          Or.inr ⟨t, v, lots1, heq, hT, rfl, Or.inr ⟨c, ?_, rfl, rfl, ?_⟩⟩⟩⟩
        · have := hfp.1
          simpa [Ledger.cents] using this.symm
        · simp only [hb, hi4']
  · simp only [branch_Err', bind_ok, from_residual_same]
    apply (WP.spec_ok _).mpr
    exact ⟨hLI, rfl, Array.make 2#usize [i1, i3], hW, Or.inl ⟨rfl, rfl, rfl, hflt⟩⟩

/-- A review that succeeds, in full: the plan `review_plan` produced (from the lots' worth `W`),
the trade of that plan with its accounts, lots and traded cents `t`, with the very `paid` and
`spent` that `TradeOkWith` speaks of, the fee `c` that `fee` computes from `t`, and the bill grown
by it (as `owe` clamps it). As a consequence of those same `paid` and `spent`, the accounts'
cash after, plus what the purchases spent, is their cash before, plus what the sales paid: no
money moves in or out of the accounts but through the lots, and the fee goes to the bill, not to
any account. -/
theorem ledger_review_laws {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (cash : books.ledger.Cash) (who : books.ledger.Who)
    (lots : L) (hLI : LInv lots) (taxable month : Usize) (quote : Array U64 2#usize) (floor : U64)
    (shift : I64) (buy sell : alloc.vec.Vec Usize) (fee_rate : U64)
    (hord : ∀ a ∈ ordNat (reviewOrder shift buy sell), a < cash.accounts.val.length)
    (hnd : (ordNat (reviewOrder shift buy sell)).Nodup) :
    books.ledger.review I cash who lots taxable month quote floor shift buy sell fee_rate ⦃ p =>
      LInv p.2.2.2 ∧ ∀ c, p.1 = .Ok c →
        p.2.2.1.tax_month = month ∧
        ∃ W : Array U64 2#usize, (∀ s < 2, W.val[s]!.val = lotsWorth (U lots s) (quoteAt quote s)) ∧
        ∃ plan t A' lots' paid spent,
          PlanOk cash.accounts taxable W quote floor shift buy sell plan ∧
          books.postings.trade I cash.accounts taxable lots quote plan = .ok (.Ok t, A', lots') ∧
          TradeOkWith U taxable cash.accounts lots quote plan A' lots' t paid spent ∧
          p.2.2.2 = lots' ∧ p.2.1.accounts = A' ∧ p.2.1.overdue = cash.overdue ∧
          feeV t.val[0]!.val t.val[1]!.val fee_rate.val = some c.val ∧
          p.2.1.bill.val = clampV (cash.bill.val + c.val) ∧
          (∑ j ∈ Finset.range cash.accounts.val.length, cashAt A'.val j) +
              ∑ j ∈ Finset.range cash.accounts.val.length, (spent j 0 + spent j 1) =
            (∑ j ∈ Finset.range cash.accounts.val.length, cashAt cash.accounts.val j) +
              ∑ j ∈ Finset.range cash.accounts.val.length, (paid j 0 + paid j 1) ⦄ := by
  apply WP.spec_mono (ledger_review_spec I U hc cash who lots hLI taxable month quote floor shift buy sell
    fee_rate hord hnd)
  rintro ⟨r, cash', who', lots'⟩ ⟨hinv, hw, W, hW, hcase⟩
  refine ⟨hinv, fun c hr => ?_⟩
  simp only at hw hr hcase ⊢
  rcases hcase with ⟨h1, -⟩ | ⟨plan, hplan, hcase⟩
  · rw [h1] at hr; cases hr
  · obtain ⟨es, rem, hfill, hlen, rows⟩ := hplan
    rcases hcase with ⟨g, A', lots'', -, h1, -⟩ | ⟨t, A', lots'', heq, ⟨paid, spent, hT⟩, hl, hf⟩
    · rw [h1] at hr; cases hr
    · rcases hf with ⟨-, h1, -⟩ | ⟨c', hfee, h1, hacc, hod, hbill⟩
      · rw [h1] at hr; cases hr
      · rw [h1] at hr
        injection hr with hr
        subst hr
        refine ⟨by rw [hw], W, hW, plan, t, A', lots'', paid, spent, ⟨es, rem, hfill, hlen, rows⟩, heq, hT,
          hl, hacc, hod, hfee, hbill, ?_⟩
        have hca := hT.2.2.2.1
        have := Finset.sum_congr rfl (fun j (hj : j ∈ Finset.range cash.accounts.val.length) =>
          hca j (by rw [hlen]; exact Finset.mem_range.1 hj))
        rw [hacc] at *
        simpa only [Finset.sum_add_distrib] using this

end Merrillfront.Simulator.Ledger
