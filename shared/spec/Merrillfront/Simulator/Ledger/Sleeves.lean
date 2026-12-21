module

public import Merrillfront.Simulator.Ledger.Flows

/-!
# Selling a sleeve, and the state the trades are stated on

A sleeve of shares is sold for the cents asked, rounded up in share units, so the sale pays at
least the cents unless the sleeve ran out; the cents beyond what was asked stay as the account's
cash.

The trades move an account's own units; the taxable account's lots are not traded here (its units
stay zero, and the order sells and buys its lots by list). Section 1 is what the real lots pay for
units, which the death proofs bound. Section 2 proves what selling a sleeve does. Section 3 is the
state `MS` on which `Trade.lean` writes the trades of a plan as plain numbers, and section 3.2 the
agreement of the Rust values with it.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger


/-! ## 1. What units pay -/

/-- What the real lots pay for `u` share units at quote `q`: their worth, or the largest amount when
the product does not fit. -/
def lotsWorth (u q : ℕ) : ℕ := (worthV u q).getD top

/-! ## 2. Selling a sleeve -/

/-- The share units a sale of `c` cents takes from `u` units worth `v`: all when `c` reaches
`v`, else the units that raise `c`, capped at `u`; none when the count does not fit. -/
def unitsSoldV (u v c q : ℕ) : Option ℕ :=
  if v ≤ c then some u else (unitsToRaiseV c q).map fun r => if r < u then r else u

theorem units_sold_spec (units value cents quote : U64) :
    books.postings.units_sold units value cents quote ⦃ o =>
      o.map (·.val) = unitsSoldV units.val value.val cents.val quote.val ⦄ := by
  unfold books.postings.units_sold
  split
  · rename_i h
    have : value.val ≤ cents.val := by scalar_tac
    apply (WP.spec_ok _).mpr
    simp [unitsSoldV, this]
  · rename_i h
    have : ¬ value.val ≤ cents.val := by scalar_tac
    apply WP.spec_bind (units_to_raise_spec cents quote)
    intro o ho
    cases o with
    | none => simp [WP.spec_ok, unitsSoldV, this, ← ho]
    | some r =>
      simp only [Option.map_some] at ho
      simp only
      split
      · rename_i lt
        have : r.val < units.val := by scalar_tac
        apply (WP.spec_ok _).mpr
        simp [unitsSoldV, ‹¬ value.val ≤ cents.val›, ← ho, this]
      · rename_i lt
        have : ¬ r.val < units.val := by scalar_tac
        apply (WP.spec_ok _).mpr
        simp [unitsSoldV, ‹¬ value.val ≤ cents.val›, ← ho, this]

/-- A sale never takes more units than the sleeve holds. -/
theorem unitsSoldV_le {u v c q n : ℕ} (h : unitsSoldV u v c q = some n) : n ≤ u := by
  unfold unitsSoldV at h
  split at h
  · injection h with h; omega
  · cases e : unitsToRaiseV c q with
    | none => simp [e] at h
    | some r => simp [e] at h; split at h <;> omega

/-- What share units an account's sleeve `t` holds. -/
def unitsAt (x : books.postings.Account) (t : ℕ) : ℕ := x.units.val[t]!.val

/-- The units a sale of `c` cents takes from a sheltered sleeve of `u` units at `q`. -/
def soldV (u c q : ℕ) : Option ℕ := (worthV u q).bind fun v => unitsSoldV u v c q

/-- The units a sale takes and the cents it pays, for a sheltered sleeve. -/
def saleV (u c q : ℕ) : Option (ℕ × ℕ) :=
  (soldV u c q).bind fun n => (worthV n q).map fun p => (n, p)

private theorem stock_c : books.postings.STOCK.val = 0 := by simp [books.postings.STOCK]
private theorem bond_c : books.postings.BOND.val = 1 := by simp [books.postings.BOND]

theorem unitsAt_set (x : books.postings.Account) (s : Usize) (n : U64) (hs : s.val < 2) (t : ℕ) :
    unitsAt { x with units := x.units.set s n } t = if t = s.val then n.val else unitsAt x t := by
  unfold unitsAt
  simp only [Array.set_val_eq]
  have hl : s.val < x.units.val.length := by simp; omega
  by_cases h : t = s.val
  · subst h
    have : s.val ≤ 1 := by omega
    simp [this]
  · simp [List.getElem!_eq_getElem?_getD, h]

theorem sell_sleeve_spec
    (accounts : alloc.vec.Vec books.postings.Account)
    (a s : Usize) (c quote : U64) (acct : books.postings.Account)
    (hA : accounts.val[a.val]? = some acct) (hs : s.val < 2) :
    books.postings.sell_sleeve accounts a s c quote ⦃ p =>
      ∃ after, p.2.val = accounts.val.set a.val after ∧ after.cash = acct.cash ∧
        (∀ t, t < 2 → t ≠ s.val → unitsAt after t = unitsAt acct t) ∧
        (∀ n, soldV (unitsAt acct s.val) c.val quote.val = some n →
          unitsAt after s.val = unitsAt acct s.val - n) ∧
        (soldV (unitsAt acct s.val) c.val quote.val = none →
          unitsAt after s.val = unitsAt acct s.val) ∧
        Ledger.cents p.1 = (saleV (unitsAt acct s.val) c.val quote.val).map (·.2) ∧
        ∀ f, p.1 = .Err f → f = .Range ⦄ := by
  have ha : a.val < accounts.val.length := by
    by_contra h
    have := List.getElem?_eq_none_iff.mpr (show accounts.val.length ≤ a.val by omega)
    simp_all
  unfold books.postings.sell_sleeve
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  step with alloc.vec.Vec.index_usize_spec accounts a ha as ⟨a1, ha1⟩
  have ha1' : a1 = acct := by rw [ha1]; simpa [List.getElem?_eq_getElem ha] using hA
  subst ha1'
  step with Array.index_usize_spec a1.units s (by simp; omega) as ⟨u, hu⟩
  have hu' : u.val = unitsAt a1 s.val := by
    rw [hu]; simp [unitsAt, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show s.val < a1.units.val.length by simp; omega)]
  have hset : accounts.val.set a.val a1 = accounts.val := by
    rw [List.getElem?_eq_getElem ha] at hA
    injection hA with h
    rw [← h]; simp
  apply WP.spec_bind (worth_spec u quote)
  intro o ho
  rw [hu'] at ho
  cases o with
  | none =>
    simp only
    apply (WP.spec_ok _).mpr
    refine ⟨a1, by simp [hset], rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro n hn; simp [soldV, ← ho] at hn
    · intro _; rfl
    · simp [saleV, soldV, ← ho, cents]
    · intro f hf; simp at hf; exact hf.symm
  | some v =>
    simp only [Option.map_some] at ho
    simp only
    apply WP.spec_bind (units_sold_spec u v c quote)
    intro o1 ho1
    rw [hu'] at ho1
    cases o1 with
    | none =>
      simp only
      apply (WP.spec_ok _).mpr
      have hn : soldV (unitsAt a1 s.val) c.val quote.val = none := by
        simp [soldV, ← ho, ← ho1]
      refine ⟨a1, by simp [hset], rfl, fun _ _ _ => rfl, ?_, fun _ => rfl, ?_, ?_⟩
      · intro n hn'; rw [hn] at hn'; cases hn'
      · simp [saleV, hn, cents]
      · intro f hf; simp at hf; exact hf.symm
    | some v1 =>
      simp only [Option.map_some] at ho1
      simp only
      have hle : v1.val ≤ u.val := by
        have := unitsSoldV_le ho1.symm
        omega
      step as ⟨i, hi⟩
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts a ha)
      rintro ⟨a2, back⟩ ⟨ha2, hback⟩
      have ha2' : a2 = a1 := by rw [ha2]; simpa [List.getElem?_eq_getElem ha] using hA
      subst ha2'
      step with Array.index_mut_usize_spec a2.units s (by simp; omega) as ⟨x, back1, hx, hback1⟩
      have hs' : { a2 with units := back1 i } = { a2 with units := a2.units.set s i } := by
        rw [hback1]
      have hafter : ∀ y, (back { a2 with units := a2.units.set s y }).val =
          accounts.val.set a.val { a2 with units := a2.units.set s y } := by
        intro y; rw [hback]; simp [alloc.vec.Vec.set_val_eq]
      have hsold : soldV (unitsAt a2 s.val) c.val quote.val = some v1.val := by
        simp [soldV, ← ho, ← ho1]
      have hiv : i.val = unitsAt a2 s.val - v1.val := by rw [hi, hu']
      have hcs : ∀ y : U64, ({ a2 with units := a2.units.set s y } : books.postings.Account).cash = a2.cash := fun _ => rfl
      have hrd : ∀ y : U64, ∀ t, t < 2 → t ≠ s.val →
          unitsAt ({ a2 with units := a2.units.set s y } : books.postings.Account) t = unitsAt a2 t := by
        intro y t _ ht; rw [unitsAt_set _ _ _ hs]; simp [ht]
      have hrs : ∀ y : U64, unitsAt ({ a2 with units := a2.units.set s y } : books.postings.Account) s.val = y.val := by
        intro y; rw [unitsAt_set _ _ _ hs]; simp
      apply WP.spec_bind (worth_spec v1 quote)
      intro o2 ho2
      cases o2 with
      | none =>
        simp only
        apply (WP.spec_ok _).mpr
        rw [hs']
        refine ⟨_, hafter i, hcs _, hrd _, ?_, ?_, ?_, ?_⟩
        · intro n hn; rw [hsold] at hn; injection hn with hn; rw [hrs, hiv, hn]
        · intro h; rw [hsold] at h; cases h
        · simp [saleV, hsold, cents, ← ho2]
        · intro f hf; simp at hf; exact hf.symm
      | some v2 =>
        simp only [Option.map_some] at ho2
        simp only
        apply (WP.spec_ok _).mpr
        rw [hs']
        refine ⟨_, hafter i, hcs _, hrd _, ?_, ?_, ?_, ?_⟩
        · intro n hn; rw [hsold] at hn; injection hn with hn; rw [hrs, hiv, hn]
        · intro h; rw [hsold] at h; cases h
        · simp [saleV, hsold, cents, ← ho2]
        · intro f hf; simp at hf

/-! ## 3. The trades' state -/

open Classical in
/-! ### The state as plain numbers

`MS` is the accounts of a run of trades as functions of the account number and the sleeve (`0`
stocks, `1` bonds): each account's cash, its units, and its pair `tk` (in a trade, the cents it
spent on purchases of stocks and of bonds). `pay` is a bookkeeping field of the proofs that no Rust
value corresponds to: the cents the sales of each account's sleeve have paid. `Trade.lean` writes the
Rust steps on this state, fault by fault; section 3.2 relates the Rust values to it. -/

structure MS where
  cash : ℕ → ℕ
  units : ℕ → ℕ → ℕ
  tk : ℕ → ℕ × ℕ
  pay : ℕ → ℕ → ℕ

namespace MS

/-- Sleeve `s` of account `a` holds `h` units. -/
def setUnits (m : MS) (a s h : ℕ) : MS :=
  { m with units := fun j t => if j = a ∧ t = s then h else m.units j t }

def setCash (m : MS) (a c : ℕ) : MS := { m with cash := Function.update m.cash a c }

def addPay (m : MS) (a s p : ℕ) : MS :=
  { m with pay := fun j t => if j = a ∧ t = s then m.pay j t + p else m.pay j t }

end MS

/-! ### What a sale of part of a sleeve does (pure) -/

/-- A sale of no more than the sleeve is worth, from a sleeve that is worth something, can always be
priced; it takes no more units than the sleeve holds and pays at least what was asked, and exactly
the sleeve's value, taking everything, when the whole value is asked. -/
theorem sheltered_sale {u q v g : ℕ} (hu : u ≤ top) (hv : worthV u q = some v) (hv0 : v ≠ 0)
    (hg : g ≤ v) :
    ∃ n p, soldV u g q = some n ∧ worthV n q = some p ∧ n ≤ u ∧ g ≤ p ∧
      (g = v → n = u ∧ p = v) := by
  by_cases hfull : v ≤ g
  · have : g = v := le_antisymm hg hfull
    subst this
    refine ⟨u, g, ?_, hv, le_rfl, le_rfl, fun _ => ⟨rfl, rfl⟩⟩
    simp [soldV, hv, unitsSoldV]
  · simp only [not_le] at hfull
    have hvw := worthV_eq hv
    have hq : q ≠ 0 := by
      rintro rfl
      apply hv0
      rw [hvw.1]
      simp [nearest]
    have hpos : 0 < q := Nat.pos_of_ne_zero hq
    have hge : g * perCent ≤ u * q := by
      by_contra hlt
      push Not at hlt
      have := nearest_mono perCent perCent_pos hlt.le
      rw [nearest_mul _ _ perCent_pos] at this
      omega
    have hr : (g * perCent + q - 1) / q < u + 1 := by
      rw [Nat.div_lt_iff_lt_mul hpos, show (u + 1) * q = u * q + q by ring]
      generalize g * perCent = A at *
      generalize u * q = B at *
      omega
    have hraise : unitsToRaiseV g q = some ((g * perCent + q - 1) / q) := by
      unfold unitsToRaiseV
      rw [ratioUpV_ne hq, ite_eq_left (by omega)]
    obtain ⟨p, hp⟩ := worth_defined_of_le (show (g * perCent + q - 1) / q ≤ u by omega) le_rfl hv
    refine ⟨(g * perCent + q - 1) / q, p, ?_, hp, by omega, sale_raises hraise hp, fun h => by omega⟩
    simp only [soldV, hv, Option.bind_some, unitsSoldV, hfull.not_ge, ↓reduceIte, hraise, Option.map_some]
    congr 1
    split <;> omega

/-! ### What the model's steps do -/

theorem sumV_some {a b s : ℕ} (h : sumV a b = some s) : s = a + b ∧ s ≤ top := by
  unfold sumV at h
  split at h
  · injection h with h; subst h; exact ⟨rfl, by assumption⟩
  · simp at h

@[simp] theorem setCash_tk (m : MS) (a c : ℕ) : (m.setCash a c).tk = m.tk := rfl
@[simp] theorem setCash_pay (m : MS) (a c : ℕ) : (m.setCash a c).pay = m.pay := rfl
@[simp] theorem setCash_units (m : MS) (a c : ℕ) : (m.setCash a c).units = m.units := rfl

theorem setCash_cash (m : MS) (a c j : ℕ) : (m.setCash a c).cash j = if j = a then c else m.cash j := by
  simp [MS.setCash, Function.update]

theorem setUnits_units (m : MS) (a s h j t : ℕ) :
    (m.setUnits a s h).units j t = if j = a ∧ t = s then h else m.units j t := rfl

@[simp] theorem setUnits_cash (m : MS) (a s h : ℕ) : (m.setUnits a s h).cash = m.cash := rfl
@[simp] theorem setUnits_tk (m : MS) (a s h : ℕ) : (m.setUnits a s h).tk = m.tk := rfl
@[simp] theorem setUnits_pay (m : MS) (a s h : ℕ) : (m.setUnits a s h).pay = m.pay := rfl
@[simp] theorem addPay_cash (m : MS) (a s p : ℕ) : (m.addPay a s p).cash = m.cash := rfl
@[simp] theorem addPay_tk (m : MS) (a s p : ℕ) : (m.addPay a s p).tk = m.tk := rfl
@[simp] theorem addPay_units (m : MS) (a s p : ℕ) : (m.addPay a s p).units = m.units := rfl

/-! ## 3.2 The Rust steps compute the model

`AccRep` says the accounts hold the model's cash and units. -/

def AccRep (A : List books.postings.Account) (m : MS) : Prop :=
  ∀ j, j < A.length → ∃ x, A[j]? = some x ∧ x.cash.val = m.cash j ∧
    ∀ s, s < 2 → unitsAt x s = m.units j s

/-- The result of a Rust step, an `Ok` or a fault, against the model's: an `Ok` matches a `some`
with the same numbers, a fault is `Range` and matches `none`. -/
def Corr {α β : Type} (r : core.result.Result α books.postings.Fault) (r' : Option β)
    (rel : α → β → Prop) : Prop :=
  (∀ x, r = .Ok x → ∃ y, r' = some y ∧ rel x y) ∧ (∀ f, r = .Err f → f = .Range ∧ r' = none)

@[simp] theorem branch_Ok' {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (E := E) (.Ok v) =
      Result.ok (.Continue v) := rfl
@[simp] theorem branch_Err' {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (E := E) (.Err e) =
      Result.ok (.Break (.Err e)) := rfl
@[simp] theorem from_residual_same {T F : Type} (e : F) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame F) (.Err e) = Result.ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    ]

theorem accRep_get {A : List books.postings.Account} {m : MS} (hA : AccRep A m) {a : ℕ}
    (ha : a < A.length) : ∃ x, A[a] = x ∧ x.cash.val = m.cash a ∧ ∀ s, s < 2 → unitsAt x s = m.units a s := by
  obtain ⟨x, hx, h1, h2⟩ := hA a ha
  exact ⟨x, by rw [List.getElem?_eq_getElem ha] at hx; exact Option.some.inj hx, h1, h2⟩

theorem AccRep.set {A : List books.postings.Account} {m m1 : MS} (hA : AccRep A m) {a : ℕ}
    (ha : a < A.length) (x' : books.postings.Account)
    (hoc : ∀ j, j ≠ a → m1.cash j = m.cash j) (hou : ∀ j, j ≠ a → m1.units j = m.units j)
    (hc : x'.cash.val = m1.cash a) (hu : ∀ s, s < 2 → unitsAt x' s = m1.units a s) :
    AccRep (A.set a x') m1 := by
  intro j hj
  have hj' : j < A.length := by simpa using hj
  by_cases hja : j = a
  · subst hja
    exact ⟨x', by simp [List.getElem?_set_self ha], hc, hu⟩
  · obtain ⟨x, hx, h1, h2⟩ := hA j hj'
    refine ⟨x, ?_, by rw [hoc j hja]; exact h1, fun s hs => by rw [hou j hja]; exact h2 s hs⟩
    rw [List.getElem?_set_ne (Ne.symm hja)]; exact hx

theorem AccRep.congr {A : List books.postings.Account} {m m1 : MS} (hA : AccRep A m)
    (h1 : m1.cash = m.cash) (h2 : m1.units = m.units) : AccRep A m1 := by
  intro j hj
  obtain ⟨x, hx, e1, e2⟩ := hA j hj
  exact ⟨x, hx, by rw [h1]; exact e1, fun s hs => by rw [h2]; exact e2 s hs⟩

/-- A sale of no more than a sleeve is worth, from a sleeve worth something, is carried out: it
takes the units that raise the cents and pays their worth. -/
theorem sell_sleeve_rep (accounts : alloc.vec.Vec books.postings.Account)
    (a s : Usize) (g quote : U64) (m : MS) (q : ℕ → ℕ) (hq : quote.val = q s.val)
    (ha : a.val < accounts.val.length) (hs : s.val < 2) (hA : AccRep accounts.val m) (v : ℕ)
    (hv : worthV (m.units a.val s.val) (q s.val) = some v) (hv0 : v ≠ 0) (hg : g.val ≤ v) :
    books.postings.sell_sleeve accounts a s g quote ⦃ p =>
      ∃ paid n, p.1 = .Ok paid ∧ soldV (m.units a.val s.val) g.val (q s.val) = some n ∧
        worthV n (q s.val) = some paid.val ∧
        AccRep p.2.val (m.setUnits a.val s.val (m.units a.val s.val - n)) ∧
        p.2.val.length = accounts.val.length ⦄ := by
  obtain ⟨x, hx, hcx, hux⟩ := accRep_get hA ha
  have hheld : m.units a.val s.val = unitsAt x s.val := (hux s.val hs).symm
  have hv' : worthV (unitsAt x s.val) (q s.val) = some v := by rw [← hheld]; exact hv
  have hxt : unitsAt x s.val ≤ top := by
    unfold unitsAt; rw [top_eq]; scalar_tac
  obtain ⟨n, pp, hn, hp, -, -, -⟩ := sheltered_sale hxt hv' hv0 hg
  have hx' : accounts.val[a.val]? = some x := by rw [List.getElem?_eq_getElem ha, hx]
  apply WP.spec_mono (sell_sleeve_spec accounts a s g quote x hx' hs)
  rintro ⟨r, acc1⟩ ⟨after, h2, h3, h4, h5, h6, h7, h8⟩
  simp only at h2 h3 h4 h5 h6 h7 h8
  rw [hq] at h5 h6 h7
  have hsale : saleV (unitsAt x s.val) g.val (q s.val) = some (n, pp) := by
    simp [saleV, hn, hp]
  rw [hsale] at h7
  cases r with
  | Err f => simp [Ledger.cents] at h7
  | Ok paid =>
    simp only [Ledger.cents, Option.map_some] at h7
    have hpaid : paid.val = pp := Option.some.inj h7
    refine ⟨paid, n, rfl, by rw [hheld]; exact hn, by rw [hpaid]; exact hp, ?_, by rw [h2]; simp⟩
    rw [h2]
    apply hA.set ha
    · intro j hj; simp
    · intro j hj; funext t; simp [setUnits_units, hj]
    · simp [h3, hcx]
    · intro t ht
      by_cases hts : t = s.val
      · subst hts
        simp [setUnits_units, h5 n hn, hheld]
      · simp [setUnits_units, hts, h4 t ht hts, hux t ht]

/-! ### Where a run starts -/

/-- Where a run of trades starts, as the model sees it: each account's cash and units, and nothing
spent or paid. -/
def mStart (accounts : List books.postings.Account) : MS where
  cash j := ((accounts[j]?).map fun x => x.cash.val).getD 0
  units j s := ((accounts[j]?).map fun x => unitsAt x s).getD 0
  tk _ := (0, 0)
  pay _ _ := 0

/-! ### The accounts' readings, without the model -/

/-- The cash of account `j` of a list of accounts (nothing for one that is not there). -/
def cashAt (A : List books.postings.Account) (j : ℕ) : ℕ := ((A[j]?).map fun x => x.cash.val).getD 0

/-- The share units account `j` holds in sleeve `s`. -/
def unitsOf (A : List books.postings.Account) (j s : ℕ) : ℕ :=
  ((A[j]?).map fun x => unitsAt x s).getD 0

/-- The quote of sleeve `s`. -/
def quoteAt (quote : Array U64 2#usize) (s : ℕ) : ℕ := quote.val[s]!.val

theorem mStart_accRep (A : List books.postings.Account) : AccRep A (mStart A) := by
  intro j hj
  obtain ⟨x, hx⟩ : ∃ x, A[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
  exact ⟨x, hx, by simp [mStart, hx], fun s hs => by simp [mStart, hx]⟩

theorem cashAt_rep {A : List books.postings.Account} {m : MS} (hA : AccRep A m) {j : ℕ}
    (hj : j < A.length) : cashAt A j = m.cash j := by
  obtain ⟨x, hx, h1, -⟩ := hA j hj
  simp [cashAt, hx, h1]

theorem unitsOf_rep {A : List books.postings.Account} {m : MS} (hA : AccRep A m) {j s : ℕ}
    (hj : j < A.length) (hs : s < 2) : unitsOf A j s = m.units j s := by
  obtain ⟨x, hx, -, h2⟩ := hA j hj
  simp [unitsOf, hx, h2 s hs]

end Merrillfront.Simulator.Ledger
