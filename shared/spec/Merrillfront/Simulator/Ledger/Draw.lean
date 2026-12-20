module

public import Merrillfront.Simulator.Ledger.Flows

/-!
# Selling a sleeve and the draw for spending

A month's spending is drawn from the accounts in a given order: each account's cash, then its
bonds, then its stocks, until the need is met. A pretax account's withdrawal is withheld at a
rate. A sleeve of shares is sold for the cents asked, rounded up in share units, so the sale pays
at least the cents unless the sleeve ran out; the cents beyond the draw stay as the account's cash.

The taxable account's lots are not in this module: the postings reach them through the trait
`Lots`. Section 1 says, as a `Prop` of hypotheses (never an axiom), what the postings assume of
any such lots; it is to be discharged later by proofs about the holdings. Section 2 proves what
selling a sleeve does, and section 3 what each step of the draw does and what the whole draw
guarantees.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger

open Merrillfront.Rounding (nearest)

/-! ## 1. What the postings assume of the taxable lots -/

/-- What the taxable lots pay for `u` share units at quote `q`: their worth, or the largest
amount when the product does not fit (the real lots answer so). -/
def lotsWorth (u q : ℕ) : ℕ := (worthV u q).getD top

/-- The units a sale of `cents` takes from a sleeve of `held` units: all of them when asked for
the whole sleeve, else the units that raise `cents`, as far as the sleeve goes (an unrepresentable
count is the largest). -/
def lotsSold (full : Bool) (held cents q : ℕ) : ℕ :=
  if full then held else min held ((unitsToRaiseV cents q).getD top)

/-- What the postings assume of the lots `I`, whose sleeve `s` holds `units lots s` share units
(an abstract reading of the lots). Only the two sleeves `0` and `1` are ever named.

* `bound`: a sleeve holds at most the largest whole number of units.
* `worth` never fails, and gives what all the units are worth at the quote.
* `sell` never fails; it takes everything when `full`, else the units that raise the cents, as
  far as the sleeve goes; it pays what the units it sold are worth, rounded once; the sleeve
  holds that many fewer units, and the other sleeve is unchanged.
* `buy` either takes no cents, or buys the units the cents buy (at least one) and adds them to
  the sleeve, or refuses and changes nothing.
-/
structure LotsContract {L : Type} (I : books.postings.Lots L) (units : L → ℕ → ℕ)
    (LInv : L → Prop) : Prop where
  bound : ∀ lots, LInv lots → ∀ s, s < 2 → units lots s ≤ top
  worth : ∀ lots, LInv lots → ∀ (s : Usize) (q : U64), s.val < 2 →
    ∃ w, I.worth lots s q = Result.ok w ∧ w.val = lotsWorth (units lots s.val) q.val
  sell : ∀ lots, LInv lots → ∀ (s : Usize) (cents q : U64) (full : Bool), s.val < 2 →
    ∃ paid lots', I.sell lots s cents q full = Result.ok (paid, lots') ∧ LInv lots' ∧
      paid.val = lotsWorth (lotsSold full (units lots s.val) cents.val q.val) q.val ∧
      units lots' s.val = units lots s.val - lotsSold full (units lots s.val) cents.val q.val ∧
      ∀ t, t < 2 → t ≠ s.val → units lots' t = units lots t
  buy : ∀ lots, LInv lots → ∀ (s : Usize) (cents q : U64), s.val < 2 →
    ∃ (r : core.result.Result Unit Str) (lots' : L), I.buy lots s cents q = Result.ok (r, lots') ∧
      LInv lots' ∧
      (r = core.result.Result.Ok () →
        (cents.val = 0 ∧ ∀ t, t < 2 → units lots' t = units lots t) ∨
        (∃ u, unitsForV cents.val q.val = some u ∧ 0 < u ∧
          units lots' s.val = units lots s.val + u ∧
          ∀ t, t < 2 → t ≠ s.val → units lots' t = units lots t)) ∧
      (∀ why, r = core.result.Result.Err why → ∀ t, t < 2 → units lots' t = units lots t)

/-- The contract as it was before the invariant: for every lots, whatever its state. -/
structure LotsContractTotal {L : Type} (I : books.postings.Lots L) (units : L → ℕ → ℕ) : Prop where
  bound : ∀ lots s, s < 2 → units lots s ≤ top
  worth : ∀ lots (s : Usize) (q : U64), s.val < 2 →
    ∃ w, I.worth lots s q = Result.ok w ∧ w.val = lotsWorth (units lots s.val) q.val
  sell : ∀ lots (s : Usize) (cents q : U64) (full : Bool), s.val < 2 →
    ∃ paid lots', I.sell lots s cents q full = Result.ok (paid, lots') ∧
      paid.val = lotsWorth (lotsSold full (units lots s.val) cents.val q.val) q.val ∧
      units lots' s.val = units lots s.val - lotsSold full (units lots s.val) cents.val q.val ∧
      ∀ t, t < 2 → t ≠ s.val → units lots' t = units lots t
  buy : ∀ lots (s : Usize) (cents q : U64), s.val < 2 →
    ∃ (r : core.result.Result Unit Str) (lots' : L), I.buy lots s cents q = Result.ok (r, lots') ∧
      (r = core.result.Result.Ok () →
        (cents.val = 0 ∧ ∀ t, t < 2 → units lots' t = units lots t) ∨
        (∃ u, unitsForV cents.val q.val = some u ∧ 0 < u ∧
          units lots' s.val = units lots s.val + u ∧
          ∀ t, t < 2 → t ≠ s.val → units lots' t = units lots t)) ∧
      (∀ why, r = core.result.Result.Err why → ∀ t, t < 2 → units lots' t = units lots t)

/-- With the trivial invariant the contract is the old one. -/
theorem LotsContract.of_total {L : Type} {I : books.postings.Lots L} {units : L → ℕ → ℕ}
    (h : LotsContractTotal I units) : LotsContract I units (fun _ => True) where
  bound lots _ := h.bound lots
  worth lots _ := h.worth lots
  sell lots _ s cents q full hs := by
    obtain ⟨paid, lots', h1, h2, h3, h4⟩ := h.sell lots s cents q full hs
    exact ⟨paid, lots', h1, trivial, h2, h3, h4⟩
  buy lots _ s cents q hs := by
    obtain ⟨r, lots', h1, h2, h3⟩ := h.buy lots s cents q hs
    exact ⟨r, lots', h1, trivial, h2, h3⟩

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

theorem sell_sleeve_sheltered {L : Type} (I : books.postings.Lots L)
    (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize) (lots : L)
    (a s : Usize) (c quote : U64) (acct : books.postings.Account)
    (hA : accounts.val[a.val]? = some acct) (hs : s.val < 2) (hne : a.val ≠ taxable.val) :
    books.postings.sell_sleeve I accounts taxable lots a s c quote ⦃ p =>
      p.2.2 = lots ∧
      ∃ after, p.2.1.val = accounts.val.set a.val after ∧ after.cash = acct.cash ∧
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
  have : ¬ a = taxable := fun h => hne (by simp [h])
  simp only [this, ↓reduceIte]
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
    refine ⟨rfl, a1, by simp [hset], rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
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
      refine ⟨rfl, a1, by simp [hset], rfl, fun _ _ _ => rfl, ?_, fun _ => rfl, ?_, ?_⟩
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
        refine ⟨rfl, _, hafter i, hcs _, hrd _, ?_, ?_, ?_, ?_⟩
        · intro n hn; rw [hsold] at hn; injection hn with hn; rw [hrs, hiv, hn]
        · intro h; rw [hsold] at h; cases h
        · simp [saleV, hsold, cents, ← ho2]
        · intro f hf; simp at hf; exact hf.symm
      | some v2 =>
        simp only [Option.map_some] at ho2
        simp only
        apply (WP.spec_ok _).mpr
        rw [hs']
        refine ⟨rfl, _, hafter i, hcs _, hrd _, ?_, ?_, ?_, ?_⟩
        · intro n hn; rw [hsold] at hn; injection hn with hn; rw [hrs, hiv, hn]
        · intro h; rw [hsold] at h; cases h
        · simp [saleV, hsold, cents, ← ho2]
        · intro f hf; simp at hf

/-- What a sale of `c` cents takes from the taxable sleeve of `held` units: everything when `c`
reaches what the sleeve is worth. -/
def soldT (held c q : ℕ) : ℕ := lotsSold (decide (lotsWorth held q ≤ c)) held c q

theorem lotsWorth_le_top (u q : ℕ) : lotsWorth u q ≤ top := by
  unfold lotsWorth
  cases h : worthV u q with
  | none => simp
  | some w => simpa using (worthV_eq h).2

/-- A sale of the taxable lots that asks for less than the sleeve is worth pays at least what
it asked. -/
theorem lots_pays {held c q : ℕ} (hb : held ≤ top) (hc : c < lotsWorth held q) :
    c ≤ lotsWorth (lotsSold false held c q) q := by
  have hw := lotsWorth_le_top held q
  unfold lotsSold
  cases hr : unitsToRaiseV c q with
  | none => simp [min_eq_left hb]; omega
  | some r =>
    simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte]
    by_cases le : r ≤ held
    · rw [min_eq_right le]
      cases hv : worthV r q with
      | none => simp [lotsWorth, hv]; have := lotsWorth_le_top held q; omega
      | some w => simpa [lotsWorth, hv] using sale_raises hr hv
    · rw [min_eq_left (by omega)]; omega

theorem sell_sleeve_taxable {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv)
    (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize) (lots : L)
    (hI : LInv lots)
    (a s : Usize) (c quote : U64) (ha : a.val < accounts.val.length) (hs : s.val < 2)
    (hT : a.val = taxable.val) :
    books.postings.sell_sleeve I accounts taxable lots a s c quote ⦃ p =>
      p.2.1 = accounts ∧ ∃ (paid : U64) (lots' : L), p.1 = .Ok paid ∧ p.2.2 = lots' ∧ LInv lots' ∧
        paid.val = lotsWorth (soldT (U lots s.val) c.val quote.val) quote.val ∧
        U lots' s.val = U lots s.val - soldT (U lots s.val) c.val quote.val ∧
        ∀ t, t < 2 → t ≠ s.val → U lots' t = U lots t ⦄ := by
  unfold books.postings.sell_sleeve
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  step with alloc.vec.Vec.index_usize_spec accounts a ha as ⟨a1, ha1⟩
  step with Array.index_usize_spec a1.units s (by simp; omega) as ⟨u, hu⟩
  have : a = taxable := UScalar.eq_of_val_eq hT
  simp only [this, ↓reduceIte]
  obtain ⟨w, hw, hwv⟩ := hc.worth lots hI s quote hs
  obtain ⟨paid, lots', hsell, hinv, hp, hu1, hu2⟩ := hc.sell lots hI s c quote (decide (c ≥ w)) hs
  rw [hw]
  simp only [bind_ok]
  rw [hsell]
  simp only [bind_ok]
  apply (WP.spec_ok _).mpr
  have hfull : decide (c ≥ w) = decide (lotsWorth (U lots s.val) quote.val ≤ c.val) := by
    rw [← hwv]; simp [ge_iff_le, UScalar.le_equiv]
  rw [hfull] at hp hu1
  exact ⟨rfl, paid, lots', rfl, rfl, hinv, hp, hu1, hu2⟩

/-! ## 3. The draw -/

theorem partV_eq {a r w : ℕ} (h : partV a r = some w) : w = nearest (a * r) rate := by
  have := ratioV_ne (n := a * r) (d := rate) (by unfold rate; omega)
  unfold partV at h
  rw [this] at h
  split_ifs at h
  · injection h with h; exact h.symm

theorem netV_some {g r n : ℕ} (h : netV g r = some n) :
    ∃ w, partV g r = some w ∧ w ≤ g ∧ n = g - w ∧ netN g r = n := by
  unfold netV at h
  cases hp : partV g r with
  | none => simp [hp] at h
  | some w =>
    simp only [hp, Option.bind_some] at h
    split at h
    · injection h with h
      exact ⟨w, rfl, by assumption, h.symm, by rw [← h, netN, partV_eq hp]⟩
    · simp at h

open Classical in
/-- The least gross whose net meets `need` at rate `rt`, when `gross_for` finds one: the rate is
under a whole, the first guess fits, and some gross up to the top covers. -/
noncomputable def grossForV (need rt : ℕ) : Option ℕ :=
  if rt < rate ∧ (ratioUpV (need * rate) (rate - rt)).isSome ∧ ∃ g ≤ top, need ≤ netN g rt
  then some (sInf {g | need ≤ netN g rt}) else none

/-- The gross a draw of `need` takes from a sleeve worth `value`: all of it when its net does not
exceed `need`, else the smallest gross that meets it. -/
noncomputable def grossOfV (value rt need : ℕ) : Option ℕ :=
  (netV value rt).bind fun n => if n ≤ need then some value else grossForV need rt

/-- What a gross of a sleeve worth `value` is: the whole sleeve when its net is within the need,
or a gross no larger than the sleeve whose net meets the need while the sleeve's net is more.
Its withholding is a part no larger than it. -/
def GrossOk (value rt need g : ℕ) : Prop :=
  g ≤ value ∧ (∃ w, partV g rt = some w ∧ w ≤ g) ∧
    ((g = value ∧ netN value rt ≤ need) ∨ (netN g rt = need ∧ need < netN value rt))

theorem grossOfV_some {value rt need g : ℕ} (hv : value ≤ top)
    (h : grossOfV value rt need = some g) : GrossOk value rt need g := by
  unfold grossOfV at h
  cases hn : netV value rt with
  | none => simp [hn] at h
  | some n =>
    obtain ⟨w, hw, hwle, hnn, hN⟩ := netV_some hn
    simp only [hn, Option.bind_some] at h
    split at h
    · injection h with h
      subst h
      exact ⟨le_rfl, ⟨w, hw, hwle⟩, Or.inl ⟨rfl, by omega⟩⟩
    · rename_i gt
      unfold grossForV at h
      split at h
      · rename_i cond
        injection h with h
        obtain ⟨hrt, -, -⟩ := cond
        have hmem : value ∈ {g | need ≤ netN g rt} := by simp only [Set.mem_ofPred_eq]; omega
        have hle : g ≤ value := h ▸ Nat.sInf_le hmem
        have hgmem : g ∈ {g | need ≤ netN g rt} := h ▸ Nat.sInf_mem ⟨value, hmem⟩
        obtain ⟨hp, hpl⟩ := part_some (a := g) (r := rt) (by omega) (by omega)
        have hlt : ∀ h' < g, netN h' rt < need := fun h' hh => by
          have := Nat.notMem_of_lt_sInf (s := {g | need ≤ netN g rt}) (h ▸ hh : h' < sInf {g | need ≤ netN g rt})
          simp only [Set.mem_ofPred_eq] at this
          omega
        exact ⟨hle, ⟨_, hp, hpl⟩, Or.inr ⟨netN_exact (by omega) hgmem hlt, by omega⟩⟩
      · simp at h

theorem grossForV_some {need rt g : ℕ} (hrt : rt < rate) (hr : (ratioUpV (need * rate) (rate - rt)).isSome)
    (hg : g ≤ top) (hc : need ≤ netN g rt) (hl : ∀ h < g, netN h rt < need) :
    grossForV need rt = some g := by
  unfold grossForV
  rw [ite_eq_left ⟨hrt, hr, g, hg, hc⟩]
  congr 1
  apply le_antisymm
  · exact Nat.sInf_le hc
  · by_contra hlt
    push Not at hlt
    have := Nat.sInf_mem (s := {g | need ≤ netN g rt}) ⟨g, hc⟩
    have := hl _ hlt
    simp only [Set.mem_ofPred_eq] at *
    omega

theorem grossForV_none {need rt : ℕ}
    (h : rate ≤ rt ∨ ratioUpV (need * rate) (rate - rt) = none ∨ ∀ h ≤ top, netN h rt < need) :
    grossForV need rt = none := by
  unfold grossForV
  rw [ite_eq_right]
  rintro ⟨h1, h2, g, hg, hc⟩
  rcases h with h | h | h
  · omega
  · simp [h] at h2
  · have := h g hg; omega

theorem gross_of_spec (value rate need : U64) :
    books.postings.gross_of value rate need ⦃ r =>
      cents r = grossOfV value.val rate.val need.val ∧ ∀ f, r = .Err f → f = .Range ⦄ := by
  unfold books.postings.gross_of
  apply WP.spec_bind (net_of_spec value rate)
  intro o ho
  cases o with
  | none =>
    apply (WP.spec_ok _).mpr
    simp [grossOfV, ← ho, cents]
  | some n =>
    simp only [Option.map_some] at ho
    simp only
    split
    · rename_i le
      have : n.val ≤ need.val := by scalar_tac
      apply (WP.spec_ok _).mpr
      simp [grossOfV, ← ho, cents, this]
    · rename_i gt
      have : ¬ n.val ≤ need.val := by scalar_tac
      apply WP.spec_bind (gross_for_spec need rate)
      intro o1 ho1
      obtain ⟨h1, h2⟩ := ho1
      cases o1 with
      | none =>
        apply (WP.spec_ok _).mpr
        refine ⟨?_, by simp⟩
        simp [grossOfV, ← ho, cents, this, grossForV_none (h2 rfl)]
      | some g =>
        obtain ⟨hrt, hr, hc, hl⟩ := h1 g rfl
        apply (WP.spec_ok _).mpr
        refine ⟨?_, by simp⟩
        simp [grossOfV, ← ho, cents, this, grossForV_some hrt hr (by rw [top_eq]; scalar_tac) hc hl]

/-! ### The draw as plain numbers

`MS` is the draw's books as functions of the account number and the sleeve (`0` stocks, `1`
bonds): each account's cash, its sheltered units, the taxable lots' units, the need left, what the
lots have paid for each sleeve, and each account's row of what was taken and withheld. `pay` is
a bookkeeping field of the proofs that no Rust value corresponds to: the cents the sales of each
account's sleeve have paid. The functions below are the Rust steps written on this state, fault
by fault; section 3.2 proves that the Rust steps compute them. -/

structure MS where
  cash : ℕ → ℕ
  units : ℕ → ℕ → ℕ
  lots : ℕ → ℕ
  need : ℕ
  trd : ℕ → ℕ
  tk : ℕ → ℕ × ℕ
  pay : ℕ → ℕ → ℕ

namespace MS

/-- The share units account `a` holds in sleeve `s`: the lots' for the taxable account. -/
def held (tx : ℕ) (m : MS) (a s : ℕ) : ℕ := if a = tx then m.lots s else m.units a s

def setHeld (tx : ℕ) (m : MS) (a s h : ℕ) : MS :=
  if a = tx then { m with lots := Function.update m.lots s h }
  else { m with units := fun j t => if j = a ∧ t = s then h else m.units j t }

def setCash (m : MS) (a c : ℕ) : MS := { m with cash := Function.update m.cash a c }

def addPay (m : MS) (a s p : ℕ) : MS :=
  { m with pay := fun j t => if j = a ∧ t = s then m.pay j t + p else m.pay j t }

end MS

/-- What the units of a sleeve would pay if sold whole: the lots' worth for the taxable account,
else the units' worth (none when it does not fit). -/
def valueV (taxed : Bool) (h q : ℕ) : Option ℕ := if taxed then some (lotsWorth h q) else worthV h q

/-- The units a sale of `c` cents takes (a sheltered sale that cannot be priced takes none; it is
shown below never to happen in a draw). -/
def soldN (taxed : Bool) (h c q : ℕ) : ℕ := if taxed then soldT h c q else (soldV h c q).getD 0

/-- What `n` units are paid. -/
def payN (taxed : Bool) (n q : ℕ) : ℕ := if taxed then lotsWorth n q else (worthV n q).getD 0

/-- Draw from the cash of account `a` at withholding rate `rt`: the step it gives (take, withheld). -/
noncomputable def cashM (a rt : ℕ) (m : MS) : MS × Option (ℕ × ℕ) :=
  if m.cash a = 0 then (m, some (0, 0)) else
  match grossOfV (m.cash a) rt m.need with
  | none => (m, none)
  | some g =>
    let m1 := m.setCash a (m.cash a - g)
    match partV g rt with
    | none => (m1, none)
    | some w => (m1, some (g, w))

/-- Draw from sleeve `s` of account `a`: the step it gives (take, withheld, traded). -/
noncomputable def unitsM (tx : ℕ) (q : ℕ → ℕ) (a rt s : ℕ) (m : MS) : MS × Option (ℕ × ℕ × ℕ) :=
  match valueV (decide (a = tx)) (m.held tx a s) (q s) with
  | none => (m, none)
  | some v =>
    if v = 0 then (m, some (0, 0, m.trd s)) else
    match grossOfV v rt m.need with
    | none => (m, none)
    | some g =>
      let n := soldN (decide (a = tx)) (m.held tx a s) g (q s)
      let p := payN (decide (a = tx)) n (q s)
      let m1 := (m.setHeld tx a s (m.held tx a s - n)).addPay a s p
      match (if a = tx then sumV (m.trd s) p else some (m.trd s)) with
      | none => (m1, none)
      | some tr =>
        let take := if p < g then p else g
        match sumV (m1.cash a) (p - take) with
        | none => (m1, none)
        | some c =>
          let m2 := m1.setCash a c
          match partV take rt with
          | none => (m2, none)
          | some w => (m2, some (take, w, tr))

/-- Book a step of account `a`. -/
def bookM (a take wh : ℕ) (m : MS) : MS × Option Unit :=
  match sumV (m.tk a).1 take with
  | none => (m, none)
  | some g =>
    let m1 := { m with tk := Function.update m.tk a (g, (m.tk a).2) }
    match sumV (m.tk a).2 wh with
    | none => (m1, none)
    | some w =>
      ({ m1 with tk := Function.update m1.tk a (g, w),
                 need := if take - wh < m.need then m.need - (take - wh) else 0 }, some ())

noncomputable def cashSleeveM (a rt : ℕ) (m : MS) : MS × Option Unit :=
  if 0 < m.need then
    match cashM a rt m with
    | (m1, none) => (m1, none)
    | (m1, some (g, w)) => bookM a g w m1
  else (m, some ())

noncomputable def unitSleeveM (tx : ℕ) (q : ℕ → ℕ) (a rt s : ℕ) (m : MS) : MS × Option Unit :=
  match unitsM tx q a rt s m with
  | (m1, none) => (m1, none)
  | (m1, some (g, w, tr)) => bookM a g w { m1 with trd := Function.update m1.trd s tr }

/-- Bonds, then stocks, while the need is not met. -/
noncomputable def sleevesM (tx : ℕ) (q : ℕ → ℕ) (a rt : ℕ) (m : MS) : MS × Option Unit :=
  if 0 < m.need then
    match unitSleeveM tx q a rt 1 m with
    | (m1, none) => (m1, none)
    | (m1, some _) => if 0 < m1.need then unitSleeveM tx q a rt 0 m1 else (m1, some ())
  else (m, some ())

noncomputable def accountM (tx : ℕ) (q : ℕ → ℕ) (a rt : ℕ) (m : MS) : MS × Option Unit :=
  match cashSleeveM a rt m with
  | (m1, none) => (m1, none)
  | (m1, some _) => sleevesM tx q a rt m1

/-- The accounts in the given order; `rt a` is the withholding rate of account `a`. -/
noncomputable def drawM (tx : ℕ) (q : ℕ → ℕ) (rt : ℕ → ℕ) : List ℕ → MS → MS × Option Unit
  | [], m => (m, some ())
  | a :: l, m =>
    match accountM tx q a (rt a) m with
    | (m1, none) => (m1, none)
    | (m1, some _) => drawM tx q rt l m1

/-! ### What a sale of part of a sleeve does (pure) -/

/-- A sheltered sale of no more than the sleeve is worth, from a sleeve that is worth something,
can always be priced; it takes no more units than the sleeve holds and pays at least what was
asked, and exactly the sleeve's value, taking everything, when the whole value is asked. -/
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

/-- The same for a sale from the taxable lots. -/
theorem lots_sale {held g q : ℕ} (hb : held ≤ top) (hg : g ≤ lotsWorth held q) :
    soldT held g q ≤ held ∧ g ≤ lotsWorth (soldT held g q) q ∧
      (g = lotsWorth held q → soldT held g q = held) := by
  by_cases hfull : lotsWorth held q ≤ g
  · have : g = lotsWorth held q := le_antisymm hg hfull
    simp [soldT, lotsSold, this]
  · simp only [not_le] at hfull
    have : soldT held g q = lotsSold false held g q := by simp [soldT, hfull.not_ge, lotsSold]
    rw [this]
    refine ⟨?_, lots_pays hb hfull, fun h => by omega⟩
    simp [lotsSold]

/-- What a payment for `n` share units is: the lots' worth for the taxable account, else the
units' worth. -/
def PayP (taxed : Bool) (n q p : ℕ) : Prop :=
  if taxed then p = lotsWorth n q else worthV n q = some p

/-- A sale of no more than the sleeve is worth (`v`, not nothing), sheltered or taxable: it takes
at most the units held, is paid for them, is paid at least what it asked, and takes everything
for exactly the sleeve's value. -/
theorem sale_facts (taxed : Bool) {u q v g : ℕ} (hu : u ≤ top) (hv : valueV taxed u q = some v)
    (hv0 : v ≠ 0) (hg : g ≤ v) :
    soldN taxed u g q ≤ u ∧ PayP taxed (soldN taxed u g q) q (payN taxed (soldN taxed u g q) q) ∧
      g ≤ payN taxed (soldN taxed u g q) q ∧
      (g = v → soldN taxed u g q = u ∧ payN taxed (soldN taxed u g q) q = v) := by
  cases taxed with
  | true =>
    simp only [valueV, ↓reduceIte, Option.some.injEq] at hv
    subst hv
    obtain ⟨h1, h2, h3⟩ := lots_sale hu hg
    simp only [soldN, payN, PayP, ↓reduceIte]
    refine ⟨h1, trivial, h2, fun h => ?_⟩
    rw [h3 h]; exact ⟨rfl, rfl⟩
  | false =>
    simp only [valueV, Bool.false_eq_true, ↓reduceIte] at hv
    obtain ⟨n, p, hn, hp, h1, h2, h3⟩ := sheltered_sale hu hv hv0 hg
    simp only [soldN, payN, PayP, Bool.false_eq_true, ↓reduceIte, hn, hp, Option.getD_some]
    exact ⟨h1, trivial, h2, h3⟩

/-! ### What the model's steps do -/

/-- A sleeve with nothing to sell: its units are worth nothing. -/
def EmptyP (taxed : Bool) (h q : ℕ) : Prop := valueV taxed h q = some 0

/-- What a step on account `a` leaves alone: every other account's cash, units, row and payments;
and the taxable lots with what they paid, unless `a` is the taxable account, whose own units
(which stay empty in the account) never change. -/
structure Frame (tx a : ℕ) (m m' : MS) : Prop where
  other : ∀ j, j ≠ a → m'.cash j = m.cash j ∧ m'.units j = m.units j ∧ m'.tk j = m.tk j ∧
    m'.pay j = m.pay j
  lots : a ≠ tx → m'.lots = m.lots ∧ m'.trd = m.trd
  own : a = tx → m'.units a = m.units a

theorem Frame.refl (tx a : ℕ) (m : MS) : Frame tx a m m := ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem Frame.trans {tx a : ℕ} {m m' m'' : MS} (h : Frame tx a m m') (h' : Frame tx a m' m'') :
    Frame tx a m m'' where
  other j hj := by
    obtain ⟨a1, a2, a3, a4⟩ := h.other j hj
    obtain ⟨b1, b2, b3, b4⟩ := h'.other j hj
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩
  lots hn := ⟨(h'.lots hn).1.trans (h.lots hn).1, (h'.lots hn).2.trans (h.lots hn).2⟩
  own he := (h'.own he).trans (h.own he)

theorem Frame.held_ne {tx a j s : ℕ} {m m' : MS} (h : Frame tx a m m') (hj : j ≠ a) :
    m'.held tx j s = m.held tx j s := by
  unfold MS.held
  split
  · rename_i e; subst e; rw [(h.lots hj.symm).1]
  · rw [(h.other j hj).2.1]

theorem Frame.of_eq {tx a : ℕ} {m m' : MS} (h : m' = m) : Frame tx a m m' := h ▸ Frame.refl _ _ _

/-- The sum of what the first `len` rows leave once withheld. -/
def netSum (len : ℕ) (m : MS) : ℕ := ∑ j ∈ Finset.range len, ((m.tk j).1 - (m.tk j).2)

/-- Cash is conserved: an account's cash and what was taken from it are what it began with and
what its sales paid. -/
def Cons (c0 : ℕ → ℕ) (m : MS) : Prop :=
  ∀ j, m.cash j + (m.tk j).1 = c0 j + m.pay j 0 + m.pay j 1

/-- What the draw's books satisfy between two steps, starting from the units `h0` and the
need `need0`, with `len` accounts: the rows withhold no more than they take; the need is what
is left of the original after the net of the rows; each sleeve of each account either has not
been sold, or was sold once, paid for the units it lost, and since then the need is met or the
sleeve is empty; and the lots' payments are what was traded. -/
structure Inv (tx : ℕ) (q : ℕ → ℕ) (len : ℕ) (h0 : ℕ → ℕ → ℕ) (need0 : ℕ)
    (m : MS) : Prop where
  rows : ∀ j, (m.tk j).2 ≤ (m.tk j).1
  need : m.need = need0 - netSum len m
  net : netSum len m ≤ need0
  pays : ∀ j s, s < 2 →
    (m.held tx j s = h0 j s ∧ m.pay j s = 0) ∨
    (m.held tx j s < h0 j s ∧ PayP (decide (j = tx)) (h0 j s - m.held tx j s) (q s) (m.pay j s) ∧
      (m.need = 0 ∨ EmptyP (decide (j = tx)) (m.held tx j s) (q s)))
  trd : ∀ s, s < 2 → m.trd s = m.pay tx s

/-- Taking `take` from a row with `wh` withheld: the row grows, and the net of it meets the need. -/
theorem bookM_ok {a take wh : ℕ} {m m' : MS} (h : bookM a take wh m = (m', some ())) :
    ∃ g w, sumV (m.tk a).1 take = some g ∧ sumV (m.tk a).2 wh = some w ∧
      m' = { m with tk := Function.update m.tk a (g, w),
                    need := if take - wh < m.need then m.need - (take - wh) else 0 } := by
  unfold bookM at h
  cases h1 : sumV (m.tk a).1 take with
  | none => simp [h1] at h
  | some g =>
    cases h2 : sumV (m.tk a).2 wh with
    | none => simp [h1, h2] at h
    | some w =>
      simp only [h1, h2, Prod.mk.injEq] at h
      refine ⟨g, w, rfl, rfl, ?_⟩
      rw [← h.1]
      simp

theorem sumV_some {a b s : ℕ} (h : sumV a b = some s) : s = a + b ∧ s ≤ top := by
  unfold sumV at h
  split at h
  · injection h with h; subst h; exact ⟨rfl, by assumption⟩
  · simp at h

theorem netSum_update {len a : ℕ} (ha : a < len) (m : MS) (g w : ℕ) :
    netSum len { m with tk := Function.update m.tk a (g, w) } + ((m.tk a).1 - (m.tk a).2) =
      netSum len m + (g - w) := by
  unfold netSum
  have ha' : a ∈ Finset.range len := Finset.mem_range.2 ha
  rw [← Finset.add_sum_erase _ _ ha', ← Finset.add_sum_erase _ (fun j => (m.tk j).1 - (m.tk j).2) ha']
  have : ∑ x ∈ (Finset.range len).erase a, ((Function.update m.tk a (g, w) x).1 - (Function.update m.tk a (g, w) x).2) =
      ∑ x ∈ (Finset.range len).erase a, ((m.tk x).1 - (m.tk x).2) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  simp
  omega

/-- What booking a step of account `a` leaves: only the account's row and the need change. -/
theorem book_fields {len a take wh : ℕ} {m m' : MS} (ha : a < len) (hrow : (m.tk a).2 ≤ (m.tk a).1)
    (hwh : wh ≤ take) (h : bookM a take wh m = (m', some ())) :
    m'.cash = m.cash ∧ m'.units = m.units ∧ m'.lots = m.lots ∧ m'.trd = m.trd ∧ m'.pay = m.pay ∧
    (∀ j, j ≠ a → m'.tk j = m.tk j) ∧ (m'.tk a).1 = (m.tk a).1 + take ∧
    (m'.tk a).2 = (m.tk a).2 + wh ∧ m'.need = (if take - wh < m.need then m.need - (take - wh) else 0) ∧
    netSum len m' = netSum len m + (take - wh) ∧ (m.tk a).1 + take ≤ top := by
  obtain ⟨g, w, h1, h2, rfl⟩ := bookM_ok h
  obtain ⟨e1, f1⟩ := sumV_some h1
  obtain ⟨e2, -⟩ := sumV_some h2
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun j hj => by simp [Function.update_of_ne hj], by simp [e1],
    by simp [e2], rfl, ?_, by omega⟩
  have := netSum_update ha m g w
  change netSum len { m with tk := Function.update m.tk a (g, w) } = _
  simp only [e1, e2] at this ⊢
  omega

theorem book_inv {tx : ℕ} {q : ℕ → ℕ} {len a take wh : ℕ} {h0 : ℕ → ℕ → ℕ} {need0 : ℕ} {m m' : MS}
    (ha : a < len) (hI : Inv tx q len h0 need0 m) (hwh : wh ≤ take) (hnet : take - wh ≤ m.need)
    (h : bookM a take wh m = (m', some ())) : Inv tx q len h0 need0 m' := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := book_fields (len := len) ha (hI.rows a) hwh h
  have hneed : m'.need ≤ m.need := by rw [f9]; split <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = a
    · subst hj; have := hI.rows j; omega
    · rw [f6 j hj]; exact hI.rows j
  · rw [f9, f10, hI.need]; split <;> omega
  · have := hI.need
    have := hI.net
    rw [f10]; omega
  · intro j s hs
    have hh : m'.held tx j s = m.held tx j s := by simp [MS.held, f2, f3]
    rw [hh, f5]
    rcases hI.pays j s hs with h1 | ⟨h1, h2, h3⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, h2, ?_⟩
      rcases h3 with h3 | h3
      · exact Or.inl (by omega)
      · exact Or.inr h3
  · intro s hs; rw [f4, f5]; exact hI.trd s hs

/-- Every cash fits `u64`. -/
def CashOk (m : MS) : Prop := ∀ j, m.cash j ≤ top

theorem need_step_le (x n : ℕ) : (if x < n then n - x else 0) ≤ n := by split <;> omega

/-- The net of a gross that `grossOfV` chose never passes the need. -/
theorem GrossOk.net_le {value rt need g w : ℕ} (hg : GrossOk value rt need g)
    (hp : partV g rt = some w) : g - w ≤ need := by
  have hnet : netN g rt = g - w := by unfold netN; rw [← partV_eq hp]
  rcases hg.2.2 with ⟨hgv, h⟩ | ⟨h, -⟩
  · subst hgv; omega
  · omega

theorem cashM_some {a rt g w : ℕ} {m m1 : MS} (hc : m.cash a ≤ top)
    (h : cashM a rt m = (m1, some (g, w))) :
    (m.cash a = 0 ∧ g = 0 ∧ w = 0 ∧ m1 = m) ∨
    (m.cash a ≠ 0 ∧ GrossOk (m.cash a) rt m.need g ∧ partV g rt = some w ∧
      m1 = m.setCash a (m.cash a - g)) := by
  unfold cashM at h
  split at h
  · rename_i z
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨z, rfl, rfl, rfl⟩
  · rename_i z
    cases hg : grossOfV (m.cash a) rt m.need with
    | none => simp [hg] at h
    | some g' =>
      simp only [hg] at h
      cases hp : partV g' rt with
      | none => simp [hp] at h
      | some w' =>
        simp only [hp, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Or.inr ⟨z, grossOfV_some hc hg, hp, rfl⟩

@[simp] theorem setCash_tk (m : MS) (a c : ℕ) : (m.setCash a c).tk = m.tk := rfl
@[simp] theorem setCash_pay (m : MS) (a c : ℕ) : (m.setCash a c).pay = m.pay := rfl
@[simp] theorem setCash_units (m : MS) (a c : ℕ) : (m.setCash a c).units = m.units := rfl
@[simp] theorem setCash_lots (m : MS) (a c : ℕ) : (m.setCash a c).lots = m.lots := rfl
@[simp] theorem setCash_trd (m : MS) (a c : ℕ) : (m.setCash a c).trd = m.trd := rfl
@[simp] theorem setCash_need (m : MS) (a c : ℕ) : (m.setCash a c).need = m.need := rfl

theorem setCash_cash (m : MS) (a c j : ℕ) : (m.setCash a c).cash j = if j = a then c else m.cash j := by
  simp [MS.setCash, Function.update]

theorem Inv.setCash {tx : ℕ} {q : ℕ → ℕ} {len : ℕ} {h0 : ℕ → ℕ → ℕ} {need0 : ℕ} {m : MS}
    (hI : Inv tx q len h0 need0 m) (a c : ℕ) : Inv tx q len h0 need0 (m.setCash a c) :=
  ⟨hI.rows, hI.need, hI.net, hI.pays, hI.trd⟩

theorem cashSleeve_inv {tx : ℕ} {q : ℕ → ℕ} {len a rt : ℕ} {c0 : ℕ → ℕ} {h0 : ℕ → ℕ → ℕ}
    {need0 : ℕ} {m m' : MS} (ha : a < len) (hI : Inv tx q len h0 need0 m) (hC : Cons c0 m)
    (hK : CashOk m) (h : cashSleeveM a rt m = (m', some ())) :
    Inv tx q len h0 need0 m' ∧ Cons c0 m' ∧ CashOk m' ∧ Frame tx a m m' ∧ m'.units = m.units ∧
      m'.lots = m.lots ∧ m'.trd = m.trd ∧ m'.pay = m.pay ∧ m'.need ≤ m.need ∧
      (0 < m'.need → m'.cash a = 0) := by
  unfold cashSleeveM at h
  by_cases hn : 0 < m.need
  · rw [ite_eq_left hn] at h
    rcases e : cashM a rt m with ⟨m1, r⟩
    rw [e] at h
    cases r with
    | none => simp at h
    | some p =>
      obtain ⟨g, w⟩ := p
      simp only at h
      rcases cashM_some (hK a) e with ⟨hz, rfl, rfl, rfl⟩ | ⟨hne, hg, hp, rfl⟩
      · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ :=
          book_fields (len := len) ha (hI.rows a) le_rfl h
        refine ⟨book_inv ha hI le_rfl (Nat.zero_le _) h, ?_, ?_, ?_, f2, f3, f4, f5, ?_, ?_⟩
        · intro j
          rw [f1, f5]
          by_cases hj : j = a
          · subst hj; have := hC j; omega
          · rw [f6 j hj]; exact hC j
        · intro j; rw [f1]; exact hK j
        · exact ⟨fun j hj => ⟨by rw [f1], by rw [f2], f6 j hj, by rw [f5]⟩,
            fun _ => ⟨f3, f4⟩, fun _ => by rw [f2]⟩
        · rw [f9]; split <;> omega
        · intro _; rw [f1]; exact hz
      · have hI1 : Inv tx q len h0 need0 (m.setCash a (m.cash a - g)) := hI.setCash _ _
        obtain ⟨w', hw', hwle⟩ := hg.2.1
        have hww : w = w' := by rw [hp] at hw'; exact (Option.some.inj hw')
        subst hww
        obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ :=
          book_fields (len := len) ha (hI1.rows a) hwle h
        simp only [setCash_tk, setCash_pay, setCash_units, setCash_lots, setCash_trd, setCash_need]
          at f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
        refine ⟨book_inv ha hI1 hwle (hg.net_le hp) h, ?_, ?_, ?_, f2, f3, f4, f5, ?_, ?_⟩
        · intro j
          rw [f1, f5, setCash_cash]
          rcases eq_or_ne j a with rfl | hj
          · have := hC j
            have hg1 := hg.1
            simp only [↓reduceIte]
            omega
          · rw [ite_eq_right hj, f6 j hj]; exact hC j
        · intro j; rw [f1, setCash_cash]; split
          · have := hK a; omega
          · exact hK j
        · exact ⟨fun j hj => ⟨by rw [f1, setCash_cash, ite_eq_right hj], by rw [f2], f6 j hj, by rw [f5]⟩,
            fun _ => ⟨f3, f4⟩, fun _ => by rw [f2]⟩
        · rw [f9]; exact need_step_le _ _
        · intro hpos
          rw [f1, setCash_cash, ite_eq_left rfl]
          have hf9 : m'.need = (if g - w < m.need then m.need - (g - w) else 0) := f9
          have hnet : netN g rt = g - w := by unfold netN; rw [← partV_eq hp]
          rcases hg.2.2 with ⟨hgv, -⟩ | ⟨hcov, -⟩
          · omega
          · rw [hf9] at hpos; split at hpos <;> omega
  · rw [ite_eq_right hn] at h
    simp only [Prod.mk.injEq, and_true] at h
    subst h
    refine ⟨hI, hC, hK, Frame.refl _ _ _, rfl, rfl, rfl, rfl, le_rfl, fun h => absurd h hn⟩

/-! ### Selling from a sleeve of units -/

@[simp] theorem held_setCash (tx : ℕ) (m : MS) (a c j s : ℕ) :
    (m.setCash a c).held tx j s = m.held tx j s := rfl
@[simp] theorem held_addPay (tx : ℕ) (m : MS) (a t p j s : ℕ) :
    (m.addPay a t p).held tx j s = m.held tx j s := rfl

theorem held_setHeld (tx : ℕ) (m : MS) (a s h j t : ℕ) :
    (m.setHeld tx a s h).held tx j t =
      if j = a ∧ t = s then h else m.held tx j t := by
  unfold MS.setHeld MS.held
  by_cases hax : a = tx
  · by_cases hj : j = a
    · subst hj; subst hax
      by_cases ht : t = s <;> simp [Function.update, ht]
    · have : j ≠ tx := fun e => hj (e.trans hax.symm)
      simp [hax, this]
  · by_cases hj : j = a
    · subst hj
      have : j ≠ tx := hax
      by_cases ht : t = s <;> simp [this, ht]
    · have hxa : ¬ tx = a := fun h => hax h.symm
      by_cases hjx : j = tx <;> simp [hax, hj, hjx, hxa]

@[simp] theorem setHeld_cash (tx : ℕ) (m : MS) (a s h : ℕ) : (m.setHeld tx a s h).cash = m.cash := by
  unfold MS.setHeld; split <;> rfl
@[simp] theorem setHeld_tk (tx : ℕ) (m : MS) (a s h : ℕ) : (m.setHeld tx a s h).tk = m.tk := by
  unfold MS.setHeld; split <;> rfl
@[simp] theorem setHeld_need (tx : ℕ) (m : MS) (a s h : ℕ) : (m.setHeld tx a s h).need = m.need := by
  unfold MS.setHeld; split <;> rfl
@[simp] theorem setHeld_pay (tx : ℕ) (m : MS) (a s h : ℕ) : (m.setHeld tx a s h).pay = m.pay := by
  unfold MS.setHeld; split <;> rfl
@[simp] theorem setHeld_trd (tx : ℕ) (m : MS) (a s h : ℕ) : (m.setHeld tx a s h).trd = m.trd := by
  unfold MS.setHeld; split <;> rfl
theorem setHeld_lots (tx : ℕ) (m : MS) (a s h : ℕ) : (m.setHeld tx a s h).lots =
    if a = tx then Function.update m.lots s h else m.lots := by
  unfold MS.setHeld; split <;> simp_all
theorem setHeld_units (tx : ℕ) (m : MS) (a s h : ℕ) : (m.setHeld tx a s h).units =
    if a = tx then m.units else fun j t => if j = a ∧ t = s then h else m.units j t := by
  unfold MS.setHeld; split <;> simp_all
@[simp] theorem addPay_cash (m : MS) (a s p : ℕ) : (m.addPay a s p).cash = m.cash := rfl
@[simp] theorem addPay_tk (m : MS) (a s p : ℕ) : (m.addPay a s p).tk = m.tk := rfl
@[simp] theorem addPay_need (m : MS) (a s p : ℕ) : (m.addPay a s p).need = m.need := rfl
@[simp] theorem addPay_trd (m : MS) (a s p : ℕ) : (m.addPay a s p).trd = m.trd := rfl
@[simp] theorem addPay_units (m : MS) (a s p : ℕ) : (m.addPay a s p).units = m.units := rfl
@[simp] theorem addPay_lots (m : MS) (a s p : ℕ) : (m.addPay a s p).lots = m.lots := rfl

theorem valueV_zero (taxed : Bool) (q : ℕ) : valueV taxed 0 q = some 0 := by
  cases taxed <;> simp [valueV, lotsWorth, worthV, ratioV, nearest, top, perCent]

theorem payN_zero (taxed : Bool) (q : ℕ) : payN taxed 0 q = 0 := by
  cases taxed <;> simp [payN, lotsWorth, worthV, ratioV, nearest, top, perCent]

theorem unitsM_some {tx a rt s take w tr : ℕ} {q : ℕ → ℕ} {m m1 : MS}
    (hbh : m.held tx a s ≤ top)
    (h : unitsM tx q a rt s m = (m1, some (take, w, tr))) :
    (valueV (decide (a = tx)) (m.held tx a s) (q s) = some 0 ∧ take = 0 ∧ w = 0 ∧ tr = m.trd s ∧
      m1 = m) ∨
    (∃ v g n p, valueV (decide (a = tx)) (m.held tx a s) (q s) = some v ∧ v ≠ 0 ∧
      GrossOk v rt m.need g ∧ n = soldN (decide (a = tx)) (m.held tx a s) g (q s) ∧
      p = payN (decide (a = tx)) n (q s) ∧ n ≤ m.held tx a s ∧
      PayP (decide (a = tx)) n (q s) p ∧ g ≤ p ∧ (g = v → n = m.held tx a s ∧ p = v) ∧
      take = g ∧ partV g rt = some w ∧
      (if a = tx then sumV (m.trd s) p = some tr else tr = m.trd s) ∧
      m.cash a + (p - g) ≤ top ∧
      m1 = ((m.setHeld tx a s (m.held tx a s - n)).addPay a s p).setCash a (m.cash a + (p - g))) := by
  unfold unitsM at h
  cases hv : valueV (decide (a = tx)) (m.held tx a s) (q s) with
  | none => simp [hv] at h
  | some v =>
    simp only [hv] at h
    by_cases hv0 : v = 0
    · subst hv0
      simp only [↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl
    · simp only [hv0, ↓reduceIte] at h
      cases hg : grossOfV v rt m.need with
      | none => simp [hg] at h
      | some g =>
        simp only [hg] at h
        have hvt : v ≤ top := by
          cases hd : decide (a = tx) <;> simp [valueV, hd] at hv
          · exact (worthV_eq hv).2
          · rw [← hv]; exact lotsWorth_le_top _ _
        have hgo := grossOfV_some hvt hg
        obtain ⟨h1, h2, h3, h4⟩ := sale_facts (decide (a = tx)) hbh hv hv0 hgo.1
        have hlt : ¬ payN (decide (a = tx)) (soldN (decide (a = tx)) (m.held tx a s) g (q s)) (q s) < g :=
          not_lt.2 h3
        simp only [hlt, ↓reduceIte] at h
        have hcash : ∀ n p, ((m.setHeld tx a s (m.held tx a s - n)).addPay a s p).cash a = m.cash a :=
          fun _ _ => by simp [MS.setHeld]; split <;> rfl
        simp only [hcash] at h
        generalize hn : soldN (decide (a = tx)) (m.held tx a s) g (q s) = n at *
        generalize hp : payN (decide (a = tx)) n (q s) = p at *
        cases htr : (if a = tx then sumV (m.trd s) p else some (m.trd s)) with
        | none => simp [htr] at h
        | some tr' =>
          simp only [htr] at h
          cases hcs : sumV (m.cash a) (p - g) with
          | none => simp [hcs] at h
          | some c =>
            simp only [hcs] at h
            cases hpt : partV g rt with
            | none => simp [hpt] at h
            | some w' =>
              simp only [hpt, Prod.mk.injEq, Option.some.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              obtain ⟨hc1, hc2⟩ := sumV_some hcs
              refine Or.inr ⟨v, g, n, p, rfl, hv0, hgo, hn.symm, hp.symm, h1, h2, h3, h4, rfl, hpt, ?_, ?_, ?_⟩
              · split_ifs at htr ⊢
                · simpa using htr
                · simpa using htr.symm
              · omega
              · rw [hc1]

theorem Inv.held_le {tx : ℕ} {q : ℕ → ℕ} {len : ℕ} {h0 : ℕ → ℕ → ℕ} {need0 : ℕ} {m : MS}
    (hb0 : ∀ j t, h0 j t ≤ top) (hI : Inv tx q len h0 need0 m) {j s : ℕ} (hs : s < 2) :
    m.held tx j s ≤ top := by
  have := hb0 j s
  rcases hI.pays j s hs with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

theorem unitSleeve_inv {tx : ℕ} {q : ℕ → ℕ} {len a rt s : ℕ} {c0 : ℕ → ℕ} {h0 : ℕ → ℕ → ℕ}
    {need0 : ℕ} {m m' : MS} (hb0 : ∀ j t, h0 j t ≤ top) (ha : a < len) (hs : s < 2)
    (hI : Inv tx q len h0 need0 m) (hC : Cons c0 m) (hK : CashOk m) (hn : 0 < m.need)
    (h : unitSleeveM tx q a rt s m = (m', some ())) :
    Inv tx q len h0 need0 m' ∧ Cons c0 m' ∧ CashOk m' ∧ Frame tx a m m' ∧ m'.need ≤ m.need ∧
      (∀ t, t ≠ s → m'.held tx a t = m.held tx a t) ∧
      (0 < m'.need → EmptyP (decide (a = tx)) (m'.held tx a s) (q s) ∧ m'.cash a = m.cash a) := by
  unfold unitSleeveM at h
  rcases e : unitsM tx q a rt s m with ⟨m1, r⟩
  rw [e] at h
  cases r with
  | none => simp at h
  | some p =>
    obtain ⟨take, w, tr⟩ := p
    simp only at h
    rcases unitsM_some (hI.held_le hb0 hs) e with ⟨hz, rfl, rfl, htr0, hm1⟩ | ⟨v, g, n, p, hv, hv0, hgo, hn_, hp_, hnle, hpay, hgp, hfull, rfl, hpt, htr, hcl, hm1⟩
    · have hm : { m1 with trd := Function.update m1.trd s tr } = m := by
        rw [htr0, hm1]; cases m; simp
      rw [hm] at h
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ :=
        book_fields (len := len) ha (hI.rows a) le_rfl h
      refine ⟨book_inv ha hI le_rfl (Nat.zero_le _) h, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        rw [f1, f5]
        by_cases hj : j = a
        · subst hj; have := hC j; omega
        · rw [f6 j hj]; exact hC j
      · intro j; rw [f1]; exact hK j
      · exact ⟨fun j hj => ⟨by rw [f1], by rw [f2], f6 j hj, by rw [f5]⟩,
          fun _ => ⟨f3, f4⟩, fun _ => by rw [f2]⟩
      · rw [f9]; exact need_step_le _ _
      · intro t _; simp [MS.held, f2, f3]
      · intro hpos
        refine ⟨?_, by rw [f1]⟩
        have : m'.held tx a s = m.held tx a s := by simp [MS.held, f2, f3]
        rw [this]; exact hz
    · obtain ⟨w', hw', hwle⟩ := hgo.2.1
      have hww : w = w' := by rw [hpt] at hw'; exact Option.some.inj hw'
      subst hww
      have c1 : m1.cash = Function.update m.cash a (m.cash a + (p - take)) := by
        rw [hm1]; simp [MS.setCash]
      have tk1 : m1.tk = m.tk := by rw [hm1]; simp
      have ne1 : m1.need = m.need := by rw [hm1]; simp
      have pay1 : m1.pay = fun j t => if j = a ∧ t = s then m.pay j t + p else m.pay j t := by
        rw [hm1]; simp [MS.addPay]
      have trd1 : m1.trd = m.trd := by rw [hm1]; simp
      have un1 : m1.units = if a = tx then m.units
          else fun j t => if j = a ∧ t = s then m.held tx a s - n else m.units j t := by
        rw [hm1]; simp [setHeld_units]
      have lo1 : m1.lots = if a = tx then Function.update m.lots s (m.held tx a s - n) else m.lots := by
        rw [hm1]; simp [setHeld_lots]
      have held1 : ∀ j t, m1.held tx j t = if j = a ∧ t = s then m.held tx a s - n else m.held tx j t := by
        intro j t; rw [hm1]; simp [held_setHeld]
      have hrow : ({ m1 with trd := Function.update m1.trd s tr }.tk a).2 ≤
          ({ m1 with trd := Function.update m1.trd s tr }.tk a).1 := by
        show (m1.tk a).2 ≤ (m1.tk a).1
        rw [tk1]; exact hI.rows a
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ :=
        book_fields (len := len) ha hrow hwle h
      simp only [tk1, ne1] at f6 f7 f8 f9 f10 f11
      have hnet : netN take rt = take - w := by unfold netN; rw [← partV_eq hpt]
      have hgpos : 0 < take := by
        rcases hgo.2.2 with ⟨hg1, -⟩ | ⟨hcov, -⟩
        · have := hv0; omega
        · by_contra hz
          have h0' : take = 0 := by omega
          rw [h0'] at hcov
          have : netN 0 rt = 0 := by simp [netN, nearest]
          omega
      have hnpos : 0 < n := by
        by_contra hz
        have : n = 0 := by omega
        subst this
        rw [hp_, payN_zero] at hgp
        omega
      have hmheld : m'.held tx = m1.held tx := by
        funext j t; simp [MS.held, f2, f3]
      have hm'pay : m'.pay = m1.pay := by rw [f5]
      have hnl : m'.need ≤ m.need := by rw [f9]; exact need_step_le _ _
      have hpsum : ∀ j, m'.pay j 0 + m'.pay j 1 = m.pay j 0 + m.pay j 1 + (if j = a then p else 0) := by
        intro j
        rw [hm'pay, pay1]
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> by_cases hj : j = a <;> simp [hj] <;> omega
      have hcash' : ∀ j, m'.cash j = if j = a then m.cash a + (p - take) else m.cash j := by
        intro j; rw [f1, c1]; simp [Function.update]
      have hheld' : ∀ j t, m'.held tx j t = if j = a ∧ t = s then m.held tx a s - n else m.held tx j t := by
        intro j t; rw [hmheld, held1]
      have hEnd : (take = v → n = m.held tx a s ∧ p = v) → True := fun _ => trivial
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hnl, ?_, ?_⟩
      · intro j
        rcases eq_or_ne j a with rfl | hj
        · rw [f7, f8]; have := hI.rows j; omega
        · rw [f6 j hj]; exact hI.rows j
      · have hnn := hI.need
        have f10' : netSum len m' = netSum len m + (take - w) := f10
        rw [f9, f10']
        by_cases hc : take - w < m.need
        · rw [ite_eq_left hc]; omega
        · rw [ite_eq_right hc]; omega
      · have hnn := hI.need
        have hnb := hI.net
        have f10' : netSum len m' = netSum len m + (take - w) := f10
        have := hgo.net_le hpt
        rw [f10']; omega
      · intro j t ht
        simp only [hheld', hm'pay, pay1]
        by_cases hjt : j = a ∧ t = s
        · rw [ite_eq_left hjt, ite_eq_left hjt]
          obtain ⟨hj, ht'⟩ := hjt
          subst hj ht'
          rcases hI.pays j t hs with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · refine Or.inr ⟨by omega, ?_, ?_⟩
            · have : h0 j t - (m.held tx j t - n) = n := by omega
              rw [this, h2, zero_add]; exact hpay
            · rcases hgo.2.2 with ⟨hg1, -⟩ | ⟨hcov, -⟩
              · right
                have : m.held tx j t - n = 0 := by have := (hfull hg1).1; omega
                rw [this]; exact valueV_zero _ _
              · left
                rw [f9, ite_eq_right]
                omega
          · exfalso
            rcases h3 with h3 | h3
            · omega
            · unfold EmptyP at h3; rw [hv] at h3; exact hv0 (Option.some.inj h3)
        · rw [ite_eq_right hjt, ite_eq_right hjt]
          rcases hI.pays j t ht with h1 | ⟨h1, h2, h3⟩
          · exact Or.inl h1
          · refine Or.inr ⟨h1, h2, ?_⟩
            rcases h3 with h3 | h3
            · left; omega
            · right; exact h3
      · intro t ht
        have f4' : m'.trd = Function.update m.trd s tr := by rw [f4]; simp only [trd1]
        rw [f4', hm'pay, pay1]
        have := hI.trd t ht
        by_cases hax : a = tx
        · rw [ite_eq_left hax] at htr
          have htr' := (sumV_some htr).1
          by_cases hts : t = s
          · subst hts; simp [Function.update, hax, htr', this]
          · simp [Function.update, hts, this, hax]
        · rw [ite_eq_right hax] at htr
          have hxa : ¬ tx = a := fun h => hax h.symm
          by_cases hts : t = s
          · subst hts; simp [Function.update, hxa, htr, this]
          · simp [Function.update, hts, hxa, this]
      · intro j
        rw [hcash' j]
        have hps := hpsum j
        have hCj := hC j
        by_cases hj : j = a
        · subst hj
          have f7' := f7
          simp only [ite_eq_left] at *
          omega
        · rw [ite_eq_right hj, f6 j hj]
          rw [ite_eq_right hj] at hps
          omega
      · intro j
        rw [hcash' j]
        split
        · exact hcl
        · exact hK j
      · refine ⟨fun j hj => ⟨?_, ?_, f6 j hj, ?_⟩, fun hax => ⟨?_, ?_⟩, fun hax => ?_⟩
        · rw [hcash' j, ite_eq_right hj]
        · have : m'.units = m1.units := f2
          rw [this, un1]
          split_ifs
          · rfl
          · funext t; simp [hj]
        · rw [hm'pay, pay1]; funext t; simp [hj]
        · have : m'.lots = m1.lots := f3
          rw [this, lo1, ite_eq_right hax]
        · have f4' : m'.trd = Function.update m.trd s tr := by rw [f4]; simp only [trd1]
          rw [f4']
          rw [ite_eq_right hax] at htr
          rw [htr]; simp
        · have : m'.units = m1.units := f2
          rw [this, un1, ite_eq_left hax]
      · intro t ht
        rw [hheld', ite_eq_right (fun h => ht h.2)]
      · intro hpos
        rcases hgo.2.2 with ⟨hg1, -⟩ | ⟨hcov, -⟩
        · have hn1 := hfull hg1
          refine ⟨?_, ?_⟩
          · rw [hheld', ite_eq_left ⟨rfl, rfl⟩]
            have : m.held tx a s - n = 0 := by omega
            rw [this]; exact valueV_zero _ _
          · rw [hcash' a, ite_eq_left rfl]; omega
        · exfalso
          have : m'.need = 0 := by
            rw [f9, ite_eq_right]; omega
          omega

/-- What the bonds and then the stocks of one account do. -/
theorem sleeves_inv {tx : ℕ} {q : ℕ → ℕ} {len a rt : ℕ} {c0 : ℕ → ℕ} {h0 : ℕ → ℕ → ℕ}
    {need0 : ℕ} {m m' : MS} (hb0 : ∀ j t, h0 j t ≤ top) (ha : a < len)
    (hI : Inv tx q len h0 need0 m) (hC : Cons c0 m) (hK : CashOk m)
    (h : sleevesM tx q a rt m = (m', some ())) :
    Inv tx q len h0 need0 m' ∧ Cons c0 m' ∧ CashOk m' ∧ Frame tx a m m' ∧ m'.need ≤ m.need ∧
      (0 < m'.need → (∀ s, s < 2 → EmptyP (decide (a = tx)) (m'.held tx a s) (q s)) ∧
        m'.cash a = m.cash a) := by
  unfold sleevesM at h
  by_cases hn : 0 < m.need
  · rw [ite_eq_left hn] at h
    rcases e1 : unitSleeveM tx q a rt 1 m with ⟨m1, r1⟩
    rw [e1] at h
    cases r1 with
    | none => simp at h
    | some u =>
      cases u
      simp only at h
      obtain ⟨i1, c1, k1, f1, n1, o1, x1⟩ := unitSleeve_inv hb0 ha (by omega) hI hC hK hn e1
      by_cases hn1 : 0 < m1.need
      · rw [ite_eq_left hn1] at h
        obtain ⟨i2, c2, k2, f2, n2, o2, x2⟩ := unitSleeve_inv hb0 ha (by omega) i1 c1 k1 hn1 h
        refine ⟨i2, c2, k2, f1.trans f2, n2.trans n1, fun hpos => ?_⟩
        obtain ⟨e2, cs2⟩ := x2 hpos
        obtain ⟨e1', cs1⟩ := x1 (by omega)
        refine ⟨fun s hs => ?_, by rw [cs2, cs1]⟩
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · exact e2
        · rw [o2 1 (by omega)]; exact e1'
      · rw [ite_eq_right hn1] at h
        simp only [Prod.mk.injEq, and_true] at h
        subst h
        exact ⟨i1, c1, k1, f1, n1, fun hpos => absurd hpos hn1⟩
  · rw [ite_eq_right hn] at h
    simp only [Prod.mk.injEq, and_true] at h
    subst h
    exact ⟨hI, hC, hK, Frame.refl _ _ _, le_rfl, fun hpos => absurd hpos hn⟩

/-- What one account does: its cash, then its bonds, then its stocks. -/
theorem account_inv {tx : ℕ} {q : ℕ → ℕ} {len a rt : ℕ} {c0 : ℕ → ℕ} {h0 : ℕ → ℕ → ℕ}
    {need0 : ℕ} {m m' : MS} (hb0 : ∀ j t, h0 j t ≤ top) (ha : a < len)
    (hI : Inv tx q len h0 need0 m) (hC : Cons c0 m) (hK : CashOk m)
    (h : accountM tx q a rt m = (m', some ())) :
    Inv tx q len h0 need0 m' ∧ Cons c0 m' ∧ CashOk m' ∧ Frame tx a m m' ∧ m'.need ≤ m.need ∧
      (0 < m'.need → m'.cash a = 0 ∧ ∀ s, s < 2 → EmptyP (decide (a = tx)) (m'.held tx a s) (q s)) := by
  unfold accountM at h
  rcases e : cashSleeveM a rt m with ⟨m1, r⟩
  rw [e] at h
  cases r with
  | none => simp at h
  | some u =>
    cases u
    simp only at h
    obtain ⟨i1, c1, k1, f1, -, -, -, -, n1, x1⟩ := cashSleeve_inv ha hI hC hK e
    obtain ⟨i2, c2, k2, f2, n2, x2⟩ := sleeves_inv hb0 ha i1 c1 k1 h
    refine ⟨i2, c2, k2, f1.trans f2, n2.trans n1, fun hpos => ?_⟩
    obtain ⟨e2, cs2⟩ := x2 hpos
    exact ⟨by rw [cs2]; exact x1 (by omega), e2⟩

/-! ### An account with nothing left is left alone -/

theorem cashSleeve_zero {a rt : ℕ} {m m' : MS} (hz : m.cash a = 0)
    (h : cashSleeveM a rt m = (m', some ())) :
    m'.cash = m.cash ∧ m'.units = m.units ∧ m'.lots = m.lots := by
  unfold cashSleeveM at h
  by_cases hn : 0 < m.need
  · rw [ite_eq_left hn] at h
    have e : cashM a rt m = (m, some (0, 0)) := by unfold cashM; simp [hz]
    rw [e] at h
    obtain ⟨g, w, -, -, rfl⟩ := bookM_ok h
    exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right hn] at h
    simp only [Prod.mk.injEq, and_true] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩

theorem unitSleeve_empty {tx a rt s : ℕ} {q : ℕ → ℕ} {m m' : MS} (hbh : m.held tx a s ≤ top)
    (hE : EmptyP (decide (a = tx)) (m.held tx a s) (q s))
    (h : unitSleeveM tx q a rt s m = (m', some ())) :
    m'.cash = m.cash ∧ m'.units = m.units ∧ m'.lots = m.lots := by
  unfold unitSleeveM at h
  rcases e : unitsM tx q a rt s m with ⟨m1, r⟩
  rw [e] at h
  cases r with
  | none => simp at h
  | some p =>
    obtain ⟨take, w, tr⟩ := p
    simp only at h
    rcases unitsM_some hbh e with ⟨-, rfl, rfl, -, hm1⟩ | ⟨v, g, n, p, hv, hv0, -⟩
    · obtain ⟨g, w, -, -, rfl⟩ := bookM_ok h
      rw [hm1]
      exact ⟨rfl, rfl, rfl⟩
    · unfold EmptyP at hE
      rw [hv] at hE
      exact absurd (Option.some.inj hE) hv0

theorem sleeves_empty {tx a rt : ℕ} {q : ℕ → ℕ} {m m' : MS}
    (hbh : ∀ s, s < 2 → m.held tx a s ≤ top)
    (hE : ∀ s, s < 2 → EmptyP (decide (a = tx)) (m.held tx a s) (q s))
    (h : sleevesM tx q a rt m = (m', some ())) :
    m'.cash = m.cash ∧ m'.units = m.units ∧ m'.lots = m.lots := by
  unfold sleevesM at h
  by_cases hn : 0 < m.need
  · rw [ite_eq_left hn] at h
    rcases e1 : unitSleeveM tx q a rt 1 m with ⟨m1, r1⟩
    rw [e1] at h
    cases r1 with
    | none => simp at h
    | some u =>
      cases u
      simp only at h
      obtain ⟨c1, u1, l1⟩ := unitSleeve_empty (hbh 1 (by omega)) (hE 1 (by omega)) e1
      by_cases hn1 : 0 < m1.need
      · rw [ite_eq_left hn1] at h
        have hh : m1.held tx a 0 = m.held tx a 0 := by simp [MS.held, u1, l1]
        obtain ⟨c2, u2, l2⟩ := unitSleeve_empty (hh ▸ hbh 0 (by omega)) (hh ▸ hE 0 (by omega)) h
        exact ⟨c2.trans c1, u2.trans u1, l2.trans l1⟩
      · rw [ite_eq_right hn1] at h
        simp only [Prod.mk.injEq, and_true] at h
        subst h
        exact ⟨c1, u1, l1⟩
  · rw [ite_eq_right hn] at h
    simp only [Prod.mk.injEq, and_true] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩

theorem account_empty {tx a rt : ℕ} {q : ℕ → ℕ} {m m' : MS} (hz : m.cash a = 0)
    (hbh : ∀ s, s < 2 → m.held tx a s ≤ top)
    (hE : ∀ s, s < 2 → EmptyP (decide (a = tx)) (m.held tx a s) (q s))
    (h : accountM tx q a rt m = (m', some ())) :
    m'.cash = m.cash ∧ m'.units = m.units ∧ m'.lots = m.lots := by
  unfold accountM at h
  rcases e : cashSleeveM a rt m with ⟨m1, r⟩
  rw [e] at h
  cases r with
  | none => simp at h
  | some u =>
    cases u
    simp only at h
    obtain ⟨c1, u1, l1⟩ := cashSleeve_zero hz e
    have hh : ∀ s, m1.held tx a s = m.held tx a s := fun s => by simp [MS.held, u1, l1]
    obtain ⟨c2, u2, l2⟩ := sleeves_empty (fun s hs => (hh s) ▸ hbh s hs) (fun s hs => (hh s) ▸ hE s hs) h
    exact ⟨c2.trans c1, u2.trans u1, l2.trans l1⟩

/-- Where a draw starts: nothing taken, nothing paid. -/
theorem Inv.start (tx : ℕ) (q : ℕ → ℕ) (len : ℕ) (m : MS) (htk : ∀ j, m.tk j = (0, 0))
    (hpay : ∀ j s, m.pay j s = 0) (htrd : ∀ s, m.trd s = 0) :
    Inv tx q len (m.held tx) m.need m ∧ Cons m.cash m := by
  refine ⟨⟨fun j => by simp [htk], ?_, ?_, fun j s _ => Or.inl ⟨rfl, hpay j s⟩,
    fun s _ => by rw [htrd, hpay]⟩, fun j => by simp [htk, hpay]⟩
  · simp [netSum, htk]
  · simp [netSum, htk]

/-- The whole draw, over the accounts in the order given. -/
theorem draw_inv {tx : ℕ} {q : ℕ → ℕ} {len : ℕ} {rt : ℕ → ℕ} {c0 : ℕ → ℕ} {h0 : ℕ → ℕ → ℕ}
    {need0 : ℕ} (hb0 : ∀ j t, h0 j t ≤ top) :
    ∀ (l : List ℕ) (m m' : MS), (∀ a ∈ l, a < len) → Inv tx q len h0 need0 m → Cons c0 m →
      CashOk m → drawM tx q rt l m = (m', some ()) →
      Inv tx q len h0 need0 m' ∧ Cons c0 m' ∧ CashOk m' ∧ m'.need ≤ m.need ∧
      (∀ j, j ∉ l → m'.cash j = m.cash j ∧ m'.units j = m.units j ∧ m'.tk j = m.tk j ∧
        m'.pay j = m.pay j ∧ ∀ s, m'.held tx j s = m.held tx j s) ∧
      (tx ∉ l → m'.lots = m.lots ∧ m'.trd = m.trd) ∧
      (0 < m'.need → ∀ a ∈ l, m'.cash a = 0 ∧
        ∀ s, s < 2 → EmptyP (decide (a = tx)) (m'.held tx a s) (q s)) := by
  intro l
  induction l with
  | nil =>
    intro m m' _ hI hC hK h
    simp only [drawM, Prod.mk.injEq, and_true] at h
    subst h
    exact ⟨hI, hC, hK, le_rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl⟩,
      fun _ a ha => absurd ha (List.not_mem_nil)⟩
  | cons a rest ih =>
    intro m m' hl hI hC hK h
    unfold drawM at h
    rcases e : accountM tx q a (rt a) m with ⟨m1, r⟩
    rw [e] at h
    cases r with
    | none => simp at h
    | some u =>
      cases u
      simp only at h
      have ha : a < len := hl a (List.mem_cons_self ..)
      obtain ⟨i1, c1, k1, f1, n1, x1⟩ := account_inv hb0 ha hI hC hK e
      obtain ⟨i2, c2, k2, n2, o2, l2, x2⟩ :=
        ih m1 m' (fun b hb => hl b (List.mem_cons_of_mem _ hb)) i1 c1 k1 h
      refine ⟨i2, c2, k2, n2.trans n1, ?_, ?_, ?_⟩
      · intro j hj
        have hja : j ≠ a := fun e => hj (e ▸ List.mem_cons_self ..)
        have hjr : j ∉ rest := fun e => hj (List.mem_cons_of_mem _ e)
        obtain ⟨a1, a2, a3, a4, a5⟩ := o2 j hjr
        obtain ⟨b1, b2, b3, b4⟩ := f1.other j hja
        exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4,
          fun s => (a5 s).trans (f1.held_ne hja)⟩
      · intro hx
        have hxa : a ≠ tx := fun e => hx (e ▸ List.mem_cons_self ..)
        have hxr : tx ∉ rest := fun e => hx (List.mem_cons_of_mem _ e)
        obtain ⟨a1, a2⟩ := l2 hxr
        obtain ⟨b1, b2⟩ := f1.lots hxa
        exact ⟨a1.trans b1, a2.trans b2⟩
      · intro hpos b hb
        rcases List.mem_cons.1 hb with rfl | hbr
        · by_cases har : b ∈ rest
          · exact x2 hpos b har
          · obtain ⟨a1, a2, a3, a4, a5⟩ := o2 b har
            obtain ⟨e1, e2⟩ := x1 (by omega)
            exact ⟨by rw [a1]; exact e1, fun s hs => by rw [a5 s]; exact e2 s hs⟩
        · exact x2 hpos b hbr

/-! ## 3.2 The Rust steps compute the model

`AccRep` says the accounts hold the model's cash and units, `LotsRep` that the lots' units are
the model's, `TrRep` and `TkRep` that the traded array and the taken rows are the model's. -/

def AccRep (A : List books.postings.Account) (m : MS) : Prop :=
  ∀ j, j < A.length → ∃ x, A[j]? = some x ∧ x.cash.val = m.cash j ∧
    ∀ s, s < 2 → unitsAt x s = m.units j s

structure LotsRep {L : Type} (U : L → ℕ → ℕ) (LInv : L → Prop) (lots : L) (m : MS) : Prop where
  inv : LInv lots
  units : ∀ s, s < 2 → U lots s = m.lots s

instance {L : Type} {U : L → ℕ → ℕ} {LInv : L → Prop} {lots : L} {m : MS} :
    CoeFun (LotsRep U LInv lots m) (fun _ => ∀ s, s < 2 → U lots s = m.lots s) := ⟨LotsRep.units⟩

theorem LotsRep.congr {L : Type} {U : L → ℕ → ℕ} {LInv : L → Prop} {lots : L} {m m1 : MS} (h : LotsRep U LInv lots m)
    (h1 : m1.lots = m.lots) : LotsRep U LInv lots m1 :=
  ⟨h.inv, fun s hs => by rw [h1]; exact h s hs⟩

def TrRep (tr : Array U64 2#usize) (m : MS) : Prop := ∀ s, s < 2 → tr.val[s]!.val = m.trd s

def TkRep (tk : List (Array U64 2#usize)) (len : ℕ) (m : MS) : Prop :=
  tk.length = len ∧ ∀ j, j < len → ∃ r, tk[j]? = some r ∧ r.val[0]!.val = (m.tk j).1 ∧
    r.val[1]!.val = (m.tk j).2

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

theorem units_value_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv)
    (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize) (lots : L)
    (a sleeve : Usize) (quote : U64) (m : MS) (ha : a.val < accounts.val.length)
    (hs : sleeve.val < 2) (hA : AccRep accounts.val m) (hL : LotsRep U LInv lots m) :
    books.postings.units_value I accounts taxable lots a sleeve quote ⦃ r =>
      Ledger.cents r = valueV (decide (a.val = taxable.val))
        (m.held taxable.val a.val sleeve.val) quote.val ∧ ∀ f, r = .Err f → f = .Range ⦄ := by
  unfold books.postings.units_value
  split
  · rename_i e
    have hT : a.val = taxable.val := by simp [e]
    obtain ⟨w, hw, hwv⟩ := hc.worth lots hL.inv sleeve quote hs
    rw [hw]
    simp only [bind_ok]
    apply (WP.spec_ok _).mpr
    refine ⟨?_, by simp⟩
    simp [Ledger.cents, valueV, hT, MS.held, hwv, hL sleeve.val hs]
  · rename_i e
    have hT : a.val ≠ taxable.val := fun h => e (UScalar.eq_of_val_eq h)
    simp only [alloc.vec.Vec.index_slice_index]
    step with alloc.vec.Vec.index_usize_spec accounts a ha as ⟨a1, ha1⟩
    obtain ⟨x, hx, hcx, hux⟩ := accRep_get hA ha
    rw [hx] at ha1
    subst ha1
    step with Array.index_usize_spec a1.units sleeve (by simp; omega) as ⟨u, hu⟩
    apply WP.spec_bind (worth_spec u quote)
    intro o ho
    have hu' : u.val = m.units a.val sleeve.val := by
      rw [← hux sleeve.val hs]
      rw [hu]; simp [unitsAt, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show sleeve.val < a1.units.val.length by simp; omega)]
    cases o with
    | none =>
      apply (WP.spec_ok _).mpr
      refine ⟨?_, by simp⟩
      simp only [Option.map_none] at ho
      simp [Ledger.cents, valueV, hT, MS.held, ← hu', ← ho]
    | some v =>
      apply (WP.spec_ok _).mpr
      refine ⟨?_, by simp⟩
      simp only [Option.map_some] at ho
      simp [Ledger.cents, valueV, hT, MS.held, ← hu', ← ho]

theorem traded_after_spec (taxed : Bool) (traded paid : U64) :
    books.postings.traded_after taxed traded paid ⦃ r =>
      Ledger.cents r = (if taxed then sumV traded.val paid.val else some traded.val) ∧
        ∀ f, r = .Err f → f = .Range ⦄ := by
  unfold books.postings.traded_after
  cases taxed with
  | true => simpa using sum_spec traded paid
  | false => apply (WP.spec_ok _).mpr; simp [Ledger.cents]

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

theorem draw_cash_spec (accounts : alloc.vec.Vec books.postings.Account) (a : Usize)
    (rate need : U64) (m : MS) (ha : a.val < accounts.val.length) (hA : AccRep accounts.val m)
    (hneed : need.val = m.need) :
    books.postings.draw_cash accounts a rate need ⦃ p =>
      ∃ m1 r', cashM a.val rate.val m = (m1, r') ∧ AccRep p.2.val m1 ∧
        p.2.val.length = accounts.val.length ∧
        Corr p.1 r' (fun st y => st.take.val = y.1 ∧ st.withheld.val = y.2 ∧ st.traded.val = 0) ⦄ := by
  unfold books.postings.draw_cash
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  step with alloc.vec.Vec.index_usize_spec accounts a ha as ⟨a1, ha1⟩
  obtain ⟨x, hx, hcx, hux⟩ := accRep_get hA ha
  rw [hx] at ha1
  subst ha1
  split
  · rename_i hz
    have hz' : m.cash a.val = 0 := by rw [← hcx]; simp [hz]
    apply (WP.spec_ok _).mpr
    refine ⟨m, (some (0, 0)), by unfold cashM; simp [hz'], hA, rfl, ?_, ?_⟩
    · intro st hst
      injection hst with hst; subst hst
      exact ⟨(0, 0), rfl, by simp⟩
    · intro f hf; cases hf
  · rename_i hz
    have hz' : m.cash a.val ≠ 0 := by
      rw [← hcx]; intro h; apply hz; exact UScalar.eq_of_val_eq (by simpa using h)
    apply WP.spec_bind (gross_of_spec a1.cash rate need)
    rintro r ⟨hr, hf⟩
    rw [hcx, hneed] at hr
    cases r with
    | Ok val =>
      simp only [Ledger.cents] at hr
      simp only [branch_Ok', bind_ok]
      have hg := grossOfV_some (show m.cash a.val ≤ top by rw [← hcx, top_eq]; scalar_tac) hr.symm
      have hle : val.val ≤ a1.cash.val := by rw [hcx]; exact hg.1
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts a ha)
      rintro ⟨a2, back⟩ ⟨ha2, hback⟩
      have ha2' : a2 = a1 := by rw [ha2]; simpa [List.getElem?_eq_getElem ha] using hx
      subst ha2'
      step as ⟨i, hi⟩
      apply WP.spec_bind (part_spec val rate)
      intro o ho
      have hm1 : ∀ g, ∃ m1, m1 = m.setCash a.val (m.cash a.val - g) := fun g => ⟨_, rfl⟩
      have hset : (back { a2 with cash := i }).val = accounts.val.set a.val { a2 with cash := i } := by
        rw [hback]; simp [alloc.vec.Vec.set_val_eq]
      have hrep : AccRep (accounts.val.set a.val { a2 with cash := i }) (m.setCash a.val (m.cash a.val - val.val)) := by
        apply hA.set ha
        · intro j hj; rw [setCash_cash, ite_eq_right hj]
        · intro j hj; rfl
        · rw [setCash_cash, ite_eq_left rfl]; simp [hi, hcx]
        · intro s hs; exact hux s hs
      cases o with
      | none =>
        apply (WP.spec_ok _).mpr
        refine ⟨m.setCash a.val (m.cash a.val - val.val), none, ?_, ?_, ?_, ?_, ?_⟩
        · unfold cashM; simp [hz', ← hr, ← ho]
        · rw [hset]; exact hrep
        · rw [hset]; simp
        · intro st hst; cases hst
        · intro f hf; simp at hf; exact ⟨hf.symm, rfl⟩
      | some v =>
        apply (WP.spec_ok _).mpr
        simp only [Option.map_some] at ho
        refine ⟨m.setCash a.val (m.cash a.val - val.val), some (val.val, v.val), ?_, ?_, ?_, ?_, ?_⟩
        · unfold cashM; simp [hz', ← hr, ← ho]
        · rw [hset]; exact hrep
        · rw [hset]; simp
        · intro st hst; injection hst with hst; subst hst
          exact ⟨_, rfl, rfl, rfl, rfl⟩
        · intro f hf; cases hf
    | Err f =>
      have := hf f rfl
      subst this
      simp only [Ledger.cents] at hr
      simp only [branch_Err', bind_ok, from_residual_same]
      apply (WP.spec_ok _).mpr
      refine ⟨m, none, ?_, hA, rfl, ?_, ?_⟩
      · unfold cashM; simp [hz', ← hr]
      · intro st hst; cases hst
      · intro f' hf'; simp at hf'; exact ⟨hf'.symm, rfl⟩

theorem TkRep.set {tk : List (Array U64 2#usize)} {len : ℕ} {m m1 : MS} (hT : TkRep tk len m) {a : ℕ}
    (ha : a < len) (r' : Array U64 2#usize)
    (hother : ∀ j, j ≠ a → m1.tk j = m.tk j) (h0 : r'.val[0]!.val = (m1.tk a).1)
    (h1 : r'.val[1]!.val = (m1.tk a).2) : TkRep (tk.set a r') len m1 := by
  refine ⟨by simp [hT.1], fun j hj => ?_⟩
  by_cases hja : j = a
  · subst hja
    exact ⟨r', by simp [List.getElem?_set_self (show j < tk.length by rw [hT.1]; exact ha)], h0, h1⟩
  · obtain ⟨r, hr, e0, e1⟩ := hT.2 j hj
    refine ⟨r, ?_, by rw [hother j hja]; exact e0, by rw [hother j hja]; exact e1⟩
    rw [List.getElem?_set_ne (Ne.symm hja)]; exact hr

theorem book_spec (step : books.postings.Step) (a : Usize) (need : U64)
    (taken : alloc.vec.Vec (Array U64 2#usize)) (m : MS) (len : ℕ)
    (hwh : step.withheld.val ≤ step.take.val) (hneed : need.val = m.need)
    (hT : TkRep taken.val len m) (ha : a.val < len) :
    books.postings.book step a need taken ⦃ p =>
      ∃ m1 r', bookM a.val step.take.val step.withheld.val m = (m1, r') ∧
        p.2.1.val = m1.need ∧ TkRep p.2.2.val len m1 ∧ Corr p.1 r' (fun _ _ => True) ⦄ := by
  have hal : a.val < taken.val.length := by rw [hT.1]; exact ha
  obtain ⟨row, hrow, e0, e1⟩ := hT.2 a.val ha
  unfold books.postings.book
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  step with alloc.vec.Vec.index_usize_spec taken a hal as ⟨a1, ha1⟩
  have ha1' : a1 = row := by rw [ha1]; simpa [List.getElem?_eq_getElem hal] using hrow
  subst ha1'
  step with Array.index_usize_spec a1 0#usize (by simp) as ⟨i, hi⟩
  apply WP.spec_bind (sum_spec i step.take)
  rintro r ⟨hr, hf⟩
  cases r with
  | Err f =>
    have := hf f rfl
    subst this
    simp only [Ledger.cents] at hr
    simp only [branch_Err', bind_ok, from_residual_same]
    apply (WP.spec_ok _).mpr
    have hi' : i.val = (m.tk a.val).1 := by rw [hi]; simpa using e0
    refine ⟨m, none, ?_, hneed, hT, ?_, ?_⟩
    · unfold bookM; simp [← hi', ← hr]
    · intro x hx; cases hx
    · intro f' hf'; simp at hf'; exact ⟨hf'.symm, rfl⟩
  | Ok val =>
    simp only [Ledger.cents] at hr
    simp only [branch_Ok', bind_ok]
    have hi' : i.val = (m.tk a.val).1 := by rw [hi]; simpa using e0
    apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec taken a hal)
    rintro ⟨a2, back⟩ ⟨ha2, hback⟩
    have ha2' : a2 = a1 := by rw [ha2]; simpa [List.getElem?_eq_getElem hal] using hrow
    subst ha2'
    apply WP.spec_bind (Array.update_spec a2 0#usize val (by simp))
    intro nv hnv
    subst hnv
    have hlen1 : (back (a2.set 0#usize val)).val = taken.val.set a.val (a2.set 0#usize val) := by
      rw [hback]; simp [alloc.vec.Vec.set_val_eq]
    have hal1 : a.val < (back (a2.set 0#usize val)).val.length := by rw [hlen1]; simp; exact hal
    step with alloc.vec.Vec.index_usize_spec (back (a2.set 0#usize val)) a hal1 as ⟨a4, ha4⟩
    have ha4' : a4 = a2.set 0#usize val := by
      simp [ha4, hlen1]
    subst ha4'
    step with Array.index_usize_spec (a2.set 0#usize val) 1#usize (by simp) as ⟨i1, hi1⟩
    have hi1' : i1.val = (m.tk a.val).2 := by
      rw [hi1]; simpa using e1
    apply WP.spec_bind (sum_spec i1 step.withheld)
    rintro r1 ⟨hr1, hf1⟩
    have hg : sumV (m.tk a.val).1 step.take.val = some val.val := by rw [← hi']; exact hr.symm
    have hset0 : TkRep (back (a2.set 0#usize val)).val len
        { m with tk := Function.update m.tk a.val (val.val, (m.tk a.val).2) } := by
      rw [hlen1]
      apply hT.set ha
      · intro j hj; simp [Function.update_of_ne hj]
      · simp [Array.set_val_eq]
      · simp [Array.set_val_eq]; simpa using e1
    cases r1 with
    | Err f =>
      have := hf1 f rfl
      subst this
      simp only [Ledger.cents] at hr1
      simp only [branch_Err', bind_ok, from_residual_same]
      apply (WP.spec_ok _).mpr
      refine ⟨{ m with tk := Function.update m.tk a.val (val.val, (m.tk a.val).2) }, none, ?_, hneed, hset0, ?_, ?_⟩
      · unfold bookM; simp [hg, ← hi1', ← hr1]
      · intro x hx; cases hx
      · intro f' hf'; simp at hf'; exact ⟨hf'.symm, rfl⟩
    | Ok val1 =>
      simp only [Ledger.cents] at hr1
      simp only [branch_Ok', bind_ok]
      have hg1 : sumV (m.tk a.val).2 step.withheld.val = some val1.val := by rw [← hi1']; exact hr1.symm
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec (back (a2.set 0#usize val)) a hal1)
      rintro ⟨a5, back1⟩ ⟨ha5, hback1⟩
      have ha5' : a5 = a2.set 0#usize val := ha5.trans ha4.symm
      subst ha5'
      apply WP.spec_bind (Array.index_mut_usize_spec (a2.set 0#usize val) 1#usize (by simp))
      rintro ⟨x, back2⟩ ⟨hx, hback2⟩
      have hfin : (back1 (back2 val1)).val =
          taken.val.set a.val ((a2.set 0#usize val).set 1#usize val1) := by
        rw [hback1, hback2]; simp [hlen1, alloc.vec.Vec.set_val_eq, List.set_set]
      have hrep : ∀ nd, TkRep (back1 (back2 val1)).val len
          { m with tk := Function.update m.tk a.val (val.val, val1.val), need := nd } := by
        intro nd
        rw [hfin]
        apply hT.set ha
        · intro j hj; simp [Function.update_of_ne hj]
        · simp [Array.set_val_eq]
        · simp [Array.set_val_eq]
      have hmodel : bookM a.val step.take.val step.withheld.val m =
          ({ m with tk := Function.update m.tk a.val (val.val, val1.val),
                    need := if step.take.val - step.withheld.val < m.need then
                      m.need - (step.take.val - step.withheld.val) else 0 }, some ()) := by
        unfold bookM; simp [hg, hg1]
      step as ⟨net, hnet⟩
      split
      · rename_i lt
        have hlt : net.val < need.val := (UScalar.lt_equiv net need).1 lt
        step as ⟨need1, hneed1⟩
        refine ⟨_, some (), hmodel, ?_, hrep _, ?_, ?_⟩
        · simp only [hneed1, hnet, hneed]; rw [ite_eq_left (by omega)]
        · intro x hx; exact ⟨(), rfl, trivial⟩
        · intro f hf; cases hf
      · rename_i nlt
        have hnl : ¬ net.val < need.val := fun h => nlt ((UScalar.lt_equiv net need).2 h)
        apply (WP.spec_ok _).mpr
        refine ⟨_, some (), hmodel, ?_, hrep _, ?_, ?_⟩
        · simp only; rw [ite_eq_right (by omega)]; rfl
        · intro x hx; exact ⟨(), rfl, trivial⟩
        · intro f hf; cases hf

theorem sell_sleeve_rep {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv)
    (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize) (lots : L)
    (a s : Usize) (g quote : U64) (m : MS) (q : ℕ → ℕ) (hq : quote.val = q s.val)
    (ha : a.val < accounts.val.length) (hs : s.val < 2) (hA : AccRep accounts.val m)
    (hL : LotsRep U LInv lots m) (v : ℕ)
    (hv : valueV (decide (a.val = taxable.val)) (m.held taxable.val a.val s.val) (q s.val) = some v)
    (hv0 : v ≠ 0) (hg : g.val ≤ v) :
    books.postings.sell_sleeve I accounts taxable lots a s g quote ⦃ p =>
      ∃ paid, p.1 = .Ok paid ∧
        paid.val = payN (decide (a.val = taxable.val))
          (soldN (decide (a.val = taxable.val)) (m.held taxable.val a.val s.val) g.val (q s.val))
          (q s.val) ∧
        AccRep p.2.1.val (m.setHeld taxable.val a.val s.val
          (m.held taxable.val a.val s.val -
            soldN (decide (a.val = taxable.val)) (m.held taxable.val a.val s.val) g.val (q s.val))) ∧
        LotsRep U LInv p.2.2 (m.setHeld taxable.val a.val s.val
          (m.held taxable.val a.val s.val -
            soldN (decide (a.val = taxable.val)) (m.held taxable.val a.val s.val) g.val (q s.val))) ∧
        p.2.1.val.length = accounts.val.length ⦄ := by
  obtain ⟨x, hx, hcx, hux⟩ := accRep_get hA ha
  by_cases hT : a.val = taxable.val
  · have hTT : decide (a.val = taxable.val) = true := by simp [hT]
    simp only [hTT] at hv ⊢
    apply WP.spec_mono (sell_sleeve_taxable I U hc accounts taxable lots hL.inv a s g quote ha hs hT)
    rintro ⟨r, acc1, lots1⟩ ⟨h1, paid, lots', h2, h3, hinv, h4, h5, h6⟩
    simp only at h1 h2 h3 hinv h4 h5 h6
    subst h1 h2 h3
    have hh : m.held taxable.val a.val s.val = U lots s.val := by
      simp [MS.held, hT, hL s.val hs]
    have hsold : soldT (U lots s.val) g.val quote.val = soldN true (m.held taxable.val a.val s.val) g.val (q s.val) := by
      simp [soldN, hh, hq]
    refine ⟨paid, rfl, ?_, ?_, ?_, rfl⟩
    · rw [h4, hsold]; simp [payN, hq]
    · intro j hj
      obtain ⟨y, hy, hc, hu⟩ := hA j hj
      exact ⟨y, hy, by simpa using hc, fun t ht => by rw [setHeld_units, ite_eq_left hT]; exact hu t ht⟩
    · refine ⟨hinv, fun t ht => ?_⟩
      rw [setHeld_lots, ite_eq_left hT]
      by_cases hts : t = s.val
      · subst hts
        simp [Function.update, h5, hh, hsold]
      · simp [Function.update, hts, h6 t ht hts, hL t ht]
  · have hFF : decide (a.val = taxable.val) = false := by simp [hT]
    simp only [hFF] at hv ⊢
    have hheld : m.held taxable.val a.val s.val = unitsAt x s.val := by
      simp [MS.held, hT, hux s.val hs]
    have hv' : worthV (unitsAt x s.val) (q s.val) = some v := by
      simpa [valueV, hheld] using hv
    have hxt : unitsAt x s.val ≤ top := by
      unfold unitsAt; rw [top_eq]; scalar_tac
    obtain ⟨n, pp, hn, hp, hle, hgp, -⟩ := sheltered_sale hxt hv' hv0 hg
    have hx' : accounts.val[a.val]? = some x := by rw [List.getElem?_eq_getElem ha, hx]
    apply WP.spec_mono (sell_sleeve_sheltered I accounts taxable lots a s g quote x hx' hs hT)
    rintro ⟨r, acc1, lots1⟩ ⟨h1, after, h2, h3, h4, h5, h6, h7, h8⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8
    subst h1
    rw [hq] at h5 h6 h7
    have hsale : saleV (unitsAt x s.val) g.val (q s.val) = some (n, pp) := by
      simp [saleV, hn, hp]
    rw [hsale] at h7
    cases r with
    | Err f => simp [Ledger.cents] at h7
    | Ok paid =>
      simp only [Ledger.cents, Option.map_some] at h7
      have hpaid : paid.val = pp := Option.some.inj h7
      have hsn : soldN false (m.held taxable.val a.val s.val) g.val (q s.val) = n := by
        simp [soldN, hheld, hn]
      have hpn : payN false n (q s.val) = pp := by simp [payN, hp]
      refine ⟨paid, rfl, ?_, ?_, ?_, by rw [h2]; simp⟩
      · rw [hsn, hpn]; exact hpaid
      · rw [h2]
        apply hA.set ha
        · intro j hj; simp
        · intro j hj; rw [setHeld_units, ite_eq_right hT]; simp [hj]
        · simp [h3, hcx]
        · intro t ht
          rw [setHeld_units, ite_eq_right hT]
          by_cases hts : t = s.val
          · subst hts
            have hsn' : soldN false (unitsAt x s.val) g.val (q s.val) = n := by rw [← hheld]; exact hsn
            simp [h5 n hn, hsn', hheld]
          · simp [hts, h4 t ht hts, hux t ht]
      · exact ⟨hL.inv, fun t ht => by rw [setHeld_lots, ite_eq_right hT]; exact hL t ht⟩

theorem cashM_same (a rt : ℕ) (m : MS) :
    (cashM a rt m).1.need = m.need ∧ (cashM a rt m).1.trd = m.trd ∧ (cashM a rt m).1.tk = m.tk ∧
      (cashM a rt m).1.units = m.units ∧ (cashM a rt m).1.lots = m.lots := by
  unfold cashM
  repeat' split
  all_goals simp [MS.setCash]

theorem draw_units_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv)
    (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize) (lots : L)
    (a : Usize) (rate quote : U64) (sleeve : Usize) (need traded : U64) (m : MS) (q : ℕ → ℕ)
    (ha : a.val < accounts.val.length) (hs : sleeve.val < 2) (hA : AccRep accounts.val m)
    (hL : LotsRep U LInv lots m) (hneed : need.val = m.need) (htr : traded.val = m.trd sleeve.val)
    (hq : quote.val = q sleeve.val) :
    books.postings.draw_units I accounts taxable lots a rate quote sleeve need traded ⦃ p =>
      ∃ m1 r', unitsM taxable.val q a.val rate.val sleeve.val m = (m1, r') ∧
        AccRep p.2.1.val m1 ∧ p.2.1.val.length = accounts.val.length ∧ LotsRep U LInv p.2.2 m1 ∧
        m1.need = m.need ∧ m1.trd = m.trd ∧ m1.tk = m.tk ∧
        Corr p.1 r' (fun st y => st.take.val = y.1 ∧ st.withheld.val = y.2.1 ∧
          st.traded.val = y.2.2) ⦄ := by
  unfold books.postings.draw_units
  apply WP.spec_bind (units_value_spec I U hc accounts taxable lots a sleeve quote m ha hs hA hL)
  rintro r ⟨hr, hf⟩
  rw [hq] at hr
  cases r with
  | Err f =>
    have := hf f rfl
    subst this
    simp only [Ledger.cents] at hr
    simp only [branch_Err', bind_ok, from_residual_same]
    apply (WP.spec_ok _).mpr
    refine ⟨m, none, ?_, hA, rfl, hL, rfl, rfl, rfl, ?_, ?_⟩
    · unfold unitsM; simp [← hr]
    · intro x hx; cases hx
    · intro f' hf'; simp at hf'; exact ⟨hf'.symm, rfl⟩
  | Ok val =>
    simp only [Ledger.cents] at hr
    simp only [branch_Ok', bind_ok]
    split
    · rename_i hz
      have hz' : val.val = 0 := by simp [hz]
      apply (WP.spec_ok _).mpr
      refine ⟨m, some (0, 0, m.trd sleeve.val), ?_, hA, rfl, hL, rfl, rfl, rfl, ?_, ?_⟩
      · unfold unitsM; simp [← hr, hz']
      · intro x hx; injection hx with hx; subst hx; exact ⟨_, rfl, by simp, by simp, htr⟩
      · intro f hf; cases hf
    · rename_i hz
      have hz' : val.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by simpa using h))
      apply WP.spec_bind (gross_of_spec val rate need)
      rintro r1 ⟨hr1, hf1⟩
      rw [hneed] at hr1
      cases r1 with
      | Err f =>
        have := hf1 f rfl
        subst this
        simp only [Ledger.cents] at hr1
        simp only [branch_Err', bind_ok, from_residual_same]
        apply (WP.spec_ok _).mpr
        refine ⟨m, none, ?_, hA, rfl, hL, rfl, rfl, rfl, ?_, ?_⟩
        · unfold unitsM; simp [← hr, hz', ← hr1]
        · intro x hx; cases hx
        · intro f' hf'; simp at hf'; exact ⟨hf'.symm, rfl⟩
      | Ok val1 =>
        simp only [Ledger.cents] at hr1
        simp only [branch_Ok', bind_ok]
        have hvt : val.val ≤ top := by rw [top_eq]; scalar_tac
        have hg := grossOfV_some hvt hr1.symm
        apply WP.spec_bind (sell_sleeve_rep I U hc accounts taxable lots a sleeve val1 quote m q hq
          ha hs hA hL val.val hr.symm hz' hg.1)
        rintro ⟨r2, accounts1, lots1⟩ ⟨paid, h1, h2, h3, h4, h5⟩
        subst h1
        have hd : decide (a = taxable) = decide (a.val = taxable.val) := by
          by_cases h : a.val = taxable.val
          · have : a = taxable := UScalar.eq_of_val_eq h
            simp [this]
          · have : a ≠ taxable := fun e => h (e ▸ rfl)
            simp [h, this]
        apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec
          (E := books.postings.Fault) paid)
        intro cf hcf
        subst hcf
        dsimp only
        rw [hd]
        obtain ⟨m1, hm1⟩ : ∃ m1 : MS, m1 =
            (m.setHeld taxable.val a.val sleeve.val (m.held taxable.val a.val sleeve.val -
              soldN (decide (a.val = taxable.val)) (m.held taxable.val a.val sleeve.val) val1.val
                (q sleeve.val))).addPay a.val sleeve.val
              (payN (decide (a.val = taxable.val))
                (soldN (decide (a.val = taxable.val)) (m.held taxable.val a.val sleeve.val) val1.val
                  (q sleeve.val)) (q sleeve.val)) := ⟨_, rfl⟩
        have hA1 : AccRep accounts1.val m1 := by rw [hm1]; exact h3
        have hL1 : LotsRep U LInv lots1 m1 := by rw [hm1]; exact h4.congr rfl
        have hm1c : m1.cash = m.cash := by rw [hm1]; simp
        have hm1n : m1.need = m.need ∧ m1.trd = m.trd ∧ m1.tk = m.tk := by rw [hm1]; simp
        apply WP.spec_bind (traded_after_spec (decide (a.val = taxable.val)) traded paid)
        rintro r3 ⟨hr3, hf3⟩
        rw [htr, h2] at hr3
        cases r3 with
        | Err f =>
          have := hf3 f rfl
          subst this
          simp only [Ledger.cents] at hr3
          simp only [branch_Err', bind_ok, from_residual_same]
          apply (WP.spec_ok _).mpr
          refine ⟨m1, none, ?_, hA1, h5, hL1, hm1n.1, hm1n.2.1, hm1n.2.2, ?_, ?_⟩
          · rw [hm1]; unfold unitsM
            by_cases hT : a.val = taxable.val
            · simp [hT] at hr hr1 hr3 ⊢
              simp [← hr, hz', ← hr1, ← hr3]
            · simp [hT] at hr3
          · intro x hx; cases hx
          · intro f' hf'; simp at hf'; exact ⟨hf'.symm, rfl⟩
        | Ok val3 =>
          simp only [Ledger.cents] at hr3
          simp only [branch_Ok', bind_ok]
          obtain ⟨t, ht, htv⟩ : ∃ t : U64, (if paid < val1 then Result.ok paid else Result.ok val1) =
              Result.ok t ∧ t.val = (if paid.val < val1.val then paid.val else val1.val) := by
            by_cases h : paid < val1
            · exact ⟨paid, by simp [h], by simp [(UScalar.lt_equiv paid val1).1 h]⟩
            · exact ⟨val1, by simp [h], by
              have h' : ¬ paid.val < val1.val := fun h' => h ((UScalar.lt_equiv paid val1).2 h')
              simp [h']⟩
          rw [ht]; simp only [bind_ok]
          simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
          have ha1 : a.val < accounts1.val.length := by rw [h5]; exact ha
          step with alloc.vec.Vec.index_usize_spec accounts1 a ha1 as ⟨a1, ha1'⟩
          obtain ⟨x, hx, hcx, hux⟩ := accRep_get hA1 ha1
          rw [hx] at ha1'
          subst ha1'
          have hle : t.val ≤ paid.val := by rw [htv]; split <;> omega
          step as ⟨i, hi⟩
          apply WP.spec_bind (sum_spec a1.cash i)
          rintro r4 ⟨hr4, hf4⟩
          rw [hcx, hm1c] at hr4
          cases r4 with
          | Err f =>
            have := hf4 f rfl
            subst this
            simp only [Ledger.cents] at hr4
            simp only [branch_Err', bind_ok, from_residual_same]
            apply (WP.spec_ok _).mpr
            rw [hi, htv, h2] at hr4
            refine ⟨m1, none, ?_, hA1, h5, hL1, hm1n.1, hm1n.2.1, hm1n.2.2, ?_, ?_⟩
            · rw [hm1]; unfold unitsM
              by_cases hT : a.val = taxable.val
              · simp [hT] at hr hr1 hr3 hr4 ⊢
                simp [← hr, hz', ← hr1, ← hr3, ← hr4]
              · simp [hT] at hr hr1 hr3 hr4 ⊢
                simp [← hr, hz', ← hr1, ← hr4]
            · intro x hx; cases hx
            · intro f' hf'; simp at hf'; exact ⟨hf'.symm, rfl⟩
          | Ok val4 =>
            simp only [Ledger.cents] at hr4
            simp only [branch_Ok', bind_ok]
            rw [hi, htv, h2] at hr4
            apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec accounts1 a ha1)
            rintro ⟨a2, back⟩ ⟨ha2, hback⟩
            have ha2' : a2 = a1 := by rw [ha2]; simpa [List.getElem?_eq_getElem ha1] using hx
            subst ha2'
            apply WP.spec_bind (part_spec t rate)
            intro o ho
            rw [htv, h2] at ho
            have hset : (back { a2 with cash := val4 }).val =
                accounts1.val.set a.val { a2 with cash := val4 } := by
              rw [hback]; simp [alloc.vec.Vec.set_val_eq]
            have hrep : AccRep (accounts1.val.set a.val { a2 with cash := val4 })
                (m1.setCash a.val val4.val) := by
              apply hA1.set ha1
              · intro j hj; rw [setCash_cash, ite_eq_right hj]
              · intro j hj; rfl
              · rw [setCash_cash, ite_eq_left rfl]
              · intro s hs; exact hux s hs
            have hlen : (back { a2 with cash := val4 }).val.length = accounts.val.length := by
              rw [hset]; simp; rw [← h5]
            cases o with
            | none =>
              apply (WP.spec_ok _).mpr
              refine ⟨m1.setCash a.val val4.val, none, ?_, ?_, hlen, hL1.congr rfl, hm1n.1, hm1n.2.1, hm1n.2.2, ?_, ?_⟩
              · rw [hm1]; unfold unitsM
                by_cases hT : a.val = taxable.val
                · simp [hT] at hr hr1 hr3 hr4 ho ⊢
                  simp [← hr, hz', ← hr1, ← hr3, ← hr4, ← ho]
                · simp [hT] at hr hr1 hr3 hr4 ho ⊢
                  simp [← hr, hz', ← hr1, ← hr4, ← ho]
              · rw [hset]; exact hrep
              · intro x hx; cases hx
              · intro f' hf'; simp at hf'; exact ⟨hf'.symm, rfl⟩
            | some v =>
              apply (WP.spec_ok _).mpr
              have htv2 := htv
              rw [h2] at htv2
              refine ⟨m1.setCash a.val val4.val, some (t.val, v.val, val3.val), ?_, ?_, hlen, hL1.congr rfl,
                hm1n.1, hm1n.2.1, hm1n.2.2, ?_, ?_⟩
              · rw [hm1]; unfold unitsM
                by_cases hT : a.val = taxable.val
                · simp [hT] at hr hr1 hr3 hr4 ho htv2 ⊢
                  simp [← hr, hz', ← hr1, ← hr3, ← hr4, ← ho, htv2]
                · simp [hT] at hr hr1 hr3 hr4 ho htv2 ⊢
                  simp [← hr, hz', ← hr1, ← hr4, ← ho, htv2, hr3]
              · rw [hset]; exact hrep
              · intro x hx; injection hx with hx; subst hx; exact ⟨_, rfl, rfl, rfl, rfl⟩
              · intro f hf; cases hf

theorem bookM_same (a g w : ℕ) (m : MS) :
    (bookM a g w m).1.cash = m.cash ∧ (bookM a g w m).1.units = m.units ∧
      (bookM a g w m).1.lots = m.lots ∧ (bookM a g w m).1.trd = m.trd := by
  unfold bookM
  repeat' split
  all_goals simp

theorem AccRep.congr {A : List books.postings.Account} {m m1 : MS} (hA : AccRep A m)
    (h1 : m1.cash = m.cash) (h2 : m1.units = m.units) : AccRep A m1 := by
  intro j hj
  obtain ⟨x, hx, e1, e2⟩ := hA j hj
  exact ⟨x, hx, by rw [h1]; exact e1, fun s hs => by rw [h2]; exact e2 s hs⟩

theorem TrRep.set {tr : Array U64 2#usize} {m m1 : MS} (h : TrRep tr m) (i : Usize) (hs : i.val < 2)
    (v : U64) (hother : ∀ j, j < 2 → j ≠ i.val → m1.trd j = m.trd j) (hv : v.val = m1.trd i.val) :
    TrRep (tr.set i v) m1 := by
  intro t ht
  by_cases hts : t = i.val
  · subst hts
    simp [Array.set_val_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_set_self (show i.val < tr.val.length by simp; omega), hv]
  · rw [hother t ht hts, ← h t ht]
    simp [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hts)]

theorem TkRep.congr {tk : List (Array U64 2#usize)} {len : ℕ} {m m1 : MS} (h : TkRep tk len m)
    (hk : m1.tk = m.tk) : TkRep tk len m1 := by
  unfold TkRep; rw [hk]; exact h

theorem draw_cash_sleeve_spec (accounts : alloc.vec.Vec books.postings.Account) (a : Usize)
    (rate need : U64) (taken : alloc.vec.Vec (Array U64 2#usize)) (m : MS) (len : ℕ)
    (ha : a.val < accounts.val.length) (hA : AccRep accounts.val m) (hneed : need.val = m.need)
    (hT : TkRep taken.val len m) (hal : a.val < len) :
    books.postings.draw_cash_sleeve accounts a rate need taken ⦃ p =>
      ∃ m1 r', cashSleeveM a.val rate.val m = (m1, r') ∧ AccRep p.2.1.val m1 ∧
        p.2.1.val.length = accounts.val.length ∧ p.2.2.1.val = m1.need ∧
        TkRep p.2.2.2.val len m1 ∧ m1.trd = m.trd ∧ m1.units = m.units ∧ m1.lots = m.lots ∧
        Corr p.1 r' (fun _ _ => True) ⦄ := by
  unfold books.postings.draw_cash_sleeve
  split
  · rename_i hpos
    have hpos' : 0 < m.need := by
      rw [← hneed]; exact (UScalar.lt_equiv 0#u64 need).1 hpos
    apply WP.spec_bind (draw_cash_spec accounts a rate need m ha hA hneed)
    rintro ⟨r, accounts1⟩ ⟨m1, r', hc, hA1, hl1, hcorr⟩
    obtain ⟨cn, ct, ck, cu, cl⟩ := cashM_same a.val rate.val m
    rw [hc] at cn ct ck cu cl
    cases r with
    | Err f =>
      obtain ⟨hf, hr'⟩ := hcorr.2 f rfl
      subst hf; subst hr'
      apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
      intro cf hcf
      dsimp only at hcf
      subst hcf
      dsimp only
      simp only [from_residual_same, bind_ok]
      apply (WP.spec_ok _).mpr
      refine ⟨m1, none, ?_, hA1, hl1, by rw [cn, hneed], ?_, ct, ?_, ?_, ?_, ?_⟩
      · unfold cashSleeveM; simp [hpos', hc]
      · exact hT.congr ck
      · exact cu
      · exact cl
      · intro x hx; cases hx
      · intro f' hf'; simp at hf'; exact ⟨hf'.symm, rfl⟩
    | Ok val =>
      obtain ⟨y, hr', hg, hw, -⟩ := hcorr.1 val rfl
      subst hr'
      have hcm : m.cash a.val ≤ top := by
        obtain ⟨x, hx, hcx, -⟩ := accRep_get hA ha
        rw [← hcx, top_eq]; scalar_tac
      have hwh : val.withheld.val ≤ val.take.val := by
        rw [hg, hw]
        rcases cashM_some hcm hc with ⟨-, h1, h2, -⟩ | ⟨-, hgo, hpt, -⟩
        · omega
        · obtain ⟨w', hw', hle⟩ := hgo.2.1
          rw [hpt] at hw'
          injection hw' with hw'
          omega
      apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
      intro cf hcf
      dsimp only at hcf
      subst hcf
      dsimp only
      apply WP.spec_bind (book_spec val a need taken m1 len hwh (by rw [cn, hneed]) (hT.congr ck) hal)
      rintro ⟨r1, need1, taken1⟩ ⟨m2, r2, hb, hn2, hT2, hcorr2⟩
      obtain ⟨b1, b2, b3, b4⟩ := bookM_same a.val val.take.val val.withheld.val m1
      rw [hb] at b1 b2 b3 b4
      have hmod : ∀ r2', bookM a.val val.take.val val.withheld.val m1 = (m2, r2') →
          cashSleeveM a.val rate.val m = (m2, r2') := by
        intro r2' h
        unfold cashSleeveM
        simp only [hpos', hc, hg, hw, ite_true] at *
        simpa [hg, hw] using h
      cases r1 with
      | Err f =>
        obtain ⟨hf, hr2⟩ := hcorr2.2 f rfl
        subst hf; subst hr2
        apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
        intro cf hcf
        dsimp only at hcf
        subst hcf
        dsimp only
        simp only [from_residual_same, bind_ok]
        apply (WP.spec_ok _).mpr
        refine ⟨m2, none, hmod none hb, hA1.congr b1 (by rw [b2, cu]), hl1, hn2, hT2,
          by rw [b4, ct], by rw [b2, cu], by rw [b3, cl], ?_, ?_⟩
        · intro x hx; cases hx
        · intro f' hf'; simp at hf'; exact ⟨hf'.symm, rfl⟩
      | Ok u =>
        obtain ⟨y2, hr2, -⟩ := hcorr2.1 u rfl
        subst hr2
        apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
        intro cf hcf
        dsimp only at hcf
        subst hcf
        dsimp only
        apply (WP.spec_ok _).mpr
        refine ⟨m2, some y2, hmod _ hb, hA1.congr b1 (by rw [b2, cu]), hl1, hn2, hT2,
          by rw [b4, ct], by rw [b2, cu], by rw [b3, cl], ?_, ?_⟩
        · intro x hx; exact ⟨y2, rfl, trivial⟩
        · intro f hf; cases hf
  · rename_i hpos
    have hpos' : ¬ 0 < m.need := by
      rw [← hneed]; intro h; exact hpos ((UScalar.lt_equiv 0#u64 need).2 h)
    apply (WP.spec_ok _).mpr
    refine ⟨m, some (), by unfold cashSleeveM; simp [hpos'], hA, rfl, hneed, hT, rfl, rfl, rfl, ?_, ?_⟩
    · intro x hx; exact ⟨(), rfl, trivial⟩
    · intro f hf; cases hf

/-- The share units a draw holds in a sleeve fit `u64`: a sheltered account's are a `u64`, the
lots' by the contract. -/
theorem held_top {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop} (hc : LotsContract I U LInv)
    {accounts : alloc.vec.Vec books.postings.Account} {taxable : Usize} {lots : L} {a s : Usize}
    {m : MS} (hA : AccRep accounts.val m) (hL : LotsRep U LInv lots m)
    (ha : a.val < accounts.val.length) (hs : s.val < 2) :
    m.held taxable.val a.val s.val ≤ top := by
  unfold MS.held
  split
  · rw [← hL s.val hs]; exact hc.bound lots hL.inv s.val hs
  · obtain ⟨x, hx, -, hux⟩ := accRep_get hA ha
    rw [← hux s.val hs]
    unfold unitsAt; rw [top_eq]; scalar_tac

theorem draw_unit_sleeve_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv)
    (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize) (lots : L)
    (a : Usize) (rate quote : U64) (sleeve : Usize) (need : U64) (traded : Array U64 2#usize)
    (taken : alloc.vec.Vec (Array U64 2#usize)) (m : MS) (q : ℕ → ℕ) (len : ℕ)
    (ha : a.val < accounts.val.length) (hs : sleeve.val < 2) (hA : AccRep accounts.val m)
    (hL : LotsRep U LInv lots m) (hneed : need.val = m.need) (hTr : TrRep traded m)
    (hq : quote.val = q sleeve.val) (hT : TkRep taken.val len m) (hal : a.val < len)
    :
    books.postings.draw_unit_sleeve I accounts taxable lots a rate quote sleeve need traded taken ⦃ p =>
      ∃ m1 r', unitSleeveM taxable.val q a.val rate.val sleeve.val m = (m1, r') ∧
        AccRep p.2.1.val m1 ∧ p.2.1.val.length = accounts.val.length ∧ LotsRep U LInv p.2.2.1 m1 ∧
        p.2.2.2.1.val = m1.need ∧ TrRep p.2.2.2.2.1 m1 ∧ TkRep p.2.2.2.2.2.val len m1 ∧
        Corr p.1 r' (fun _ _ => True) ⦄ := by
  unfold books.postings.draw_unit_sleeve
  step with Array.index_usize_spec traded sleeve (by simp; omega) as ⟨i, hi⟩
  have hi' : i.val = m.trd sleeve.val := by
    rw [← hTr sleeve.val hs, hi]
    simp [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show sleeve.val < traded.val.length by simp; omega)]
  apply WP.spec_bind (draw_units_spec I U hc accounts taxable lots a rate quote sleeve need i m q
    ha hs hA hL hneed hi' hq)
  rintro ⟨r, accounts1, lots1⟩ ⟨m1, r', hu, hA1, hl1, hL1, hn1, ht1, hk1, hcorr⟩
  cases r with
  | Err f =>
    obtain ⟨hf, hr'⟩ := hcorr.2 f rfl
    subst hf; subst hr'
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
    intro cf hcf
    dsimp only at hcf
    subst hcf
    dsimp only
    simp only [from_residual_same, bind_ok]
    apply (WP.spec_ok _).mpr
    refine ⟨m1, none, by unfold unitSleeveM; simp [hu], hA1, hl1, hL1, by rw [hn1, hneed],
      fun t ht => by rw [ht1]; exact hTr t ht, hT.congr hk1, ?_, ?_⟩
    · intro x hx; cases hx
    · intro f' hf'; simp at hf'; exact ⟨hf'.symm, rfl⟩
  | Ok st =>
    obtain ⟨⟨g, w, tr⟩, hr', hg, hw, htr'⟩ := hcorr.1 st rfl
    subst hr'
    dsimp only at hg hw htr'
    have hwh : st.withheld.val ≤ st.take.val := by
      rw [hg, hw]
      rcases unitsM_some (held_top I U hc hA hL ha hs) hu with ⟨-, h1, h2, -⟩ | ⟨v, g', n, p, -, -, hgo, -, -, -, -, -, -, h3, hpt, -⟩
      · omega
      · obtain ⟨w', hw', hle⟩ := hgo.2.1
        rw [hpt] at hw'
        injection hw' with hw'
        subst h3
        omega
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
    intro cf hcf
    dsimp only at hcf
    subst hcf
    dsimp only
    apply WP.spec_bind (Array.update_spec traded sleeve st.traded (by simp; omega))
    intro nv hnv
    subst hnv
    apply WP.spec_bind (book_spec st a need taken { m1 with trd := Function.update m1.trd sleeve.val tr }
      len hwh (by simpa using hn1.symm ▸ hneed) (TkRep.congr (m1 := { m1 with trd := Function.update m1.trd sleeve.val tr }) hT hk1) hal)
    rintro ⟨r1, need1, taken1⟩ ⟨m3, r3, hb, hn3, hT3, hcorr3⟩
    obtain ⟨b1, b2, b3, b4⟩ := bookM_same a.val st.take.val st.withheld.val
      { m1 with trd := Function.update m1.trd sleeve.val tr }
    rw [hb] at b1 b2 b3 b4
    apply (WP.spec_ok _).mpr
    refine ⟨m3, r3, ?_, hA1.congr b1 b2, hl1, hL1.congr b3, hn3, ?_, hT3, hcorr3⟩
    · unfold unitSleeveM
      rw [hu]
      simp only
      rw [← hg, ← hw]
      exact hb
    · apply TrRep.set hTr sleeve hs
      · intro j hj hne
        rw [b4]
        simp only [Function.update_of_ne hne, ht1]
      · rw [b4]; simp [htr']

/-! ### The bonds-then-stocks loop -/

/-- The sleeve the loop of `draw_unit_sleeves` takes at step `j`: bonds, then stocks. -/
def slv : ℕ → ℕ
  | 0 => 1
  | _ => 0

/-- `sleevesM` from step `j` of the loop on: the sleeves still to come, while the need is not met. -/
noncomputable def sleevesJ (tx : ℕ) (q : ℕ → ℕ) (a rt : ℕ) (j : ℕ) (m : MS) : MS × Option Unit :=
  if _h : j < 2 ∧ 0 < m.need then
    match unitSleeveM tx q a rt (slv j) m with
    | (m1, none) => (m1, none)
    | (m1, some _) => sleevesJ tx q a rt (j + 1) m1
  else (m, some ())
termination_by 2 - j
decreasing_by omega

theorem sleevesJ_zero (tx : ℕ) (q : ℕ → ℕ) (a rt : ℕ) (m : MS) :
    sleevesJ tx q a rt 0 m = sleevesM tx q a rt m := by
  rw [sleevesJ]
  unfold sleevesM
  by_cases hn : 0 < m.need
  · simp only [hn, and_true, show 0 < 2 from by omega, _root_.dite_true, ite_true, slv]
    rcases e : unitSleeveM tx q a rt 1 m with ⟨m1, r⟩
    cases r with
    | none => rfl
    | some u =>
      simp only
      rw [sleevesJ]
      by_cases hn1 : 0 < m1.need
      · simp [hn1, slv]
        rcases e2 : unitSleeveM tx q a rt 0 m1 with ⟨m2, r2⟩
        cases r2 with
        | none => rfl
        | some u2 => simp only; rw [sleevesJ]; simp
      · simp [hn1]
  · simp [hn]

theorem bond_val : books.postings.BOND.val = 1 := by simp [books.postings.BOND]
theorem stock_val : books.postings.STOCK.val = 0 := by simp [books.postings.STOCK]

/-- A loop's fault matches the model's result: no fault is a result, `Range` is none. -/
def FCorr (f : Option books.postings.Fault) (r : Option Unit) : Prop :=
  (f = none ∧ r = some ()) ∨ (f = some .Range ∧ r = none)

/-- What the Rust state of a draw says about the model's: accounts, lots, need, traded and taken. -/
def StRep {L : Type} (U : L → ℕ → ℕ) (LInv : L → Prop) (len : ℕ) (accts : List books.postings.Account) (lots : L)
    (need : U64) (traded : Array U64 2#usize) (taken : List (Array U64 2#usize)) (m : MS) : Prop :=
  AccRep accts m ∧ LotsRep U LInv lots m ∧ need.val = m.need ∧ TrRep traded m ∧ TkRep taken len m

theorem draw_unit_sleeves_body_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (taxable a : Usize) (rate : U64) (quote : Array U64 2#usize)
    (sleeves : Array Usize 2#usize) (q : ℕ → ℕ) (len : ℕ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s) (hsl : ∀ j, j < 2 → sleeves.val[j]!.val = slv j)
    (hal : a.val < len)
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (need : U64)
    (traded : Array U64 2#usize) (taken : alloc.vec.Vec (Array U64 2#usize)) (j : Usize) (m : MS)
    (ha : a.val < accounts.val.length) (hrep : StRep U LInv len accounts.val lots need traded taken.val m) :
    books.postings.draw_unit_sleeves_loop.body I taxable a rate quote sleeves accounts lots need
      traded taken j ⦃ r =>
      match r with
      | .cont x => ∃ m1, StRep U LInv len x.1.val x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.val m1 ∧
          x.1.val.length = accounts.val.length ∧
          sleevesJ taxable.val q a.val rate.val j.val m = sleevesJ taxable.val q a.val rate.val (j.val + 1) m1 ∧
          x.2.2.2.2.2.val = j.val + 1 ∧ j.val < 2
      | .done y => ∃ m1 r', sleevesJ taxable.val q a.val rate.val j.val m = (m1, r') ∧
          StRep U LInv len y.1.val y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1.val m1 ∧
          y.1.val.length = accounts.val.length ∧ FCorr y.2.2.2.2.2 r' ⦄ := by
  obtain ⟨hA, hL, hneed, hTr, hT⟩ := hrep
  simp only [books.postings.draw_unit_sleeves_loop.body]
  split
  · rename_i hj2
    have hj2' : j.val < 2 := (UScalar.lt_equiv j 2#usize).1 hj2
    split
    · rename_i hpos
      have hpos' : 0 < m.need := by
        rw [← hneed]; exact (UScalar.lt_equiv 0#u64 need).1 hpos
      step with Array.index_usize_spec sleeves j (by simp; omega) as ⟨sleeve, hsleeve⟩
      have hsv : sleeve.val = slv j.val := by
        rw [hsleeve]
        have := hsl j.val hj2'
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem
          (show j.val < sleeves.val.length by simp; omega)] using this
      have hs : sleeve.val < 2 := by rw [hsv]; unfold slv; split <;> omega
      step with Array.index_usize_spec quote sleeve (by simp; omega) as ⟨qi, hqi⟩
      have hqi' : qi.val = q sleeve.val := by
        rw [← hq sleeve.val hs, hqi]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem
          (show sleeve.val < quote.val.length by simp; omega)]
      apply WP.spec_bind (draw_unit_sleeve_spec I U hc accounts taxable lots a rate qi sleeve need
        traded taken m q len ha hs hA hL hneed hTr hqi' hT hal)
      rintro ⟨r, accounts1, lots1, need1, traded1, taken1⟩
        ⟨m1, r', hu, hA1, hl1, hL1, hn1, hTr1, hT1, hcorr⟩
      rw [hsv] at hu
      cases r with
      | Err f =>
        obtain ⟨hf, hr'⟩ := hcorr.2 f rfl
        subst hf; subst hr'
        apply (WP.spec_ok _).mpr
        refine ⟨m1, none, ?_, ⟨hA1, hL1, hn1, hTr1, hT1⟩, hl1, Or.inr ⟨rfl, rfl⟩⟩
        rw [sleevesJ, dite_eq_left ⟨hj2', hpos'⟩, hu]
      | Ok u =>
        obtain ⟨y, hr', -⟩ := hcorr.1 u rfl
        subst hr'
        step as ⟨j1, hj1⟩
        refine ⟨m1, ⟨hA1, hL1, hn1, hTr1, hT1⟩, hl1, ?_, hj1, hj2'⟩
        rw [sleevesJ, dite_eq_left ⟨hj2', hpos'⟩, hu]
    · rename_i hpos
      have hpos' : ¬ 0 < m.need := by
        rw [← hneed]; intro h; exact hpos ((UScalar.lt_equiv 0#u64 need).2 h)
      apply (WP.spec_ok _).mpr
      refine ⟨m, some (), ?_, ⟨hA, hL, hneed, hTr, hT⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
      rw [sleevesJ, dite_eq_right (fun h => hpos' h.2)]
  · rename_i hj2
    have hj2' : ¬ j.val < 2 := fun h => hj2 ((UScalar.lt_equiv j 2#usize).2 h)
    apply (WP.spec_ok _).mpr
    refine ⟨m, some (), ?_, ⟨hA, hL, hneed, hTr, hT⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
    rw [sleevesJ, dite_eq_right (fun h => hj2' h.1)]

theorem draw_unit_sleeves_loop_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (taxable a : Usize) (rate : U64) (quote : Array U64 2#usize)
    (sleeves : Array Usize 2#usize) (q : ℕ → ℕ) (len : ℕ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s) (hsl : ∀ j, j < 2 → sleeves.val[j]!.val = slv j)
    (hal : a.val < len) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (need : U64)
      (traded : Array U64 2#usize) (taken : alloc.vec.Vec (Array U64 2#usize)) (j : Usize) (m : MS),
      2 - j.val = n → a.val < accounts.val.length →
      StRep U LInv len accounts.val lots need traded taken.val m →
      books.postings.draw_unit_sleeves_loop I accounts taxable lots a rate quote need traded taken
        sleeves j ⦃ res =>
        ∃ m1 r', sleevesJ taxable.val q a.val rate.val j.val m = (m1, r') ∧
          StRep U LInv len res.1.val res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2.1.val m1 ∧
          res.1.val.length = accounts.val.length ∧ FCorr res.2.2.2.2.2 r' ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts lots need traded taken j m hn ha hrep
    unfold books.postings.draw_unit_sleeves_loop
    rw [loop]
    apply WP.spec_bind (draw_unit_sleeves_body_spec I U hc taxable a rate quote sleeves q len hq hsl
      hal accounts lots need traded taken j m ha hrep)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, lots1, need1, traded1, taken1, j1⟩ := x
      obtain ⟨m1, hrep1, hlen1, hmod, hj1, hj2⟩ := hr
      simp only at hrep1 hlen1 hj1
      dsimp only
      have ha1 : a.val < acc1.val.length := by rw [hlen1]; exact ha
      apply WP.spec_mono (ih (2 - j1.val) (by omega) acc1 lots1 need1 traded1 taken1 j1 m1 rfl ha1 hrep1)
      rintro res ⟨m2, r2, hm, hrep2, hlen2, hf⟩
      exact ⟨m2, r2, by rw [hmod, ← hj1]; exact hm, hrep2, by rw [hlen2, hlen1], hf⟩
    | done y =>
      obtain ⟨m1, r', hm, hrep1, hlen1, hf⟩ := hr
      dsimp only
      apply (WP.spec_ok _).mpr
      exact ⟨m1, r', hm, hrep1, hlen1, hf⟩

theorem draw_unit_sleeves_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots : L) (a : Usize) (rate : U64) (quote : Array U64 2#usize) (need : U64)
    (traded : Array U64 2#usize) (taken : alloc.vec.Vec (Array U64 2#usize)) (m : MS)
    (q : ℕ → ℕ) (len : ℕ) (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (ha : a.val < accounts.val.length) (hal : a.val < len)
    (hrep : StRep U LInv len accounts.val lots need traded taken.val m) :
    books.postings.draw_unit_sleeves I accounts taxable lots a rate quote need traded taken ⦃ p =>
      ∃ m1 r', sleevesM taxable.val q a.val rate.val m = (m1, r') ∧
        StRep U LInv len p.2.1.val p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.val m1 ∧
        p.2.1.val.length = accounts.val.length ∧ Corr p.1 r' (fun _ _ => True) ⦄ := by
  unfold books.postings.draw_unit_sleeves
  have hsl : ∀ j, j < 2 → (Array.make 2#usize [books.postings.BOND, books.postings.STOCK]).val[j]!.val
      = slv j := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp [Array.make, slv, bond_val]
    · simp [Array.make, slv, stock_val]
  apply WP.spec_bind (draw_unit_sleeves_loop_spec I U hc taxable a rate quote _ q len hq hsl hal
    (2 - 0#usize.val) accounts lots need traded taken 0#usize m rfl ha hrep)
  rintro ⟨accounts1, lots1, need1, traded1, taken1, fault⟩ ⟨m1, r', hm, hrep1, hlen1, hf⟩
  rw [← sleevesJ_zero] 
  cases fault with
  | none =>
    obtain ⟨-, hr'⟩ | ⟨h, -⟩ := hf
    · subst hr'
      apply (WP.spec_ok _).mpr
      exact ⟨m1, some (), hm, hrep1, hlen1, fun x hx => ⟨(), rfl, trivial⟩, fun f hf => by cases hf⟩
    · cases h
  | some f =>
    obtain ⟨h, -⟩ | ⟨h, hr'⟩ := hf
    · cases h
    · injection h with h; subst h; subst hr'
      apply (WP.spec_ok _).mpr
      refine ⟨m1, none, hm, hrep1, hlen1, fun x hx => (by cases hx), fun f hf => ?_⟩
      injection hf with hf; exact ⟨hf.symm, rfl⟩

theorem draw_account_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots : L) (a : Usize) (rate : U64) (quote : Array U64 2#usize) (need : U64)
    (traded : Array U64 2#usize) (taken : alloc.vec.Vec (Array U64 2#usize)) (m : MS)
    (q : ℕ → ℕ) (len : ℕ) (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (ha : a.val < accounts.val.length) (hal : a.val < len)
    (hrep : StRep U LInv len accounts.val lots need traded taken.val m) :
    books.postings.draw_account I accounts taxable lots a rate quote need traded taken ⦃ p =>
      ∃ m1 r', accountM taxable.val q a.val rate.val m = (m1, r') ∧
        StRep U LInv len p.2.1.val p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.val m1 ∧
        p.2.1.val.length = accounts.val.length ∧ Corr p.1 r' (fun _ _ => True) ⦄ := by
  obtain ⟨hA, hL, hneed, hTr, hT⟩ := hrep
  unfold books.postings.draw_account
  apply WP.spec_bind (draw_cash_sleeve_spec accounts a rate need taken m len ha hA hneed hT hal)
  rintro ⟨r, accounts1, need1, taken1⟩ ⟨m1, r', hm, hA1, hl1, hn1, hT1, ht1, hu1, hl1', hcorr⟩
  cases r with
  | Err f =>
    obtain ⟨hf, hr'⟩ := hcorr.2 f rfl
    subst hf; subst hr'
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
    intro cf hcf
    dsimp only at hcf
    subst hcf
    dsimp only
    simp only [from_residual_same, bind_ok]
    apply (WP.spec_ok _).mpr
    refine ⟨m1, none, by unfold accountM; simp [hm], ⟨hA1, hL.congr hl1', hn1, fun t ht => by
      rw [ht1]; exact hTr t ht, hT1⟩, hl1, fun x hx => (by cases hx), fun f hf => ?_⟩
    simp at hf; exact ⟨hf.symm, rfl⟩
  | Ok u =>
    obtain ⟨y, hr', -⟩ := hcorr.1 u rfl
    subst hr'
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
    intro cf hcf
    dsimp only at hcf
    subst hcf
    dsimp only
    have ha1 : a.val < accounts1.val.length := by rw [hl1]; exact ha
    apply WP.spec_mono (draw_unit_sleeves_spec I U hc accounts1 taxable lots a rate quote need1 traded
      taken1 m1 q len hq ha1 hal ⟨hA1, hL.congr hl1', hn1, fun t ht => by rw [ht1]; exact hTr t ht, hT1⟩)
    rintro p ⟨m2, r2, hm2, hrep2, hlen2, hcorr2⟩
    exact ⟨m2, r2, by unfold accountM; simp [hm, hm2], hrep2, by rw [hlen2, hl1], hcorr2⟩

/-! ### The whole draw -/

theorem draw_loop0_spec (accounts : alloc.vec.Vec books.postings.Account) :
    books.postings.draw_loop0 accounts (alloc.vec.Vec.new (Array U64 2#usize)) 0#usize ⦃ t =>
      t.val.length = accounts.val.length ∧
        ∀ r ∈ t.val, r.val[0]!.val = 0 ∧ r.val[1]!.val = 0 ⦄ := by
  unfold books.postings.draw_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec (Array U64 2#usize) × Usize) => accounts.val.length - x.2.val)
    (inv := fun (x : alloc.vec.Vec (Array U64 2#usize) × Usize) => x.1.val.length = x.2.val ∧
      x.2.val ≤ accounts.val.length ∧ ∀ r ∈ x.1.val, r.val[0]!.val = 0 ∧ r.val[1]!.val = 0)
  · rintro ⟨taken, a⟩ ⟨h1, h2, h3⟩
    simp only [books.postings.draw_loop0.body]
    split
    · rename_i lt
      have lt' : a.val < accounts.val.length := by simpa using lt
      step with alloc.vec.Vec.push_spec taken (Array.repeat 2#usize 0#u64) (by scalar_tac) as ⟨t1, ht1⟩
      step as ⟨a2, ha2⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [ht1, ha2]; simpa using h1
      · omega
      · intro r hr
        rw [ht1] at hr
        rcases List.mem_append.1 hr with h | h
        · exact h3 r h
        · simp at h; subst h; simp [Array.repeat_val]
      · omega
    · rename_i nlt
      have : ¬ a.val < accounts.val.length := fun h => nlt (by simpa using h)
      have h1' : taken.val.length = a.val := h1
      have h2' : a.val ≤ accounts.val.length := h2
      apply (WP.spec_ok _).mpr
      exact ⟨by omega, h3⟩
  · exact ⟨by simp, by simp, by simp⟩

theorem drawM_cons_none {tx : ℕ} {q : ℕ → ℕ} {rt : ℕ → ℕ} {a : ℕ} {l : List ℕ} {m m1 : MS}
    (h : accountM tx q a (rt a) m = (m1, none)) : drawM tx q rt (a :: l) m = (m1, none) := by
  conv_lhs => rw [drawM]
  rw [h]

theorem drawM_cons_some {tx : ℕ} {q : ℕ → ℕ} {rt : ℕ → ℕ} {a : ℕ} {l : List ℕ} {m m1 : MS}
    (h : accountM tx q a (rt a) m = (m1, some ())) : drawM tx q rt (a :: l) m = drawM tx q rt l m1 := by
  conv_lhs => rw [drawM]
  rw [h]

/-- The accounts of the order from index `i` on, as numbers. -/
def ordL (order : List Usize) (i : ℕ) : List ℕ := (order.drop i).map (·.val)

theorem ordL_cons {order : List Usize} {i : ℕ} (h : i < order.length) :
    ordL order i = order[i].val :: ordL order (i + 1) := by
  unfold ordL; rw [List.drop_eq_getElem_cons h, List.map_cons]

theorem ordL_nil {order : List Usize} {i : ℕ} (h : ¬ i < order.length) : ordL order i = [] := by
  simp [ordL, List.drop_eq_nil_of_le (by omega : order.length ≤ i)]

theorem draw_loop1_body_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (taxable : Usize) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool) (withhold : U64) (quote : Array U64 2#usize) (q : ℕ → ℕ)
    (len : ℕ) (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hord : ∀ x ∈ order.val, x.val < len ∧ x.val < pretax.val.length)
    (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (need : U64)
    (traded : Array U64 2#usize) (taken : alloc.vec.Vec (Array U64 2#usize)) (i : Usize) (m : MS)
    (hlen : accounts.val.length = len)
    (hrep : StRep U LInv len accounts.val lots need traded taken.val m) :
    books.postings.draw_loop1.body I taxable order pretax withhold quote accounts lots need
      traded taken i ⦃ r =>
      match r with
      | .cont x => ∃ m1, StRep U LInv len x.1.val x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.val m1 ∧
          x.1.val.length = len ∧ i.val < order.val.length ∧
          drawM taxable.val q (fun b => rateV pretax.val[b]! withhold.val) (ordL order.val i.val) m =
            drawM taxable.val q (fun b => rateV pretax.val[b]! withhold.val)
              (ordL order.val (i.val + 1)) m1 ∧
          x.2.2.2.2.2.val = i.val + 1
      | .done y => ∃ m1 r', drawM taxable.val q (fun b => rateV pretax.val[b]! withhold.val)
            (ordL order.val i.val) m = (m1, r') ∧
          StRep U LInv len y.1.val y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1.val m1 ∧
          y.1.val.length = len ∧ FCorr y.2.2.2.2.2 r' ⦄ := by
  unfold books.postings.draw_loop1.body
  dsimp only
  split
  · rename_i hlt
    have hlt' : i.val < order.val.length := by simpa using hlt
    simp only [alloc.vec.Vec.index_slice_index]
    step with alloc.vec.Vec.index_usize_spec order i hlt' as ⟨a, ha⟩
    have hmem : a ∈ order.val := by rw [ha]; exact List.getElem_mem hlt'
    obtain ⟨hal, hap⟩ := hord a hmem
    apply WP.spec_bind (rate_of_spec pretax a withhold hap)
    intro rate hrate
    have ha' : a.val < accounts.val.length := by rw [hlen]; exact hal
    apply WP.spec_bind (draw_account_spec I U hc accounts taxable lots a rate quote need traded taken
      m q len hq ha' hal hrep)
    rintro ⟨r, accounts1, lots1, need1, traded1, taken1⟩ ⟨m1, r', hm, hrep1, hlen1, hcorr⟩
    have hcons : ordL order.val i.val = a.val :: ordL order.val (i.val + 1) := by
      rw [ordL_cons hlt', ha]
    rw [hrate] at hm
    cases r with
    | Err f =>
      obtain ⟨hf, hr'⟩ := hcorr.2 f rfl
      subst hf; subst hr'
      apply (WP.spec_ok _).mpr
      exact ⟨m1, none, by rw [hcons]; exact drawM_cons_none hm, hrep1, by rw [hlen1, hlen],
        Or.inr ⟨rfl, rfl⟩⟩
    | Ok u =>
      obtain ⟨y, hr', -⟩ := hcorr.1 u rfl
      subst hr'
      step as ⟨i2, hi2⟩
      refine ⟨m1, hrep1, by rw [hlen1, hlen], hlt', ?_, hi2⟩
      rw [hcons]; exact drawM_cons_some hm
  · rename_i hlt
    have hlt' : ¬ i.val < order.val.length := fun h => hlt (by simpa using h)
    apply (WP.spec_ok _).mpr
    exact ⟨m, some (), by rw [ordL_nil hlt']; rfl, hrep, hlen, Or.inl ⟨rfl, rfl⟩⟩

theorem draw_loop1_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ)
    {LInv : L → Prop} (hc : LotsContract I U LInv) (taxable : Usize) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool) (withhold : U64) (quote : Array U64 2#usize) (q : ℕ → ℕ)
    (len : ℕ) (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hord : ∀ x ∈ order.val, x.val < len ∧ x.val < pretax.val.length) (n : ℕ) :
    ∀ (accounts : alloc.vec.Vec books.postings.Account) (lots : L) (need : U64)
      (traded : Array U64 2#usize) (taken : alloc.vec.Vec (Array U64 2#usize)) (i : Usize) (m : MS),
      order.val.length - i.val = n → accounts.val.length = len →
      StRep U LInv len accounts.val lots need traded taken.val m →
      books.postings.draw_loop1 I accounts taxable lots order pretax withhold quote need traded
        taken i ⦃ res =>
        ∃ m1 r', drawM taxable.val q (fun b => rateV pretax.val[b]! withhold.val)
            (ordL order.val i.val) m = (m1, r') ∧
          StRep U LInv len res.1.val res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2.1.val m1 ∧
          res.1.val.length = len ∧ FCorr res.2.2.2.2.2 r' ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro accounts lots need traded taken i m hn hlen hrep
    unfold books.postings.draw_loop1
    rw [loop]
    apply WP.spec_bind (draw_loop1_body_spec I U hc taxable order pretax withhold quote q len hq hord
      accounts lots need traded taken i m hlen hrep)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨acc1, lots1, need1, traded1, taken1, i1⟩ := x
      obtain ⟨m1, hrep1, hlen1, hlt, hmod, hi1⟩ := hr
      simp only at hrep1 hlen1 hi1
      dsimp only
      apply WP.spec_mono (ih (order.val.length - i1.val) (by omega) acc1 lots1 need1 traded1 taken1 i1
        m1 rfl hlen1 hrep1)
      rintro res ⟨m2, r2, hm, hrep2, hlen2, hf⟩
      exact ⟨m2, r2, by rw [hmod, ← hi1]; exact hm, hrep2, hlen2, hf⟩
    | done y =>
      obtain ⟨m1, r', hm, hrep1, hlen1, hf⟩ := hr
      dsimp only
      apply (WP.spec_ok _).mpr
      exact ⟨m1, r', hm, hrep1, hlen1, hf⟩

/-- Where a draw starts, as the model sees it: each account's cash and units, the lots' units, the
need, and nothing taken, traded or paid. -/
def mStart {L : Type} (U : L → ℕ → ℕ) (accounts : List books.postings.Account) (lots : L)
    (need : ℕ) : MS where
  cash j := ((accounts[j]?).map fun x => x.cash.val).getD 0
  units j s := ((accounts[j]?).map fun x => unitsAt x s).getD 0
  lots s := if s < 2 then U lots s else 0
  need := need
  trd _ := 0
  tk _ := (0, 0)
  pay _ _ := 0

theorem mStart_lotsRep {L : Type} (U : L → ℕ → ℕ) {LInv : L → Prop} (A : List books.postings.Account)
    (lots : L) (hI : LInv lots) (need : ℕ) : LotsRep U LInv lots (mStart U A lots need) := by
  refine ⟨hI, fun s hs => ?_⟩
  show U lots s = if s < 2 then U lots s else 0
  rw [ite_eq_left hs]

theorem draw_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop} (hc : LotsContract I U LInv)
    (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize) (lots : L) (hI : LInv lots)
    (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool) (withhold : U64)
    (quote : Array U64 2#usize) (need : U64) (q : ℕ → ℕ)
    (hq : ∀ s, s < 2 → quote.val[s]!.val = q s)
    (hord : ∀ x ∈ order.val, x.val < accounts.val.length ∧ x.val < pretax.val.length) :
    books.postings.draw I accounts taxable lots order pretax withhold quote need ⦃ p =>
      ∃ m1 r', drawM taxable.val q (fun b => rateV pretax.val[b]! withhold.val) (ordL order.val 0)
          (mStart U accounts.val lots need.val) = (m1, r') ∧
        AccRep p.2.1.val m1 ∧ p.2.1.val.length = accounts.val.length ∧ LotsRep U LInv p.2.2 m1 ∧
        Corr p.1 r' (fun d _ => d.unfunded.val = m1.need ∧ TrRep d.traded m1 ∧
          TkRep d.taken.val accounts.val.length m1) ⦄ := by
  unfold books.postings.draw
  apply WP.spec_bind (draw_loop0_spec accounts)
  intro taken ⟨hlen0, hrows⟩
  have hTk : TkRep taken.val accounts.val.length (mStart U accounts.val lots need.val) := by
    refine ⟨hlen0, fun j hj => ?_⟩
    have hj' : j < taken.val.length := by rw [hlen0]; exact hj
    refine ⟨taken.val[j], List.getElem?_eq_getElem hj', ?_⟩
    obtain ⟨h0, h1⟩ := hrows _ (List.getElem_mem hj')
    exact ⟨by simpa [mStart] using h0, by simpa [mStart] using h1⟩
  have hrep : StRep U LInv accounts.val.length accounts.val lots need (Array.repeat 2#usize 0#u64) taken.val
      (mStart U accounts.val lots need.val) := by
    refine ⟨?_, ?_, rfl, ?_, hTk⟩
    · intro j hj
      obtain ⟨x, hx⟩ : ∃ x, accounts.val[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      exact ⟨x, hx, by simp [mStart, hx], fun s hs => by simp [mStart, hx]⟩
    · exact mStart_lotsRep U accounts.val lots hI need.val
    · intro s hs
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [mStart, Array.repeat_val]
  apply WP.spec_bind (draw_loop1_spec I U hc taxable order pretax withhold quote q
    accounts.val.length hq hord (order.val.length - 0#usize.val) accounts lots need
    (Array.repeat 2#usize 0#u64) taken 0#usize _ rfl rfl hrep)
  rintro ⟨accounts1, lots1, need1, traded1, taken1, fault⟩ ⟨m1, r', hm, ⟨hA1, hL1, hn1, hT1, hK1⟩, hlen1, hf⟩
  cases fault with
  | none =>
    obtain ⟨-, hr'⟩ | ⟨h, -⟩ := hf
    · subst hr'
      apply (WP.spec_ok _).mpr
      exact ⟨m1, some (), hm, hA1, hlen1, hL1, fun x hx => ⟨(), rfl, by injection hx with hx; subst hx; exact ⟨hn1, hT1, hK1⟩⟩,
        fun f hf => by cases hf⟩
    · cases h
  | some f =>
    obtain ⟨h, -⟩ | ⟨h, hr'⟩ := hf
    · cases h
    · injection h with h; subst h; subst hr'
      apply (WP.spec_ok _).mpr
      exact ⟨m1, none, hm, hA1, hlen1, hL1, fun x hx => (by cases hx), fun f hf => by
        injection hf with hf; exact ⟨hf.symm, rfl⟩⟩

/-! ### The laws of the whole draw, without the model -/

/-- The cash of account `j` of a list of accounts (nothing for one that is not there). -/
def cashAt (A : List books.postings.Account) (j : ℕ) : ℕ := ((A[j]?).map fun x => x.cash.val).getD 0

/-- The share units account `j` holds in sleeve `s`. -/
def unitsOf (A : List books.postings.Account) (j s : ℕ) : ℕ :=
  ((A[j]?).map fun x => unitsAt x s).getD 0

/-- The units account `j` holds in sleeve `s`: the lots' for the taxable account. -/
def heldAt {L : Type} (U : L → ℕ → ℕ) (tx : ℕ) (A : List books.postings.Account) (lots : L)
    (j s : ℕ) : ℕ := if j = tx then U lots s else unitsOf A j s

/-- What the row `j` of a draw's `taken` says: the gross taken and what was withheld from it. -/
def rowOf (tk : List (Array U64 2#usize)) (j : ℕ) : ℕ × ℕ :=
  ((tk[j]?).map fun r => (r.val[0]!.val, r.val[1]!.val)).getD (0, 0)

/-- The quote of sleeve `s`. -/
def quoteAt (quote : Array U64 2#usize) (s : ℕ) : ℕ := quote.val[s]!.val

theorem heldAt_start {L : Type} (U : L → ℕ → ℕ) (tx : ℕ) (A : List books.postings.Account)
    (lots : L) (need j s : ℕ) (hs : s < 2) :
    (mStart U A lots need).held tx j s = heldAt U tx A lots j s := by
  unfold MS.held heldAt
  by_cases h : j = tx
  · have h2 : ¬ 1 < s := by omega
    simp [h, mStart, h2]
  · simp [h, mStart, unitsOf]

theorem heldAt_rep {L : Type} {U : L → ℕ → ℕ} {LInv : L → Prop} {tx : ℕ} {A : List books.postings.Account} {lots : L}
    {m : MS} (hA : AccRep A m) (hL : LotsRep U LInv lots m) {j s : ℕ} (hj : j < A.length) (hs : s < 2) :
    m.held tx j s = heldAt U tx A lots j s := by
  unfold MS.held heldAt
  by_cases h : j = tx
  · simp [h, hL s hs]
  · obtain ⟨x, hx, -, hux⟩ := hA j hj
    simp [h, unitsOf, hx, hux s hs]

theorem unitsAt_le_top (x : books.postings.Account) (t : ℕ) : unitsAt x t ≤ top := by
  unfold unitsAt; rw [top_eq]; scalar_tac

theorem mStart_accRep {L : Type} (U : L → ℕ → ℕ) (A : List books.postings.Account) (lots : L)
    (need : ℕ) : AccRep A (mStart U A lots need) := by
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

theorem rowOf_rep {tk : List (Array U64 2#usize)} {len : ℕ} {m : MS} (hT : TkRep tk len m) {j : ℕ}
    (hj : j < len) : rowOf tk j = m.tk j := by
  obtain ⟨r, hr, e0, e1⟩ := hT.2 j hj
  simp only [rowOf, hr, Option.map_some, Option.getD_some]
  rw [e0, e1]

theorem draw_laws {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop} (hc : LotsContract I U LInv)
    (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize) (lots : L) (hLI : LInv lots)
    (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool) (withhold : U64)
    (quote : Array U64 2#usize) (need : U64)
    (hord : ∀ x ∈ order.val, x.val < accounts.val.length ∧ x.val < pretax.val.length) :
    books.postings.draw I accounts taxable lots order pretax withhold quote need ⦃ p =>
      LInv p.2.2 ∧ (∀ f, p.1 = .Err f → f = .Range) ∧
      ∀ d, p.1 = .Ok d →
        p.2.1.val.length = accounts.val.length ∧ d.taken.val.length = accounts.val.length ∧
        (∀ j < accounts.val.length,
          (rowOf d.taken.val j).2 ≤ (rowOf d.taken.val j).1) ∧
        d.unfunded.val = need.val - ∑ j ∈ Finset.range accounts.val.length,
          ((rowOf d.taken.val j).1 - (rowOf d.taken.val j).2) ∧
        (∑ j ∈ Finset.range accounts.val.length,
          ((rowOf d.taken.val j).1 - (rowOf d.taken.val j).2)) ≤ need.val ∧
        (∀ j < accounts.val.length, (∀ x ∈ order.val, x.val ≠ j) →
          cashAt p.2.1.val j = cashAt accounts.val j ∧
          (∀ s < 2, unitsOf p.2.1.val j s = unitsOf accounts.val j s) ∧
          rowOf d.taken.val j = (0, 0)) ∧
        ((∀ x ∈ order.val, x.val ≠ taxable.val) →
          (∀ s < 2, U p.2.2 s = U lots s) ∧ (∀ s < 2, d.traded.val[s]!.val = 0)) ∧
        (∀ j < accounts.val.length, j ≠ taxable.val → ∀ s < 2,
          unitsOf p.2.1.val j s ≤ unitsOf accounts.val j s) ∧
        (∃ paid : ℕ → ℕ → ℕ,
          (∀ j < accounts.val.length, cashAt p.2.1.val j + (rowOf d.taken.val j).1 =
            cashAt accounts.val j + paid j 0 + paid j 1) ∧
          (∀ j < accounts.val.length, ∀ s < 2,
            (heldAt U taxable.val p.2.1.val p.2.2 j s = heldAt U taxable.val accounts.val lots j s ∧
              paid j s = 0) ∨
            (heldAt U taxable.val p.2.1.val p.2.2 j s < heldAt U taxable.val accounts.val lots j s ∧
              PayP (decide (j = taxable.val))
                (heldAt U taxable.val accounts.val lots j s - heldAt U taxable.val p.2.1.val p.2.2 j s)
                (quoteAt quote s) (paid j s))) ∧
          (∀ s < 2, d.traded.val[s]!.val = paid taxable.val s)) ∧
        (0 < d.unfunded.val → ∀ x ∈ order.val, cashAt p.2.1.val x.val = 0 ∧ ∀ s < 2,
          valueV (decide (x.val = taxable.val)) (heldAt U taxable.val p.2.1.val p.2.2 x.val s)
            (quoteAt quote s) = some 0) ⦄ := by
  apply WP.spec_mono (draw_spec I U hc accounts taxable lots hLI order pretax withhold quote need
    (quoteAt quote) (fun s _ => rfl) hord)
  rintro ⟨r, A', lots'⟩ ⟨m1, r', hm, hA, hlen, hL, hcorr⟩
  refine ⟨hL.inv, fun f hf => (hcorr.2 f hf).1, ?_⟩
  intro d hd
  obtain ⟨y, hr', hunf, hTrd, hTk⟩ := hcorr.1 d hd
  subst hr'
  cases y
  dsimp only at hA hlen hL hTrd hTk hunf ⊢
  have hl : ∀ a ∈ ordL order.val 0, a < accounts.val.length := by
    intro a ha
    simp only [ordL, List.drop_zero, List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact (hord x hx).1
  have hb0 : ∀ j t, (mStart U accounts.val lots need.val).held taxable.val j t ≤ top := by
    intro j t
    unfold MS.held
    split
    · show (if t < 2 then U lots t else 0) ≤ top
      split
      · rename_i ht; exact hc.bound lots hLI t ht
      · exact Nat.zero_le _
    · show (((accounts.val[j]?).map fun x => unitsAt x t).getD 0) ≤ top
      cases accounts.val[j]? with
      | none => exact Nat.zero_le _
      | some x => exact unitsAt_le_top x t
  have hK0 : CashOk (mStart U accounts.val lots need.val) := by
    intro j
    show (((accounts.val[j]?).map fun x => x.cash.val).getD 0) ≤ top
    cases accounts.val[j]? with
    | none => exact Nat.zero_le _
    | some x => simp only [Option.map_some, Option.getD_some]; rw [top_eq]; scalar_tac
  obtain ⟨hI0, hC0⟩ := Inv.start taxable.val (quoteAt quote) accounts.val.length
    (mStart U accounts.val lots need.val) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  obtain ⟨hI, hC, hK, hle, hother, hlots, hempty⟩ := draw_inv hb0 (ordL order.val 0) _ m1 hl hI0 hC0
    hK0 hm
  have hA0 := mStart_accRep U accounts.val lots need.val
  have hL0 := mStart_lotsRep U accounts.val lots hLI need.val
  have hlenT : d.taken.val.length = accounts.val.length := hTk.1
  have hrow : ∀ j < accounts.val.length, rowOf d.taken.val j = m1.tk j := fun j hj => rowOf_rep hTk hj
  have hheld1 : ∀ j s, j < accounts.val.length → s < 2 →
      m1.held taxable.val j s = heldAt U taxable.val A'.val lots' j s := fun j s hj hs =>
    heldAt_rep hA hL (by rw [hlen]; exact hj) hs
  have hheld0 : ∀ j s, j < accounts.val.length → s < 2 →
      (mStart U accounts.val lots need.val).held taxable.val j s =
        heldAt U taxable.val accounts.val lots j s := fun j s hj hs => heldAt_start U _ _ _ _ _ _ hs
  have hnotin : ∀ j, (∀ x ∈ order.val, x.val ≠ j) → j ∉ ordL order.val 0 := by
    intro j hj hmem
    simp only [ordL, List.drop_zero, List.mem_map] at hmem
    obtain ⟨x, hx, rfl⟩ := hmem
    exact hj x hx rfl
  refine ⟨hlen, hlenT, fun j hj => by rw [hrow j hj]; exact hI.rows j, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hunf, hI.need]
    show _ = need.val - _
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hrow j (Finset.mem_range.1 hj)]
  · have := hI.net
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j hj => by rw [hrow j (Finset.mem_range.1 hj)]) this
  · intro j hj hno
    obtain ⟨o1, o2, o3, o4, o5⟩ := hother j (hnotin j hno)
    refine ⟨?_, fun s hs => ?_, ?_⟩
    · rw [cashAt_rep hA (by rw [hlen]; exact hj), o1, ← cashAt_rep hA0 hj]
    · rw [unitsOf_rep hA (by rw [hlen]; exact hj) hs, o2, ← unitsOf_rep hA0 hj hs]
    · rw [hrow j hj, o3]; rfl
  · intro hno
    have hnot : taxable.val ∉ ordL order.val 0 := hnotin _ hno
    obtain ⟨l1, l2⟩ := hlots hnot
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · rw [hL s hs, l1, hL0 s hs]
    · rw [hTrd s hs, l2]; rfl
  · intro j hj hne s hs
    have e1 := hheld1 j s hj hs
    have e0 := hheld0 j s hj hs
    have hh : ∀ B l2, heldAt U taxable.val B l2 j s = unitsOf B j s := fun B l2 => by
      simp [heldAt, hne]
    rw [hh] at e1 e0
    rcases hI.pays j s hs with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  · refine ⟨m1.pay, fun j hj => ?_, fun j hj s hs => ?_, fun s hs => ?_⟩
    · rw [cashAt_rep hA (by rw [hlen]; exact hj), cashAt_rep hA0 hj, hrow j hj]
      exact hC j
    · rcases hI.pays j s hs with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · left
        rw [hheld0 j s hj hs] at h1
        rw [hheld1 j s hj hs] at h1
        exact ⟨h1, h2⟩
      · right
        rw [hheld0 j s hj hs, hheld1 j s hj hs] at h1 h2
        exact ⟨h1, h2⟩
    · rw [hTrd s hs]; exact hI.trd s hs
  · intro hpos x hx
    have hmem : x.val ∈ ordL order.val 0 := by
      simp only [ordL, List.drop_zero, List.mem_map]; exact ⟨x, hx, rfl⟩
    obtain ⟨hc0, he⟩ := hempty (by omega) x.val hmem
    have hxl : x.val < accounts.val.length := (hord x hx).1
    refine ⟨by rw [cashAt_rep hA (by rw [hlen]; exact hxl)]; exact hc0, fun s hs => ?_⟩
    have := he s hs
    unfold EmptyP at this
    rw [hheld1 x.val s hxl hs] at this
    exact this

end Merrillfront.Simulator.Ledger
