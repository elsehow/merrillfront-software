module

public import Merrillfront.Simulator.Ledger.Flows

/-!
# Selling a sleeve, and the state the trades are stated on

A sleeve of shares is sold for the cents asked, rounded up in share units, so the sale pays at
least the cents unless the sleeve ran out; the cents beyond what was asked stay as the account's
cash.

The taxable account's lots are not in this module: the postings reach them through the trait
`Lots`. Section 1 says, as a `Prop` of hypotheses (never an axiom), what the postings assume of
any such lots; it is to be discharged later by proofs about the holdings. Section 2 proves what
selling a sleeve does. Section 3 is the state `MS` on which `Trade.lean` writes the trades of a
plan as plain numbers, and section 3.2 the agreement of the Rust values with it.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger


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

/-! ## 3. The trades' state -/

open Classical in
/-! ### The state as plain numbers

`MS` is the books of a run of trades as functions of the account number and the sleeve (`0`
stocks, `1` bonds): each account's cash, its sheltered units, the taxable lots' units, `need`
(which no trade changes), what the lots have traded for each sleeve, and each account's pair `tk`
(in a trade, the cents it spent on purchases of stocks and of bonds). `pay` is a bookkeeping field
of the proofs that no Rust value corresponds to: the cents the sales of each account's sleeve have
paid. `Trade.lean` writes the Rust steps on this state, fault by fault; section 3.2 relates the
Rust values to it. -/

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
shown never to happen in a sale of no more than the sleeve is worth). -/
def soldN (taxed : Bool) (h c q : ℕ) : ℕ := if taxed then soldT h c q else (soldV h c q).getD 0

/-- What `n` units are paid. -/
def payN (taxed : Bool) (n q : ℕ) : ℕ := if taxed then lotsWorth n q else (worthV n q).getD 0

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

/-- What a payment for `n` share units is: the lots' worth for the taxable account, else the
units' worth. -/
def PayP (taxed : Bool) (n q p : ℕ) : Prop :=
  if taxed then p = lotsWorth n q else worthV n q = some p

/-! ### What the model's steps do -/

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

theorem sumV_some {a b s : ℕ} (h : sumV a b = some s) : s = a + b ∧ s ≤ top := by
  unfold sumV at h
  split at h
  · injection h with h; subst h; exact ⟨rfl, by assumption⟩
  · simp at h

@[simp] theorem setCash_tk (m : MS) (a c : ℕ) : (m.setCash a c).tk = m.tk := rfl
@[simp] theorem setCash_pay (m : MS) (a c : ℕ) : (m.setCash a c).pay = m.pay := rfl
@[simp] theorem setCash_units (m : MS) (a c : ℕ) : (m.setCash a c).units = m.units := rfl
@[simp] theorem setCash_lots (m : MS) (a c : ℕ) : (m.setCash a c).lots = m.lots := rfl
@[simp] theorem setCash_trd (m : MS) (a c : ℕ) : (m.setCash a c).trd = m.trd := rfl
@[simp] theorem setCash_need (m : MS) (a c : ℕ) : (m.setCash a c).need = m.need := rfl

theorem setCash_cash (m : MS) (a c j : ℕ) : (m.setCash a c).cash j = if j = a then c else m.cash j := by
  simp [MS.setCash, Function.update]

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

/-! ## 3.2 The Rust steps compute the model

`AccRep` says the accounts hold the model's cash and units, `LotsRep` that the lots' units are
the model's, `TrRep` that the traded array is the model's. -/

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

/-! ### Where a run starts -/

/-- Where a run of trades starts, as the model sees it: each account's cash and units, the lots'
units, the need, and nothing spent, traded or paid. -/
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

/-! ### The accounts' readings, without the model -/

/-- The cash of account `j` of a list of accounts (nothing for one that is not there). -/
def cashAt (A : List books.postings.Account) (j : ℕ) : ℕ := ((A[j]?).map fun x => x.cash.val).getD 0

/-- The share units account `j` holds in sleeve `s`. -/
def unitsOf (A : List books.postings.Account) (j s : ℕ) : ℕ :=
  ((A[j]?).map fun x => unitsAt x s).getD 0

/-- The units account `j` holds in sleeve `s`: the lots' for the taxable account. -/
def heldAt {L : Type} (U : L → ℕ → ℕ) (tx : ℕ) (A : List books.postings.Account) (lots : L)
    (j s : ℕ) : ℕ := if j = tx then U lots s else unitsOf A j s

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

end Merrillfront.Simulator.Ledger
