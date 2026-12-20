module

public import Merrillfront.Simulator.Ledger.Amounts

/-!
# The ledger's flows

What the ledger lets a household take out and what a month adds. Withholding takes
a part of a withdrawal, and `gross_for` finds the least withdrawal that still covers
what is needed. What can be spent is the net of every account's cash and sleeves,
withheld at the account's rate when it is a pretax one. A month's growth adds interest
to every account's cash and the payout of each sleeve's units, and leaves the units alone.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger

open Merrillfront.Rounding (nearest)

/-! ## 1. Withholding -/

/-- What is left of `g` cents after the withholding at rate `r`, if it fits. -/
def netV (g r : ℕ) : Option ℕ := (partV g r).bind fun w => if w ≤ g then some (g - w) else none

theorem net_of_spec (g r : U64) :
    books.postings.net_of g r ⦃ o => o.map (·.val) = netV g.val r.val ⦄ := by
  unfold books.postings.net_of
  apply WP.spec_bind (part_spec g r)
  intro o ho
  cases o with
  | none => simp [WP.spec_ok, netV, ← ho]
  | some w =>
    simp only [Option.map_some] at ho
    have h := U64.checked_sub_bv_spec g w
    simp only [WP.spec_ok]
    cases eq : U64.checked_sub g w with
    | none => rw [eq] at h; simp [netV, ← ho]; omega
    | some z => rw [eq] at h; simp [netV, ← ho, h.1, h.2.1]

/-- With a rate of at most one whole, a part always exists and is no more than the amount. -/
theorem part_some {a r : ℕ} (hr : r ≤ rate) (h : a ≤ top) :
    partV a r = some (nearest (a * r) rate) ∧ nearest (a * r) rate ≤ a := by
  have ne : rate ≠ 0 := by unfold rate; omega
  have := nearest_mono rate rate_pos (show a * r ≤ a * rate from Nat.mul_le_mul_left a hr)
  rw [nearest_mul _ _ rate_pos] at this
  refine ⟨?_, this⟩
  simp only [partV, ratioV_ne ne, show nearest (a * r) rate ≤ top by omega, ↓reduceIte]

/-- The net of `g` at rate `r`, as a plain number. -/
def netN (g r : ℕ) : ℕ := g - nearest (g * r) rate

theorem netV_eq {g r : ℕ} (hr : r ≤ rate) (h : g ≤ top) : netV g r = some (netN g r) := by
  obtain ⟨e, le⟩ := part_some hr h
  simp [netV, e, netN, le]

/-- One more cent of gross withholds at most one more cent, so the net does not fall. At a
whole rate everything is withheld. -/
theorem netN_succ {g r : ℕ} (hr : r ≤ rate) : netN g r ≤ netN (g + 1) r := by
  rcases Nat.eq_or_lt_of_le hr with rfl | lt
  · simp [netN, nearest_mul _ _ rate_pos]
  have a := nearest_add_le (g * r) r rate rate_pos lt
  unfold netN
  rw [show (g + 1) * r = g * r + r by ring]
  omega

/-- One more cent of gross leaves at most one more cent of net (the withholding never falls). -/
theorem netN_succ_le {g r : ℕ} (hr : r ≤ rate) : netN (g + 1) r ≤ netN g r + 1 := by
  have a := nearest_mono rate rate_pos (show g * r ≤ (g + 1) * r by nlinarith)
  have b : nearest (g * r) rate ≤ g := by
    have := nearest_mono rate rate_pos (show g * r ≤ g * rate from Nat.mul_le_mul_left g hr)
    rwa [nearest_mul _ _ rate_pos] at this
  unfold netN
  omega

/-- The least gross whose net covers a need has exactly that net: the net rises by at most a cent
for each cent of gross. -/
theorem netN_exact {g r need : ℕ} (hr : r ≤ rate) (hc : need ≤ netN g r)
    (hl : ∀ h < g, netN h r < need) : netN g r = need := by
  rcases g with _ | g
  · have : netN 0 r = 0 := by simp [netN, nearest, rate]
    omega
  · have := hl g (by omega)
    have := netN_succ_le (g := g) hr
    omega

theorem netN_mono {g g' r : ℕ} (hr : r ≤ rate) (h : g ≤ g') : netN g r ≤ netN g' r := by
  induction g', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (netN_succ hr)

/-- With a rate of at most one whole, the net of any gross is some number: `net_of` never
gives `none` (the withheld part cannot overflow nor exceed the gross). -/
theorem net_of_total (g r : U64) (hr : r.val ≤ rate) :
    books.postings.net_of g r ⦃ o => ∃ n : U64, o = some n ∧ n.val = netN g.val r.val ⦄ := by
  apply WP.spec_mono (net_of_spec g r)
  intro o ho
  have : g.val ≤ top := by rw [top_eq]; scalar_tac
  rw [netV_eq hr this] at ho
  cases o with
  | none => simp at ho
  | some n => exact ⟨n, rfl, by simpa using ho⟩

/-- The first loop of `gross_for` lowers the gross while one cent less still covers the need;
it stops at nothing or at a gross whose predecessor falls short. It never fails, and it
keeps a gross that covers the need covering it. -/
theorem gross_for_loop0_spec (need rt g : U64) (hr : rt.val ≤ rate) :
    books.postings.gross_for_loop0 need rt g true ⦃ p =>
      p.2 = false ∧ (need.val ≤ netN g.val rt.val → need.val ≤ netN p.1.val rt.val) ∧
      (p.1.val = 0 ∨ netN (p.1.val - 1) rt.val < need.val) ⦄ := by
  unfold books.postings.gross_for_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : U64 × Bool) => 2 * x.1.val + if x.2 then 1 else 0)
    (inv := fun (x : U64 × Bool) => (need.val ≤ netN g.val rt.val → need.val ≤ netN x.1.val rt.val) ∧
      (x.2 = false → x.1.val = 0 ∨ netN (x.1.val - 1) rt.val < need.val))
  · rintro ⟨gross, lowering⟩ ⟨keep, stop⟩
    simp only [books.postings.gross_for_loop0.body]
    cases lowering with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      simpa using ⟨keep, stop rfl⟩
    | true =>
      simp only [↓reduceIte]
      split
      · step as ⟨i, hi⟩
        apply WP.spec_bind (net_of_total i rt hr)
        rintro o ⟨n, rfl, hn⟩
        simp only
        split
        · have : n.val ≥ need.val := by scalar_tac
          simp only [WP.spec_ok]
          exact ⟨fun _ => by omega, by simp, by scalar_tac⟩
        · have : ¬ n.val ≥ need.val := by scalar_tac
          rw [hi] at hn
          simp only [WP.spec_ok]
          refine ⟨keep, fun _ => Or.inr (by omega), by simp⟩
      · simp only [WP.spec_ok]
        refine ⟨by simp, keep, Or.inl (by scalar_tac)⟩
  · exact ⟨id, by simp⟩

/-- The second loop raises the gross one cent at a time until the net covers the need. It
fails only at the top of `u64` with nothing below covering. -/
theorem gross_for_loop1_spec (need rt g : U64) (hr : rt.val ≤ rate)
    (below : ∀ h < g.val, netN h rt.val < need.val) :
    books.postings.gross_for_loop1 need rt g false true ⦃ p =>
      (p.2 = false → need.val ≤ netN p.1.val rt.val ∧ ∀ h < p.1.val, netN h rt.val < need.val) ∧
      (p.2 = true → ∀ h ≤ top, netN h rt.val < need.val) ⦄ := by
  unfold books.postings.gross_for_loop1
  apply loop.spec_decr_nat
    (measure := fun (x : U64 × Bool) => 2 * (U64.max - x.1.val) + if x.2 then 1 else 0)
    (inv := fun (x : U64 × Bool) => (∀ h < x.1.val, netN h rt.val < need.val) ∧
      (x.2 = false → need.val ≤ netN x.1.val rt.val))
  · rintro ⟨gross, raising⟩ ⟨low, found⟩
    simp only [books.postings.gross_for_loop1.body]
    cases raising with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨fun _ => ⟨found rfl, low⟩, by simp⟩
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (net_of_total gross rt hr)
      rintro o ⟨n, rfl, hn⟩
      simp only
      split
      · have : n.val ≥ need.val := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨⟨low, fun _ => by omega⟩, by simp⟩
      · have : ¬ n.val ≥ need.val := by scalar_tac
        simp only [lift, bind_ok]
        have h := U64.checked_add_bv_spec gross 1#u64
        cases eq : U64.checked_add gross 1#u64 with
        | none =>
          rw [eq] at h
          simp only [WP.spec_ok]
          refine ⟨by simp, fun _ k hk => ?_⟩
          have : gross.val = U64.max := by simp at h; scalar_tac
          rcases Nat.lt_or_ge k gross.val with lt | ge
          · exact low k lt
          · rw [top_eq] at hk; have : k = gross.val := by omega
            subst this; omega
        | some z =>
          rw [eq] at h
          simp only [WP.spec_ok]
          have hz : z.val = gross.val + 1 := by simpa using h.2.1
          refine ⟨⟨fun k hk => ?_, by simp⟩, ?_⟩
          · rcases Nat.lt_or_ge k gross.val with lt | ge
            · exact low k lt
            · have : k = gross.val := by omega
              subst this; omega
          · simp only [hz, ite_true]
            have : gross.val < U64.max := by have := z.hBounds; scalar_tac
            omega
  · exact ⟨below, by simp⟩

private theorem rate_const : books.postings.RATE.val = rate := by
  simp [books.postings.RATE, rate]

/-- `gross_for need rt` is the least gross whose net covers `need`. It gives nothing at a rate of
a whole or more; nothing when the first guess (`need` over what a cent of gross leaves, rounded
up) does not fit `u64`, even if the top gross would cover (this happens: at a rate of
`rate - 7` the top gross nets 129127209, but the guess for that need is too large); and
nothing when no gross up to the top covers. Otherwise the gross returned covers the need and
every smaller gross falls short. -/
theorem gross_for_spec (need rt : U64) :
    books.postings.gross_for need rt ⦃ o =>
      (∀ g, o = some g → rt.val < rate ∧ (ratioUpV (need.val * rate) (rate - rt.val)).isSome ∧
        need.val ≤ netN g.val rt.val ∧ ∀ h < g.val, netN h rt.val < need.val) ∧
      (o = none → rate ≤ rt.val ∨ ratioUpV (need.val * rate) (rate - rt.val) = none ∨
        ∀ h ≤ top, netN h rt.val < need.val) ⦄ := by
  unfold books.postings.gross_for
  simp only [lift, bind_ok]
  by_cases big : rate ≤ rt.val
  · have : (UScalar.cast .U128 rt) >= books.postings.RATE := by
      rw [ge_iff_le, UScalar.le_equiv]
      simp only [U64.cast_U128_val_eq, rate_const]
      exact big
    simp [this, WP.spec_ok, big]
  · have small : rt.val < rate := by omega
    have : ¬ (UScalar.cast .U128 rt) >= books.postings.RATE := by
      rw [ge_iff_le, UScalar.le_equiv]
      simp only [U64.cast_U128_val_eq, rate_const]
      omega
    simp only [this, ↓reduceIte]
    have n1 : need.val ≤ top := by rw [top_eq]; scalar_tac
    step as ⟨i2, h2⟩
    · have : need.val * rate ≤ U128.max := by
        have : need.val * rate ≤ top * rate := Nat.mul_le_mul_right _ n1
        have e : top * rate ≤ U128.max := by unfold top rate; scalar_tac
        omega
      simp only [U64.cast_U128_val_eq, rate_const]
      exact this
    step as ⟨i4, h4⟩
    apply WP.spec_bind (ratio_up_spec i2 i4)
    intro o ho
    have hi2 : i2.val = need.val * rate := by simpa [rate_const] using h2
    have hi4 : i4.val = rate - rt.val := by simpa [rate_const] using h4
    rw [hi2, hi4] at ho
    cases o with
    | none =>
      simp only [WP.spec_ok]
      refine ⟨by simp, fun _ => Or.inr (Or.inl (by simpa using ho.symm))⟩
    | some first =>
      simp only
      apply WP.spec_bind (gross_for_loop0_spec need rt first (by omega))
      rintro ⟨gross, failed⟩ ⟨nf, _, lowest⟩
      have nf' : failed = false := nf
      subst nf'
      replace lowest : gross.val = 0 ∨ netN (gross.val - 1) rt.val < need.val := lowest
      have below : ∀ h < gross.val, netN h rt.val < need.val := by
        intro h hh
        rcases lowest with z | lt
        · omega
        · exact lt_of_le_of_lt (netN_mono (by omega) (by omega)) lt
      apply WP.spec_bind (gross_for_loop1_spec need rt gross (by omega) below)
      rintro ⟨g, failed1⟩ ⟨ok, bad⟩
      replace ok : failed1 = false → need.val ≤ netN g.val rt.val ∧ ∀ h < g.val, netN h rt.val < need.val := ok
      replace bad : failed1 = true → ∀ h ≤ top, netN h rt.val < need.val := bad
      cases failed1 with
      | true =>
        simp [WP.spec_ok]
        exact Or.inr (Or.inr (bad rfl))
      | false =>
        simp [WP.spec_ok]
        obtain ⟨c, l⟩ := ok rfl
        refine ⟨small, ?_, c, l⟩
        rw [← ho]
        rfl

/-- The first guess can fail although a gross exists: at a rate of `rate - 7` the top gross
nets 129127209, yet the guess for that need does not fit `u64`, so `gross_for` gives nothing. -/
theorem gross_for_guess_overflow :
    ratioUpV (129127209 * rate) (rate - (rate - 7)) = none ∧
    netN top (rate - 7) = 129127209 := by
  constructor
  · unfold ratioUpV top rate; decide +kernel
  · unfold netN top rate nearest; decide +kernel

/-! ## 2. What can be spent -/

/-- The cents a sleeve of an account holds: for the taxable account what its lots would pay,
for another account its units at the quote. -/
def sleeveV (taxable : Bool) (lots units quote : ℕ) : Option ℕ :=
  if taxable then some lots else worthV units quote

/-- The rate withheld on an account: the withholding rate when it is pretax, none otherwise. -/
def rateV (pretax : Bool) (withhold : ℕ) : ℕ := if pretax then withhold else 0

/-- Add a list of possibly missing amounts to a running total, each sum held to `u64`. -/
def sumAllV (t : ℕ) : List (Option ℕ) → Option ℕ
  | [] => some t
  | x :: xs => x.bind fun v => (sumV t v).bind fun t' => sumAllV t' xs

/-- Every amount is there and the whole sum fits `u64`; the order of the additions does not
matter. -/
theorem sumAllV_some {t : ℕ} (ht : t ≤ top) (xs : List (Option ℕ)) {s : ℕ} :
    sumAllV t xs = some s ↔ ∃ ys, List.Forall₂ (fun x y => x = some y) xs ys ∧
      t + ys.sum ≤ top ∧ s = t + ys.sum := by
  induction xs generalizing t with
  | nil => simp [sumAllV]; constructor <;> intro h <;> omega
  | cons x xs ih =>
    cases x with
    | none =>
      simp only [sumAllV, Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨_, h, -⟩
      cases h with
      | cons e _ => cases e
    | some v =>
      by_cases fit : t + v ≤ top
      · simp only [sumAllV, Option.bind_some, sumV, fit, ↓reduceIte, ih fit]
        constructor
        · rintro ⟨ys, h1, h2, h3⟩
          exact ⟨v :: ys, .cons rfl h1, by simp; omega, by simp; omega⟩
        · rintro ⟨_, h1, h2, h3⟩
          cases h1 with
          | cons e h1 => 
            injection e with e; subst e
            exact ⟨_, h1, by simp at h2; omega, by simp at h3; omega⟩
      · simp only [sumAllV, Option.bind_some, sumV, fit, ↓reduceIte, Option.bind_none]
        constructor
        · intro h; cases h
        · rintro ⟨_, h1, h2, h3⟩
          cases h1 with
          | cons e h1 => 
            injection e with e; subst e
            simp at h2; omega

private theorem bang {α : Type _} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) :
    l[i]! = l[i] := by
  simp [h]

/-- What `value_of` reads: the lots' worth for the taxable account, the units at the quote
for another one. -/
theorem value_of_spec (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots quote : Array U64 2#usize) (a s : Usize) (acct : books.postings.Account)
    (hacct : accounts.val[a.val]? = some acct) (hs : s.val < 2) :
    books.postings.value_of accounts taxable lots quote a s ⦃ o =>
      o.map (·.val) = sleeveV (decide (a.val = taxable.val)) lots.val[s.val]!.val
        acct.units.val[s.val]!.val quote.val[s.val]!.val ⦄ := by
  have ha : a.val < accounts.val.length := by
    by_contra h
    have := List.getElem?_eq_none_iff.mpr (show accounts.val.length ≤ a.val by omega)
    simp_all
  have hl : s.val < lots.val.length := by simp; omega
  have hu : s.val < acct.units.val.length := by simp; omega
  have hq : s.val < quote.val.length := by simp; omega
  unfold books.postings.value_of
  split
  · rename_i e
    have : a.val = taxable.val := by simp [e]
    step as ⟨x, hx⟩
    rw [bang _ _ hl]
    simp [sleeveV, this, hx]
  · rename_i e
    have : ¬ a.val = taxable.val := fun h => e (UScalar.eq_of_val_eq h)
    simp only [alloc.vec.Vec.index_slice_index]
    step with alloc.vec.Vec.index_usize_spec accounts a ha as ⟨ac, hac⟩
    have : ac = acct := by rw [hac]; simpa [List.getElem?_eq_getElem ha] using hacct
    subst this
    step as ⟨u, hu'⟩
    step as ⟨qq, hq'⟩
    apply WP.spec_mono (worth_spec u qq)
    intro o ho
    rw [bang _ _ hu, bang _ _ hq]
    simp [sleeveV, *]

theorem rate_of_spec (pretax : alloc.vec.Vec Bool) (a : Usize) (withhold : U64)
    (ha : a.val < pretax.val.length) :
    books.postings.rate_of pretax a withhold ⦃ r =>
      r.val = rateV pretax.val[a.val]! withhold.val ⦄ := by
  unfold books.postings.rate_of
  simp only [alloc.vec.Vec.index_slice_index]
  step with alloc.vec.Vec.index_usize_spec pretax a ha as ⟨b, hb⟩
  rw [bang _ _ ha, ← hb]
  split <;> simp_all [rateV]

/-- What sleeve `s` of an account holds, in cents (none when its worth overflows). -/
def sleeveAt (taxable : Bool) (lots units quote : Array U64 2#usize) (s : ℕ) : Option ℕ :=
  sleeveV taxable lots.val[s]!.val units.val[s]!.val quote.val[s]!.val

/-- What the two sleeves of an account hold. -/
def sleevesOf (taxable : Bool) (lots units quote : Array U64 2#usize) : List (Option ℕ) :=
  [sleeveAt taxable lots units quote 0, sleeveAt taxable lots units quote 1]

/-- What an account can pay once `r` is withheld: the net of its cash and of each sleeve,
added up (none when one is missing or the sum does not fit `u64`). -/
def spendableOfV (r cash : ℕ) (vals : List (Option ℕ)) : Option ℕ :=
  (netV cash r).bind fun t => sumAllV t (vals.map fun v => v.bind (netV · r))

private theorem drop_sleeves (F : Option ℕ → Option ℕ) (tx : Bool) (lots units quote : Array U64 2#usize)
    (s : ℕ) (hs : s < 2) :
    ((sleevesOf tx lots units quote).map F).drop s =
      F (sleeveAt tx lots units quote s) :: ((sleevesOf tx lots units quote).map F).drop (s + 1) := by
  have : s = 0 ∨ s = 1 := by omega
  rcases this with rfl | rfl <;> simp [sleevesOf]

theorem spendable_of_loop_spec (accounts : alloc.vec.Vec books.postings.Account)
    (taxable : Usize) (lots quote : Array U64 2#usize) (a : Usize) (rt : U64)
    (acct : books.postings.Account) (hacct : accounts.val[a.val]? = some acct) (t : U64) :
    books.postings.spendable_of_loop accounts taxable lots quote a rt t 0#usize ⦃ p =>
      let xs := (sleevesOf (decide (a.val = taxable.val)) lots acct.units quote).map
        fun v => v.bind (netV · rt.val)
      (p.2 = none ∧ sumAllV t.val xs = some p.1.val) ∨
      (p.2 = some .Range ∧ sumAllV t.val xs = none) ⦄ := by
  unfold books.postings.spendable_of_loop
  set tx := decide (a.val = taxable.val)
  set xs := (sleevesOf tx lots acct.units quote).map fun v => v.bind (netV · rt.val) with hxs
  apply loop.spec_decr_nat (measure := fun (x : U64 × Usize) => 2 - x.2.val)
    (inv := fun (x : U64 × Usize) => x.2.val ≤ 2 ∧ sumAllV x.1.val (xs.drop x.2.val) = sumAllV t.val xs)
  · rintro ⟨total, s⟩ ⟨le, tgt⟩
    simp only [books.postings.spendable_of_loop.body]
    split
    · rename_i lt
      have hs : s.val < 2 := by scalar_tac
      rw [hxs, drop_sleeves _ tx lots acct.units quote s.val hs] at tgt
      apply WP.spec_bind (value_of_spec accounts taxable lots quote a s acct hacct hs)
      intro o ho
      change o.map (·.val) = sleeveAt tx lots acct.units quote s.val at ho
      rw [← ho] at tgt
      cases o with
      | none =>
        simp only [WP.spec_ok]
        right
        simp [sumAllV] at tgt
        simp [hxs, ← tgt]
      | some v =>
        simp only
        apply WP.spec_bind (net_of_spec v rt)
        intro o1 ho1
        simp only [Option.map_some, Option.bind_some] at tgt
        cases o1 with
        | none =>
          simp only [WP.spec_ok]
          right
          simp only [Option.map_none] at ho1
          simp [sumAllV, ← ho1] at tgt
          simp [hxs, ← tgt]
        | some v1 =>
          simp only [Option.map_some] at ho1
          simp only
          apply WP.spec_bind (sum_spec total v1)
          rintro r ⟨hr, hf⟩
          cases r with
          | Ok v2 =>
            simp only [cents] at hr
            step as ⟨s1, hs1⟩
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            rw [← tgt, hs1, ← ho1]
            simp [sumAllV, ← hr, hxs]
          | Err f =>
            simp only [WP.spec_ok]
            right
            refine ⟨by rw [hf f rfl], ?_⟩
            simp only [cents] at hr
            rw [← tgt, ← ho1]
            simp [sumAllV, ← hr]
    · have : s.val = 2 := by scalar_tac
      simp only [WP.spec_ok]
      left
      refine ⟨by simp, ?_⟩
      rw [← tgt, this]
      simp [hxs, sleevesOf, sumAllV]
  · refine ⟨by simp, ?_⟩
    simp

theorem spendable_of_spec (accounts : alloc.vec.Vec books.postings.Account)
    (taxable : Usize) (lots quote : Array U64 2#usize) (a : Usize) (rt : U64)
    (acct : books.postings.Account) (hacct : accounts.val[a.val]? = some acct) :
    books.postings.spendable_of accounts taxable lots quote a rt ⦃ r =>
      cents r = spendableOfV rt.val acct.cash.val
        (sleevesOf (decide (a.val = taxable.val)) lots acct.units quote) ∧
      ∀ f, r = .Err f → f = .Range ⦄ := by
  have ha : a.val < accounts.val.length := by
    by_contra h
    have := List.getElem?_eq_none_iff.mpr (show accounts.val.length ≤ a.val by omega)
    simp_all
  unfold books.postings.spendable_of
  simp only [alloc.vec.Vec.index_slice_index]
  step with alloc.vec.Vec.index_usize_spec accounts a ha as ⟨ac, hac⟩
  have : ac = acct := by rw [hac]; simpa [List.getElem?_eq_getElem ha] using hacct
  subst this
  apply WP.spec_bind (net_of_spec ac.cash rt)
  intro o ho
  cases o with
  | none =>
    simp only [WP.spec_ok]
    simp only [Option.map_none] at ho
    simp [cents, spendableOfV, ← ho]
  | some n =>
    simp only [Option.map_some] at ho
    simp only
    apply WP.spec_bind (spendable_of_loop_spec accounts taxable lots quote a rt ac hacct n)
    rintro ⟨total, fault⟩ post
    simp only [spendableOfV, ← ho, Option.bind_some]
    rcases post with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      subst h1
      simp [WP.spec_ok, cents, h2]
    · simp only at h1 h2
      subst h1
      simp [WP.spec_ok, cents, h2]

/-- What account `a` of the list can pay: its cash and sleeves net of the rate withheld on it. -/
def spendableAt (taxable : ℕ) (lots quote : Array U64 2#usize) (pretax : List Bool)
    (withhold : ℕ) (a : ℕ) (acct : books.postings.Account) : Option ℕ :=
  spendableOfV (rateV pretax[a]! withhold) acct.cash.val
    (sleevesOf (decide (a = taxable)) lots acct.units quote)

/-- What the accounts can pay: the sum over the accounts, in order, of what each can pay. -/
def spendableV (accounts : List books.postings.Account) (taxable : ℕ)
    (lots quote : Array U64 2#usize) (pretax : List Bool) (withhold : ℕ) : Option ℕ :=
  sumAllV 0 (accounts.mapIdx (spendableAt taxable lots quote pretax withhold))

private theorem drop_accounts {α β : Type _} (f : ℕ → α → β) (l : List α) (a : ℕ) (h : a < l.length) :
    (l.mapIdx f).drop a = f a l[a] :: (l.mapIdx f).drop (a + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp

theorem spendable_loop_spec (accounts : alloc.vec.Vec books.postings.Account)
    (taxable : Usize) (lots quote : Array U64 2#usize) (pretax : alloc.vec.Vec Bool)
    (withhold : U64) (hp : accounts.val.length ≤ pretax.val.length) :
    books.postings.spendable_loop accounts taxable lots quote pretax withhold 0#u64 0#usize ⦃ p =>
      (p.2 = none ∧ spendableV accounts.val taxable.val lots quote pretax.val withhold.val
        = some p.1.val) ∨
      (p.2 = some .Range ∧ spendableV accounts.val taxable.val lots quote pretax.val withhold.val
        = none) ⦄ := by
  unfold books.postings.spendable_loop
  set xs := accounts.val.mapIdx (spendableAt taxable.val lots quote pretax.val withhold.val) with hxs
  apply loop.spec_decr_nat (measure := fun (x : U64 × Usize) => accounts.val.length - x.2.val)
    (inv := fun (x : U64 × Usize) => x.2.val ≤ accounts.val.length ∧
      sumAllV x.1.val (xs.drop x.2.val) = spendableV accounts.val taxable.val lots quote pretax.val withhold.val)
  · rintro ⟨total, a⟩ ⟨le, tgt⟩
    replace le : a.val ≤ accounts.val.length := le
    simp only [books.postings.spendable_loop.body]
    split
    · rename_i lt
      have ha : a.val < accounts.val.length := by simpa using lt
      have hap : a.val < pretax.val.length := by omega
      rw [hxs, drop_accounts _ _ _ ha] at tgt
      apply WP.spec_bind (rate_of_spec pretax a withhold hap)
      intro rt hrt
      apply WP.spec_bind (spendable_of_spec accounts taxable lots quote a rt accounts.val[a.val]
        (List.getElem?_eq_getElem ha))
      rintro r ⟨hr, hf⟩
      have hx : spendableAt taxable.val lots quote pretax.val withhold.val a.val accounts.val[a.val]
          = cents r := by
        rw [hr, hrt]; rfl
      rw [hx] at tgt
      cases r with
      | Ok v =>
        simp only [cents, sumAllV, Option.bind_some] at tgt
        simp only
        apply WP.spec_bind (sum_spec total v)
        rintro r1 ⟨hr1, hf1⟩
        cases r1 with
        | Ok v1 =>
          simp only [cents] at hr1
          step as ⟨a1, ha1⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [← tgt, ha1, ← hr1]
          simp [hxs]
        | Err f =>
          simp only [cents] at hr1
          simp [WP.spec_ok]
          refine ⟨hf1 f rfl, ?_⟩
          rw [← tgt, ← hr1]
          simp
      | Err f =>
        simp only [cents, sumAllV, Option.bind_none] at tgt
        simp only [WP.spec_ok]
        right
        exact ⟨by rw [hf f rfl], tgt.symm⟩
    · rename_i nlt
      have : a.val = accounts.val.length := by
        have : ¬ a.val < accounts.val.length := fun h => nlt (by simpa using h)
        omega
      simp only [WP.spec_ok]
      left
      refine ⟨by simp, ?_⟩
      rw [← tgt, this]
      simp [hxs, sumAllV]
  · refine ⟨by simp, ?_⟩
    simp [spendableV, hxs]

theorem spendable_spec (accounts : alloc.vec.Vec books.postings.Account)
    (taxable : Usize) (lots quote : Array U64 2#usize) (pretax : alloc.vec.Vec Bool)
    (withhold : U64) (hp : accounts.val.length ≤ pretax.val.length) :
    books.postings.spendable accounts taxable lots quote pretax withhold ⦃ r =>
      cents r = spendableV accounts.val taxable.val lots quote pretax.val withhold.val ∧
      ∀ f, r = .Err f → f = .Range ⦄ := by
  unfold books.postings.spendable
  apply WP.spec_bind (spendable_loop_spec accounts taxable lots quote pretax withhold hp)
  rintro ⟨total, fault⟩ post
  rcases post with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h1
    simp [WP.spec_ok, cents, h2]
  · simp only at h1 h2
    subst h1
    simp [WP.spec_ok, cents, h2]

/-- What an account can pay, in plain words: its cash and each sleeve have a net at the rate,
and together they fit `u64`; the amount is their sum. Nothing is paid when any net is missing
(a worth or a withholding that overflows) or the sum is too large. -/
theorem spendableOfV_some {r cash : ℕ} (hc : cash ≤ top) (vals : List (Option ℕ)) {s : ℕ} :
    spendableOfV r cash vals = some s ↔ ∃ n ns, netV cash r = some n ∧
      List.Forall₂ (fun v y => v.bind (netV · r) = some y) vals ns ∧
      n + ns.sum ≤ top ∧ s = n + ns.sum := by
  unfold spendableOfV
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    have nt : n ≤ top := by
      unfold netV at hn
      obtain ⟨w, -, hw⟩ := Option.bind_eq_some_iff.mp hn
      split_ifs at hw; injection hw with hw; omega
    obtain ⟨ys, h1, h2, h3⟩ := (sumAllV_some nt _).mp h
    exact ⟨n, ys, hn, List.forall₂_map_left_iff.mp h1, h2, h3⟩
  · rintro ⟨n, ns, hn, h1, h2, h3⟩
    have nt : n ≤ top := by omega
    exact ⟨n, hn, (sumAllV_some nt _).mpr ⟨ns, List.forall₂_map_left_iff.mpr h1, h2, h3⟩⟩

/-- All the accounts can pay, and what they pay fits `u64`; the amount is the sum. -/
theorem spendableV_some (accounts : List books.postings.Account) (taxable : ℕ)
    (lots quote : Array U64 2#usize) (pretax : List Bool) (withhold : ℕ) {s : ℕ} :
    spendableV accounts taxable lots quote pretax withhold = some s ↔
      ∃ ys, List.Forall₂ (fun x y => x = some y)
        (accounts.mapIdx (spendableAt taxable lots quote pretax withhold)) ys ∧
        ys.sum ≤ top ∧ s = ys.sum := by
  unfold spendableV
  have : (0 : ℕ) ≤ top := Nat.zero_le _
  simp [sumAllV_some this]

/-! ## 3. The month's growth -/

/-- What sleeve `s` of an account pays at the paying quotes, in cents (none on overflow). -/
def payoutAt (units paying : Array U64 2#usize) (s : ℕ) : Option ℕ :=
  worthV units.val[s]!.val paying.val[s]!.val

/-- What the two sleeves pay. -/
def payoutsOf (units paying : Array U64 2#usize) : List (Option ℕ) :=
  [payoutAt units paying 0, payoutAt units paying 1]

/-- An account's cash after a month and the interest it earned: the cash plus its interest
plus the payouts, each partial sum held to `u64` (none when one part is missing or a sum
does not fit). -/
def growV (cash interest : ℕ) (pays : List (Option ℕ)) : Option (ℕ × ℕ) :=
  (partV cash interest).bind fun e => (sumV cash e).bind fun c =>
    (sumAllV c pays).map fun g => (g, e)

private theorem arr_len (x : Array U64 2#usize) : x.val.length = 2 := by simp

private theorem drop_pays (units paying : Array U64 2#usize) (s : ℕ) (hs : s < 2) :
    (payoutsOf units paying).drop s =
      payoutAt units paying s :: (payoutsOf units paying).drop (s + 1) := by
  have : s = 0 ∨ s = 1 := by omega
  rcases this with rfl | rfl <;> simp [payoutsOf]

private theorem pays_get (units paying : Array U64 2#usize) (s : ℕ) (hs : s < 2) :
    (payoutsOf units paying)[s]? = some (payoutAt units paying s) := by
  have : s = 0 ∨ s = 1 := by omega
  rcases this with rfl | rfl <;> simp [payoutsOf]

private theorem payout_eq (units paying : Array U64 2#usize) (s : Usize) (hs : s.val < 2)
    (x y : U64) (hx : x = units.val[s.val]'(by simp; omega))
    (hy : y = paying.val[s.val]'(by simp; omega)) :
    payoutAt units paying s.val = worthV x.val y.val := by
  have h1 : s.val < units.val.length := by simp; omega
  have h2 : s.val < paying.val.length := by simp; omega
  simp [payoutAt, bang _ _ h1, bang _ _ h2, hx, hy]

theorem grown_cash_loop_spec (units paying : Array U64 2#usize) (grown : U64)
    (paid : Array U64 2#usize) :
    books.postings.grown_cash_loop units paying grown paid 0#usize ⦃ p =>
      let pays := payoutsOf units paying
      (p.2.2 = none ∧ sumAllV grown.val pays = some p.1.val ∧
        ∀ i < 2, ∃ x, p.2.1.val[i]? = some x ∧ pays[i]? = some (some x.val)) ∨
      (p.2.2 = some .Range ∧ sumAllV grown.val pays = none) ⦄ := by
  unfold books.postings.grown_cash_loop
  set pays := payoutsOf units paying with hpays
  apply loop.spec_decr_nat (measure := fun (x : U64 × Array U64 2#usize × Usize) => 2 - x.2.2.val)
    (inv := fun (x : U64 × Array U64 2#usize × Usize) => x.2.2.val ≤ 2 ∧
      sumAllV x.1.val (pays.drop x.2.2.val) = sumAllV grown.val pays ∧
      ∀ i < x.2.2.val, ∃ y, x.2.1.val[i]? = some y ∧ pays[i]? = some (some y.val))
  · rintro ⟨g, pd, s⟩ ⟨le, tgt, done⟩
    replace le : s.val ≤ 2 := le
    simp only [books.postings.grown_cash_loop.body]
    split
    · rename_i lt
      have hs : s.val < 2 := by scalar_tac
      have d := drop_pays units paying s.val hs
      have pg := pays_get units paying s.val hs
      rw [← hpays] at d pg
      rw [d] at tgt
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      apply WP.spec_bind (worth_spec x y)
      intro o ho
      rw [← payout_eq units paying s hs x y hx hy] at ho
      rw [← ho] at tgt
      cases o with
      | none =>
        simp only [WP.spec_ok]
        right
        simp [sumAllV] at tgt
        exact ⟨trivial, tgt.symm⟩
      | some v =>
        simp only [Option.map_some] at ho
        step as ⟨paid1, hp1⟩
        step as ⟨i2, hi2⟩
        have e2 : i2 = v := by
          rw [hi2, hp1]
          simp [Array.set_val_eq]
        subst e2
        apply WP.spec_bind (sum_spec g i2)
        rintro r ⟨hr, hf⟩
        cases r with
        | Ok v1 =>
          simp only [cents] at hr
          step as ⟨s1, hs1⟩
          simp only [sumAllV, Option.bind_some, Option.map_some] at tgt
          rw [← hr] at tgt
          refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
          · rw [hs1]; simpa using tgt
          · intro i hi
            rcases Nat.lt_or_ge i s.val with lt | ge
            · obtain ⟨y, h1, h2⟩ := done i lt
              refine ⟨y, ?_, h2⟩
              rw [hp1]
              simp [Array.set_val_eq, List.getElem?_set_ne (show s.val ≠ i by omega), h1]
            · have : i = s.val := by omega
              subst this
              refine ⟨i2, ?_, ?_⟩
              · have hlen : s.val < pd.val.length := by rw [arr_len]; omega
                rw [hp1, Array.set_val_eq]
                exact List.getElem?_set_self hlen
              · rw [pg, ← ho]
        | Err f =>
          simp only [cents] at hr
          simp only [WP.spec_ok]
          right
          refine ⟨by rw [hf f rfl], ?_⟩
          simp only [sumAllV, Option.bind_some, Option.map_some] at tgt
          rw [← hr] at tgt
          simpa using tgt.symm
    · rename_i nlt
      have hs : s.val = 2 := by
        have : ¬ s.val < 2 := fun h => nlt (by scalar_tac)
        omega
      have pl : pays.length = 2 := by simp [hpays, payoutsOf]
      rw [hs, List.drop_eq_nil_of_le (by omega)] at tgt
      simp only [WP.spec_ok]
      left
      refine ⟨trivial, ?_, ?_⟩
      · simpa [sumAllV] using tgt.symm
      · intro i hi
        exact done i (by simpa [hs] using hi)
  · refine ⟨by simp, by simp, by simp⟩

/-- One account's month: the cash grows by its interest and by the payout of each sleeve's
units at the paying quote. It gives a result exactly when every part is there and every
partial sum fits `u64`; the fault is always `Range`. -/
theorem grown_cash_spec (cash : U64) (units : Array U64 2#usize) (interest : U64)
    (paying : Array U64 2#usize) :
    books.postings.grown_cash cash units interest paying ⦃ r =>
      (∀ g, r = .Ok g → growV cash.val interest.val (payoutsOf units paying) =
          some (g.cash.val, g.interest.val) ∧
        ∀ i < 2, ∃ x, g.paid.val[i]? = some x ∧
          (payoutsOf units paying)[i]? = some (some x.val)) ∧
      (∀ f, r = .Err f → f = .Range ∧ growV cash.val interest.val (payoutsOf units paying) = none) ⦄ := by
  unfold books.postings.grown_cash
  apply WP.spec_bind (part_spec cash interest)
  intro o ho
  cases o with
  | none =>
    simp only [WP.spec_ok]
    simp only [Option.map_none] at ho
    simp [growV, ← ho]
  | some e =>
    simp only [Option.map_some] at ho
    simp only
    apply WP.spec_bind (sum_spec cash e)
    rintro r ⟨hr, hf⟩
    cases r with
    | Ok c =>
      simp only [cents] at hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (grown_cash_loop_spec units paying c (Array.repeat 2#usize 0#u64))
      rintro ⟨gr, pd, fault⟩ post
      rcases post with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · simp only at h1 h2 h3
        subst h1
        apply (WP.spec_ok _).mpr
        refine ⟨?_, by simp⟩
        intro g hg
        injection hg with hg
        subst hg
        refine ⟨?_, h3⟩
        simp [growV, ← ho, ← hr, h2]
      · simp only at h1 h2
        subst h1
        apply (WP.spec_ok _).mpr
        refine ⟨by simp, ?_⟩
        intro f hf'
        injection hf' with hf'
        subst hf'
        refine ⟨rfl, ?_⟩
        simp [growV, ← ho, ← hr, h2]
    | Err f =>
      have := hf f rfl
      subst this
      simp only [cents] at hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      apply WP.spec_bind (Pₘ := fun v : books.postings.Fault => v = .Range)
      · exact WP.spec_ok _ |>.mpr rfl
      · intro v hv
        subst hv
        apply (WP.spec_ok _).mpr
        refine ⟨by simp, ?_⟩
        intro f hf'
        injection hf' with hf'
        subst hf'
        refine ⟨rfl, ?_⟩
        simp [growV, ← ho, ← hr]

/-- What one cent-unit of sleeve `s` pays in a month at the quote: the payout rate scaled by
the month's inflation, then applied to the sleeve's quote, each rounded once. -/
def payingAt (rates : books.postings.Rates) (quote : Array U64 2#usize) (s : ℕ) : Option ℕ :=
  (partV rates.payout.val[s]!.val rates.inflation.val).bind fun scale =>
    partV quote.val[s]!.val scale

theorem grow_loop0_spec (quote : Array U64 2#usize) (rates : books.postings.Rates)
    (paying : Array U64 2#usize) :
    books.postings.grow_loop0 quote rates paying 0#usize ⦃ p =>
      p.1 = rates ∧
      ((p.2.2 = none ∧ ∀ i < 2, ∃ x, p.2.1.val[i]? = some x ∧ payingAt rates quote i = some x.val) ∨
       (p.2.2 = some .Range ∧ ∃ i < 2, payingAt rates quote i = none)) ⦄ := by
  unfold books.postings.grow_loop0
  apply loop.spec_decr_nat (measure := fun (x : Array U64 2#usize × Usize) => 2 - x.2.val)
    (inv := fun (x : Array U64 2#usize × Usize) => x.2.val ≤ 2 ∧
      ∀ i < x.2.val, ∃ y, x.1.val[i]? = some y ∧ payingAt rates quote i = some y.val)
  · rintro ⟨pd, s⟩ ⟨le, done⟩
    replace le : s.val ≤ 2 := le
    simp only [books.postings.grow_loop0.body]
    split
    · rename_i lt
      have hs : s.val < 2 := by scalar_tac
      have h1 : s.val < rates.payout.val.length := by rw [arr_len]; omega
      have h2 : s.val < quote.val.length := by rw [arr_len]; omega
      step as ⟨pa, hpa⟩
      simp only [lift, bind_ok]
      step as ⟨i3, hi3⟩
      apply WP.spec_bind (ratio_spec i3 books.postings.RATE)
      intro o ho
      rw [rate_const] at ho
      have e3 : i3.val = pa.val * rates.inflation.val := by rw [hi3]; simp
      rw [e3] at ho
      change Option.map (·.val) o = partV pa.val rates.inflation.val at ho
      have pS : payingAt rates quote s.val =
          (partV pa.val rates.inflation.val).bind fun scale => partV quote.val[s.val]!.val scale := by
        simp [payingAt, bang _ _ h1, hpa]
      rw [← ho] at pS
      cases o with
      | none =>
        simp only [WP.spec_ok]
        refine ⟨by simp, Or.inr ⟨by simp, s.val, hs, by simpa using pS⟩⟩
      | some v =>
        simp only [Option.map_some, Option.bind_some] at pS
        simp only
        step as ⟨i4, h4⟩
        step as ⟨i7, h7⟩
        apply WP.spec_bind (ratio_spec i7 books.postings.RATE)
        intro o1 ho1
        rw [rate_const] at ho1
        have e7 : i7.val = i4.val * v.val := by rw [h7]; simp
        rw [e7] at ho1
        change Option.map (·.val) o1 = partV i4.val v.val at ho1
        have hq : i4.val = quote.val[s.val]!.val := by rw [bang _ _ h2, h4]
        rw [← hq] at pS
        rw [← ho1] at pS
        cases o1 with
        | none =>
          simp only [WP.spec_ok]
          refine ⟨by simp, Or.inr ⟨by simp, s.val, hs, by simpa using pS⟩⟩
        | some v1 =>
          simp only [Option.map_some] at pS
          step as ⟨a, ha⟩
          step as ⟨s1, hs1⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          intro i hi
          rcases Nat.lt_or_ge i s.val with lt | ge
          · obtain ⟨y, h1', h2'⟩ := done i lt
            refine ⟨y, ?_, h2'⟩
            rw [ha]
            simp [Array.set_val_eq, List.getElem?_set_ne (show s.val ≠ i by omega), h1']
          · have : i = s.val := by omega
            subst this
            refine ⟨v1, ?_, by simpa using pS⟩
            have hlen : s.val < pd.val.length := by rw [arr_len]; omega
            rw [ha, Array.set_val_eq]
            exact List.getElem?_set_self hlen
    · rename_i nlt
      have hs : s.val = 2 := by
        have : ¬ s.val < 2 := fun h => nlt (by scalar_tac)
        omega
      simp only [WP.spec_ok]
      refine ⟨by simp, Or.inl ⟨by simp, ?_⟩⟩
      intro i hi
      exact done i (by simpa [hs] using hi)
  · exact ⟨by simp, by simp⟩

/-- What account `j` of the list becomes after a month, and what it earned in interest: none
when the account is not there or a part or a sum does not fit. The taxable account's units
are the lots. -/
def growAt (L : List books.postings.Account) (taxable : ℕ) (lots paying : Array U64 2#usize)
    (interest : ℕ) (j : ℕ) : Option (ℕ × ℕ) :=
  match L[j]? with
  | none => none
  | some acct => growV acct.cash.val interest
      (payoutsOf (if j = taxable then lots else acct.units) paying)

/-- The state after the first `k` accounts have grown: they hold their grown cash and their
units, the rest is as it was, and what the taxable account was paid is recorded once it has
grown (nothing before). -/
def Grown (L : List books.postings.Account) (taxable : ℕ) (lots paying : Array U64 2#usize)
    (interest : ℕ) (accts : List books.postings.Account) (i i1 i2 : U64) (k : ℕ) : Prop :=
  k ≤ L.length ∧ accts.length = L.length ∧
  (∀ j < k, ∃ c e acct y, L[j]? = some acct ∧ growAt L taxable lots paying interest j = some (c, e) ∧
    accts[j]? = some y ∧ y.units = acct.units ∧ y.cash.val = c) ∧
  (∀ j, k ≤ j → accts[j]? = L[j]?) ∧
  (taxable < k → ∃ c e, growAt L taxable lots paying interest taxable = some (c, e) ∧
    payoutAt lots paying 0 = some i.val ∧ payoutAt lots paying 1 = some i1.val ∧ e = i2.val) ∧
  (k ≤ taxable → i.val = 0 ∧ i1.val = 0 ∧ i2.val = 0)

private theorem stock_c : books.postings.STOCK.val = 0 := by simp [books.postings.STOCK]
private theorem bond_c : books.postings.BOND.val = 1 := by simp [books.postings.BOND]

theorem grow_loop1_spec (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots : Array U64 2#usize) (rates : books.postings.Rates) (paying : Array U64 2#usize) :
    books.postings.grow_loop1 accounts taxable lots rates paying 0#u64 0#u64 0#u64 0#usize ⦃ p =>
      ∃ k, Grown accounts.val taxable.val lots paying rates.interest.val p.1.val
          p.2.2.1 p.2.2.2.1 p.2.2.2.2 k ∧
        ((p.2.1 = none ∧ k = accounts.val.length) ∨
         (p.2.1 = some .Range ∧ k < accounts.val.length ∧
          growAt accounts.val taxable.val lots paying rates.interest.val k = none)) ⦄ := by
  unfold books.postings.grow_loop1
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec books.postings.Account × U64 × U64 × U64 × Usize) =>
      accounts.val.length - x.2.2.2.2.val)
    (inv := fun (x : alloc.vec.Vec books.postings.Account × U64 × U64 × U64 × Usize) =>
      Grown accounts.val taxable.val lots paying rates.interest.val x.1.val x.2.1 x.2.2.1
        x.2.2.2.1 x.2.2.2.2.val)
  · rintro ⟨accts, i, i1, i2, a⟩ inv
    change Grown accounts.val taxable.val lots paying rates.interest.val accts.val i i1 i2 a.val at inv
    obtain ⟨hk, hlen, hdone, hrest, hrec, hzero⟩ := inv
    simp only [books.postings.grow_loop1.body]
    split
    · rename_i lt
      have ha : a.val < accts.val.length := by simpa using lt
      have haL : a.val < accounts.val.length := by omega
      obtain ⟨acct, hacct⟩ : ∃ acct, accounts.val[a.val]? = some acct :=
        ⟨_, List.getElem?_eq_getElem haL⟩
      have hcur : accts.val[a.val]? = some acct := by rw [hrest a.val le_rfl]; exact hacct
      have hcur' : accts.val[a.val] = acct := by
        rw [List.getElem?_eq_getElem ha] at hcur; exact Option.some.inj hcur
      apply WP.spec_bind (Pₘ := fun units : Array U64 2#usize =>
        units = if a.val = taxable.val then lots else acct.units)
      · split
        · rename_i e
          apply (WP.spec_ok _).mpr
          simp [e]
        · rename_i e
          simp only [alloc.vec.Vec.index_slice_index]
          step with alloc.vec.Vec.index_usize_spec accts a ha as ⟨a1, ha1⟩
          have : a.val ≠ taxable.val := fun h => e (UScalar.eq_of_val_eq h)
          simp [this, ha1, hcur']
      intro units hU
      simp only [alloc.vec.Vec.index_slice_index]
      step with alloc.vec.Vec.index_usize_spec accts a ha as ⟨a1, ha1⟩
      rw [hcur'] at ha1
      rw [ha1]
      apply WP.spec_bind (grown_cash_spec acct.cash units rates.interest paying)
      intro r ⟨hok, herr⟩
      have hg : growAt accounts.val taxable.val lots paying rates.interest.val a.val =
          growV acct.cash.val rates.interest.val (payoutsOf units paying) := by
        simp [growAt, hacct, hU]
      cases r with
      | Ok v =>
        obtain ⟨hv, hpaid⟩ := hok v rfl
        simp only
        step with alloc.vec.Vec.index_mut_usize_spec accts a ha as ⟨a2, back, ha2, hback⟩
        have ha2' : a2 = acct := by rw [ha2, hcur']
        rw [ha2']
        have hbk : ∀ y, (back y).val = accts.val.set a.val y := by
          intro y; rw [hback]; simp [alloc.vec.Vec.set_val_eq]
        have hlist : a.val + 1 ≤ accounts.val.length ∧
            (accts.val.set a.val ⟨v.cash, acct.units⟩).length = accounts.val.length ∧
            (∀ j < a.val + 1, ∃ c e acct' y, accounts.val[j]? = some acct' ∧
              growAt accounts.val taxable.val lots paying rates.interest.val j = some (c, e) ∧
              (accts.val.set a.val ⟨v.cash, acct.units⟩)[j]? = some y ∧ y.units = acct'.units ∧
              y.cash.val = c) ∧
            (∀ j, a.val + 1 ≤ j → (accts.val.set a.val ⟨v.cash, acct.units⟩)[j]? = accounts.val[j]?) := by
          refine ⟨by omega, by simp [hlen], ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_or_ge j a.val with lt' | ge'
            · obtain ⟨c, e, ac, y, h1, h2, h3, h4, h5⟩ := hdone j lt'
              refine ⟨c, e, ac, y, h1, h2, ?_, h4, h5⟩
              rw [List.getElem?_set_ne (show a.val ≠ j by omega), h3]
            · have : j = a.val := by omega
              subst this
              refine ⟨v.cash.val, v.interest.val, acct, ⟨v.cash, acct.units⟩, hacct, ?_, ?_, rfl, rfl⟩
              · rw [hg]; exact hv
              · exact List.getElem?_set_self ha
          · intro j hj
            rw [List.getElem?_set_ne (show a.val ≠ j by omega)]
            exact hrest j (by omega)
        obtain ⟨l1, l2, l3, l4⟩ := hlist
        split
        · rename_i e
          have eT : a.val = taxable.val := by simp [e]
          have hu : units = lots := by rw [hU]; simp [eT]
          subst hu
          obtain ⟨x0, hx0, hp0⟩ := hpaid 0 (by omega)
          obtain ⟨x1, hx1, hp1⟩ := hpaid 1 (by omega)
          have hp0' : payoutAt units paying 0 = some x0.val := by
            have := pays_get units paying 0 (by omega)
            rw [this] at hp0; simpa using hp0
          have hp1' : payoutAt units paying 1 = some x1.val := by
            have := pays_get units paying 1 (by omega)
            rw [this] at hp1; simpa using hp1
          have hlen' : v.paid.val.length = 2 := by simp
          step with Array.index_usize_spec v.paid books.postings.STOCK (by simp [stock_c, hlen']) as ⟨i7, h7⟩
          step with Array.index_usize_spec v.paid books.postings.BOND (by simp [bond_c, hlen']) as ⟨i8, h8⟩
          have e7 : i7 = x0 := by
            obtain ⟨hb, he⟩ := List.getElem?_eq_some_iff.mp hx0
            rw [h7]; simp only [stock_c]; exact he
          have e8 : i8 = x1 := by
            obtain ⟨hb, he⟩ := List.getElem?_eq_some_iff.mp hx1
            rw [h8]; simp only [bond_c]; exact he
          step as ⟨a3, h3⟩
          rw [hbk]
          refine ⟨⟨by omega, l2, ?_, ?_, ?_, ?_⟩, by omega⟩
          · rw [h3]; exact l3
          · rw [h3]; exact l4
          · intro _
            exact ⟨v.cash.val, v.interest.val, (congrArg (growAt accounts.val taxable.val units paying rates.interest.val) eT.symm).trans (hg.trans hv),
              by rw [e7]; exact hp0', by rw [e8]; exact hp1', rfl⟩
          · intro h; omega
        · rename_i e
          have eT : a.val ≠ taxable.val := fun h => e (UScalar.eq_of_val_eq h)
          step as ⟨a3, h3⟩
          rw [hbk]
          refine ⟨⟨by omega, l2, ?_, ?_, ?_, ?_⟩, by omega⟩
          · rw [h3]; exact l3
          · rw [h3]; exact l4
          · intro h; exact hrec (by omega)
          · intro h; exact hzero (by omega)
      | Err f =>
        obtain ⟨hf, hn⟩ := herr f rfl
        subst hf
        apply (WP.spec_ok _).mpr
        refine ⟨a.val, ⟨hk, hlen, hdone, hrest, hrec, hzero⟩, Or.inr ⟨by simp, haL, ?_⟩⟩
        rw [hg]; exact hn
    · rename_i nlt
      have : ¬ a.val < accts.val.length := fun h => nlt (by simpa using h)
      apply (WP.spec_ok _).mpr
      exact ⟨a.val, ⟨hk, hlen, hdone, hrest, hrec, hzero⟩, Or.inl ⟨by simp, by omega⟩⟩
  · refine ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- A month's growth of every account. First the paying quotes are worked out
(`payingAt`); if one overflows nothing changes. Then the accounts grow one by one: on success
every account has its grown cash and its own units, and the result is what the taxable account
received; on a fault the accounts left are a prefix that has grown (`Grown`, with `k` accounts)
followed by the rest as it was, and the account `k` is the one that did not fit. -/
theorem grow_spec (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots quote : Array U64 2#usize) (rates : books.postings.Rates) :
    books.postings.grow accounts taxable lots quote rates ⦃ p =>
      (∀ got, p.1 = .Ok got → ∃ ps : Array U64 2#usize,
        (∀ i < 2, ∃ x, ps.val[i]? = some x ∧ payingAt rates quote i = some x.val) ∧
        Grown accounts.val taxable.val lots ps rates.interest.val p.2.val
          got.stock got.bond got.interest accounts.val.length) ∧
      (∀ f, p.1 = .Err f → f = .Range ∧
        ((p.2 = accounts ∧ ∃ i < 2, payingAt rates quote i = none) ∨
         ∃ ps : Array U64 2#usize, (∀ i < 2, ∃ x, ps.val[i]? = some x ∧ payingAt rates quote i = some x.val) ∧
           ∃ k i i1 i2, Grown accounts.val taxable.val lots ps rates.interest.val p.2.val i i1 i2 k ∧
             k < accounts.val.length ∧
             growAt accounts.val taxable.val lots ps rates.interest.val k = none)) ⦄ := by
  unfold books.postings.grow
  apply WP.spec_bind (grow_loop0_spec quote rates (Array.repeat 2#usize 0#u64))
  rintro ⟨rates1, paying1, fault⟩ ⟨hr, post⟩
  replace hr : rates1 = rates := hr
  subst hr
  rcases post with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · replace h1 : fault = none := h1
    subst h1
    apply WP.spec_bind (grow_loop1_spec accounts taxable lots rates1 paying1)
    rintro ⟨accts, fault1, i, i1, i2⟩ ⟨k, hg, hf⟩
    rcases hf with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
    · replace h3 : fault1 = none := h3
      subst h3
      apply (WP.spec_ok _).mpr
      refine ⟨?_, by simp⟩
      intro got hgot
      injection hgot with hgot
      subst hgot
      exact ⟨paying1, h2, by rw [← h4]; exact hg⟩
    · replace h3 : fault1 = some .Range := h3
      subst h3
      apply (WP.spec_ok _).mpr
      refine ⟨by simp, ?_⟩
      intro f hf
      injection hf with hf
      subst hf
      exact ⟨rfl, Or.inr ⟨paying1, h2, k, i, i1, i2, hg, h4, h5⟩⟩
  · replace h1 : fault = some .Range := h1
    subst h1
    apply (WP.spec_ok _).mpr
    refine ⟨by simp, ?_⟩
    intro f hf
    injection hf with hf
    subst hf
    exact ⟨rfl, Or.inl ⟨rfl, h2⟩⟩

/-- An account's cash after the month is its cash, its interest and each payout, all added,
when every part is there and every partial sum fits `u64`. -/
theorem growV_some {cash interest : ℕ} (_hc : cash ≤ top) (pays : List (Option ℕ)) {c e : ℕ} :
    growV cash interest pays = some (c, e) ↔ ∃ ys, partV cash interest = some e ∧
      List.Forall₂ (fun x y => x = some y) pays ys ∧ cash + e + ys.sum ≤ top ∧ c = cash + e + ys.sum := by
  unfold growV
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨e', he, c', hc', g, hg, rfl, rfl⟩
    have hs : c' = cash + e' ∧ cash + e' ≤ top := by
      simp only [sumV] at hc'
      split_ifs at hc' with fit
      · injection hc' with hc'; exact ⟨hc'.symm, fit⟩
    obtain ⟨ys, h1, h2, h3⟩ := (sumAllV_some (by omega) pays).mp hg
    exact ⟨ys, he, h1, by omega, by omega⟩
  · rintro ⟨ys, he, h1, h2, h3⟩
    refine ⟨e, he, cash + e, by simp [sumV]; omega, c, ?_, rfl, rfl⟩
    exact (sumAllV_some (by omega) pays).mpr ⟨ys, h1, h2, by omega⟩

/-- What account `j` becomes, taken apart: its interest, the payout of each sleeve's units
(the taxable account's units are the lots), and its new cash as the sum. -/
theorem growAt_parts {L : List books.postings.Account} {taxable : ℕ} {lots paying : Array U64 2#usize}
    {interest j c e : ℕ} (h : growAt L taxable lots paying interest j = some (c, e)) :
    ∃ acct p0 p1, L[j]? = some acct ∧ partV acct.cash.val interest = some e ∧
      payoutAt (if j = taxable then lots else acct.units) paying 0 = some p0 ∧
      payoutAt (if j = taxable then lots else acct.units) paying 1 = some p1 ∧
      c = acct.cash.val + e + p0 + p1 := by
  unfold growAt at h
  cases hl : L[j]? with
  | none => simp [hl] at h
  | some acct =>
    rw [hl] at h
    simp only at h
    have hc : acct.cash.val ≤ top := by rw [top_eq]; scalar_tac
    obtain ⟨ys, he, h1, h2, h3⟩ := (growV_some hc _).mp h
    cases h1 with
    | cons e0 t =>
      cases t with
      | cons e1 t' =>
        cases t' with
        | nil => 
          exact ⟨acct, _, _, rfl, he, e0, e1, by simp at h3; omega⟩

/-- Totals add when every entry grows by its own gain. -/
theorem sum_pointwise (n : ℕ) (A B G : List ℕ) (hA : A.length = n) (hB : B.length = n)
    (hG : G.length = n)
    (h : ∀ j < n, ∃ a b g, A[j]? = some a ∧ B[j]? = some b ∧ G[j]? = some g ∧ b = a + g) :
    B.sum = A.sum + G.sum := by
  induction A generalizing B G n with
  | nil =>
    subst hA
    simp at hB hG
    subst hB; subst hG; simp
  | cons a A ih =>
    subst hA
    match B, G, hB, hG with
    | b :: B', g :: G', hB, hG =>
      have h0 := h 0 (by simp)
      simp at h0
      obtain ⟨rfl, rfl⟩ := h0
      have := ih A.length B' G' rfl (by simpa using hB) (by simpa using hG) (by
        intro j hj
        simpa using h (j + 1) (by simpa using hj))
      simp [this]
      omega

/-- The month's growth, in plain terms. If it succeeds, there are the paying quotes `ps` (one
rounded product per sleeve), the accounts are the same in number and in units, each account's
cash is its cash plus its interest plus the payout of each sleeve's units, all the cash
paid out is added to the total (`gains` holds each account's), and the taxable account's
receipts are its stock payout, its bond payout and its interest (nothing if it is not among
the accounts). -/
theorem grow_laws (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots quote : Array U64 2#usize) (rates : books.postings.Rates) :
    books.postings.grow accounts taxable lots quote rates ⦃ p =>
      ∀ got, p.1 = .Ok got → ∃ ps : Array U64 2#usize,
        (∀ i < 2, ∃ x, ps.val[i]? = some x ∧ payingAt rates quote i = some x.val) ∧
        p.2.val.length = accounts.val.length ∧
        (∀ j < accounts.val.length, ∃ acct y e p0 p1, accounts.val[j]? = some acct ∧
          p.2.val[j]? = some y ∧ y.units = acct.units ∧
          partV acct.cash.val rates.interest.val = some e ∧
          payoutAt (if j = taxable.val then lots else acct.units) ps 0 = some p0 ∧
          payoutAt (if j = taxable.val then lots else acct.units) ps 1 = some p1 ∧
          y.cash.val = acct.cash.val + e + p0 + p1) ∧
        (∃ gains : List ℕ, gains.length = accounts.val.length ∧
          (∀ j < accounts.val.length, ∃ acct e p0 p1, accounts.val[j]? = some acct ∧
            partV acct.cash.val rates.interest.val = some e ∧
            payoutAt (if j = taxable.val then lots else acct.units) ps 0 = some p0 ∧
            payoutAt (if j = taxable.val then lots else acct.units) ps 1 = some p1 ∧
            gains[j]? = some (e + p0 + p1)) ∧
          (p.2.val.map (·.cash.val)).sum = (accounts.val.map (·.cash.val)).sum + gains.sum) ∧
        (taxable.val < accounts.val.length → ∃ acct, accounts.val[taxable.val]? = some acct ∧
          partV acct.cash.val rates.interest.val = some got.interest.val ∧
          payoutAt lots ps 0 = some got.stock.val ∧ payoutAt lots ps 1 = some got.bond.val) ∧
        (accounts.val.length ≤ taxable.val →
          got.stock.val = 0 ∧ got.bond.val = 0 ∧ got.interest.val = 0) ⦄ := by
  apply WP.spec_mono (grow_spec accounts taxable lots quote rates)
  rintro ⟨r, accts⟩ ⟨hok, -⟩ got hgot
  obtain ⟨ps, hps, hk, hlen, hdone, -, hrec, hzero⟩ := hok got hgot
  have parts : ∀ j < accounts.val.length, ∃ acct y e p0 p1 c, accounts.val[j]? = some acct ∧
      accts.val[j]? = some y ∧ y.units = acct.units ∧
      partV acct.cash.val rates.interest.val = some e ∧
      payoutAt (if j = taxable.val then lots else acct.units) ps 0 = some p0 ∧
      payoutAt (if j = taxable.val then lots else acct.units) ps 1 = some p1 ∧
      y.cash.val = acct.cash.val + e + p0 + p1 ∧
      growAt accounts.val taxable.val lots ps rates.interest.val j = some (c, e) ∧
      c = acct.cash.val + e + p0 + p1 := by
    intro j hj
    obtain ⟨c, e, acct, y, h1, h2, h3, h4, h5⟩ := hdone j hj
    obtain ⟨acct', p0, p1, h1', h6, h7, h8, h9⟩ := growAt_parts h2
    rw [h1] at h1'
    cases h1'
    exact ⟨acct, y, e, p0, p1, c, h1, h3, h4, h6, h7, h8, by omega, h2, h9⟩
  refine ⟨ps, hps, hlen, fun j hj => ?_, ?_, ?_, ?_⟩
  · obtain ⟨acct, y, e, p0, p1, c, h1, h2, h3, h4, h5, h6, h7, -⟩ := parts j hj
    exact ⟨acct, y, e, p0, p1, h1, h2, h3, h4, h5, h6, h7⟩
  · refine ⟨(List.range accounts.val.length).map fun j =>
      (((growAt accounts.val taxable.val lots ps rates.interest.val j).map Prod.fst).getD 0) -
        ((accounts.val[j]?.map (·.cash.val)).getD 0), by simp, ?_, ?_⟩
    · intro j hj
      obtain ⟨acct, y, e, p0, p1, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := parts j hj
      refine ⟨acct, e, p0, p1, h1, h4, h5, h6, ?_⟩
      have hA : accounts.val[j]'hj = acct :=
        Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans h1)
      simp [hj, h8, hA]
      omega
    · refine sum_pointwise accounts.val.length _ _ _ (by simp) (by simpa using hlen) (by simp) ?_
      intro j hj
      obtain ⟨acct, y, e, p0, p1, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := parts j hj
      have hA : accounts.val[j]'hj = acct :=
        Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans h1)
      refine ⟨acct.cash.val, y.cash.val, e + p0 + p1, by simp [h1], by simp [h2], ?_, by omega⟩
      simp [hj, h8, hA]
      omega
  · intro ht
    have := hrec (by omega)
    obtain ⟨c, e, h2, h3, h4, h5⟩ := this
    obtain ⟨acct, p0, p1, h1, h6, h7, h8, h9⟩ := growAt_parts h2
    simp only [ite_true] at h7 h8
    exact ⟨acct, h1, h5 ▸ h6, h3, h4⟩
  · intro ht
    exact hzero (by omega)

/-! ## 4. The review plan: its first half -/

private theorem hcast128 (x : U64) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  simp only [UScalar.hcast_val_eq]
  have : (x.val : ℤ) < 2 ^ 64 := by scalar_tac
  rw [Int.bmod_eq_of_le] <;> norm_num; omega

/-- The cash of account `j` above what it keeps (the taxable account keeps the floor). -/
def spareAt (floor taxable : ℕ) (j : ℕ) (acct : books.postings.Account) : ℕ :=
  acct.cash.val - if j = taxable then floor else 0

/-- The first loop of `review_plan` starts every account's plan as no stock exchange and
the cash above its floor swept into bonds. It fails exactly when some account's spare cash
does not fit `i64`; the plan then holds the accounts before it. -/
theorem review_plan_loop0_spec (accounts : alloc.vec.Vec books.postings.Account)
    (taxable : Usize) (floor : U64) :
    books.postings.review_plan_loop0 accounts taxable floor
        (alloc.vec.Vec.new (Array I64 2#usize)) 0#usize ⦃ p =>
      (p.2 = none ∧ p.1.val.length = accounts.val.length ∧
        ∀ j < accounts.val.length, ∃ acct arr, accounts.val[j]? = some acct ∧
          p.1.val[j]? = some arr ∧
          arr.val.map (·.val) = [0, (spareAt floor.val taxable.val j acct : ℤ)] ∧ (spareAt floor.val taxable.val j acct : ℤ) ≤ hi) ∨
      (p.2 = some .Range ∧ ∃ j < accounts.val.length, ∃ acct, accounts.val[j]? = some acct ∧
        hi < (spareAt floor.val taxable.val j acct : ℤ)) ⦄ := by
  unfold books.postings.review_plan_loop0
  apply loop.spec_decr_nat (measure := fun (x : alloc.vec.Vec (Array I64 2#usize) × Usize) =>
      accounts.val.length - x.2.val)
    (inv := fun (x : alloc.vec.Vec (Array I64 2#usize) × Usize) =>
      x.2.val ≤ accounts.val.length ∧ x.1.val.length = x.2.val ∧
        ∀ j < x.2.val, ∃ acct arr, accounts.val[j]? = some acct ∧ x.1.val[j]? = some arr ∧
          arr.val.map (·.val) = [0, (spareAt floor.val taxable.val j acct : ℤ)] ∧
          (spareAt floor.val taxable.val j acct : ℤ) ≤ hi)
  · rintro ⟨plan, a⟩ ⟨le, plen, done⟩
    replace le : a.val ≤ accounts.val.length := le
    replace plen : plan.val.length = a.val := plen
    simp only [books.postings.review_plan_loop0.body]
    split
    · rename_i lt
      have ha : a.val < accounts.val.length := by simpa using lt
      obtain ⟨acct, hacct⟩ : ∃ acct, accounts.val[a.val]? = some acct :=
        ⟨_, List.getElem?_eq_getElem ha⟩
      apply WP.spec_bind (Pₘ := fun k : U64 => k.val = if a.val = taxable.val then floor.val else 0)
      · split
        · rename_i e
          apply (WP.spec_ok _).mpr
          simp [e]
        · rename_i e
          have : a.val ≠ taxable.val := fun h => e (UScalar.eq_of_val_eq h)
          apply (WP.spec_ok _).mpr
          simp [this]
      intro keep hkeep
      simp only [alloc.vec.Vec.index_slice_index]
      step with alloc.vec.Vec.index_usize_spec accounts a ha as ⟨a1, ha1⟩
      have ha1' : a1 = acct := by rw [ha1]; simpa [List.getElem?_eq_getElem ha] using hacct
      rw [ha1']
      apply WP.spec_bind (Pₘ := fun sp : U64 => sp.val = spareAt floor.val taxable.val a.val acct)
      · split
        · rename_i gt
          step as ⟨sp, hsp⟩
          have : keep.val < acct.cash.val := by scalar_tac
          simp only [spareAt]; omega
        · rename_i gt
          apply (WP.spec_ok _).mpr
          have : ¬ keep.val < acct.cash.val := by scalar_tac
          simp only [spareAt]; simp; omega
      intro sp hsp
      simp only [lift, bind_ok]
      apply WP.spec_bind (narrow_spec (UScalar.hcast .I128 sp))
      rintro r ⟨hr, hf⟩
      have hv : (UScalar.hcast .I128 sp).val = (sp.val : ℤ) := hcast128 sp
      rw [hv, hsp] at hr
      cases r with
      | Ok v =>
        simp only [signed, narrowV] at hr
        split_ifs at hr with fit
        injection hr with hr
        simp only
        step with alloc.vec.Vec.push_spec plan (Array.make 2#usize [0#i64, v] (by simp)) (by scalar_tac) as ⟨plan1, hp1⟩
        step as ⟨a2, ha2⟩
        refine ⟨by scalar_tac, by simp [hp1, plen, ha2], ?_, by scalar_tac⟩
        intro j hj
        rcases Nat.lt_or_ge j a.val with lt' | ge'
        · obtain ⟨ac, arr, h1, h2, h3, h4⟩ := done j lt'
          exact ⟨ac, arr, h1, by rw [hp1]; simp [List.getElem?_append_left (by omega : j < plan.val.length), h2], h3, h4⟩
        · have : j = a.val := by omega
          subst this
          refine ⟨acct, Array.make 2#usize [0#i64, v] (by simp), hacct, ?_, ?_, fit.2⟩
          · rw [hp1]; simp [plen]
          · simp [Array.make, hr]
      | Err f =>
        simp only [signed, narrowV] at hr
        split_ifs at hr with fit
        have := hf f rfl
        subst this
        apply (WP.spec_ok _).mpr
        refine Or.inr ⟨by simp, a.val, ha, acct, hacct, ?_⟩
        by_contra hle
        exact fit ⟨by unfold lo; omega, by omega⟩
    · rename_i nlt
      have : a.val = accounts.val.length := by
        have : ¬ a.val < accounts.val.length := fun h => nlt (by simpa using h)
        omega
      apply (WP.spec_ok _).mpr
      refine Or.inl ⟨by simp, by simp only []; omega, ?_⟩
      intro j hj
      exact done j (by simpa [this] using hj)
  · exact ⟨by simp, by simp [alloc.vec.Vec.new], by simp⟩

end Merrillfront.Simulator.Ledger
