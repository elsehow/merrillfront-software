module

public import Merrillfront.Core.Extracted.Books

/-!
# The checks of an order review

The order review books the rule's own basket and then checks it. Two of its
checks are integer code that Aeneas translates, and each is proved here: when
it accepts, the property holds.

The sale check takes the units each lot holds, which security each lot is of,
the units that make one share, and the sales, each naming a lot and the units
sold from it. When it accepts, every sale names a lot and sells more than
nothing and no more than the lot holds, no lot is sold twice, so no lot is
sold beyond what it holds, and a sale that takes part of a share is of a
security all of whose lots are sold in full.

The purchase check takes the securities bought, the securities that are
barred, the realized losses (a security and a day number each), today and the
window. When it accepts, no security bought is barred, none had a loss
realized in the window ending today, and none is bought twice.

Neither check fails, whatever it is given. The caller supplies the conversion
of shares to units, which securities are barred, the loss days and the window.
-/

@[expose] public section

open Aeneas Aeneas.Std books.basket

namespace Merrillfront.BrokerCash.Native

private theorem exists_lt_succ {P : ℕ → Prop} {j : ℕ} :
    (∃ m, m < j + 1 ∧ P m) ↔ (∃ m, m < j ∧ P m) ∨ P j := by
  constructor
  · rintro ⟨m, hm, p⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
    · exact Or.inl ⟨m, h, p⟩
    · exact Or.inr p
  · rintro (⟨m, hm, p⟩ | p)
    · exact ⟨m, by omega, p⟩
    · exact ⟨j, by omega, p⟩

private theorem occurs_spec (xs : Slice Usize) (x e : Usize) (h : e.val ≤ xs.val.length) :
    occurs xs x e ⦃ r => (r = true ↔ ∃ m, m < e.val ∧ xs.val[m]? = some x) ⦄ := by
  unfold occurs occurs_loop
  apply loop.spec_decr_nat (measure := fun (_, j) => e.val - j.val)
    (inv := fun (found, j) => j.val ≤ e.val ∧
      (found = true ↔ ∃ m, m < j.val ∧ xs.val[m]? = some x))
  · rintro ⟨found, j⟩ ⟨le, iff⟩
    simp only
    simp only [occurs_loop.body]
    split
    · have lt : j.val < xs.val.length := by scalar_tac
      step with Slice.index_usize_spec xs j lt as ⟨y, hy⟩
      have hy' : xs.val[j.val]? = some y := by simp [hy]
      split
      · rename_i eq
        simp only [bind_ok]
        step as ⟨k, hk⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk]
        simp only [true_iff]
        exact ⟨j.val, by omega, by rw [hy', eq]⟩
      · rename_i ne
        simp only [bind_ok]
        step as ⟨k, hk⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk, iff, exists_lt_succ]
        constructor
        · intro hf; exact Or.inl hf
        · rintro (hf | hf)
          · exact hf
          · exfalso
            rw [hy'] at hf
            exact ne (by cases hf; rfl)
    · have : j.val = e.val := by scalar_tac
      simp [this] at iff
      simpa [this] using iff
  · simp

private theorem exists_idx_iff {α : Type} (l : List α) (P : α → Prop) :
    (∃ m, m < l.length ∧ ∃ t, l[m]? = some t ∧ P t) ↔ ∃ t ∈ l, P t := by
  constructor
  · rintro ⟨m, _, t, h, p⟩
    exact ⟨t, List.mem_of_getElem? h, p⟩
  · rintro ⟨t, ht, p⟩
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp ht
    exact ⟨m, (List.getElem?_eq_some_iff.mp hm).1, t, hm, p⟩

private theorem exists_idx_succ {α : Type} {l : List α} {j : ℕ} {s : α} (h : l[j]? = some s)
    (Q : α → Prop) :
    (∃ m, m < j + 1 ∧ ∃ t, l[m]? = some t ∧ Q t) ↔
      (∃ m, m < j ∧ ∃ t, l[m]? = some t ∧ Q t) ∨ Q s := by
  rw [exists_lt_succ]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨t, ht, q⟩
    rw [h] at ht
    cases ht
    exact q
  · intro q
    exact ⟨s, h, q⟩

/-- A sale among the first `e` names the lot. -/
private theorem named_before_spec (sales : Slice Sold) (lot e : Usize)
    (h : e.val ≤ sales.val.length) :
    named_before sales lot e ⦃ r => (r = true ↔
      ∃ m, m < e.val ∧ ∃ s, sales.val[m]? = some s ∧ s.lot.val = lot.val) ⦄ := by
  unfold named_before named_before_loop
  apply loop.spec_decr_nat (measure := fun (_, j) => e.val - j.val)
    (inv := fun (found, j) => j.val ≤ e.val ∧
      (found = true ↔ ∃ m, m < j.val ∧ ∃ s, sales.val[m]? = some s ∧ s.lot.val = lot.val))
  · rintro ⟨found, j⟩ ⟨le, iff⟩
    simp only
    simp only [named_before_loop.body]
    split
    · have lt : j.val < sales.val.length := by scalar_tac
      step with Slice.index_usize_spec sales j lt as ⟨y, hy⟩
      have hy' : sales.val[j.val]? = some y := by simp [hy]
      split
      · rename_i eq
        simp only [bind_ok]
        step as ⟨k, hk⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk]
        simp only [true_iff]
        exact ⟨j.val, by omega, y, hy', by rw [eq]⟩
      · rename_i ne
        simp only [bind_ok]
        step as ⟨k, hk⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk, iff, exists_idx_succ hy']
        constructor
        · intro hf; exact Or.inl hf
        · rintro (hf | hf)
          · exact hf
          · exact absurd (UScalar.eq_of_val_eq hf) ne
    · have : j.val = e.val := by scalar_tac
      simpa [this] using iff
  · simp

/-- Some sale names lot `k` and sells all of `held`. -/
private theorem sold_in_full_spec (sales : Slice Sold) (k : Usize) (held : U64) :
    sold_in_full sales k held ⦃ r => (r = true ↔
      ∃ t ∈ sales.val, t.lot.val = k.val ∧ t.units.val = held.val) ⦄ := by
  unfold sold_in_full sold_in_full_loop
  apply loop.spec_decr_nat (measure := fun (_, j) => sales.val.length - j.val)
    (inv := fun (found, j) => j.val ≤ sales.val.length ∧
      (found = true ↔ ∃ m, m < j.val ∧ ∃ s, sales.val[m]? = some s ∧
        (s.lot.val = k.val ∧ s.units.val = held.val)))
  · rintro ⟨found, j⟩ ⟨le, iff⟩
    simp only
    simp only [sold_in_full_loop.body]
    split
    · have lt : j.val < sales.val.length := by scalar_tac
      step with Slice.index_usize_spec sales j lt as ⟨y, hy⟩
      have hy' : sales.val[j.val]? = some y := by simp [hy]
      split
      · rename_i e1
        split
        · rename_i e2
          simp only [bind_ok]
          step as ⟨i, hi⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hi]
          simp only [true_iff]
          exact ⟨j.val, by omega, y, hy', by rw [e1, e2]; exact ⟨rfl, rfl⟩⟩
        · rename_i e2
          simp only [bind_ok]
          step as ⟨i, hi⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hi, iff, exists_idx_succ hy']
          constructor
          · intro hf; exact Or.inl hf
          · rintro (hf | hf)
            · exact hf
            · exact absurd (UScalar.eq_of_val_eq hf.2) e2
      · rename_i e1
        simp only [bind_ok]
        step as ⟨i, hi⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi, iff, exists_idx_succ hy']
        constructor
        · intro hf; exact Or.inl hf
        · rintro (hf | hf)
          · exact hf
          · exact absurd (UScalar.eq_of_val_eq hf.1) e1
    · have : j.val = sales.val.length := by scalar_tac
      rw [this] at iff
      simp only [WP.spec_ok]
      exact iff.trans (exists_idx_iff sales.val
        (fun s => s.lot.val = k.val ∧ s.units.val = held.val))
  · simp

/-- The first sale that sells part of a share of a lot of `security`, or the
number of sales when there is none. -/
private theorem first_partial_spec (sales : Slice Sold) (of : Slice Usize) (unit : U64)
    (security : Usize) (hl : ∀ t ∈ sales.val, t.lot.val < of.val.length) (hu : unit.val ≠ 0) :
    first_partial sales of unit security ⦃ r => r.val ≤ sales.val.length ∧
      (r.val < sales.val.length → ∃ t, sales.val[r.val]? = some t ∧
        of.val[t.lot.val]? = some security ∧ t.units.val % unit.val ≠ 0) ∧
      (∀ m, m < r.val → ∀ t, sales.val[m]? = some t →
        ¬ (of.val[t.lot.val]? = some security ∧ t.units.val % unit.val ≠ 0)) ⦄ := by
  unfold first_partial first_partial_loop
  apply loop.spec_decr_nat (measure := fun j => sales.val.length - j.val)
    (inv := fun j => j.val ≤ sales.val.length ∧ ∀ m, m < j.val → ∀ t, sales.val[m]? = some t →
      ¬ (of.val[t.lot.val]? = some security ∧ t.units.val % unit.val ≠ 0))
  · rintro j ⟨le, none⟩
    simp only [first_partial_loop.body]
    split
    · have lt : j.val < sales.val.length := by scalar_tac
      step with Slice.index_usize_spec sales j lt as ⟨y, hy⟩
      have hy' : sales.val[j.val]? = some y := by simp [hy]
      have hyl : y.lot.val < of.val.length := hl y (List.mem_of_getElem? hy')
      step with Slice.index_usize_spec of y.lot hyl as ⟨z, hz⟩
      have hz' : of.val[y.lot.val]? = some z := by simp [hz]
      split
      · rename_i e1
        step with U64.rem_spec y.units hu as ⟨r, hr⟩
        split
        · rename_i e2
          have nz : r ≠ 0#u64 := by simpa using e2
          simp only [WP.spec_ok]
          refine ⟨by scalar_tac, fun _ => ⟨y, hy', ?_, ?_⟩, none⟩
          · rw [hz', e1]
          · intro h0
            apply nz
            apply UScalar.eq_of_val_eq
            rw [hr]
            simpa using h0
        · rename_i e2
          have : r.val = 0 := by simpa using e2
          step as ⟨k, hk⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          intro m hm t ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [hk] at hm; exact hm) with h | h
          · exact none m h t ht
          · subst h
            rw [hy'] at ht
            cases ht
            rintro ⟨_, h2⟩
            apply h2
            rw [← hr]
            exact this
      · rename_i e1
        step as ⟨k, hk⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro m hm t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [hk] at hm; exact hm) with h | h
        · exact none m h t ht
        · subst h
          rw [hy'] at ht
          cases ht
          rintro ⟨h1, _⟩
          rw [hz'] at h1
          cases h1
          exact e1 rfl
    · have : j.val = sales.val.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨by scalar_tac, by scalar_tac, ?_⟩
      intro m hm t ht
      exact none m (by scalar_tac) t ht
  · exact ⟨by scalar_tac, fun m hm => by simp at hm⟩

/-- Some loss on `security` was realized on a day within the window ending
today, or on today. -/
private theorem lost_within_spec (losses : Slice Loss) (security : Usize) (today window : U64) :
    lost_within losses security today window ⦃ r => (r = true ↔
      ∃ t ∈ losses.val, t.security.val = security.val ∧ t.day.val ≤ today.val ∧
        today.val - t.day.val ≤ window.val) ⦄ := by
  unfold lost_within lost_within_loop
  apply loop.spec_decr_nat (measure := fun (_, j) => losses.val.length - j.val)
    (inv := fun (found, j) => j.val ≤ losses.val.length ∧
      (found = true ↔ ∃ m, m < j.val ∧ ∃ s, losses.val[m]? = some s ∧
        (s.security.val = security.val ∧ s.day.val ≤ today.val ∧
          today.val - s.day.val ≤ window.val)))
  · rintro ⟨found, j⟩ ⟨le, iff⟩
    simp only
    simp only [lost_within_loop.body]
    split
    · have lt : j.val < losses.val.length := by scalar_tac
      step with Slice.index_usize_spec losses j lt as ⟨y, hy⟩
      have hy' : losses.val[j.val]? = some y := by simp [hy]
      split
      · rename_i e1
        split
        · rename_i e2
          have le2 : y.day.val ≤ today.val := by scalar_tac
          step with U64.sub_spec le2 as ⟨d, hd, _⟩
          split
          · rename_i e3
            simp only [bind_ok]
            step as ⟨i, hi⟩
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            rw [hi]
            simp only [true_iff]
            refine ⟨j.val, by omega, y, hy', by rw [e1], le2, ?_⟩
            have : d.val ≤ window.val := by scalar_tac
            omega
          · rename_i e3
            simp only [bind_ok]
            step as ⟨i, hi⟩
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            rw [hi, iff, exists_idx_succ hy']
            constructor
            · intro hf; exact Or.inl hf
            · rintro (hf | hf)
              · exact hf
              · exfalso
                have : ¬ d.val ≤ window.val := by scalar_tac
                omega
        · rename_i e2
          simp only [bind_ok]
          step as ⟨i, hi⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hi, iff, exists_idx_succ hy']
          constructor
          · intro hf; exact Or.inl hf
          · rintro (hf | hf)
            · exact hf
            · exfalso
              have : ¬ y.day.val ≤ today.val := by scalar_tac
              omega
      · rename_i e1
        simp only [bind_ok]
        step as ⟨i, hi⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi, iff, exists_idx_succ hy']
        constructor
        · intro hf; exact Or.inl hf
        · rintro (hf | hf)
          · exact hf
          · exact absurd (UScalar.eq_of_val_eq hf.1) e1
    · have : j.val = losses.val.length := by scalar_tac
      rw [this] at iff
      simp only [WP.spec_ok]
      exact iff.trans (exists_idx_iff losses.val
        (fun s => s.security.val = security.val ∧ s.day.val ≤ today.val ∧
          today.val - s.day.val ≤ window.val))
  · simp

/-- What the sale check promises when it accepts. -/
private def Admitted (held : Slice U64) (of : Slice Usize) (unit : U64) (sales : Slice Sold) :
    Prop :=
  (∀ s ∈ sales.val, ∃ x : U64, held.val[s.lot.val]? = some x ∧ 0 < s.units.val ∧
    s.units.val ≤ x.val) ∧
  (∀ (i j : ℕ) (s t : Sold), sales.val[i]? = some s → sales.val[j]? = some t → i ≠ j →
    s.lot.val ≠ t.lot.val) ∧
  (∀ s ∈ sales.val, s.units.val % unit.val = 0 ∨
    ∀ k, k < held.val.length → of.val[k]? = of.val[s.lot.val]? →
      ∃ t ∈ sales.val, t.lot.val = k ∧ held.val[k]? = some t.units)

/-- Over the lots, one at a time: every lot of the security of a sale that takes
part of a share is sold in full, or the least such sale is the one found. -/
private theorem partial_loop_spec (held : Slice U64) (of : Slice Usize) (unit : U64)
    (sales : Slice Sold) (hlen : of.val.length = held.val.length)
    (hl : ∀ t ∈ sales.val, t.lot.val < of.val.length) (hu : unit.val ≠ 0)
    (first : Usize) (hf : first.val = sales.val.length) :
    check_sales_loop0_loop0 held of unit sales first 0#usize ⦃ r =>
      r.val ≤ sales.val.length ∧ (r.val = sales.val.length → ∀ k y, k < held.val.length →
        of.val[k]? = some y →
        (∃ t ∈ sales.val, t.lot.val = k ∧ held.val[k]? = some t.units) ∨
        ∀ t ∈ sales.val, ¬ (of.val[t.lot.val]? = some y ∧ t.units.val % unit.val ≠ 0)) ⦄ := by
  unfold check_sales_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (_, k) => held.val.length - k.val)
    (inv := fun (first, k) => k.val ≤ held.val.length ∧ first.val ≤ sales.val.length ∧
      (first.val = sales.val.length → ∀ k' y, k' < k.val → of.val[k']? = some y →
        (∃ t ∈ sales.val, t.lot.val = k' ∧ held.val[k']? = some t.units) ∨
        ∀ t ∈ sales.val, ¬ (of.val[t.lot.val]? = some y ∧ t.units.val % unit.val ≠ 0)))
  · rintro ⟨first, k⟩ ⟨le, lef, good⟩
    simp only
    simp only [check_sales_loop0_loop0.body]
    split
    · have lt : k.val < held.val.length := by scalar_tac
      step with Slice.index_usize_spec held k lt as ⟨x, hx⟩
      have hx' : held.val[k.val]? = some x := by simp [hx]
      apply WP.spec_bind (sold_in_full_spec sales k x)
      intro b hb
      split
      · rename_i eb
        have full := hb.mp eb
        simp only [bind_ok]
        step as ⟨k1, hk1⟩
        refine ⟨by scalar_tac, lef, ?_, by scalar_tac⟩
        intro heq k' y hk' hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [hk1] at hk'; exact hk') with h | h
        · exact good heq k' y h hy
        · subst h
          obtain ⟨t, ht, h1, h2⟩ := full
          exact Or.inl ⟨t, ht, h1, by rw [hx', UScalar.eq_of_val_eq h2]⟩
      · rename_i eb
        have lt2 : k.val < of.val.length := by omega
        step with Slice.index_usize_spec of k lt2 as ⟨z, hz⟩
        have hz' : of.val[k.val]? = some z := by simp [hz]
        apply WP.spec_bind (first_partial_spec sales of unit z hl hu)
        intro j hj
        split
        · rename_i ej
          simp only [bind_ok]
          step as ⟨k1, hk1⟩
          refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
          intro heq
          scalar_tac
        · rename_i ej
          simp only [bind_ok]
          step as ⟨k1, hk1⟩
          refine ⟨by scalar_tac, lef, ?_, by scalar_tac⟩
          intro heq k' y hk' hy
          rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [hk1] at hk'; exact hk') with h | h
          · exact good heq k' y h hy
          · subst h
            have jn : j.val = sales.val.length := by scalar_tac
            right
            intro t ht
            obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp ht
            have yz : y = z := by rw [hz'] at hy; cases hy; rfl
            subst yz
            exact hj.2.2 m (by have := (List.getElem?_eq_some_iff.mp hm).1; omega) t hm
    · have : k.val = held.val.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨lef, ?_⟩
      intro heq k' y hk' hy
      exact good heq k' y (by omega) hy
  · refine ⟨by simp, by scalar_tac, ?_⟩
    intro _ k' y hk'
    simp at hk'

/-- The sales, one at a time. -/
private theorem sales_loop_spec (held : Slice U64) (of : Slice Usize) (unit : U64)
    (sales : Slice Sold) (hlen : of.val.length = held.val.length) (hu : unit.val ≠ 0) :
    check_sales_loop0 held of unit sales 0#usize ⦃ r =>
      r.1.val = 0 → Admitted held of unit sales ⦄ := by
  unfold check_sales_loop0
  apply loop.spec_decr_nat (measure := fun i => sales.val.length - i.val)
    (inv := fun i => i.val ≤ sales.val.length ∧
      (∀ m, m < i.val → ∀ s, sales.val[m]? = some s → ∃ x : U64,
        held.val[s.lot.val]? = some x ∧ 0 < s.units.val ∧ s.units.val ≤ x.val) ∧
      (∀ m m' s t, m' < m → m < i.val → sales.val[m]? = some s → sales.val[m']? = some t →
        t.lot.val ≠ s.lot.val))
  · rintro i ⟨le, fits, apart⟩
    simp only [check_sales_loop0.body]
    split
    · have lt : i.val < sales.val.length := by scalar_tac
      step with Slice.index_usize_spec sales i lt as ⟨s, hs⟩
      have hs' : sales.val[i.val]? = some s := by simp [hs]
      split
      · simp
      · rename_i inside
        have inside' : s.lot.val < held.val.length := by scalar_tac
        apply WP.spec_bind (named_before_spec sales s.lot i (by scalar_tac))
        intro b hb
        split
        · simp
        · rename_i fresh
          have fresh' : ¬ ∃ m, m < i.val ∧ ∃ t, sales.val[m]? = some t ∧ t.lot.val = s.lot.val :=
            fun h => fresh (hb.mpr h)
          split
          · simp
          · rename_i nz
            step with Slice.index_usize_spec held s.lot inside' as ⟨x, hx⟩
            have hx' : held.val[s.lot.val]? = some x := by simp [hx]
            split
            · simp
            · rename_i within
              step as ⟨k, hk⟩
              refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
              · intro m hm s' hs''
                rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [hk] at hm; exact hm) with h | h
                · exact fits m h s' hs''
                · subst h
                  rw [hs'] at hs''
                  cases hs''
                  exact ⟨x, hx', by scalar_tac, by scalar_tac⟩
              · intro m m' s' t hm' hm hs'' ht
                rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [hk] at hm; exact hm) with h | h
                · exact apart m m' s' t hm' h hs'' ht
                · subst h
                  rw [hs'] at hs''
                  cases hs''
                  intro heq
                  exact fresh' ⟨m', hm', t, ht, heq⟩
    · have hn : i.val = sales.val.length := by scalar_tac
      have hl : ∀ t ∈ sales.val, t.lot.val < of.val.length := by
        intro t ht
        obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp ht
        obtain ⟨x, hx, _⟩ := fits m (by have := (List.getElem?_eq_some_iff.mp hm).1; omega) t hm
        have := (List.getElem?_eq_some_iff.mp hx).1
        omega
      apply WP.spec_bind (partial_loop_spec held of unit sales hlen hl hu (Slice.len sales)
        (by simp))
      intro f hf
      split
      · simp
      · rename_i big
        have fn : f.val = sales.val.length := by scalar_tac
        simp only [WP.spec_ok]
        intro _
        refine ⟨?_, ?_, ?_⟩
        · intro t ht
          obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp ht
          exact fits m (by have := (List.getElem?_eq_some_iff.mp hm).1; omega) t hm
        · intro a b s t hs ht ne
          have ha := (List.getElem?_eq_some_iff.mp hs).1
          have hb := (List.getElem?_eq_some_iff.mp ht).1
          rcases Nat.lt_or_gt_of_ne ne with h | h
          · exact apart b a t s h (by omega) ht hs
          · exact fun e => apart a b s t h (by omega) hs ht e.symm
        · intro t ht
          by_cases hmod : t.units.val % unit.val = 0
          · exact Or.inl hmod
          · right
            intro k hk hk'
            obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp ht
            obtain ⟨x, hx, _⟩ := fits m (by have := (List.getElem?_eq_some_iff.mp hm).1; omega) t hm
            have hin : t.lot.val < of.val.length := hl t ht
            obtain ⟨y, hy⟩ : ∃ y, of.val[t.lot.val]? = some y :=
              ⟨_, List.getElem?_eq_getElem hin⟩
            rw [hy] at hk'
            rcases hf.2 fn k y hk hk' with full | nopart
            · exact full
            · exact absurd ⟨hy, hmod⟩ (nopart t ht)
  · refine ⟨by scalar_tac, ?_, ?_⟩
    · intro m hm
      simp at hm
    · intro m m' s t _ hm
      simp at hm

/-- The sale check never fails. When it accepts (reason 0): every sale names a lot
and sells more than nothing and no more than the lot holds; no two sales name the
same lot; and a sale that does not sell a whole number of shares is of a security
all of whose lots are sold in full. -/
theorem check_sales_spec (held : Slice U64) (of : Slice Usize) (unit : U64)
    (sales : Slice Sold) :
    check_sales held of unit sales ⦃ r => r.1.val = 0 →
      (∀ s ∈ sales.val, ∃ x : U64, held.val[s.lot.val]? = some x ∧ 0 < s.units.val ∧
        s.units.val ≤ x.val) ∧
      (∀ (i j : ℕ) (s t : Sold), sales.val[i]? = some s → sales.val[j]? = some t → i ≠ j →
        s.lot.val ≠ t.lot.val) ∧
      (∀ s ∈ sales.val, s.units.val % unit.val = 0 ∨
        ∀ k, k < held.val.length → of.val[k]? = of.val[s.lot.val]? →
          ∃ t ∈ sales.val, t.lot.val = k ∧ held.val[k]? = some t.units) ⦄ := by
  unfold check_sales
  simp only
  split
  · simp
  · rename_i same
    split
    · simp
    · rename_i nonzero
      have hlen : of.val.length = held.val.length := by
        simp only [Slice.len] at same
        scalar_tac
      have hu : unit.val ≠ 0 := by scalar_tac
      exact WP.spec_mono (sales_loop_spec held of unit sales hlen hu) (fun r h => h)

private theorem sum_le {L : List Sold} (k x : ℕ)
    (apart : L.Pairwise (fun a b => a.lot.val ≠ b.lot.val))
    (fits : ∀ s ∈ L, s.lot.val = k → s.units.val ≤ x) :
    (L.map (fun s => if s.lot.val = k then s.units.val else 0)).sum ≤ x := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at apart
    obtain ⟨pa, pr⟩ := apart
    simp only [List.map_cons, List.sum_cons]
    by_cases h : a.lot.val = k
    · have none : (rest.map (fun s => if s.lot.val = k then s.units.val else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
        have := pa s hs
        simp only [ite_eq_right_iff]
        intro e
        exact absurd (h.trans e.symm) this
      have this : (if a.lot.val = k then a.units.val else 0) = a.units.val := by simp [h]
      rw [none, this, Nat.add_zero]
      exact fits a (by simp) h
    · have this : (if a.lot.val = k then a.units.val else 0) = 0 := by simp [h]
      rw [this, Nat.zero_add]
      exact ih pr (fun s hs => fits s (List.mem_cons_of_mem _ hs))

/-- When the sale check accepts, the units sold from each lot, added over the sales
that name it, are at most what the lot holds. -/
theorem sold_le_held (held : Slice U64) (of : Slice Usize) (unit : U64)
    (sales : Slice Sold) :
    check_sales held of unit sales ⦃ r => r.1.val = 0 → ∀ (k : ℕ) (x : U64),
      held.val[k]? = some x →
      (sales.val.map (fun s => if s.lot.val = k then s.units.val else 0)).sum ≤ x.val ⦄ := by
  apply WP.spec_mono (check_sales_spec held of unit sales)
  intro r h zero k x hx
  obtain ⟨fits, apart, _⟩ := h zero
  apply sum_le
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact apart i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) (by omega)
  · intro s hs e
    obtain ⟨y, hy, _, le⟩ := fits s hs
    rw [e, hx] at hy
    cases hy
    exact le

/-- The purchases, one at a time. -/
private theorem buys_loop_spec (bought barred : Slice Usize) (losses : Slice Loss)
    (today window : U64) :
    check_buys_loop bought barred losses today window 0#usize ⦃ r => r.1.val = 0 →
      (∀ s ∈ bought.val, s ∉ barred.val) ∧
      (∀ l ∈ losses.val, ∀ s ∈ bought.val, l.security.val = s.val →
        ¬ (l.day.val ≤ today.val ∧ today.val - l.day.val ≤ window.val)) ∧
      (∀ (i j : ℕ) (s t : Usize), bought.val[i]? = some s → bought.val[j]? = some t → i ≠ j →
        s.val ≠ t.val) ⦄ := by
  unfold check_buys_loop
  apply loop.spec_decr_nat (measure := fun i => bought.val.length - i.val)
    (inv := fun i => i.val ≤ bought.val.length ∧
      ∀ m, m < i.val → ∀ s, bought.val[m]? = some s →
        s ∉ barred.val ∧
        (∀ l ∈ losses.val, l.security.val = s.val →
          ¬ (l.day.val ≤ today.val ∧ today.val - l.day.val ≤ window.val)) ∧
        ∀ m', m' < m → ∀ t, bought.val[m']? = some t → t.val ≠ s.val)
  · rintro i ⟨le, ok⟩
    simp only [check_buys_loop.body]
    split
    · have lt : i.val < bought.val.length := by scalar_tac
      step with Slice.index_usize_spec bought i lt as ⟨s, hs⟩
      have hs' : bought.val[i.val]? = some s := by simp [hs]
      apply WP.spec_bind (occurs_spec barred s (Slice.len barred) (by simp))
      intro b hb
      split
      · simp
      · rename_i notbarred
        apply WP.spec_bind (lost_within_spec losses s today window)
        intro b1 hb1
        split
        · simp
        · rename_i notlost
          apply WP.spec_bind (occurs_spec bought s i (by scalar_tac))
          intro b2 hb2
          split
          · simp
          · rename_i notrepeat
            step as ⟨k, hk⟩
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            intro m hm s' hs''
            rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [hk] at hm; exact hm) with h | h
            · exact ok m h s' hs''
            · subst h
              rw [hs'] at hs''
              cases hs''
              refine ⟨?_, ?_, ?_⟩
              · intro mem
                apply notbarred
                rw [hb]
                obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp mem
                exact ⟨m, by simpa using (List.getElem?_eq_some_iff.mp hm).1, hm⟩
              · intro l hl e w
                apply notlost
                rw [hb1]
                exact ⟨l, hl, e, w⟩
              · intro m' hm' t ht e
                apply notrepeat
                rw [hb2]
                exact ⟨m', hm', by rw [ht, UScalar.eq_of_val_eq e]⟩
    · have : i.val = bought.val.length := by scalar_tac
      simp only [WP.spec_ok]
      intro _
      refine ⟨?_, ?_, ?_⟩
      · intro s hs
        obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hs
        exact (ok m (by have := (List.getElem?_eq_some_iff.mp hm).1; omega) s hm).1
      · intro l hl s hs
        obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hs
        exact (ok m (by have := (List.getElem?_eq_some_iff.mp hm).1; omega) s hm).2.1 l hl
      · intro a b s t hs ht ne
        have ha := (List.getElem?_eq_some_iff.mp hs).1
        have hb := (List.getElem?_eq_some_iff.mp ht).1
        rcases Nat.lt_or_gt_of_ne ne with h | h
        · exact fun e => (ok b (by omega) t ht).2.2 a h s hs e
        · exact fun e => (ok a (by omega) s hs).2.2 b h t ht e.symm
  · exact ⟨by scalar_tac, fun m hm => by simp at hm⟩

/-- The purchase check never fails. When it accepts (reason 0): no security bought
is barred; no loss on a security bought was realized on a day `d` with `d ≤ today`
and `today - d ≤ window`; and no security is bought twice. -/
theorem check_buys_spec (bought barred : Slice Usize) (losses : Slice Loss)
    (today window : U64) :
    check_buys bought barred losses today window ⦃ r => r.1.val = 0 →
      (∀ s ∈ bought.val, s ∉ barred.val) ∧
      (∀ l ∈ losses.val, ∀ s ∈ bought.val, l.security.val = s.val →
        ¬ (l.day.val ≤ today.val ∧ today.val - l.day.val ≤ window.val)) ∧
      (∀ (i j : ℕ) (s t : Usize), bought.val[i]? = some s → bought.val[j]? = some t → i ≠ j →
        s.val ≠ t.val) ⦄ := by
  unfold check_buys
  exact buys_loop_spec bought barred losses today window

end Merrillfront.BrokerCash.Native
