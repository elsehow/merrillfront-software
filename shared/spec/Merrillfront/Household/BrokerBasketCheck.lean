module

public import Merrillfront.Core.Extracted.Books

/-!
# The purchase check

The rule asks this of each fund it could buy, before it chooses. The check takes the
securities bought, the securities that are barred, the realized losses (a
security and a day number each), today and the window. When it accepts, no
security bought is barred, none had a loss realized in the window ending today,
and none is bought twice.

It never fails, whatever it is given. The caller supplies which securities are
barred, the loss days and the window.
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
