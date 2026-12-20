module

public import Merrillfront.Simulator.Ledger.Lots

/-!
# Putting the tickets back in the sale order

`pass` changes the keys of the tickets it steps up, then re-sorts the list by insertion. The sort
returns the same tickets, in the order the invariant needs, whenever the tickets entered at distinct
places (so the order is total).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks

/-- Some ticket, for the slice lemmas that want a default. -/
instance : Inhabited (books.lots.Ticket books.lots.Scheduling) :=
  ⟨{ holding := 0#usize, slot := 0#usize, pool := 0#usize,
     metadata := { cost := 0#u64, day := 0#u64, entered := 0#u64 } }⟩

/-- A later ticket sells before an earlier one: `TicketsSorted` is `Pairwise Before`. -/
def Before (t u : books.lots.Ticket books.lots.Scheduling) : Prop :=
  SellsBefore (lotKeyOf u.metadata) (lotKeyOf t.metadata)

theorem before_trans {a b c : books.lots.Ticket books.lots.Scheduling} (h : Before a b) (h' : Before b c) :
    Before a c := sellsBefore_trans h' h

theorem before_total {a b : books.lots.Ticket books.lots.Scheduling}
    (h : a.metadata.entered.val ≠ b.metadata.entered.val) : Before a b ∨ Before b a := by
  have : (lotKeyOf a.metadata).entered ≠ (lotKeyOf b.metadata).entered := fun e =>
    h (by simpa [lotKeyOf] using congrArg (·.val) e)
  rcases sellsBefore_total this with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inr h1
  · exact Or.inl h1

theorem swap_eq {α : Type} [Inhabited α] (A R : List α) (a x : α) (s : List α)
    (len : s.length = (A ++ a :: x :: R).length) (h1 : s[A.length]! = x) (h2 : s[A.length + 1]! = a)
    (h3 : ∀ k, k ≠ A.length → k ≠ A.length + 1 → s[k]! = (A ++ a :: x :: R)[k]!) :
    s = A ++ x :: a :: R := by
  apply List.ext_getElem (by simpa using len)
  intro k hk hk'
  have hs : k < s.length := hk
  have hl : k < (A ++ a :: x :: R).length := len ▸ hs
  rw [← getElem!_pos s k hs]
  by_cases e1 : k = A.length
  · subst e1
    rw [h1]; simp
  · by_cases e2 : k = A.length + 1
    · subst e2
      rw [h2]
      simp
    · rw [h3 k e1 e2, getElem!_pos _ k hl]
      rcases Nat.lt_or_gt_of_ne e1 with lt | gt
      · simp [List.getElem_append_left lt]
      · have gt2 : A.length + 2 ≤ k := by omega
        simp only [List.getElem_append_right (by omega : A.length ≤ k)]
        obtain ⟨m, rfl⟩ : ∃ m, k = A.length + 2 + m := ⟨k - (A.length + 2), by omega⟩
        simp [show A.length + 2 + m - A.length = m + 2 by omega]

theorem sort_finish {l0 list : List (books.lots.Ticket books.lots.Scheduling)} {n : ℕ}
    {A B : List (books.lots.Ticket books.lots.Scheduling)} {t : books.lots.Ticket books.lots.Scheduling}
    (eq : list = A ++ t :: B ++ l0.drop n) (len : A.length + 1 + B.length = n) (perm : list.Perm l0)
    (sorted : (A ++ t :: B).Pairwise Before) :
    list.Perm l0 ∧ (list.take n).Pairwise Before ∧ list.drop n = l0.drop n := by
  have l1 : (A ++ t :: B).length = n := by simp; omega
  rw [eq]
  refine ⟨eq ▸ perm, ?_, ?_⟩
  · rw [List.take_left' l1]; exact sorted
  · rw [List.drop_left' l1]

/-- The inner loop of the insertion sort: the ticket at `i` moves down past every ticket that sells
before it. -/
theorem sort_inner_spec (l0 : List (books.lots.Ticket books.lots.Scheduling))
    (nodup : (l0.map (·.metadata.entered.val)).Nodup)
    (list : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling)) (i : Usize)
    (hi : i.val < l0.length) (start : list.val = l0) (pref : (l0.take i.val).Pairwise Before) :
    books.lots.sort_lots_loop0_loop0 list i ⦃ out =>
      out.val.Perm l0 ∧ (out.val.take (i.val + 1)).Pairwise Before ∧
        out.val.drop (i.val + 1) = l0.drop (i.val + 1) ⦄ := by
  unfold books.lots.sort_lots_loop0_loop0
  have decomp : l0 = l0.take i.val ++ l0[i.val] :: [] ++ l0.drop (i.val + 1) := by
    simp [List.take_append_drop]
  apply loop.spec_decr_nat (measure := fun (x : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) × Usize) => x.2.val)
    (inv := fun (x : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) × Usize) =>
      ∃ (A : List _) (t : books.lots.Ticket books.lots.Scheduling) (B : List _),
        x.1.val = A ++ t :: B ++ l0.drop (i.val + 1) ∧ A.length = x.2.val ∧
        A.length + 1 + B.length = i.val + 1 ∧ x.1.val.Perm l0 ∧ A.Pairwise Before ∧ B.Pairwise Before ∧
        (∀ a ∈ A, ∀ b ∈ B, Before a b) ∧ (∀ b ∈ B, Before t b))
  · rintro ⟨list, j⟩ ⟨A, t, B, eq, lenA, lenAll, perm, sA, sB, AB, tB⟩
    dsimp only
    unfold books.lots.sort_lots_loop0_loop0.body
    split
    · rename_i pos
      have jpos : 0 < j.val := by simpa using (UScalar.lt_equiv 0#usize j).mp pos
      obtain ⟨A', a, rfl⟩ : ∃ A' a, A = A' ++ [a] := by
        rcases List.eq_nil_or_concat A with h | ⟨L, b, h⟩
        · subst h; simp at lenA; omega
        · exact ⟨L, b, by simpa using h⟩
      have lenA' : A'.length + 1 = j.val := by simpa using lenA
      have total : list.val.length = l0.length := perm.length_eq
      have inb : j.val < list.val.length := by
        rw [eq]; simp only [List.length_append, List.length_cons]; omega
      step as ⟨j1, hj1⟩
      have at1 : list.val[j1.val]? = some a := by
        rw [eq]; simp [show j1.val = A'.length by omega]
      have at2 : list.val[j.val]? = some t := by
        rw [eq]
        simp [show j.val = A'.length + 1 by omega]
      step with alloc.vec.Vec.index_usize_spec list j1 (by simp only [alloc.vec.Vec.length]; omega) as ⟨ta, hta⟩
      have hta' : ta = a := hta.trans (List.getElem?_eq_some_iff.mp at1).2
      have keyEq : ∀ u : books.lots.Ticket books.lots.Scheduling, u.metadata.key = Result.ok (lotKeyOf u.metadata) :=
        fun _ => rfl
      rw [keyEq]
      simp only [bind_ok]
      step with alloc.vec.Vec.index_usize_spec list j (by simp only [alloc.vec.Vec.length]; omega) as ⟨tb, htb⟩
      have htb' : tb = t := htb.trans (List.getElem?_eq_some_iff.mp at2).2
      rw [keyEq]
      simp only [bind_ok]
      step with sells_before_spec (lotKeyOf ta.metadata) (lotKeyOf tb.metadata) as ⟨c, hc⟩
      rw [hta', htb'] at hc
      have eqR : list.val = A' ++ a :: t :: (B ++ l0.drop (i.val + 1)) := by simp [eq]
      have sAA : ∀ a' ∈ A', Before a' a := by
        intro a' m
        have := List.pairwise_append.mp sA
        exact this.2.2 a' m a (by simp)
      have sA' : A'.Pairwise Before := (List.pairwise_append.mp sA).1
      cases c with
      | true =>
        have R : Before t a := hc.mp rfl
        simp only [↓reduceIte, lift, bind_ok]
        dsimp only [alloc.vec.Vec.deref_mut]
        have lenS : list.slice.length = list.val.length := rfl
        have sw := core.slice.Slice.swap_spec list.slice j1 j (by omega) (by omega)
        refine WP.spec_bind sw ?_
        intro s1 ⟨hlen, h1, h2, h3⟩
        have vs : list.slice.val = A' ++ a :: t :: (B ++ l0.drop (i.val + 1)) := eqR
        have jj : j1.val = A'.length := by omega
        have jj' : j.val = A'.length + 1 := by omega
        have g1 : (list.slice.val)[j.val]! = t := by
          rw [vs, jj']; simp [getElem!_pos]
        have g2 : (list.slice.val)[j1.val]! = a := by
          rw [vs, jj]; simp [getElem!_pos]
        have newEq : s1.val = A' ++ t :: a :: (B ++ l0.drop (i.val + 1)) := by
          refine swap_eq A' _ a t s1.val (by simpa [vs] using hlen) (by rw [← jj, h1, g1]) (by rw [← jj', h2, g2]) ?_
          intro k k1 k2
          rw [h3 k (by omega) (by omega), vs]
        refine (WP.spec_ok _).mpr ⟨⟨A', t, a :: B, ?_, ?_, ?_, ?_, sA', ?_, ?_, ?_⟩, ?_⟩
        · show s1.val = _; rw [newEq]; simp
        · show A'.length = j1.val; omega
        · simp at lenAll ⊢; omega
        · show (({ slice := s1 } : alloc.vec.Vec _).val).Perm l0
          have : (A' ++ t :: a :: (B ++ l0.drop (i.val + 1))).Perm list.val := by
            rw [eqR]; exact List.Perm.append_left _ (List.Perm.swap _ _ _)
          exact (show ({ slice := s1 } : alloc.vec.Vec _).val = s1.val from rfl) ▸ (newEq ▸ this.trans perm)
        · exact List.pairwise_cons.mpr ⟨fun b m => AB a (by simp) b m, sB⟩
        · intro a' m b mb
          rcases List.mem_cons.mp mb with rfl | mb
          · exact sAA a' m
          · exact AB a' (List.mem_append_left _ m) b mb
        · intro b mb
          rcases List.mem_cons.mp mb with rfl | mb
          · exact R
          · exact tB b mb
        · show j1.val < j.val; omega
      | false =>
        have R : ¬ Before t a := fun h => by have := hc.mpr h; simp at this
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have ne : a.metadata.entered.val ≠ t.metadata.entered.val := by
          have nd := ((perm.map (fun x : books.lots.Ticket books.lots.Scheduling => x.metadata.entered.val)).nodup_iff).mpr nodup
          rw [eqR] at nd
          simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at nd
          intro e
          exact nd.2.1.1 (by simp [e])
        have Rat : Before a t := (before_total ne).resolve_right R
        refine sort_finish (A := A' ++ [a]) (B := B) (t := t) (by simp [eq]) lenAll perm ?_
        refine List.pairwise_append.mpr ⟨sA, List.pairwise_cons.mpr ⟨tB, sB⟩, ?_⟩
        intro a1 m1 b mb
        rcases List.mem_cons.mp mb with rfl | mb
        · rcases List.mem_append.mp m1 with m1 | m1
          · exact before_trans (sAA a1 m1) Rat
          · rw [List.mem_singleton.mp m1]; exact Rat
        · exact AB a1 m1 b mb
    · rename_i npos
      have j0 : j.val = 0 := by
        have : ¬ 0 < j.val := fun h => npos (by simpa using (UScalar.lt_equiv 0#usize j).mpr (by simpa using h))
        omega
      have lenA' : A.length = j.val := lenA
      have A0 : A = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst A0
      simp only [WP.spec_ok]
      refine sort_finish (A := []) (B := B) (t := t) (by simpa using eq) lenAll perm ?_
      exact List.pairwise_cons.mpr ⟨tB, sB⟩
  · exact ⟨l0.take i.val, l0[i.val], [], by rw [start]; simp, by simp; omega,
      by simp; omega, by rw [start], pref, List.Pairwise.nil, by simp, by simp⟩

/-- **The insertion sort puts the tickets in the sale order**, and keeps exactly the tickets it was
given, whenever no two entered at the same place. -/
theorem sort_lots_spec (list : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling))
    (nodup : (list.val.map (·.metadata.entered.val)).Nodup) :
    books.lots.sort_lots list ⦃ out => out.val.Perm list.val ∧ TicketsSorted out.val ⦄ := by
  unfold books.lots.sort_lots books.lots.sort_lots_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) × Usize) =>
      list.val.length - x.2.val)
    (inv := fun (x : alloc.vec.Vec (books.lots.Ticket books.lots.Scheduling) × Usize) =>
      1 ≤ x.2.val ∧ x.1.val.Perm list.val ∧ (x.1.val.take x.2.val).Pairwise Before)
  · rintro ⟨cur, i⟩ ⟨pos, perm, sorted⟩
    dsimp only
    unfold books.lots.sort_lots_loop0.body
    dsimp only at pos perm sorted ⊢
    split
    · rename_i lt
      have lt' : i.val < cur.val.length := by simpa [alloc.vec.Vec.len] using (UScalar.lt_equiv _ _).mp lt
      have nd : (cur.val.map (·.metadata.entered.val)).Nodup :=
        ((perm.map (fun x : books.lots.Ticket books.lots.Scheduling => x.metadata.entered.val)).nodup_iff).mpr nodup
      step with sort_inner_spec cur.val nd cur i lt' rfl sorted as ⟨out, hperm, hsorted, hdrop⟩
      step as ⟨i2, hi2⟩
      have hlen := perm.length_eq
      have hlen2 := hperm.length_eq
      have : i2.val = i.val + 1 := hi2
      refine ⟨by omega, hperm.trans perm, ?_, by omega⟩
      rw [this]; exact hsorted
    · rename_i nlt
      simp only [WP.spec_ok]
      have : list.val.length ≤ i.val := by
        have := perm.length_eq
        have h2 := (UScalar.lt_equiv i (alloc.vec.Vec.len cur)).not.mpr (by simpa using nlt)
        simp [alloc.vec.Vec.len] at h2
        omega
      refine ⟨perm, ?_⟩
      have h3 : cur.val.length ≤ i.val := by have := perm.length_eq; omega
      rw [List.take_of_length_le h3] at sorted
      exact sorted
  · refine ⟨by simp, List.Perm.refl _, ?_⟩
    rcases list.val with _ | ⟨x, _⟩ <;> simp

end Merrillfront.Simulator.Ledger.Lots
