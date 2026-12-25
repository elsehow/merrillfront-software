module

public import Merrillfront.Law.Engine.Returned

/-!
# Lists of people

A Rust place `q` and the person `P` it names have the same number,
`q.val = P.val`; so do a list of places and a list of people (`Names`), a
list by place and one by person (`ByName`), and the members of a return
(`grouped`).
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.People

variable {n : ℕ} {v : alloc.vec.Vec Usize} {l : List (Fin n)} {p q : Usize} {b : Bool} {P Q : Fin n}

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

/-- The places of `v` are those of `l`. -/
def Names {n : ℕ} (v : List Usize) (l : List (Fin n)) : Prop := v.map (·.val) = l.map (·.val)

theorem idx_names (l : List (Fin n)) (P : Fin n) : (l.map (·.val)).idxOf P.val = l.idxOf P := by
  induction l <;> simp_all [List.idxOf_cons, beq_eq_decide, Fin.ext_iff]

theorem names_cons {i : ℕ} {P : Fin n} {l : List (Fin n)} (hv : Names (v.val.drop i) (P :: l)) (h : v.val[i]? = some q) : q.val = P.val ∧ Names (v.val.drop (i + 1)) l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hi] at hv; simpa only [Names, List.map_cons, List.cons.injEq] using hv

theorem names_at {i : ℕ} (hv : Names v.val l) (h : v.val[i]? = some q) : ∃ P, l[i]? = some P ∧ q.val = P.val := by
  have := congrArg (·[i]?) hv; simp only [List.getElem?_map, h, Option.map_some] at this
  obtain ⟨P, h, e⟩ := Option.map_eq_some_iff.mp this.symm; exact ⟨P, h, e.symm⟩

/-- What a table holds of each of the people named. -/
theorem pick_ {α β : Type} {all o : alloc.vec.Vec α} {read : α → β} {f : Fin n → β} {l : List (Fin n)}
    {c : core.marker.Copy α} (h : ∀ (P : Fin n) r, all.val[P.val]? = some r → read r = f P) (hv : Names v.val l)
    (run : taxes.pick c all v = .ok o) : o.val.map read = l.map f := by
  rw [push_loop l (·.2.val) (·.1.val.map read) (·.val.map read) f ?_ run]
  · simp
  · rintro ⟨out, i⟩ o; unfold taxes.pick_loop.body; back
    rintro (⟨h', q, hq, r, hr, out', ho, i', hi, rfl⟩ | ⟨h', rfl⟩)
    · obtain ⟨P, hP, e⟩ := names_at hv hq
      exact ⟨P, hP, hi, by simp [ho, h P r (e ▸ hr)]⟩
    · exact ⟨by simpa [show v.val.length = _ by simpa using congrArg List.length hv] using h', rfl⟩

/-! ## Lists of places -/

theorem idx_of_val : taxes.idx_of v q = .ok p → p.val = (v.val.map (·.val)).idxOf q.val := by
  intro run
  have := stop_loop v.val (·.val) (fun s r y => s.val ≤ v.val.length → y.val = s.val + (r.map (·.val)).idxOf q.val) ?_ run
  · simpa using this
  · rintro i o; unfold taxes.idx_of_loop.body; back; simp only [UScalar.eq_equiv]
    rintro (⟨h, a, ha, ⟨e, rfl⟩ | ⟨e, i', hi, rfl⟩⟩ | ⟨h, rfl⟩)
    · exact .inr ⟨a, ha, by simp [e]⟩
    · exact ⟨a, ha, hi, fun l y ih le => by rw [ih (by omega), hi]; simp [e]; omega⟩
    · exact .inl ⟨by simpa using h, by simp; omega⟩

theorem contains_val : taxes.contains v q = .ok b → b = decide (q.val ∈ v.val.map (·.val)) := by
  unfold taxes.contains; back; rintro ⟨i, hi, rfl⟩
  have h := List.idxOf_lt_length_iff (a := q.val) (l := v.val.map (·.val)); rw [List.length_map] at h
  simp only [idx_of_val hi, h]

theorem idx_of_ {n : ℕ} {l : List (Fin n)} {P : Fin n} (hv : Names v.val l) (hq : q.val = P.val) (run : taxes.idx_of v q = .ok p) : p.val = l.idxOf P := by
  rw [idx_of_val run, hv, hq, idx_names]

theorem contains_ {n : ℕ} {l : List (Fin n)} {P : Fin n} (hv : Names v.val l) (hq : q.val = P.val) (run : taxes.contains v q = .ok b) : b = decide (P ∈ l) := by
  rw [contains_val run, hv, hq]; simp [Fin.val_inj]

/-! ## Returns -/

/-- A return's members, by number, and how it is filed. -/
def grouped (r : alloc.vec.Vec Usize × taxes.us.rates.Filing) : List ℕ × US.Filing := (r.1.val.map (·.val), filing r.2)
def lawGroup {n : ℕ} (r : List (Fin n) × US.Filing) : List ℕ × US.Filing := (r.1.map (·.val), r.2)

theorem group_at {gs : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.rates.Filing)} {L : List (List (Fin n) × US.Filing)}
    (hg : gs.val.map grouped = L.map lawGroup) {i : ℕ} {r} (h : gs.val[i]? = some r) :
    ∃ grp, L[i]? = some grp ∧ Names r.1.val grp.1 ∧ filing r.2 = grp.2 := by
  have := congrArg (·[i]?) hg; simp only [List.getElem?_map, h, Option.map_some] at this
  obtain ⟨grp, h, e⟩ := Option.map_eq_some_iff.mp this.symm
  exact ⟨grp, h, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩

/-- An entry of a list read as another is the other's. -/
theorem read_at {α β γ : Type} {v : List α} {l : List β} {f : α → γ} {h : β → γ} (e : v.map f = l.map h) {j : ℕ} {r : α} (hr : v[j]? = some r) :
    ∃ x, l[j]? = some x ∧ f r = h x := by
  have := congrArg (·[j]?) e; simp only [List.getElem?_map, hr, Option.map_some] at this
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp this.symm; exact ⟨x, hx, e.symm⟩

theorem group_of_ {gs : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.rates.Filing)} {L : List (List (Fin n) × US.Filing)}
    (hg : gs.val.map grouped = L.map lawGroup) (hq : q.val = Q.val) {o : Option (alloc.vec.Vec Usize × taxes.us.rates.Filing)}
    (run : taxes.treaty_year.group_of gs q = .ok o) : o.map grouped = (L.find? (Q ∈ ·.1)).map lawGroup := by
  let f (e : List ℕ × US.Filing) := if q.val ∈ e.1 then some e else none
  have := find_loop gs.val (·.val) (·.map grouped) (f ∘ grouped) ?_ run
  · rw [this, UScalar.ofNatCore_val_eq, List.drop_zero, ← List.findSome?_map, hg]
    clear this hg run
    induction L with
    | nil => rfl
    | cons e L ih => by_cases h : Q ∈ e.1 <;> simp_all [f, lawGroup, Fin.val_inj]
  · rintro i o; unfold taxes.treaty_year.group_of_loop.body; back
    rintro (⟨h, v, w, hv, b, hb, ⟨e, rfl⟩ | ⟨e, i', hi, rfl⟩⟩ | ⟨h, rfl⟩)
    · have := contains_val hb
      rw [e] at this
      exact .inr ⟨v, w, hv, by simp [f, grouped, of_decide_eq_true this.symm]⟩
    · have := contains_val hb
      rw [Bool.not_eq_true] at e; rw [e] at this
      exact ⟨v, w, hv, hi, by simp [f, grouped, of_decide_eq_false this.symm]⟩
    · exact .inl ⟨by simpa using h, rfl⟩

/-! ## Lists with their people -/

/-- `v` holds what `l` does of the same people. -/
def ByName {α β : Type} (v : List (Usize × α)) (read : α → β) (l : List (Fin n × β)) : Prop :=
  v.map (fun m => (m.1.val, read m.2)) = l.map fun m => (m.1.val, m.2)

theorem by_name_read {α β : Type} {v : List (Usize × α)} {read : α → β} {l : List (Fin n × β)} (h : ByName v read l) :
    v.filterMap (fun m => (person n m.1).map (·, read m.2)) = l := by
  induction v generalizing l with
  | nil => cases l <;> simp_all [ByName]
  | cons a v ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [ByName] at h
    · simp only [ByName, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      have : person n a.1 = some b.1 := by simp [person, h.1.1]
      simp [this, h.1.2, ih h.2]

theorem by_name_among {α β : Type} {v : List (Usize × α)} {read : α → β} {l : List (Fin n × β)} (h : ByName v read l) : ∀ m ∈ v, m.1.val < n := by
  intro m hm
  have : (m.1.val, read m.2) ∈ l.map fun m => (m.1.val, m.2) := h ▸ List.mem_map_of_mem hm
  obtain ⟨b, -, e⟩ := List.mem_map.mp this
  exact (Prod.mk.inj e).1 ▸ b.1.isLt

theorem names_read {v : List Usize} (h : Names v l) : v.filterMap (person n) = l := by
  induction v generalizing l with
  | nil => cases l <;> simp_all [Names]
  | cons a v ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [Names] at h
    · simp only [Names, List.map_cons, List.cons.injEq] at h
      have : person n a = some b := by simp [person, h.1]
      simp [this, ih h.2]

end Merrillfront.Law.RustTaxes.Returned.People
