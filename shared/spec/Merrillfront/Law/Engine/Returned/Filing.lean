module

public import Merrillfront.Law.Engine.Returned.Reading
public import Merrillfront.Law.Engine.Returned.Checks
public import Merrillfront.Law.Engine.Returned.People

/-!
# Who files

One lemma for each function of `returns/filing.rs`. A Rust place `q` and the
person `P` it names have the same number, `q.val = P.val`.
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.Filing

open taxes.returns.filing Reading People

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ} {us : TaxTreatment (input x).year US.Rates}
  {ca : TaxTreatment (input x).year Canada.Rates} {q p : Usize} {P : Fin x.people.length} {w : taxes.returns.Person} {b : Bool}

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

theorem finRange_eq (n : ℕ) : FinEnum.toList (Fin n) = List.finRange n := by
  have nd : (List.finRange n).dedup = List.finRange n := List.Nodup.dedup (List.nodup_finRange n)
  apply List.ext_getElem
  · simp [FinEnum.toList]
  · intro i h1 h2
    simp only [FinEnum.toList, List.getElem_map, List.getElem_finRange]
    show (List.finRange n).dedup.get _ = _
    simp [List.get_eq_getElem, List.getElem_of_eq nd]

/-- What `w` says of `P`. -/
theorem of_person (hd : (input x).Describes g us ca) (h : x.people.val[P.val]? = some w) :
    g.alive P = w.alive ∧ g.spouse P = w.spouse.bind (person x.people.length) ∧ (input x).carried P = carry w.carried := by
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨congrFun hd.alive P, congrFun hd.spouse P, rfl⟩

theorem is_ {o : Option Usize} : taxes.returns.filing.is o q = .ok b → b = (o.map (·.val) == some q.val) := by
  cases o <;> simp [taxes.returns.filing.is, UScalar.eq_equiv, eq_comm, beq_eq_decide]

/-- Everyone the input names is among its people. -/
abbrev Named (x : taxes.returns.Input) : Prop := ∀ w ∈ x.people.val, PersonOk x.people.length w

/-- The return `P` files as, or none if their spouse's names them. -/
def groupFor {n : ℕ} (g : Given (Fin n) ℕ) (p : Fin n) : Option (List (Fin n) × US.Filing) :=
  match g.spouse p with
  | none => some ([p], .other)
  | some q =>
    if g.spouse q == some p && q != p then
      if p.val < q.val then some ([p, q], .joint) else none
    else some ([p], .other)

theorem us_groups_eq {n : ℕ} (g : Given (Fin n) ℕ) : Returns.usGroups g = (List.finRange n).filterMap (groupFor g) := by
  simp only [Returns.usGroups, finRange_eq, List.idxOf_finRange]
  refine List.filterMap_congr fun p _ => ?_
  unfold groupFor; cases g.spouse p with
  | none => rfl
  | some q => simp only [beq_eq_decide, bne]

theorem group_ {o : Option (alloc.vec.Vec Usize × taxes.us.rates.Filing)} (hd : (input x).Describes g us ca) (hn : Named x)
    (hp : p.val = P.val) : taxes.returns.filing.group x p = .ok o → o.map grouped = (groupFor g P).map lawGroup := by
  unfold taxes.returns.filing.group; back; rintro ⟨ms, hms, w, hw, h⟩
  rw [hp] at hw
  unfold groupFor; rw [(of_person hd hw).2.1]
  have ok := (hn w (List.mem_of_getElem? hw)).spouse
  cases hs : w.spouse with
  | none =>
    simp only [hs, Result.ok.injEq] at h; subst h
    simp [grouped, lawGroup, hms, hp, filing]
  | some q =>
    let Q : Fin x.people.length := ⟨q.val, ok q hs⟩
    simp only [hs, bind_inv, ite_inv, Result.ok.injEq, push_inv] at h
    obtain ⟨w', hw', b, hb, h⟩ := h
    rw [index_inv] at hw'
    have hb : b = (g.spouse Q == some P) := by
      rw [is_ hb, hp, (of_person (P := Q) hd hw').2.1]
      have ok := (hn w' (List.mem_of_getElem? hw')).spouse
      cases hs : w'.spouse with
      | none => rfl
      | some s => simp [person, ok s hs, beq_eq_decide, Fin.ext_iff]
    have e : (q != p) = (Q != P) := by simp [bne, beq_eq_decide, UScalar.eq_equiv, hp, Fin.ext_iff, Q]
    rw [show (some q).bind (person x.people.length) = some Q by simp [person, ok q hs, Q]]
    rw [hp, e] at h; simp only [← hb, Bool.and_eq_true]
    rcases h with ⟨hb, ⟨hn, ⟨h, r, hr, h'⟩ | ⟨h, h'⟩⟩ | ⟨hn, h⟩⟩ | ⟨hb, h⟩
    · simp [hb, hn, h, ← h', grouped, lawGroup, filing, hr, hms, hp, Q]
    · simp [hb, hn, h, ← h', Q]
    · simp [hn, ← h, grouped, lawGroup, hms, hp, filing]
    · simp [hb, ← h, grouped, lawGroup, hms, hp, filing]

theorem us_groups_ {o : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.rates.Filing)} (hd : (input x).Describes g us ca) (hn : Named x) :
    us_groups x = .ok o → o.val.map grouped = (Returns.usGroups g).map lawGroup := by
  intro run
  rw [pick_loop (List.finRange x.people.length) (·.2.val) (·.1.val.map grouped) (·.val.map grouped) (fun P => (groupFor g P).map lawGroup) ?_ run]
  · simp [us_groups_eq, List.map_filterMap]
  · rintro ⟨out, p⟩ o; unfold us_groups_loop.body; back
    rintro (⟨h, r, hr, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨⟨p.val, h⟩, by simp [h], hp, ?_⟩
      rw [← group_ hd hn (P := ⟨p.val, h⟩) rfl hr]
      cases r <;> simp_all [push_inv]
    · simpa using h

end Merrillfront.Law.RustTaxes.Returned.Filing
