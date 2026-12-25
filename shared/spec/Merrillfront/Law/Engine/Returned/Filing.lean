module

public import Merrillfront.Law.Engine.Returned.Reading
public import Merrillfront.Law.Engine.Returned.Checks
public import Merrillfront.Law.Engine.Returned.People

/-!
# Who files

One lemma for each function of `returns/filing.rs`. A Rust place `q` and the
person `P` it names have the same number, `q.val = P.val`; so do a list of
places and a list of people.
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.Filing

open taxes.returns.filing taxes.returns.reading Reading People

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}
  {q p : Usize} {P Q : Fin x.people.length} {w : taxes.returns.Person} {b : Bool} {o : Option Usize}
  {v : alloc.vec.Vec Usize} {l : List (Fin x.people.length)} {rs : alloc.vec.Vec Reported}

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
    us.view (g.facts P) = legal x.people.length w.us_view ∧ ca.view (g.facts P) = legal x.people.length w.canada_view ∧
      (g.facts P).member = w.facts.member ∧ (input x).carried P = carry w.carried := by
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨(congrArg us.view (congrFun hd.facts P)).trans (hd.usView P), (congrArg ca.view (congrFun hd.facts P)).trans (hd.canadaView P),
    congrArg (·.member) (congrFun hd.facts P), rfl⟩

theorem is_ : taxes.returns.filing.is o q = .ok b → b = (o.map (·.val) == some q.val) := by
  cases o <;> simp [taxes.returns.filing.is, UScalar.eq_equiv, eq_comm, beq_eq_decide]

/-- A spouse the figures name. -/
theorem named {n : ℕ} (o : Option Usize) (h : ∀ q, o = some q → q.val < n) : (o.bind (person n)).map (·.val) = o.map (·.val) := by
  cases o <;> simp_all [person]

/-! ## Who files -/

/-- Everyone the input names is among its people. -/
abbrev Named (x : taxes.returns.Input) : Prop := ∀ w ∈ x.people.val, PersonOk x.people.length w

theorem named_some {n : ℕ} {o : Option Usize} (h : ∀ q, o = some q → q.val < n) : (o.bind (person n)).isSome = o.isSome := by
  cases o <;> simp_all [person]

theorem filers_ (hd : (input x).Describes g us ca) (u : Bool) : filers x u = .ok v → Names v.val (if u then Returns.filers g us else Returns.filers g ca) := by
  intro run
  have := pick_loop (List.finRange x.people.length) (·.2.val) (·.1.val.map (·.val)) (·.val.map (·.val))
    (fun P => if (if u then us.view (g.facts P) else ca.view (g.facts P)).taxes then some P.val else none) ?_ run
  · rw [Names, this]
    cases u <;> simp only [Returns.filers, ite_true, ite_false, Bool.false_eq_true, finRange_eq, UScalar.ofNatCore_val_eq, List.drop_zero,
      ← List.filterMap_eq_filter, ← List.filterMap_eq_map, List.filterMap_filterMap] <;>
    · refine List.filterMap_congr fun P _ => ?_
      split <;> simp_all [Option.guard]
  · rintro ⟨out, p⟩ o; unfold filers_loop.body; back
    rintro (⟨h, w, hw, view, hv, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
    · obtain ⟨h1, h2, -⟩ := of_person (P := ⟨p.val, h⟩) hd hw
      refine ⟨⟨p.val, h⟩, by simp [h], hp, ?_⟩
      rw [h1, h2]; cases u <;> grind [legal]
    · simpa using h

/-! ## The US's returns -/

theorem partner_ (hd : (input x).Describes g us ca) (hn : Named x) (hv : Names v.val l) (hq : q.val = Q.val) : partner x v q = .ok o →
    o.map (·.val) = ((us.view (g.facts Q)).spouse.filter (· ∈ l)).map (·.val) := by
  unfold partner; back; rintro ⟨w, hw, h⟩
  rw [hq] at hw; rw [(of_person hd hw).1]
  have ok := (hn w (List.mem_of_getElem? hw)).us
  cases hs : w.us_view.spouse with
  | none => rw [hs, Result.ok.injEq] at h; simp [legal, hs, ← h]
  | some s =>
    have hs' := ok s hs
    simp only [hs, bind_inv, ite_inv, Result.ok.injEq] at h
    obtain ⟨b, hb, h⟩ := h
    have := contains_ (P := ⟨s.val, hs'⟩) hv rfl hb
    simp [legal, hs, person, hs', Option.filter]; grind

/-- The return `P` files as, or none if their spouse's names them. -/
def groupFor {Person Account : Type} [DecidableEq Person] {year : TaxYear} (g : Given Person Account)
    (us : TaxTreatment year Person Wrapper Status US.Rates) (l : List Person) (p : Person) : Option (List Person × US.Filing) :=
  let partner := fun q => (us.view (g.facts q)).spouse.filter (· ∈ l)
  match partner p with
  | none => some ([p], .other)
  | some q =>
    if g.joint && partner q == some p && q != p then
      if l.idxOf p < l.idxOf q then some ([p, q], .joint) else none
    else some ([p], .separate)

theorem us_groups_eq {Person Account : Type} [DecidableEq Person] {year : TaxYear} (g : Given Person Account)
    (us : TaxTreatment year Person Wrapper Status US.Rates) (l : List Person) : Returns.usGroups g us l = l.filterMap (groupFor g us l) := rfl

theorem group_ {o : Option (alloc.vec.Vec Usize × taxes.us.rates.Filing)} (hd : (input x).Describes g us ca) (hn : Named x) (hv : Names v.val l)
    (hp : p.val = P.val) : taxes.returns.filing.group x v p = .ok o → o.map grouped = (groupFor g us l P).map lawGroup := by
  unfold taxes.returns.filing.group; back; rintro ⟨ms, hms, a, ha, h⟩
  have ha := partner_ hd hn hv hp ha
  have hj : g.joint = x.joint := hd.joint
  unfold groupFor; dsimp only
  cases hs : (us.view (g.facts P)).spouse.filter (· ∈ l) with
  | none =>
    rw [hs, Option.map_none, Option.map_eq_none_iff] at ha; subst ha
    simp only [Result.ok.injEq] at h; subst h
    simp [grouped, lawGroup, hms, hp, filing]
  | some Q =>
    rw [hs, Option.map_some, Option.map_eq_some_iff] at ha; obtain ⟨q, rfl, hq⟩ := ha
    simp only [hj, bind_inv, ite_inv, Result.ok.injEq, push_inv] at h ⊢
    rcases h with ⟨j, a, ha, b, hb, h⟩ | ⟨j, h⟩
    · have ha := partner_ hd hn hv hq ha
      have hb := is_ hb
      have e : (q != p) = (Q != P) := by simp only [bne, beq_eq_decide, UScalar.eq_equiv, hq, hp, Fin.ext_iff]
      rw [ha, hp] at hb
      have hb : b = ((us.view (g.facts Q)).spouse.filter (· ∈ l) == some P) := by
        rw [hb]; cases (us.view (g.facts Q)).spouse.filter (· ∈ l) <;> simp [beq_eq_decide, Fin.ext_iff]
      rw [e] at h; simp only [j, ← hb, Bool.true_and, Bool.and_eq_true]
      rcases h with ⟨hb, ⟨hn, i, hi, k, hk, h⟩ | ⟨hn, h⟩⟩ | ⟨hb, h⟩
      · rw [idx_of_ hv hp hi, idx_of_ hv hq hk] at h
        rcases h with ⟨h, r, hr, h'⟩ | ⟨h, h'⟩
        · simp [hb, hn, h, ← h', grouped, lawGroup, filing, hr, hms, hp, hq]
        · simp [hb, hn, h, ← h']
      · simp [hn, ← h, grouped, lawGroup, hms, hp, filing]
      · simp [hb, ← h, grouped, lawGroup, hms, hp, filing]
    · simp [j, ← h, grouped, lawGroup, hms, hp, filing]

theorem us_groups_ {o : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.rates.Filing)} (hd : (input x).Describes g us ca) (hn : Named x)
    (hv : Names v.val l) : us_groups x v = .ok o → o.val.map grouped = (Returns.usGroups g us l).map lawGroup := by
  intro run
  rw [pick_loop v.val (·.2.val) (·.1.val.map grouped) (·.val.map grouped)
    (fun e => (person x.people.length e).bind fun P => (groupFor g us l P).map lawGroup) ?_ run]
  · have : ∀ (a : List Usize) (b : List (Fin x.people.length)), Names a b →
        a.filterMap (fun e => (person x.people.length e).bind fun P => (groupFor g us l P).map lawGroup) =
          (b.filterMap (groupFor g us l)).map lawGroup := by
      intro a
      induction a with
      | nil => intro b h; cases b <;> simp_all [Names]
      | cons e a ih =>
        rintro (_ | ⟨P, b⟩) h
        · simp [Names] at h
        · simp only [Names, List.map_cons, List.cons.injEq] at h
          have : person x.people.length e = some P := by simp [person, h.1]
          simp only [List.filterMap_cons, this, Option.bind_some, ih b h.2]
          cases groupFor g us l P <;> simp
    rw [us_groups_eq, ← this _ _ hv]; simp
  · rintro ⟨out, i⟩ o; unfold us_groups_loop.body; back
    rintro (⟨h, a, ha, r, hr, out', ho, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨a, ha, hi, ?_⟩
      have : ∃ P : Fin x.people.length, a.val = P.val := by
        have : a.val ∈ l.map (·.val) := hv ▸ List.mem_map_of_mem (List.mem_of_getElem? ha)
        obtain ⟨P, -, h⟩ := List.mem_map.mp this; exact ⟨P, h.symm⟩
      obtain ⟨P, hP⟩ := this
      have hr := group_ hd hn hv hP hr
      have : person x.people.length a = some P := by simp [person, hP]
      simp only [this, Option.bind_some, ← hr]
      cases r <;> simp_all [push_inv]
    · simpa using h

end Merrillfront.Law.RustTaxes.Returned.Filing
