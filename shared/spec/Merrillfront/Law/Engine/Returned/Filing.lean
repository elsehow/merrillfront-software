module

public import Merrillfront.Law.Engine.Returned.Reading
public import Merrillfront.Law.Engine.Returned.Checks

/-!
# Who files, and whose return claims each gift

One lemma for each function of `returns/filing.rs` and `returns/gifts.rs`. A
Rust place `q` and the person `P` it names have the same number, `q.val =
P.val`; so do a list of places and a list of people.
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.Filing

open taxes.returns.filing taxes.returns.gifts taxes.returns.reading Reading

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}
  {q p : Usize} {P Q : Fin x.people.length} {w : taxes.returns.Person} {b : Bool} {o : Option Usize}
  {v : alloc.vec.Vec Usize} {l : List (Fin x.people.length)} {rs : alloc.vec.Vec Reported}

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

/-- The places of `v` are those of `l`. -/
def Names {n : ℕ} (v : List Usize) (l : List (Fin n)) : Prop := v.map (·.val) = l.map (·.val)

theorem finRange_eq (n : ℕ) : FinEnum.toList (Fin n) = List.finRange n := by
  have nd : (List.finRange n).dedup = List.finRange n := List.Nodup.dedup (List.nodup_finRange n)
  apply List.ext_getElem
  · simp [FinEnum.toList]
  · intro i h1 h2
    simp only [FinEnum.toList, List.getElem_map, List.getElem_finRange]
    show (List.finRange n).dedup.get _ = _
    simp [List.get_eq_getElem, List.getElem_of_eq nd]

theorem idx_names {n : ℕ} (l : List (Fin n)) (P : Fin n) : (l.map (·.val)).idxOf P.val = l.idxOf P := by
  induction l <;> simp_all [List.idxOf_cons, beq_eq_decide, Fin.ext_iff]

theorem names_cons {n i : ℕ} {P : Fin n} {l : List (Fin n)} (hv : Names (v.val.drop i) (P :: l)) (h : v.val[i]? = some q) : q.val = P.val ∧ Names (v.val.drop (i + 1)) l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hi] at hv; simpa only [Names, List.map_cons, List.cons.injEq] using hv

theorem names_lt {n i : ℕ} {l : List (Fin n)} (hv : Names (v.val.drop i) l) : i < v.val.length ↔ l ≠ [] := by
  have := congrArg List.length hv; cases l <;> simp at this ⊢ <;> omega

/-- What `w` says of `P`. -/
theorem of_person (hd : (input x).Describes g us ca) (h : x.people.val[P.val]? = some w) :
    us.view (g.facts P) = legal x.people.length w.us_view ∧ ca.view (g.facts P) = legal x.people.length w.canada_view ∧
      (g.facts P).member = w.facts.member ∧ g.claims P = giftClaim x.people.length w.claim ∧ (input x).carried P = carry w.carried := by
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨(congrArg us.view (congrFun hd.facts P)).trans (hd.usView P), (congrArg ca.view (congrFun hd.facts P)).trans (hd.canadaView P),
    congrArg (·.member) (congrFun hd.facts P), congrFun hd.claims P, rfl⟩

theorem is_ : taxes.returns.filing.is o q = .ok b → b = (o.map (·.val) == some q.val) := by
  cases o <;> simp [taxes.returns.filing.is, UScalar.eq_equiv, eq_comm, beq_eq_decide]

/-- A spouse the figures name. -/
theorem named {n : ℕ} (o : Option Usize) (h : ∀ q, o = some q → q.val < n) : (o.bind (person n)).map (·.val) = o.map (·.val) := by
  cases o <;> simp_all [person]

theorem named_iff {n : ℕ} {o : Option Usize} {P : Fin n} (hq : q.val = P.val) :
    (o.map (·.val) == some q.val) = (o.bind (person n) == some P) := by
  cases o with
  | none => simp
  | some s => by_cases h : s.val < n <;> simp [person, h, hq, Fin.ext_iff]; omega

/-! ## Who files -/

/-- Everyone the input names is among its people. -/
abbrev Named (x : taxes.returns.Input) : Prop := ∀ w ∈ x.people.val, PersonOk x.people.length w

theorem named_some {n : ℕ} {o : Option Usize} (h : ∀ q, o = some q → q.val < n) : (o.bind (person n)).isSome = o.isSome := by
  cases o <;> simp_all [person]

theorem files_ (hd : (input x).Describes g us ca) (hn : Named x) (hr : List.Forall₂ (ReportOf g us ca) rs.val (List.finRange x.people.length))
    (hq : q.val = P.val) (u : Bool) : files x rs u q = .ok b → (b = true ↔ if u then P ∈ Returns.filers g us (paidIn x) (usGain g us) true
      else P ∈ Returns.filers g ca (paidIn x) (caGain g ca)) := by
  unfold files; back
  rintro ⟨w, hw, y, hy, view, gain, hv, h⟩
  rw [hq] at hw hy
  have hy := table_at hr hy; obtain ⟨h1, h2, h3, -, -⟩ := of_person hd hw
  have ok := hn w (List.mem_of_getElem? hw)
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have c1 := hd.currencyLoss P; have c2 := hd.currencyGain P; have s1 := hd.shortLoss P; have s2 := hd.shortGain P
  have pd : (paidIn x P).isEmpty = decide (y.paid.val.length = 0) := by rw [← hy.paid]; cases y.paid.val <;> rfl
  have hu := hy.usGain; have hc := hy.caGain
  simp only [Returns.filers, List.mem_filter, FinEnum.mem_toList, true_and, h1, h2, h3, pd, legal, named_some ok.us, named_some ok.canada]
  have c : g.usCurrency (input x).year P = 0 ↔ x.people.val[P.val].us_currency_loss.val = 0 ∧ x.people.val[P.val].us_currency_gain.val = 0 := by
    simp only [input] at c1 c2 ⊢; omega
  have s : g.usShort (input x).year P = 0 ↔ x.people.val[P.val].us_short_loss.val = 0 ∧ x.people.val[P.val].us_short_gain.val = 0 := by
    simp only [input] at s1 s2 ⊢; omega
  obtain ⟨view', m, hm, o, ho, h⟩ := h
  cases u <;> simp only [ite_true, ite_false, Bool.false_eq_true, core.option.Option.is_some, c, s, bne, beq_eq_decide,
    UScalar.eq_equiv, IScalar.eq_equiv, UScalar.ofNatCore_val_eq, IScalar.ofInt_val_eq, Bool.and_eq_true, Bool.or_eq_true, false_and, not_false_eq_true,
    true_and, false_or, not_true, or_false] at h hv hm ho ⊢ <;> grind

theorem filers_ (hd : (input x).Describes g us ca) (hn : Named x) (hr : List.Forall₂ (ReportOf g us ca) rs.val (List.finRange x.people.length)) (u : Bool) :
    filers x rs u = .ok v → Names v.val (if u then Returns.filers g us (paidIn x) (usGain g us) true
      else Returns.filers g ca (paidIn x) (caGain g ca)) := by
  intro run
  have key (l : List (Fin x.people.length)) (f : Fin x.people.length → Bool) (hl : l = (FinEnum.toList _).filter f)
      (h : ∀ q P b, q.val = P.val → files x rs u q = .ok b → (b = true ↔ P ∈ l)) : Names v.val l := by
    have := pick_loop (List.finRange x.people.length) (·.2.val) (·.1.val.map (·.val)) (·.val.map (·.val))
      (fun P => if P ∈ l then some P.val else none) ?_ run
    · subst hl; rw [Names, this]
      simp only [finRange_eq, UScalar.ofNatCore_val_eq, List.drop_zero,
        ← List.filterMap_eq_filter, ← List.filterMap_eq_map, List.filterMap_filterMap]
      refine List.filterMap_congr fun P _ => ?_
      cases h : f P <;> simp [Option.guard, h]
    · rintro ⟨out, p⟩ o; unfold filers_loop.body; back
      rintro (⟨h', b, hb, out', ho, p', hp, rfl⟩ | ⟨h', rfl⟩)
      · refine ⟨⟨p.val, h'⟩, by simp [h'], hp, ?_⟩
        have := h p ⟨p.val, h'⟩ b rfl hb
        grind
      · simpa using h'
  cases u
  · exact key _ _ rfl fun q P b hq hb => by simpa using files_ hd hn hr hq false hb
  · exact key _ _ rfl fun q P b hq hb => by simpa using files_ hd hn hr hq true hb

/-! ## Lists of places -/

theorem idx_of_val : idx_of v q = .ok p → p.val = (v.val.map (·.val)).idxOf q.val := by
  intro run
  have := stop_loop v.val (·.val) (fun s r y => s.val ≤ v.val.length → y.val = s.val + (r.map (·.val)).idxOf q.val) ?_ run
  · simpa using this
  · rintro i o; unfold idx_of_loop.body; back; simp only [UScalar.eq_equiv]
    rintro (⟨h, a, ha, ⟨e, rfl⟩ | ⟨e, i', hi, rfl⟩⟩ | ⟨h, rfl⟩)
    · exact .inr ⟨a, ha, by simp [e]⟩
    · exact ⟨a, ha, hi, fun l y ih le => by rw [ih (by omega), hi]; simp [e]; omega⟩
    · exact .inl ⟨by simpa using h, by simp; omega⟩

theorem contains_val : contains v q = .ok b → b = decide (q.val ∈ v.val.map (·.val)) := by
  unfold contains; back; rintro ⟨i, hi, rfl⟩
  have h := List.idxOf_lt_length_iff (a := q.val) (l := v.val.map (·.val)); rw [List.length_map] at h
  simp only [idx_of_val hi, h]

theorem idx_of_ {n : ℕ} {l : List (Fin n)} {P : Fin n} (hv : Names v.val l) (hq : q.val = P.val) (run : idx_of v q = .ok p) : p.val = l.idxOf P := by
  rw [idx_of_val run, hv, hq, idx_names]

theorem contains_ {n : ℕ} {l : List (Fin n)} {P : Fin n} (hv : Names v.val l) (hq : q.val = P.val) (run : contains v q = .ok b) : b = decide (P ∈ l) := by
  rw [contains_val run, hv, hq]; simp [Fin.val_inj]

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
    if g.joint year && partner q == some p && q != p then
      if l.idxOf p < l.idxOf q then some ([p, q], .joint) else none
    else some ([p], .separate)

theorem us_groups_eq {Person Account : Type} [DecidableEq Person] {year : TaxYear} (g : Given Person Account)
    (us : TaxTreatment year Person Wrapper Status US.Rates) (l : List Person) : Returns.usGroups g us l = l.filterMap (groupFor g us l) := rfl

/-- A return's members, by number, and how it is filed. -/
def group (r : alloc.vec.Vec Usize × taxes.us.Filing) : List ℕ × US.Filing := (r.1.val.map (·.val), filing r.2)
def lawGroup {n : ℕ} (r : List (Fin n) × US.Filing) : List ℕ × US.Filing := (r.1.map (·.val), r.2)

theorem group_ {o : Option (alloc.vec.Vec Usize × taxes.us.Filing)} (hd : (input x).Describes g us ca) (hn : Named x) (hv : Names v.val l)
    (hp : p.val = P.val) : taxes.returns.filing.group x v p = .ok o → o.map group = (groupFor g us l P).map lawGroup := by
  unfold taxes.returns.filing.group; back; rintro ⟨ms, hms, a, ha, h⟩
  have ha := partner_ hd hn hv hp ha
  have hj : g.joint (input x).year = x.joint := hd.joint
  unfold groupFor; dsimp only
  cases hs : (us.view (g.facts P)).spouse.filter (· ∈ l) with
  | none =>
    rw [hs, Option.map_none, Option.map_eq_none_iff] at ha; subst ha
    simp only [Result.ok.injEq] at h; subst h
    simp [group, lawGroup, hms, hp, filing]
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
        · simp [hb, hn, h, ← h', group, lawGroup, filing, hr, hms, hp, hq]
        · simp [hb, hn, h, ← h']
      · simp [hn, ← h, group, lawGroup, hms, hp, filing]
      · simp [hb, ← h, group, lawGroup, hms, hp, filing]
    · simp [j, ← h, group, lawGroup, hms, hp, filing]

theorem us_groups_ {o : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)} (hd : (input x).Describes g us ca) (hn : Named x)
    (hv : Names v.val l) : us_groups x v = .ok o → o.val.map group = (Returns.usGroups g us l).map lawGroup := by
  intro run
  rw [pick_loop v.val (·.2.val) (·.1.val.map group) (·.val.map group)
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

theorem group_of_ {gs : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)} {L : List (List (Fin x.people.length) × US.Filing)}
    (hg : gs.val.map group = L.map lawGroup) (hq : q.val = Q.val) {o : Option (alloc.vec.Vec Usize × taxes.us.Filing)}
    (run : group_of gs q = .ok o) : o.map group = (L.find? (Q ∈ ·.1)).map lawGroup := by
  let f (e : List ℕ × US.Filing) := if q.val ∈ e.1 then some e else none
  have := find_loop gs.val (·.val) (·.map group) (f ∘ group) ?_ run
  · rw [this, UScalar.ofNatCore_val_eq, List.drop_zero, ← List.findSome?_map, hg]
    clear this hg run
    induction L with
    | nil => rfl
    | cons e L ih => by_cases h : Q ∈ e.1 <;> simp_all [f, lawGroup, Fin.val_inj]
  · rintro i o; unfold group_of_loop.body; back
    rintro (⟨h, v, w, hv, b, hb, ⟨e, rfl⟩ | ⟨e, i', hi, rfl⟩⟩ | ⟨h, rfl⟩)
    · have := contains_val hb
      rw [e] at this
      exact .inr ⟨v, w, hv, by simp [f, group, of_decide_eq_true this.symm]⟩
    · have := contains_val hb
      rw [Bool.not_eq_true] at e; rw [e] at this
      exact ⟨v, w, hv, hi, by simp [f, group, of_decide_eq_false this.symm]⟩
    · exact .inl ⟨by simpa using h, rfl⟩

/-! ## Whose return claims each person's gifts in Canada -/

variable {s c : Usize} {S C : Fin x.people.length} (hd : (input x).Describes g us ca)
include hd

theorem gift_spouses_ (hq : q.val = Q.val) (hs : s.val = S.val) : gift_spouses x q s = .ok b → b = Returns.giftSpouses g ca Q S := by
  unfold gift_spouses; back; rintro ⟨a, ha, a', ha', i, hi, h⟩
  rw [hq] at ha; rw [hs] at ha'
  obtain ⟨-, h1, h2, -, -⟩ := of_person hd ha; obtain ⟨-, k1, k2, -, -⟩ := of_person hd ha'
  have hi := is_ hi; rw [named_iff hs] at hi
  simp only [Returns.giftSpouses, h1, h2, k1, k2, legal, ← hi]
  rcases h with ⟨h, j, hj, h⟩ | ⟨h, h'⟩
  · have hj := is_ hj; rw [named_iff hq] at hj; rw [← hj]; grind
  · rw [← h', Bool.not_eq_true] at *; simp [h]

variable (hn : Named x)
include hn

theorem claimant_ (hq : q.val = Q.val) : claimant x q = .ok c → c.val = (Returns.claimant g ca Q).val := by
  unfold claimant; back; rintro ⟨w, hw, h⟩
  rw [hq] at hw; have ok := (hn w (List.mem_of_getElem? hw)).claim
  unfold Returns.claimant; rw [(of_person hd hw).2.2.2.1]
  cases hs : w.claim.claimed_by with
  | none => simp_all [giftClaim]
  | some s =>
    have hs' := ok s hs
    simp only [hs, bind_inv, ite_inv, Result.ok.injEq] at h
    obtain ⟨b, hb, h⟩ := h
    have := gift_spouses_ (S := ⟨s.val, hs'⟩) hd hq rfl hb
    simp [giftClaim, hs, person, hs', ← this]; grind

theorem partner_of_ (hc : c.val = C.val) : partner_of x c = .ok o → o.map (·.val) = (Returns.partnerOf g ca C).map (·.val) := by
  unfold partner_of; back; rintro ⟨w, hw, h⟩
  rw [hc] at hw; have ok := (hn w (List.mem_of_getElem? hw)).canada
  unfold Returns.partnerOf; rw [(of_person hd hw).2.1]
  cases hs : w.canada_view.spouse with
  | none => rw [hs, Result.ok.injEq] at h; simp [legal, hs, ← h]
  | some s =>
    have hs' := ok s hs
    simp only [hs, bind_inv, ite_inv, Result.ok.injEq] at h
    have : (s != c) = ((⟨s.val, hs'⟩ : Fin x.people.length) != C) := by simp only [bne, beq_eq_decide, UScalar.eq_equiv, hc, Fin.ext_iff]
    rw [this] at h
    rcases h with ⟨h1, i, hi, h⟩ | ⟨h1, h⟩
    · have := claimant_ (Q := ⟨s.val, hs'⟩) hd hn rfl hi
      simp only [UScalar.eq_equiv, this, hc] at h
      simp [legal, hs, person, hs', Option.filter, h1, beq_eq_decide, Fin.ext_iff]; grind
    · simp [legal, hs, person, hs', Option.filter, h1, ← h]

/-- What a return may claim of someone's gifts. -/
def GiftsOf (r : alloc.vec.Vec U128 × U128) (l : Forward 5 × ℕ) : Prop := r.1.val.length = 5 ∧ (forward 5 r.1, r.2.val) = l

variable (hr : List.Forall₂ (ReportOf g us ca) rs.val (List.finRange x.people.length))
include hr

theorem gifts_of_ {r : alloc.vec.Vec U128 × U128} (hq : q.val = Q.val) :
    gifts_of x rs q = .ok r → GiftsOf r (Returns.giftsOf (input x).carried (paidIn x) Q) := by
  unfold gifts_of; back; rintro ⟨w, hw, v, hv, y, hy, a, ha, rfl⟩
  rw [hq] at hw hy
  have hy := table_at hr hy; have ha := given_of Q ha
  have hv := Carry.copy_list hv
  have ok := (hn w (List.mem_of_getElem? hw)).gifts
  refine ⟨by simpa [hv] using ok, ?_⟩
  show _ = (((input x).carried Q).gifts, _)
  rw [(of_person hd hw).2.2.2.2, ha, hy.canadian]
  simp [forward, carry, nums, hv]; rfl

omit hr hd hn in
theorem none_ {v : alloc.vec.Vec U128} (h : taxes.returns.zeros 5#usize = .ok v) : GiftsOf (v, 0#u128) (.none 5, 0) := by
  have := Carry.zeros h; simp [GiftsOf, this, Carry.forward_eq, Forward.none, nums]

theorem own_gifts_ {r : alloc.vec.Vec U128 × U128} (hc : c.val = C.val) :
    own_gifts x rs c = .ok r → GiftsOf r (Returns.ownGifts g ca (input x).carried (paidIn x) C) := by
  unfold own_gifts; back; rintro ⟨i, hi, h⟩
  have hi := claimant_ hd hn hc hi
  simp only [UScalar.eq_equiv, hi, hc, ← Fin.ext_iff] at h
  unfold Returns.ownGifts
  rcases h with ⟨e, h⟩ | ⟨e, v, hv, rfl⟩
  · rw [ite_eq_left e]; exact gifts_of_ hd hn hr hc h
  · rw [ite_eq_right e]; exact none_ hv

theorem partner_gifts_ {r : alloc.vec.Vec U128 × U128} (hc : c.val = C.val) :
    partner_gifts x rs c = .ok r → GiftsOf r (Returns.partnerGifts g ca (input x).carried (paidIn x) C) := by
  unfold partner_gifts; back; rintro ⟨o, ho, h⟩
  have ho := partner_of_ hd hn hc ho
  unfold Returns.partnerGifts
  cases hs : Returns.partnerOf g ca C with
  | none =>
    rw [hs, Option.map_none, Option.map_eq_none_iff] at ho; subst ho
    simp only [bind_inv, Result.ok.injEq] at h; obtain ⟨v, hv, rfl⟩ := h; exact none_ hv
  | some S =>
    rw [hs, Option.map_some, Option.map_eq_some_iff] at ho; obtain ⟨s, rfl, hs⟩ := ho
    exact gifts_of_ hd hn hr hs h

theorem claimed_gifts_ {a : U128} (hc : c.val = C.val) :
    claimed_gifts x rs c = .ok a → a.val = Returns.claimedGifts g ca (input x).carried (paidIn x) C := by
  unfold claimed_gifts; back
  rintro ⟨v, i, hv, w, j, hw, a1, h1, a2, h2, b1, h3, b2, h4, m, hm, p, hp, h⟩
  have hv := own_gifts_ hd hn hr hc hv; have hw := partner_gifts_ hd hn hr hc hw
  rw [hc] at hp
  unfold Returns.claimedGifts; rw [(of_person hd hp).2.2.2.1, ← hv.2, ← hw.2, Carry.forward_eq hv.1, Carry.forward_eq hw.1]
  have h1 := Carry.list_sum h1; have h3 := Carry.list_sum h3
  cases ho : p.claim.up_to <;> simp only [ho] at h <;> revert h <;> back <;> intro h <;>
    simp_all [giftClaim, Canada.claimedOf]

theorem gifts_out_ (ok : canadaRatesOk x.canada_rates) {r : alloc.vec.Vec U128 × taxes.schedule.Moved} {fs : alloc.vec.Vec taxes.canada.Return} {T : Fin x.people.length → ℕ}
    (hf : ∀ p y, fs.val[p.val]? = some y → (canadaReturn y).totalGifts (canadaRates x.canada_rates) = T p)
    (hq : q.val = Q.val) : gifts_out x rs fs q = .ok r →
    (forward 5 r.1, forwardMoved r.2) = Returns.giftsOut g ca (input x).carried (paidIn x) T Q := by
  unfold gifts_out; back
  rintro ⟨c, hc, v, i, hv, w, j, hw, y, hy, t, ht, m, m', n, n', hm, h⟩
  have hc := claimant_ hd hn hq hc
  have hv := own_gifts_ hd hn hr hc hv; have hw := partner_gifts_ hd hn hr hc hw
  rw [hc] at hy
  have ht := CA.total_gifts ok ht; rw [hf _ _ hy] at ht
  have hm := Carry.forward_both hv.1 hw.1 hm
  have ev := congrArg Prod.fst hv.2; have ei := congrArg Prod.snd hv.2; have ew := congrArg Prod.fst hw.2; have ej := congrArg Prod.snd hw.2
  dsimp only at ev ei ew ej hm
  rw [ev, ei, ew, ej, ht] at hm
  simp only [UScalar.eq_equiv, hc, hq, ← Fin.ext_iff] at h
  unfold Returns.giftsOut; dsimp only; rw [← hm]
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · rw [ite_eq_left e]
  · rw [ite_eq_right e]

end Merrillfront.Law.RustTaxes.Returned.Filing
