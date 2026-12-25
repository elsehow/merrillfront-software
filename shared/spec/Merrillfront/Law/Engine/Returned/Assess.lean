module

public import Merrillfront.Law.Engine.Returned.Carrying
public import Merrillfront.Law.Engine.Spec

/-!
# Whatever the Rust's year is, it is the law's

`taxes::returns::assess` checks its input, reads what was reported, and runs
the law's stages in the law's order; each stage's file says what its run
gave. Here they are put together (`assess`).
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned

open taxes.returns Returns Filing Reading USReturns Carrying

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates} {n : ℕ}

/-! ## The returns -/

theorem sourced_ {rows : alloc.vec.Vec sales.MemberSales} {o : alloc.vec.Vec sales.Sources} {R : Fin n → _}
    (hr : Table rows.val Sales.row R) (run : assemble_loop rows (alloc.vec.Vec.new _) 0#usize = .ok o) : Table o.val sourced fun p => (R p).1 := by
  refine table_loop (List.finRange n) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  have len : rows.val.length = n := by simpa using hr.length_eq
  rintro ⟨out, p⟩ o; unfold assemble_loop.body; back
  rintro (⟨h, r, hr', out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · exact ⟨⟨p.val, len ▸ h⟩, _, by simp [← len, h], hp, ho, by rw [← table_at (p := ⟨p.val, len ▸ h⟩) hr hr']; rfl⟩
  · exact ⟨by simpa [len] using h, rfl⟩

/-- A table read by place, with something past its end. -/
theorem table_get {α β : Type} {v : List α} {read : α → β} {f : Fin n → β} (h : Table v read f) (d : β) (p : Fin n) : ((v[p.val]?).map read).getD d = f p := by
  have len : v.length = n := by simpa using h.length_eq
  have e : v[p.val]? = some (v[p.val]'(by omega)) := List.getElem?_eq_getElem _
  rw [e]; exact table_at h e

theorem map_of {α β γ : Type} {l : List α} {l' : List β} {f : α → γ} {f' : β → γ} (h : List.Forall₂ (fun a b => f a = f' b) l l') : l.map f = l'.map f' := by
  induction h <;> simp_all

theorem assemble_ (hd : (input x).Describes g us ca) {r : taxes.returns.Returns} : taxes.returns.assemble x = .ok r →
    returns x.people.length r = Returns.of g us ca (input x).paid (input x).usGains (input x).canadaGains (input x).sales (input x).carried (input x).investment ∧
      (∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < x.people.length) ∧ r.carried.val.length = x.people.length := by
  unfold taxes.returns.assemble; back
  rintro ⟨_, hc, rs, inv, hrs, v, hv, gs, hgs, ms, hms, rows, hrows, ur, hur, w, hw, cr, hcr, co, hco, so, hso, rfl⟩
  obtain ⟨okf, okr, hn⟩ := check hc
  obtain ⟨hrs, hi⟩ := all_reported hd hrs
  have hv := filers_ hd true hv; have hw := filers_ hd false hw
  have hgs := us_groups_ hd hn hv hgs
  have hms := Treaty.members_ hd hrs hn ⟨okf, okr⟩ hgs hms
  have hrows := Sales.members_stages (sales := (input x).sales) hms (fun p => rfl) hrows
  have hur := us_returns_ hn ⟨okf, hd.usFigures⟩ hrows hms hgs hur
  have us_ := map_of (hur.imp fun _ _ h => h.1)
  have hcr := canada_returns_ hd hn okr hrs hms hw hcr
  have hco := all_carried_out_ hd us_ hcr hco
  have hso := sourced_ hrows hso
  refine ⟨?_, ?_, by simpa using hco.length_eq⟩
  · refine (Returns.mk.injEq ..).mpr ⟨us_, hcr, ?_, hi, ?_⟩
    · funext p; exact (by simp [carriedOut] : carriedOut _ co p = _).trans (table_get hco Carry.none p)
    · funext p; exact table_get hso _ p
  · intro u hu m hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    exact ((List.forall₂_iff_get.mp hur).2 i hi (by rwa [← hur.length_eq])).2 m hm

/-! ## What follows from them -/

theorem refund_one {n : ℕ} {c : alloc.vec.Vec (Usize × MovedAll)} (h : ∀ m ∈ c.val, m.1.val < n) {s o : U128}
    (run : refund_loop0_loop0 s c 0#usize = .ok o) : o.val = s.val + total (c.val.filterMap fun m => (person n m.1).map (·, readMoved m.2)) fun x =>
      total [(US.Category.passive, Source.canada), (.passive, .resourced), (.general, .canada), (.general, .resourced)] fun b => (x.2 b.1 b.2).2.back := by
  have := sum_loop c.val (·.2.val) (·.1.val) (·.val) (fun m => total [(US.Category.passive, Source.canada), (.passive, .resourced), (.general, .canada),
    (.general, .resourced)] fun b => (readMoved m.2 b.1 b.2).2.back) ?_ run
  · rw [this]; simp only [UScalar.ofNatCore_val_eq, List.drop_zero]; congr 1
    generalize c.val = l at h
    induction l with
    | nil => rfl
    | cons m l ih =>
      rw [List.map_cons, List.sum_cons, ih fun m hm => h m (by simp [hm]), List.filterMap_cons, show person n m.1 = some ⟨m.1.val, h m (by simp)⟩ from dite_eq_left _]; rfl
  · rintro ⟨s, i⟩ o; unfold refund_loop0_loop0.body; back
    rintro (⟨h, p, m, hm, run⟩ | ⟨h, rfl⟩)
    · obtain ⟨⟨_, ⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩⟩ := m
      revert run; back; rintro ⟨a, ha, b, hb, d, hd, e, he, s', hs, i', hi, rfl⟩
      exact ⟨p, _, hm, hi, by simp [hs, he, hd, hb, ha, total, readMoved, perCategory, perSource, moved]⟩
    · exact ⟨by simpa using h, rfl⟩

variable {r : taxes.returns.Returns}

theorem refund_ (h : ∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < n) {o : U128} (run : refund r = .ok o) : o.val = (returns n r).refund := by
  have := list_loop r.us.val (·.2.val) (fun s l o => (∀ u ∈ l, ∀ m ∈ u.carried.val, m.1.val < n) → o.val = s.1.val + total (l.map (usReturn n)) fun u => total u.carried fun x =>
    total [(US.Category.passive, Source.canada), (.passive, .resourced), (.general, .canada), (.general, .resourced)] fun b => (x.2 b.1 b.2).2.back) ?_ run (by simpa using h)
  · simpa [Returns.refund, returns] using this
  · rintro ⟨s, i⟩ o; unfold refund_loop0.body; back
    rintro (⟨h, u, hu, s', hs, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨u, hu, hi, fun l y ih hl => ?_⟩
      rw [ih fun u hu => hl u (by simp [hu]), refund_one (hl u (by simp)) hs]
      simp only [total, List.map_cons, List.sum_cons, Nat.add_assoc]; rfl
    · exact ⟨by simpa using h, by simp [total]⟩

theorem us_base_ {o : U128} (run : us_base r = .ok o) : o.val = Engine.usBase (returns n r) := by
  rw [sum_loop r.us.val (·.2.val) (·.1.val) (·.val) (fun u => US.priorYear (usReturn n u).due (usReturn n u).agi (decide ((usReturn n u).filing = .separate))) ?_ run]
  · simp [Engine.usBase, returns, total, Function.comp_def]
  · rintro ⟨s, i⟩ o; unfold us_base_loop.body; back
    rintro (⟨h, u, hu, t, ht, b, hb, a, ha, s', hs, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · have hb : b = decide ((usReturn n u).filing = .separate) := Bool.eq_iff_iff.mpr ((USA.is_separate hb).trans decide_eq_true_iff.symm)
      exact ⟨u, hu, hi, by simp only [hs, USA.prior_year ha, USA.owed_total ht, hb]; rfl⟩
    · exact ⟨by simpa using h, rfl⟩

theorem canada_owing_ {c : taxes.returns.CanadaReturn} {o : U128} : canada_owing x c = .ok o →
    ∃ c' w, canadaReturnOf x.people.length c = some c' ∧ o.val = Engine.canadaOwing (input x).withheld c' ∧
      x.people.val[c.person.val]? = some w ∧ (input x).carried c'.person = carry w.carried := by
  unfold canada_owing; back; rintro ⟨a, ha, b, hb, w, hw, h⟩
  have ⟨hp, e⟩ := List.getElem?_eq_some_iff.mp hw
  refine ⟨_, w, by rw [canadaReturnOf, person, dite_eq_left hp]; rfl, ?_, hw, by subst e; rfl⟩
  subst e; rw [h, hb, ha]; rfl

theorem canada_base_ {o : U128} (run : canada_base x r = .ok o) :
    o.val = Engine.canadaBase (canadaRates x.canada_rates) (returns x.people.length r) (input x).withheld (input x).carried := by
  rw [sum_loop r.canada.val (·.2.val) (·.1.val) (·.val) (fun c => (canadaReturnOf x.people.length c).elim 0 fun c =>
    if Canada.exempt (canadaRates x.canada_rates) (Engine.canadaOwing (input x).withheld c) ((input x).carried c.person).canada.owing then 0
      else Engine.canadaOwing (input x).withheld c) ?_ run]
  · simp only [Engine.canadaBase, returns, total, UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add]
    induction r.canada.val with
    | nil => rfl
    | cons c l ih => rw [List.map_cons, List.sum_cons, ih, List.filterMap_cons]; cases canadaReturnOf x.people.length c <;> simp; rfl
  · rintro ⟨s, i⟩ o; unfold canada_base_loop.body; back
    rintro (⟨h, c, hc, w, hw, e, he, a, ha, s', hs, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · obtain ⟨c', w', hc', hw, hp, hcs⟩ := canada_owing_ hw
      refine ⟨c, hc, hi, ?_⟩
      rw [hc', hs]; simp only [Option.elim, Canada.exempt, hcs, ← hw]
      have th : (canadaRates x.canada_rates).instalmentThreshold = x.canada_rates.instalment_threshold.val := rfl
      have ow : (carry w'.carried).canada.owing = w'.carried.canada.owing.val := rfl
      rw [th, ow]; grind
    · exact ⟨by simpa using h, rfl⟩

theorem owing_of_ {c : Option taxes.returns.CanadaReturn} {D : Option (CanadaReturn (Fin x.people.length))}
    (h : c.map (canadaReturnOf x.people.length) = D.map some) {o : U128} (run : owing_of x c = .ok o) :
    o.val = (D.map (Engine.canadaOwing (input x).withheld)).getD 0 := by
  revert run; unfold owing_of
  cases c <;> cases D <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h <;> back
  · rintro rfl; rfl
  · intro run; obtain ⟨c', _, hc, e, _⟩ := canada_owing_ run; obtain rfl := Option.some.inj (hc.symm.trans h); exact e

theorem copy_carry_ {c d : taxes.returns.Carry} {w : U128} : copy_carry c w = .ok d →
    carry d = { carry c with canada := { (carry c).canada with owing := w.val } } := by
  unfold copy_carry; back; rintro ⟨f, hf, e, he, rfl⟩
  have he := RustTaxes.Returned.Carry.copy_canada he
  simp only [canadaCarry, Canada.Carry.mk.injEq] at he
  exact (Law.Carry.mk.injEq ..).mpr ⟨(US.Carry.mk.injEq ..).mpr ⟨left_ hf, rfl⟩, by simp [carry, canadaCarry, he]⟩

theorem settled_ (hl : r.carried.val.length = x.people.length) {o : alloc.vec.Vec taxes.returns.Carry} (run : settled x r = .ok o) :
    carriedOut x.people.length o = Engine.carriedOut (returns x.people.length r) (input x).withheld := by
  have : Table o.val carry (Engine.carriedOut (returns x.people.length r) (input x).withheld) := by
    refine table_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
    rintro ⟨out, p⟩ o; unfold settled_loop.body; back
    rintro (⟨h, c, hc, w, hw, a, ha, d, hd, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
    · have hc := canada_of_ (P := (⟨p.val, hl ▸ h⟩ : Fin x.people.length)) rfl hc
      have hw := owing_of_ hc hw
      refine ⟨⟨p.val, hl ▸ h⟩, d, by simp [← hl, h], hp, ho, ?_⟩
      have ha : carriedOut x.people.length r.carried ⟨p.val, hl ▸ h⟩ = carry a := by simp [carriedOut, ha]
      rw [copy_carry_ hd, hw, ← ha]; rfl
    · exact ⟨by simpa [hl] using h, rfl⟩
  funext p; exact (by simp [carriedOut] : carriedOut _ o p = _).trans (table_get this Carry.none p)

/-- What the year settles, from its returns. -/
theorem settle_ (h : ∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < x.people.length) (hl : r.carried.val.length = x.people.length)
    {o : taxes.returns.Assessed} : settle x r = .ok o → assessed x.people.length o = (input x).settle (canadaRates x.canada_rates) (returns x.people.length r) := by
  unfold settle; back; rintro ⟨a, ha, b, hb, d, hd, cs, hc, rfl⟩
  exact (Engine.Assessed.mk.injEq ..).mpr ⟨rfl, refund_ h ha, us_base_ hb, canada_base_ hd, settled_ hl hc⟩

/-- **Whatever `assess` returns for a year is the law's**: for every household
and every country's treatment of the year that the input describes. -/
theorem assess_ (hd : (input x).Describes g us ca) {o : taxes.returns.Assessed} : assess x = .ok o →
    assessed x.people.length o = (input x).assess g us ca := by
  unfold assess; back; rintro ⟨r, hr, run⟩
  obtain ⟨e, h, hl⟩ := assemble_ hd hr
  rw [settle_ h hl run, e, show canadaRates x.canada_rates = ca.rates from hd.canadaRates.symm]; rfl

/-! ## What is owed for the year -/

theorem us_due_ {o : U128} (run : us_due r = .ok o) : o.val = ((returns n r).us.map (·.due)).sum := by
  rw [sum_loop r.us.val (·.2.val) (·.1.val) (·.val) (fun u => (usReturn n u).due) ?_ run]
  · simp [returns, Function.comp_def]
  · rintro ⟨s, i⟩ o; unfold us_due_loop.body; back
    rintro (⟨h, u, hu, t, ht, s', hs, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨u, hu, hi, by simp only [hs, USA.owed_total ht]; rfl⟩
    · exact ⟨by simpa using h, rfl⟩

theorem canada_due_ (h : ∀ c ∈ r.canada.val, c.person.val < n) {o : U128} (run : canada_due r = .ok o) : o.val = ((returns n r).canada.map (·.due)).sum := by
  rw [sum_loop r.canada.val (·.2.val) (·.1.val) (·.val) (fun c => c.federal.val + c.provincial.val + c.recovery.val + c.contributions.val) ?_ run]
  · simp only [returns, UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add]
    generalize r.canada.val = l at h
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.map_cons, List.sum_cons, ih fun c hc => h c (by simp [hc]), List.filterMap_cons, canadaReturnOf, person, dite_eq_left (h c (by simp))]; rfl
  · rintro ⟨s, i⟩ o; unfold canada_due_loop.body; back
    rintro (⟨h, c, hc, a, ha, b, hb, d, hd, s', hs, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨c, hc, hi, by simp only [hs, hd, hb, ha]⟩
    · exact ⟨by simpa using h, rfl⟩

/-- Everyone whose return the base is figured on is one of the household. -/
theorem canada_people {o : U128} (run : canada_base x r = .ok o) : ∀ c ∈ r.canada.val, c.person.val < x.people.length := by
  refine list_loop r.canada.val (·.2.val) (fun _ l _ => ∀ c ∈ l, c.person.val < x.people.length) ?_ run
  rintro ⟨s, i⟩ o; unfold canada_base_loop.body canada_owing; back
  rintro (⟨h, c, hc, _, ⟨_, _, _, _, w, hw, _⟩, _, _, _, _, _, _, i', hi, rfl⟩ | ⟨h, rfl⟩)
  · exact ⟨c, hc, hi, fun l y ih d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ (List.getElem?_eq_some_iff.mp hw).1) (ih d)⟩
  · exact ⟨by simpa using h, by simp⟩

/-- **Each country's tax on the returns**, the US's less what they refund of the year before's. -/
theorem net_due_ {o : taxes.returns.Assessed} (run : assess x = .ok o) {a b : I128} (due : net_due o.year o.refund = .ok (a, b)) :
    let r := returns x.people.length o.year
    a.val = ((r.us.map (·.due)).sum : ℕ) - (o.refund.val : ℤ) ∧ b.val = ((r.canada.map (·.due)).sum : ℕ) := by
  revert run due; unfold assess settle net_due; back
  rintro ⟨r, hr, _, _, _, _, d, hd, _, _, rfl⟩ ⟨u, hu, v, hv, w, hw, z, hz, c, hc, t, ht, ha, hb⟩
  exact ⟨by rw [← ha, hz, hv, hw, us_due_ hu], by rw [← hb, ht, canada_due_ (canada_people hd) hc]⟩

end Merrillfront.Law.RustTaxes.Returned
