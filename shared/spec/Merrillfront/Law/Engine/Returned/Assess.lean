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
      (∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < x.people.length) ∧ r.canada.val.length = x.people.length := by
  unfold taxes.returns.assemble; back
  rintro ⟨_, hc, rs, inv, hrs, v, hv, gs, hgs, ms, hms, cr, hcr, rows, hrows, ur, hur, co, hco, so, hso, rfl⟩
  obtain ⟨okf, okr, hn⟩ := check hc
  obtain ⟨hrs, hi⟩ := all_reported hd hrs
  have hv := filers_ hd true hv
  have hgs := us_groups_ hd hn hv hgs
  have hms := Treaty.members_ hd hrs hn okf hgs hms
  have hcr := Treaty.canada_returns_ hd hrs hn okr hms hcr
  have hrows := Sales.members_stages (sales := (input x).sales) hms hcr (fun p => rfl) hrows
  have hur := us_returns_ hn ⟨okf, hd.usFigures⟩ hrows hms hgs hur
  have us_ := map_of (hur.imp fun _ _ h => h.1)
  have hco := all_carried_out_ hd us_ hcr hco
  have hso := sourced_ hrows hso
  refine ⟨?_, ?_, by simpa using hcr.length_eq⟩
  · refine (Returns.mk.injEq ..).mpr ⟨us_, ?_, ?_, hi, ?_⟩
    · funext p; exact (by simp [returns] : (returns _ _).canada p = _).trans (table_get hcr none p)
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

theorem canada_base_ (hl : r.canada.val.length = x.people.length) {o : U128} (run : canada_base x r = .ok o) :
    o.val = Engine.canadaBase (canadaRates x.canada_rates) (returns x.people.length r) (input x).carried := by
  rw [sum_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) (fun p => ((returns x.people.length r).canada p).elim 0 fun c =>
    if Canada.exempt (canadaRates x.canada_rates) c.carries.owing ((input x).carried p).canada.owing then 0 else c.carries.owing) ?_ run]
  · simp [Engine.canadaBase, total, Filing.finRange_eq]
  · have one {t w b o : U128} : instalment_base t w b = .ok o → o.val = if w.val ≤ t.val ∧ b.val ≤ t.val then 0 else w.val := by
      unfold instalment_base; back; grind
    rintro ⟨s, p⟩ o; unfold canada_base_loop.body; back
    rintro (⟨h, w, hw, c, hc, a, ha, s', hs, p', hp, rfl⟩ | ⟨h, rfl⟩)
    · have h : p.val < x.people.length := by simpa [hl] using h
      refine ⟨⟨p.val, h⟩, by simp [h], hp, ?_⟩
      have hc : (returns x.people.length r).canada ⟨p.val, h⟩ = c.map canadaAssessed := by simp [returns, hc]
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
      rw [hc, hs]
      cases c with
      | none => obtain rfl : _ = a := by simpa using ha
                rfl
      | some c => rw [one ha]; exact congrArg (s.val + ·) (if_congr (by simp [Canada.exempt]; rfl) rfl rfl)
    · exact ⟨by simpa [hl] using h, rfl⟩

/-- What the year settles, from its returns. -/
theorem settle_ (h : ∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < x.people.length) (hl : r.canada.val.length = x.people.length)
    {o : taxes.returns.Assessed} : settle x r = .ok o → assessed x.people.length o = (input x).settle (canadaRates x.canada_rates) (returns x.people.length r) := by
  unfold settle; back; rintro ⟨a, ha, b, hb, d, hd, rfl⟩
  exact (Engine.Assessed.mk.injEq ..).mpr ⟨rfl, refund_ h ha, us_base_ hb, canada_base_ hl hd⟩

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

theorem canada_due_ (hl : r.canada.val.length = n) {o : U128} (run : canada_due r = .ok o) :
    o.val = total (List.finRange n) fun p => ((returns n r).canada p).elim 0 (·.due) := by
  rw [sum_loop (List.finRange n) (·.2.val) (·.1.val) (·.val) (fun p => ((returns n r).canada p).elim 0 (·.due)) ?_ run]
  · simp [total]
  · rintro ⟨s, p⟩ o; unfold canada_due_loop.body; back
    rintro (⟨h, c, hc, a, ha, s', hs, p', hp, rfl⟩ | ⟨h, rfl⟩)
    · have h : p.val < n := by simpa [hl] using h
      refine ⟨⟨p.val, h⟩, by simp [h], hp, ?_⟩
      have hc : (returns n r).canada ⟨p.val, h⟩ = c.map canadaAssessed := by simp [returns, hc]
      rw [hc, hs]
      cases c with
      | none => obtain rfl : _ = a := by simpa using ha
                rfl
      | some c => exact congrArg (s.val + ·) (CanadaYear.due_ ha)
    · exact ⟨by simpa [hl] using h, rfl⟩

/-- **Each country's tax on the returns**, the US's less what they refund of the year before's. -/
theorem net_due_ (hd : (input x).Describes g us ca) {o : taxes.returns.Assessed} (run : assess x = .ok o) {a b : I128} (due : net_due o.year o.refund = .ok (a, b)) :
    let r := returns x.people.length o.year
    a.val = ((r.us.map (·.due)).sum : ℕ) - (o.refund.val : ℤ) ∧ b.val = (total (List.finRange x.people.length) fun p => (r.canada p).elim 0 (·.due) : ℕ) := by
  revert run due; unfold assess settle net_due; back
  rintro ⟨r, hr, _, _, _, _, d, _, rfl⟩ ⟨u, hu, v, hv, w, hw, z, hz, c, hc, t, ht, ha, hb⟩
  exact ⟨by rw [← ha, hz, hv, hw, us_due_ hu], by rw [← hb, ht, canada_due_ (assemble_ hd hr).2.2 hc]⟩

end Merrillfront.Law.RustTaxes.Returned
