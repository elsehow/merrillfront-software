module

public import Merrillfront.Law.Engine.Returned.Residents
public import Merrillfront.Law.Engine.Spec

/-!
# Whatever the Rust's year is, it is the law's

`taxes::returns::assess` checks its input, reads what was reported, and asks
the treaty for the year's returns; each file says what its part gave. Here
they are put together (`assess_`).
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned

open taxes.returns Filing Reading Residents

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates} {n : ℕ}

/-! ## The returns -/

/-- Whoever carries nothing in. -/
theorem carry_none {c : taxes.returns.Carry} : taxes.returns.carry_none = .ok c → carry c = Law.Carry.none := by
  unfold taxes.returns.carry_none taxes.us.year.carry_none taxes.us.year.none_carried taxes.canada.year.carry_none; back
  rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨m, hm, g, hg, rfl⟩, rfl⟩
  have foreign : (usCarry ⟨⟨⟨a, a, a⟩, ⟨a, a, a⟩⟩, ⟨0#u128, 0#u128⟩⟩).foreign = fun _ _ => .none := by
    funext k s; cases k <;> cases s <;> exact Carry.none_from ha
  refine (Law.Carry.mk.injEq ..).mpr ⟨(US.Carry.mk.injEq ..).mpr ⟨foreign, rfl⟩, ?_⟩
  simp [canadaCarry, Canada.Carry.none, Carry.forward_eq (n := 7) (l := m) (by simp [Carry.zeros hm]), Carry.forward_eq (n := 5) (l := g) (by simp [Carry.zeros hg]),
    Forward.none, nums, Carry.zeros hm, Carry.zeros hg]

theorem canada_out_ {r : Option taxes.canada.year.Assessed} {c o : taxes.canada.year.Carry} : canada_out r c = .ok o →
    canadaCarry o = (r.map canadaAssessed).elim { canadaCarry c with owing := 0 } (·.carries) := by
  unfold canada_out; cases r <;> back
  · rintro ⟨d, hd, rfl⟩; have := (Carry.copy_canada hd).1
    simp only [canadaCarry, Canada.Carry.mk.injEq] at this ⊢; simp [this]
  · intro h; exact (Carry.copy_canada h).1

/-- **What each person carries out of the year.** -/
theorem all_carried_out_ (hd : (input x).Describes g us ca) {both : taxes.treaty_year.Year} {U : List (US.Assessed (Fin x.people.length))}
    {D : Fin x.people.length → Option Canada.Assessed} (hu : both.us.val.map (usAssessed x.people.length) = U)
    (hc : Table both.canada.val (Option.map canadaAssessed) D) {o : alloc.vec.Vec taxes.returns.Carry} (run : all_carried_out x both = .ok o) :
    Table o.val carry fun p => ⟨US.carries U p ((input x).carried p).us, (D p).elim { ((input x).carried p).canada with owing := 0 } (·.carries)⟩ := by
  refine table_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, p⟩ o; unfold all_carried_out_loop.body; back
  rintro (⟨h, w, hw, a, ha, c, hc', b, hb, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · refine ⟨⟨p.val, h⟩, _, by simp [h], hp, ho, ?_⟩
    have ha := USYear.carries_ (P := ⟨p.val, h⟩) rfl ha
    have hb := canada_out_ hb; rw [table_at (p := ⟨p.val, h⟩) hc hc'] at hb
    rw [(of_person (P := ⟨p.val, h⟩) hd hw).2.2.2, ← hu]
    exact (Law.Carry.mk.injEq ..).mpr ⟨ha, hb⟩
  · exact ⟨by simpa using h, rfl⟩

/-- A table read by place, with something past its end. -/
theorem table_get {α β : Type} {v : List α} {read : α → β} {f : Fin n → β} (h : Table v read f) (d : β) (p : Fin n) : ((v[p.val]?).map read).getD d = f p := by
  have len : v.length = n := by simpa using h.length_eq
  have e : v[p.val]? = some (v[p.val]'(by omega)) := List.getElem?_eq_getElem _
  rw [e]; exact table_at h e

theorem assemble_ (hd : (input x).Describes g us ca) {r : taxes.returns.Returns} : taxes.returns.assemble x = .ok r →
    returns x.people.length r = Returns.of g us ca (input x).paid (input x).usGains (input x).usShort (input x).canadaGains (input x).carried (input x).investment ∧
      (∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < x.people.length) ∧ r.canada.val.length = x.people.length := by
  unfold taxes.returns.assemble; back
  rintro ⟨_, hc, rs, inv, hrs, v, hv, gs, hgs, of, hof, both, hy, co, hco, rfl⟩
  obtain ⟨okf, okr, hn⟩ := check hc
  obtain ⟨hrs, hi⟩ := all_reported hd hrs
  have hgs := us_groups_ hd hn (filers_ hd true hv) hgs
  obtain ⟨us_, among, ca_⟩ := TreatyYear.year_ ⟨okf, hd.usFigures⟩ okr hgs (residents_ hd hn hrs hof) hy
  have hco := all_carried_out_ hd us_ ca_ hco
  rw [show canadaRates x.canada_rates = ca.rates from hd.canadaRates.symm] at us_ ca_ hco
  refine ⟨(Returns.mk.injEq ..).mpr ⟨us_, ?_, ?_, hi⟩, among, by simpa using ca_.length_eq⟩
  · funext p; exact (by simp [returns] : (returns _ _).canada p = _).trans (table_get ca_ none p)
  · funext p; exact (by simp [carriedOut] : carriedOut _ co p = _).trans (table_get hco Carry.none p)

/-! ## What follows from them -/

variable {r : taxes.returns.Returns}

theorem refund_ (h : ∀ u ∈ r.us.val, ∀ m ∈ u.carried.val, m.1.val < n) {o : U128} (run : refund r = .ok o) : o.val = (returns n r).refund := by
  have := list_loop r.us.val (·.2.val) (fun s l o => (∀ u ∈ l, ∀ m ∈ u.carried.val, m.1.val < n) →
    o.val = s.1.val + total (l.map (usAssessed n)) (·.refund)) ?_ run (by simpa using h)
  · simpa [Returns.refund, returns] using this
  · rintro ⟨s, i⟩ o; unfold refund_loop.body; back
    rintro (⟨h, u, hu, a, ha, s', hs, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨u, hu, hi, fun l y ih hl => ?_⟩
      rw [ih fun u hu => hl u (by simp [hu]), hs, USYear.refund_ (hl u (by simp)) ha]
      simp only [total, List.map_cons, List.sum_cons, Nat.add_assoc]
    · exact ⟨by simpa using h, by simp [total]⟩

theorem us_base_ {o : U128} (run : us_base r = .ok o) : o.val = Engine.usBase (returns n r) := by
  rw [sum_loop r.us.val (·.2.val) (·.1.val) (·.val) (fun u => US.priorYear (usAssessed n u).due (usAssessed n u).agi (decide ((usAssessed n u).filing = .separate))) ?_ run]
  · simp [Engine.usBase, returns, total, Function.comp_def]
  · rintro ⟨s, i⟩ o; unfold us_base_loop.body; back
    rintro (⟨h, u, hu, t, ht, b, hb, a, ha, s', hs, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · have hb : b = decide ((usAssessed n u).filing = .separate) := Bool.eq_iff_iff.mpr ((USA.is_separate hb).trans decide_eq_true_iff.symm)
      exact ⟨u, hu, hi, by simp only [hs, USA.prior_year ha, USYear.due_ (n := n) ht, hb]; rfl⟩
    · exact ⟨by simpa using h, rfl⟩

theorem canada_base_ (hl : r.canada.val.length = x.people.length) {o : U128} (run : canada_base x r = .ok o) :
    o.val = Engine.canadaBase (canadaRates x.canada_rates) (returns x.people.length r) (input x).carried := by
  rw [sum_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) (fun p => ((returns x.people.length r).canada p).elim 0 fun c =>
    if Canada.exempt (canadaRates x.canada_rates) c.carries.owing ((input x).carried p).canada.owing then 0 else c.carries.owing) ?_ run]
  · simp [Engine.canadaBase, total, Filing.finRange_eq]
  · have one {w b o : U128} : instalment_base x.canada_rates w b = .ok o → o.val = if Canada.exempt (canadaRates x.canada_rates) w.val b.val then 0 else w.val := by
      unfold instalment_base; back; rintro ⟨e, he, h⟩; rw [← CA.exempt he]; grind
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
      | some c => rw [one ha]; rfl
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
  rw [sum_loop r.us.val (·.2.val) (·.1.val) (·.val) (fun u => (usAssessed n u).due) ?_ run]
  · simp [returns, Function.comp_def]
  · rintro ⟨s, i⟩ o; unfold us_due_loop.body; back
    rintro (⟨h, u, hu, t, ht, s', hs, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨u, hu, hi, by simp only [hs, USYear.due_ (n := n) ht]⟩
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
