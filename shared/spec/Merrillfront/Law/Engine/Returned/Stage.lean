module

public import Merrillfront.Law.Engine.Returned.CanadaYear
public import Merrillfront.Law.Engine.Returned.Filing

/-!
# A person's year up to their sales, in the treaty's order

One lemma for each function of `returns/treaty_stage.rs`: what `member`
returns of a person is what `Returns.Stage` has of them, up to `atSource`
(`MemberOf`), and `canada_returns` gives each one's Canadian return.
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.Treaty

open taxes.returns.treaty_stage taxes.returns.reading Reading Filing Returns CanadaYear

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

section Member

variable {n : ℕ} {year : TaxYear} (g : Given (Fin n) ℕ) (us : TaxTreatment year (Fin n) Wrapper Status US.Rates)
  (paid : Fin n → List (Payment (Fin n) ℕ Item × Option US.Distribution)) (gu gc : Fin n → ℤ) (cs : Fin n → Carry)

/-- `m` holds what the stages before the sales give of `p`. -/
structure MemberOf (m : Member) (p : Fin n) : Prop where
  abroad : m.abroad = g.abroad p
  usGain : m.us_gain.val = gu p
  caGain : m.ca_gain.val = gc p
  short : m.short.val = g.usShort year p
  carried : losses m.carried = (cs p).us.losses
  usTax : kinds m.us_tax = Stage.usTax g us paid gu cs p
  atSource : kinds m.at_source = Stage.atSource g us paid p
  valid : receivedValid m.received
  received : received m.received = Stage.received g us paid gu cs p
  totals : RustTaxes.totals m.totals = (Stage.received g us paid gu cs p).totals

end Member

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}
  {q p : Usize} {P Q : Fin x.people.length} {rs : alloc.vec.Vec Reported} {y : Reported} {k : Kind}
  {gs : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)} {f from' : taxes.PerKind U128}

local notation "Paid" => paidIn x g
local notation "Cs" => Engine.Input.carried (input x)

/-! ## The US tax of income arising in the US -/

theorem us_from_us_ {m : taxes.us.Received} : us_from_us m = .ok f → ∀ k ≠ .gains, kinds f k = usFromUS (received m) k := by
  unfold us_from_us; back; rintro ⟨a, ha, b, hb, rfl⟩ k hk
  have := USA.count (fun d => if d.source = .us then d.taxable else 0) (by each) ha
  cases k <;> simp only [usFromUS, total_filter] <;>
    simp_all [perKind, received, income, amounts, perSource, US.sumOf, total, Function.comp_def]

variable (hd : (input x).Describes g us ca) (hn : Named x) (hf : USA.FiguresOf us.rates x.us_figures)
  (hr : List.Forall₂ (ReportOf g us ca) rs.val (List.finRange x.people.length))
include hd hr

theorem all_totals_ {o : alloc.vec.Vec taxes.us.Totals} (run : all_totals x rs = .ok o) (P : Fin x.people.length) (t)
    (ht : o.val[P.val]? = some t) : totals t = (Stage.received g us Paid (usGain g us) Cs P).totals := by
  refine table_at (R := fun t P => totals t = (Stage.received g us Paid (usGain g us) Cs P).totals) ?_ ht
  refine table_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, p⟩ o; unfold all_totals_loop.body; back
  rintro (⟨h, y, hy, m, hm, t, ht, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · obtain ⟨hv, hm⟩ := us_received hd (P := ⟨p.val, h⟩) rfl (table_at (p := ⟨p.val, h⟩) hr hy) hm
    exact ⟨⟨p.val, h⟩, t, by simp [h], hp, ho, by rw [USA.member_totals hv ht, hm]; rfl⟩
  · exact ⟨by simpa using h, rfl⟩

omit hr in
theorem figures_of (ok : figuresOk x.us_figures) : USA.FiguresOf us.rates x.us_figures := ⟨ok, hd.usFigures⟩

omit hr hd in
theorem us_tax_ (hf : USA.FiguresOf us.rates x.us_figures) {each : alloc.vec.Vec taxes.us.Totals}
    (hg : gs.val.map group = (Stage.groups g us).map lawGroup)
    (ht : ∀ (P : Fin x.people.length) t, each.val[P.val]? = some t →
      totals t = (Stage.received g us Paid (usGain g us) Cs P).totals)
    (hq : q.val = P.val) (hg0 : from'.gains.val = 0) (hi : ∀ k ≠ .gains, kinds from' k = usFromUS (Stage.received g us Paid (usGain g us) Cs P) k) :
    us_tax x gs each q from' = .ok f → kinds f = Stage.usTax g us Paid (usGain g us) Cs P := by
  unfold us_tax; back; rintro ⟨o, ho, h⟩; funext k
  have ho := group_of_ hg hq ho
  unfold Stage.usTax
  have hi : k = .gains ∧ kinds from' k = 0 ∨ k ≠ .gains ∧ kinds from' k = usFromUS (Stage.received g us Paid (usGain g us) Cs P) k := by
    by_cases h : k = .gains
    · exact .inl ⟨h, h ▸ hg0⟩
    · exact .inr ⟨h, hi k h⟩
  cases hL : (Stage.groups g us).find? (P ∈ ·.1) with
  | none =>
    rw [hL, Option.map_none, Option.map_eq_none_iff] at ho; subst ho
    rw [by_kind_ h]; simp [_root_.Merrillfront.share]
  | some G =>
    rw [hL, Option.map_some, Option.map_eq_some_iff] at ho; obtain ⟨⟨v, w⟩, rfl, hG⟩ := ho
    simp only [group, lawGroup, Prod.mk.injEq] at hG
    revert h; back
    rintro ⟨m, hm, t, hT, r, hR, a, ha, b, hb, c, hc, h⟩
    have hR := USA.regular_tax hf hR; have ha := USA.gross ha; have hb := USA.absorbed hb
    have hb : b.val = (totals t).capital.absorbed := hb
    have hT : totals t = US.totals (G.1.map (Stage.received g us Paid (usGain g us) Cs)) := by
      rw [USA.total hT, US.totals, List.map_map]
      exact congrArg _ (pick_ (f := US.Received.totals ∘ Stage.received g us Paid (usGain g us) Cs) ht hG.1 hm)
    rw [by_kind_ h]
    simp only [Option.elim, ← hT, ← hG.2, hR, hc, ha, hb]
    rcases hi with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [h] <;> simp [e, _root_.Merrillfront.share]

omit hd hr in
theorem pick_filter {α β : Type} (l : List α) (c : α → Bool) (h : α → β) :
    (l.filterMap fun e => if c e then some (h e) else none) = (l.filter c).map h := by
  induction l with
  | nil => rfl
  | cons e l ih => by_cases h : c e <;> simp [h, ih]

omit hd hr in
theorem from_us_items_ {k : taxes.Kind} {v : alloc.vec.Vec Row} {o : alloc.vec.Vec (U128 × taxes.treaty.Item)}
    (L : List (Payment (Fin x.people.length) ℕ Item × CanadaUS.Item))
    (h : v.val.map (row P) = L.map fun e => (e, Returns.source g P L e.2)) : from_us_items v k = .ok o →
    o.val.map (fun x => (x.1.val, treatyItem x.2)) =
      (L.filter fun e => e.2.kind = kind k ∧ Returns.source g P L e.2 = .us).map fun e => (e.1.amount, e.2) := by
  intro run
  rw [pick_loop v.val (·.2.val) (·.1.val.map fun x => (x.1.val, treatyItem x.2)) (·.val.map fun x => (x.1.val, treatyItem x.2))
    ((fun e => if e.1.2.kind = kind k ∧ e.2 = .us then some (e.1.1.amount, e.1.2) else none) ∘ row P) ?_ run]
  · have := congrArg (List.filterMap fun e => if e.1.2.kind = kind k ∧ e.2 = Source.us then some (e.1.1.amount, e.1.2) else none) h
    rw [List.filterMap_map, List.filterMap_map] at this
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, this, ← pick_filter, decide_eq_true_eq]; rfl
  · rintro ⟨out, i⟩ o; unfold from_us_items_loop.body; simp only [same_kind, same_source]; back
    rintro (⟨h, r, hr, k', hk, c, rfl, out', ho, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · obtain ⟨k'', hk', e⟩ := item_kind r.item
      obtain rfl : k'' = k' := by simp_all
      refine ⟨r, hr, hi, ?_⟩
      simp only [Function.comp_apply, row, entry, pay, ← e]
      revert ho; grind [source, push_inv]
    · simpa using h

/-! ## What the US would tax a non-citizen -/

omit hr in
theorem at_source_ (hn : Named x) (hf : USA.FiguresOf us.rates x.us_figures) (hq : q.val = P.val) (hy : ReportOf g us ca y P) :
    at_source x q y = .ok f → kinds f = Stage.atSource g us Paid P := by
  have one {k : taxes.Kind} {K b v o} (hK : kind k = K) (h : from_us_items y.us k = .ok v) (ho : taxes.treaty.non_citizen_tax x.us_figures b v = .ok o) :
      o.val = CanadaUS.nonCitizenTax us.rates b (((Stage.xsUS g us Paid P).filter fun e =>
        e.2.kind = K ∧ Returns.source g P (Stage.xsUS g us Paid P) e.2 = .us).map fun e => (e.1.amount, e.2)) := by
    subst hK; rw [USA.non_citizen_tax hf ho, ← from_us_items_ _ hy.rowsUS h]
  unfold at_source; back; rintro ⟨w, hw, a, ha, i, hi, a1, ha1, i1, hi1, a2, ha2, i2, hi2, a3, ha3, i3, hi3, a4, ha4, i4, hi4, a5, ha5, i5, hi5, rfl⟩
  rw [hq] at hw
  have ok : (us.view (g.facts P)).spouse.isSome = core.option.Option.is_some w.us_view.spouse := by
    rw [(of_person hd hw).1]; exact named_some (hn w (List.mem_of_getElem? hw)).us
  funext k; unfold Stage.atSource; rw [ok]
  cases k; exacts [one rfl ha hi, one rfl ha1 hi1, one rfl ha2 hi2, one rfl ha3 hi3, one rfl ha4 hi4, one rfl ha5 hi5]

/-! ## Canada's return -/

omit hd hr in
theorem canada_arising_ (hy : ReportOf g us ca y P) {i : taxes.Income} : canada_arising y = .ok i →
    income i = caArising g P (Stage.xsCA g ca Paid P) (Stage.allCA g ca Paid P) := by
  unfold canada_arising; back; rintro ⟨a, ha, b, hb, c, hc, n, hn, d, hd, e, he, rfl⟩
  have ha := ca_sources P hy.rowsCA ha; have hb := ca_sources P hy.rowsCA hb; have hc := ca_sources P hy.rowsCA hc
  have hd := ca_sources P hy.rowsCA hd; have he := ca_sources P hy.rowsCA he; have hn := USA.nothing hn
  simp only [income, caArising, Income.mk.injEq]
  funext k z; cases k <;> simp [ha, hb, hc, hd, he, hn, kind] <;> rfl

omit hd hr in
theorem canada_income_ (hy : ReportOf g us ca y P) {i : taxes.canada.Income} : canada_income y = .ok i →
    canadaIncome i = caIncome (Stage.xsCA g ca Paid P) (caGain g ca P) := by
  unfold canada_income; back
  rintro ⟨a, ha, n, hn, b, hb, c, hc, o, ho, s, hs, r, hr, i, hi, e, he, t, ht, u, hu, l, hl, m, hm, q, hq, rfl⟩
  have hu := hu.trans (congrArg _ hy.caGain); have hl := (loss hl).trans (by rw [hy.caGain])
  simp only [canadaIncome, caIncome, Canada.Income.mk.injEq]
  have of {pick b} (h : ofIncome pick) := ca_amount P (y := b) hy.rowsCA h
  exact ⟨of (by trivial) ha, of (by trivial) hn, of (by trivial) hb, of (by trivial) hc, of (by trivial) ho, of (by trivial) hs, of (by trivial) hr, rfl,
    of (by trivial) hi, of (by trivial) he, of (by trivial) ht, hu, hl, of (by trivial) hm, of (by trivial) hq⟩

omit hd hr in
theorem age_ {b : taxes.Date} {a : U128} (hb : g.born P = date b) : taxes.returns.age b x.year = .ok a → a.val = g.age P (input x).year := by
  unfold taxes.returns.age Given.age; back; rw [hb]; simp [input, date_year]

omit hr in
theorem canadian_ (hn : Named x) (hq : q.val = P.val) (hy : ReportOf g us ca y P) {o : taxes.canada_year.Member} : canadian x q y = .ok o →
    canadaMember o = Stage.canadian g ca Paid (caGain g ca) Cs P ∧ o.carried.minimum.val.length = 7 ∧ o.carried.gifts.val.length = 5 := by
  unfold canadian; back
  rintro ⟨w, hw, i, hi, ar, har, e, he, v, hv, c, hc, d, hd', rfl⟩
  rw [hq] at hw
  obtain ⟨-, -, h3, h5⟩ := of_person hd hw
  have ok := hn w (List.mem_of_getElem? hw)
  have hg : g.wrapper = wrappers x.wrappers := hd.wrapper
  have hv := Reading.given_of P hv; have hc := premiums P hg hc
  rw [hy.canadian] at hc hv
  have wh : g.withheld P = w.withheld.val := by rw [hd.withheld]; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw; rfl
  have he := age_ (by obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw; exact congrFun hd.born P : g.born P = date w.born) he
  obtain ⟨hd', h7, h5'⟩ := Carry.copy_canada hd'
  refine ⟨?_, by simp [h7, ok.minimum], by simp [h5', ok.gifts]⟩
  simp only [canadaMember, Stage.canadian, canada_income_ hy hi, canada_arising_ hy har, hd', h3, h5, wh, hv, hc, he, carry]
  simp

omit hd hr in
theorem widen {a : U64} {b : I128} : lift (UScalar.hcast .I128 a) = .ok b → b.val = a.val := by
  simp only [lift, Result.ok.injEq]; rintro rfl
  have := a.hBounds; rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le]
  · simp
  · simp at *; omega

/-- **One person's stages.** -/
theorem member_ (hn : Named x) (okf : figuresOk x.us_figures) {each : alloc.vec.Vec taxes.us.Totals}
    (hg : gs.val.map group = (Stage.groups g us).map lawGroup)
    (ht : ∀ (P : Fin x.people.length) t, each.val[P.val]? = some t →
      totals t = (Stage.received g us Paid (usGain g us) Cs P).totals)
    (hq : q.val = P.val) {o : Member} : taxes.returns.treaty_stage.member x rs gs each q = .ok o →
    MemberOf g us Paid (usGain g us) (caGain g ca) Cs o P := by
  unfold taxes.returns.treaty_stage.member; back
  rintro ⟨w, hw, y, hy, r, hr', s1, hs1, s2, hs2, s, hs, fu, hfu, ut, hut, at_, hat, t, ht', rfl⟩
  have hf0 := figures_of hd okf
  rw [hq] at hw hy
  have hy := table_at hr hy; obtain ⟨-, p2, -, p5⟩ := of_person hd hw
  obtain ⟨hv, hr'⟩ := us_received hd hq hy hr'
  have h0 : fu.gains.val = 0 := by revert hfu; unfold us_from_us; back; rintro ⟨_, _, _, _, rfl⟩; rfl
  have hfu := us_from_us_ hfu; rw [hr'] at hfu
  refine ⟨?_, hy.usGain, hy.caGain, ?_, ?_, us_tax_ hf0 hg ht hq h0 hfu hut, at_source_ hd hn hf0 hq hy hat, hv, hr', ?_⟩
  · obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw; exact (congrArg (·.status.residentInCanada) (congrFun hd.facts P)).symm
  · have := hd.shortGain P; have := hd.shortLoss P
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
    rw [hs, widen hs1, widen hs2]; simp only [input] at *; omega
  · rw [p5]; rfl
  · rw [hq] at ht'; exact ht P t ht'

/-- **Everyone's.** -/
theorem members_ (hn : Named x) (okf : figuresOk x.us_figures)
    (hg : gs.val.map group = (Stage.groups g us).map lawGroup) {o : alloc.vec.Vec Member}
    (run : members x rs gs = .ok o) :
    List.Forall₂ (MemberOf g us Paid (usGain g us) (caGain g ca) Cs) o.val (List.finRange x.people.length) := by
  revert run; unfold members; back; rintro ⟨each, hf, run⟩
  refine table_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, p⟩ o; unfold members_loop.body; back
  rintro (⟨h, m, hm, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · exact ⟨⟨p.val, h⟩, m, by simp [h], hp, ho, member_ hd hr hn okf hg (all_totals_ hd hr hf) rfl hm⟩
  · exact ⟨by simpa using h, rfl⟩

/-- **Canada's return for each person it taxes.** -/
theorem canada_returns_ (hn : Named x) (ok : canadaRatesOk x.canada_rates) {ms : alloc.vec.Vec Member}
    (hm : List.Forall₂ (MemberOf g us Paid (usGain g us) (caGain g ca) Cs) ms.val (List.finRange x.people.length))
    {o : alloc.vec.Vec (Option taxes.canada_year.Assessed)} (run : canada_returns x rs ms = .ok o) :
    Table o.val (Option.map canadaAssessed) (Stage.canada g us ca Paid (usGain g us) (caGain g ca) Cs) := by
  refine table_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, p⟩ o; unfold canada_returns_loop.body; back
  rintro (⟨h, w, hw, ⟨tx, m, hm', y, hy, c, hc, a, ha, out', ho, p', hp, rfl⟩ | ⟨tx, out', ho, p', hp, rfl⟩⟩ | ⟨h, rfl⟩)
  · refine ⟨⟨p.val, h⟩, _, by simp [h], hp, ho, ?_⟩
    have view := (of_person (P := ⟨p.val, h⟩) hd hw).2.1
    have hm := table_at (p := ⟨p.val, h⟩) hm hm'
    obtain ⟨hc, h7, h5⟩ := canadian_ (P := ⟨p.val, h⟩) hd hn rfl (table_at (p := ⟨p.val, h⟩) hr hy) hc
    have hu : perKind _ m.us_tax = _ := hm.usTax
    have hs : perKind _ m.at_source = _ := hm.atSource
    show some _ = Stage.canada g us ca Paid (usGain g us) (caGain g ca) Cs ⟨p.val, h⟩
    unfold Stage.canada
    rw [assess_ ok h7 h5 ha, hc, view, canadaForeign, hu, hs, show canadaRates x.canada_rates = ca.rates from hd.canadaRates.symm]
    exact (ite_eq_left tx).symm
  · refine ⟨⟨p.val, h⟩, _, by simp [h], hp, ho, ?_⟩
    have view := (of_person (P := ⟨p.val, h⟩) hd hw).2.1
    show none = Stage.canada g us ca Paid (usGain g us) (caGain g ca) Cs ⟨p.val, h⟩
    unfold Stage.canada; rw [view]
    exact (ite_eq_right tx).symm
  · exact ⟨by simpa using h, rfl⟩

end Merrillfront.Law.RustTaxes.Returned.Treaty
