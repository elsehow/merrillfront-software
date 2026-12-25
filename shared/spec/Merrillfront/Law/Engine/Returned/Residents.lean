module

public import Merrillfront.Law.Engine.Returned.Filing
public import Merrillfront.Law.Engine.Returned.TreatyYear

/-!
# What the treaty reads of everyone

One lemma for each function of `returns/residents.rs`, up to `residents_`:
each person's year as each country reads it (`Returns.resident`).
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.Residents

open taxes.returns.residents taxes.returns.reading Reading Filing
open USA (kinds)

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}
  {q : Usize} {P : Fin x.people.length} {y : Reported}

/-- What the year taxes of `p`'s gains, long and short to the US, and to Canada. -/
abbrev usLong (x : taxes.returns.Input) (g : Given (Fin x.people.length) ℕ) (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (p : Fin x.people.length) := us.taxed g.wrapper ((input x).usGains p)
abbrev usShort (x : taxes.returns.Input) (g : Given (Fin x.people.length) ℕ) (us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates)
    (p : Fin x.people.length) := us.taxed g.wrapper ((input x).usShort p)
abbrev caGain (x : taxes.returns.Input) (g : Given (Fin x.people.length) ℕ) (ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates)
    (p : Fin x.people.length) := (ca.taxed g.wrapper ((input x).canadaGains p)).sum

omit P in
theorem age_ {P : Fin x.people.length} {b : taxes.Date} {a : U128} (hb : g.born P = date b) : taxes.returns.age b x.year = .ok a → a.val = g.age P (input x).year := by
  unfold taxes.returns.age Given.age; back; rw [hb]; simp [input, date_year]

/-! ## As the US reads it -/

theorem us_received_ (hd : (input x).Describes g us ca) (hq : q.val = P.val) (h : ReportOf g us ca y P) {m : taxes.us.tax_return.Received} (run : us_received x q y = .ok m) :
    receivedValid m ∧ received m = (Returns.american g us (paidIn x g P) ((input x).carried P) P (usLong x g us P) (usShort x g us P)).received := by
  revert run; unfold us_received; back
  rintro ⟨who, hw, wa, hwa, int, hint, di, hdi, gn, hgn, gs, hgs, no, hno, ql, hql, ds, hds, be, hbe, ag, hag, lo, hlo, sg, hsg, sl, hsl, ca', hca, rfl⟩
  rw [hq] at hw; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have hg : g.wrapper = wrappers x.wrappers := hd.wrapper
  have ha : (g.facts P).status.residentInCanada = x.people.val[P.val].facts.status.resident_in_canada := by rw [hd.facts]; rfl
  have rows := h.us
  have wages := us_income P rows (by simp [kind]) hwa
  have interest := us_income P rows (by simp [kind]) hint
  have dividends := us_income P rows (by simp [kind]) hdi
  have qualified := us_qualified P rows hql
  have ben := us_benefits P rows hbe
  have cash := given_of P hca
  have gains : amounts gs = fun s => if s = .us then ((usLong x g us P).map Int.toNat).sum else 0 := by
    rw [usLong, hg]; exact (USA.all_at hgs).trans (by rw [gains_ (hg ▸ hd.usShelters) rfl hgn]; rfl)
  have none : ∀ k s, k = .pensions ∨ k = .benefits → Returns.usIncome (Returns.items g us.shelters ((paidIn x g P).map (·.1))) k s = 0 := by
    rintro k s (rfl | rfl) <;> simp [Returns.usIncome, Returns.amount, total]
  have nothing := USA.nothing hno
  have inc : income { wages := wa, interest := int, dividends := di, gains := gs, pensions := no, benefits := no } =
      ⟨fun k s => if k = .gains then (if s = .us then ((usLong x g us P).map Int.toNat).sum else 0)
        else Returns.usIncome (Returns.items g us.shelters ((paidIn x g P).map (·.1))) k s⟩ := by
    simp only [income, Income.mk.injEq]; funext k s
    cases k <;> simp [wages, interest, dividends, gains, nothing, none, kind]
  refine ⟨fun s => ?_, ?_⟩
  · rw [qualified, dividends]; exact Returns.usQualified_le _ s
  simp only [received, Returns.american, Returns.usReceived, US.Received.mk.injEq]
  refine ⟨inc, ?_, ?_, ?_, age_ (congrFun hd.born P) hag, ?_, rfl, ?_, ?_, ?_, ha.symm, ?_, ?_⟩
  · funext s
    simpa [inc, qualified] using Returns.usQualified_le (Returns.items g us.shelters ((paidIn x g P).map (·.1))) s
  · rw [USA.copy_distributions hds]; exact h.distributions
  · rw [ben, ← ha]; rfl
  · rw [losses_ (hg ▸ hd.usShelters) rfl hlo, ← hg]; rfl
  · rw [cash, h.paid]
  · exact (hd.currencyLoss P).symm
  · exact (hd.currencyGain P).symm
  · rw [gains_ (hg ▸ hd.usShelters) rfl hsg, ← hg]; rfl
  · rw [losses_ (hg ▸ hd.usShelters) rfl hsl, ← hg]; rfl

theorem copy_sources_ {c o : taxes.PerSource taxes.us.carryover.Carried} : copy_sources c = .ok o →
    perSource carried o = perSource carried c ∧ ∀ s, Carry.ten (perSource id c s) → Carry.ten (perSource id o s) := by
  have ten {c d : taxes.us.carryover.Carried} (h : taxes.us.carryover.copy_carried c = .ok d) : Carry.ten c → Carry.ten d := by
    revert h; unfold taxes.us.carryover.copy_carried Carry.ten; back; rintro ⟨l, hl, rfl⟩; rw [Carry.copy_list hl]; exact id
  unfold copy_sources; back; rintro ⟨a, ha, b, hb, c, hc, rfl⟩
  refine ⟨?_, fun s => ?_⟩
  · funext s; cases s; exacts [Carry.copy_carried ha, Carry.copy_carried hb, Carry.copy_carried hc]
  · cases s; exacts [ten ha, ten hb, ten hc]

theorem american_ (hd : (input x).Describes g us ca) (hn : Named x) (hq : q.val = P.val) (hy : ReportOf g us ca y P) {o : taxes.us.year.Member} :
    american x q y = .ok o → USYear.MemberOf o (Returns.american g us (paidIn x g P) ((input x).carried P) P (usLong x g us P) (usShort x g us P)) := by
  unfold american; back; rintro ⟨w, hw, m, hm, a, ha, b, hb, rfl⟩
  obtain ⟨hv, hm⟩ := us_received_ hd hq hy hm
  rw [hq] at hw; have ok := (hn w (List.mem_of_getElem? hw)).foreign; have hc := (of_person hd hw).2.2.2
  obtain ⟨ha, ha'⟩ := copy_sources_ ha; obtain ⟨hb, hb'⟩ := copy_sources_ hb
  refine ⟨hv, fun c s => ?_, (US.Member.mk.injEq ..).mpr ⟨hm, ?_⟩⟩
  · cases c; exacts [ha' s (ok .passive s), hb' s (ok .general s)]
  · rw [hc]; funext c; cases c; exacts [ha, hb]

/-! ## As Canada reads it -/

theorem canada_arising_ (hy : ReportOf g us ca y P) {i : taxes.Income} : canada_arising y = .ok i →
    income i = Returns.caArising (Returns.items g ca.shelters ((paidIn x g P).map (Returns.included g))) (Returns.items g ca.shelters ((paidIn x g P).map (·.1))) := by
  unfold canada_arising; back; rintro ⟨a, ha, b, hb, c, hc, n, hn, d, hd, e, he, rfl⟩
  have ha := ca_sources P hy.canada ha; have hb := ca_sources P hy.canada hb; have hc := ca_sources P hy.canada hc
  have hd := ca_sources P hy.canada hd; have he := ca_sources P hy.canada he; have hn := USA.nothing hn
  simp only [income, Returns.caArising, Income.mk.injEq]
  funext k z; cases k <;> simp [ha, hb, hc, hd, he, hn, kind] <;> rfl

theorem canada_income_ (hy : ReportOf g us ca y P) {gain : I128} {i : taxes.canada.income_tax.Income} : canada_income y gain = .ok i →
    canadaIncome i = Returns.caIncome (Returns.items g ca.shelters ((paidIn x g P).map (Returns.included g))) gain.val := by
  unfold canada_income; back
  rintro ⟨a, ha, n, hn, b, hb, c, hc, o, ho, s', hs', s, hs, r, hr, i, hi, e, he, t, ht, u, hu, l, hl, m, hm, q, hq, rfl⟩
  have hl := loss hl
  simp only [canadaIncome, Returns.caIncome, Canada.Income.mk.injEq]
  have of {pick b} (h : ofIncome pick) := ca_amount P (y := b) hy.canada h
  exact ⟨of (by trivial) ha, of (by trivial) hn, of (by trivial) hb, of (by trivial) hc, of (by trivial) ho, by rw [exempt_ hs, of (by trivial) hs']; rfl, of (by trivial) hr, rfl,
    of (by trivial) hi, of (by trivial) he, of (by trivial) ht, hu, hl, of (by trivial) hm, of (by trivial) hq⟩

theorem canadian_ (hd : (input x).Describes g us ca) (hn : Named x) (hq : q.val = P.val) (hy : ReportOf g us ca y P) {o : taxes.canada.year.Member} :
    canadian x q y = .ok o → canadaMember o = Returns.canadian g ca (paidIn x g P) ((input x).carried P) P (caGain x g ca P) ∧
      o.carried.minimum.val.length = 7 ∧ o.carried.gifts.val.length = 5 := by
  unfold canadian; back
  rintro ⟨w, hw, z, hz, i, hi, ar, har, e, he, v, hv, c, hc, d, hd', rfl⟩
  rw [hq] at hw
  obtain ⟨-, -, h3, h5⟩ := of_person hd hw
  have ok := hn w (List.mem_of_getElem? hw)
  have hg : g.wrapper = wrappers x.wrappers := hd.wrapper
  have hz := net_ (hg ▸ hd.canadaShelters) rfl hz
  have hv := Reading.given_of P hv; have hc := premiums P hg hc
  rw [hy.canadian] at hc hv
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have wh : g.withheld P = (x.people.val[P.val]).withheld.val := by rw [hd.withheld]; rfl
  have he := age_ (congrFun hd.born P : g.born P = date (x.people.val[P.val]).born) he
  obtain ⟨hd', h7, h5'⟩ := Carry.copy_canada hd'
  refine ⟨?_, by simp [h7, ok.minimum], by simp [h5', ok.gifts]⟩
  simp only [canadaMember, Returns.canadian, canada_income_ hy hi, canada_arising_ hy har, hd', h3, h5, wh, hv, hc, he, carry, caGain, hz, hg]
  simp; rfl

/-! ## Everyone -/

theorem from_us_ {v : alloc.vec.Vec Row} {o : alloc.vec.Vec (U128 × taxes.treaty.Item)} {L : List (Payment (Fin x.people.length) ℕ Item × CanadaUS.Item)}
    (h : v.val.map (row P) = L.map fun e => (e, Returns.source L e.2)) : from_us v = .ok o →
    o.val.map TreatyYear.paidItem = (L.filter fun e => Returns.source L e.2 = .us).map fun e => (e.1.amount, e.2) := by
  intro run
  rw [pick_loop v.val (·.2.val) (·.1.val.map TreatyYear.paidItem) (·.val.map TreatyYear.paidItem)
    ((fun e => if e.2 = .us then some (e.1.1.amount, e.1.2) else none) ∘ row P) ?_ run]
  · rw [UScalar.ofNatCore_val_eq, List.drop_zero, ← List.filterMap_map, h, List.filterMap_map]
    show [] ++ _ = _; rw [List.nil_append]; generalize Returns.source L = src; clear h run
    induction L with
    | nil => rfl
    | cons e L ih => by_cases h : src e.2 = .us <;> simp_all
  · rintro ⟨out, i⟩ o; unfold from_us_loop.body; simp only [same_source]; back
    rintro (⟨h, r, hr, c, rfl, out', ho, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨r, hr, hi, ?_⟩
      simp only [Function.comp_apply, row, entry, pay]
      revert ho; grind [source, push_inv, TreatyYear.paidItem]
    · simpa using h

theorem residents_ (hd : (input x).Describes g us ca) (hn : Named x) {rs : alloc.vec.Vec Reported}
    (hr : List.Forall₂ (ReportOf g us ca) rs.val (List.finRange x.people.length)) {o : taxes.treaty_year.Residents} (run : residents x rs = .ok o) :
    TreatyYear.ResidentsOf o fun p => Returns.resident g us ca (paidIn x g p) ((input x).carried p) p (usLong x g us p) (usShort x g us p) (caGain x g ca p) := by
  revert run; unfold residents; back; rintro ⟨a, b, c, d, run, rfl⟩
  let S := alloc.vec.Vec taxes.us.year.Member × alloc.vec.Vec (Option taxes.canada.year.Member) × alloc.vec.Vec (alloc.vec.Vec (U128 × taxes.treaty.Item)) ×
    alloc.vec.Vec Bool × Usize
  have step (s : S) o (h : residents_loop.body x rs s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = .ok o) : match o with
      | .done y => (List.finRange x.people.length)[s.2.2.2.2.val]? = none ∧ y = (s.1, s.2.1, s.2.2.1, s.2.2.2.1)
      | .cont s' => ∃ (p : Fin x.people.length) (a : taxes.us.year.Member) (b : Option taxes.canada.year.Member) (c : alloc.vec.Vec (U128 × taxes.treaty.Item))
          (d : Bool), ((List.finRange x.people.length)[s.2.2.2.2.val]? = some p ∧ s'.2.2.2.2.val = s.2.2.2.2.val + 1) ∧
          (s'.1.val = s.1.val ++ [a] ∧ s'.2.1.val = s.2.1.val ++ [b] ∧ s'.2.2.1.val = s.2.2.1.val ++ [c] ∧ s'.2.2.2.1.val = s.2.2.2.1.val ++ [d]) ∧
          let R := Returns.resident g us ca (paidIn x g p) ((input x).carried p) p (usLong x g us p) (usShort x g us p) (caGain x g ca p)
          USYear.MemberOf a R.american ∧ TreatyYear.CanadianOf b R.canadian ∧ c.val.map TreatyYear.paidItem = R.arising ∧ d = R.married := by
    revert h; unfold residents_loop.body; back
    rintro (⟨h, w, hw, y, hy, m, hm, a, ha, ⟨tx, m', hm', b, hb, i, hi, c, hc, d, hd', p, hp, rfl⟩ | ⟨tx, b, hb, i, hi, c, hc, d, hd', p, hp, rfl⟩⟩ | ⟨h, rfl⟩)
    all_goals try
      let P : Fin x.people.length := ⟨s.2.2.2.2.val, h⟩
      have hy := table_at (p := P) hr hy
      obtain ⟨v1, v2, -, -⟩ := of_person (P := P) hd hw
      have married : core.option.Option.is_some w.us_view.spouse = (us.view (g.facts P)).spouse.isSome := by
        rw [v1]; exact (named_some (hn w (List.mem_of_getElem? hw)).us).symm
    · refine ⟨P, m, _, i, _, ⟨by simp [P, h], hp⟩, ⟨ha, hb, hc, hd'⟩, american_ hd hn rfl hy hm, ?_, from_us_ hy.us hi, married⟩
      obtain ⟨hm', L⟩ := canadian_ (P := P) hd hn rfl hy hm'
      refine ⟨?_, fun _ e => Option.some_inj.mp e ▸ L⟩
      unfold Returns.resident; rw [v2]; exact (congrArg some hm').trans (ite_eq_left tx).symm
    · refine ⟨P, m, _, i, _, ⟨by simp [P, h], hp⟩, ⟨ha, hb, hc, hd'⟩, american_ hd hn rfl hy hm, ?_, from_us_ hy.us hi, married⟩
      refine ⟨?_, by simp⟩
      unfold Returns.resident; rw [v2]; exact (ite_eq_right tx).symm
    · exact ⟨by simpa using h, rfl⟩
  constructor
  · refine table_loop (List.finRange _) (·.2.2.2.2.val) (·.1.val) (·.1.val) _ (fun s o h => ?_) run (by simp)
    have := step s o h; cases o with
    | done => exact ⟨this.1, by rw [this.2]⟩
    | cont => obtain ⟨p, a, b, c, d, h, k, R⟩ := this; exact ⟨p, a, h.1, h.2, k.1, R.1⟩
  · refine table_loop (List.finRange _) (·.2.2.2.2.val) (·.2.1.val) (·.2.1.val) _ (fun s o h => ?_) run (by simp)
    have := step s o h; cases o with
    | done => exact ⟨this.1, by rw [this.2]⟩
    | cont => obtain ⟨p, a, b, c, d, h, k, R⟩ := this; exact ⟨p, b, h.1, h.2, k.2.1, R.2.1⟩
  · refine table_loop (List.finRange _) (·.2.2.2.2.val) (·.2.2.1.val) (·.2.2.1.val) _ (fun s o h => ?_) run (by simp)
    have := step s o h; cases o with
    | done => exact ⟨this.1, by rw [this.2]⟩
    | cont => obtain ⟨p, a, b, c, d, h, k, R⟩ := this; exact ⟨p, c, h.1, h.2, k.2.2.1, R.2.2.1⟩
  · refine table_loop (List.finRange _) (·.2.2.2.2.val) (·.2.2.2.1.val) (·.2.2.2.val) _ (fun s o h => ?_) run (by simp)
    have := step s o h; cases o with
    | done => exact ⟨this.1, by rw [this.2]⟩
    | cont => obtain ⟨p, a, b, c, d, h, k, R⟩ := this; exact ⟨p, d, h.1, h.2, k.2.2.2, R.2.2.2⟩

end Merrillfront.Law.RustTaxes.Returned.Residents
