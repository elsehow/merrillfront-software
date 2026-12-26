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

variable {x : taxes.returns.Input} {q : Usize} {P : Fin x.people.length} {y : Reported}

/-- What the year taxes of `p`'s gains, long and short to the US, and to Canada. -/
abbrev longIn (x : taxes.returns.Input) (p : Fin x.people.length) := Returns.taxed (given x) (yearOf x) (usLong x p)
abbrev shortIn (x : taxes.returns.Input) (p : Fin x.people.length) := Returns.taxed (given x) (yearOf x) (usShort x p)
abbrev gainIn (x : taxes.returns.Input) (p : Fin x.people.length) := (Returns.taxed (given x) (yearOf x) (canadaGains x p)).sum

omit P in
theorem age_ {P : Fin x.people.length} {b : taxes.Date} {a : U128} (hb : (given x).born P = date b) : taxes.returns.age b x.year = .ok a → a.val = (given x).age P (yearOf x) := by
  unfold taxes.returns.age Given.age; back; rw [hb]; simp [yearOf, date_year]

/-! ## As the US reads it -/

theorem us_received_ (hq : q.val = P.val) (h : ReportOf x y P) {m : taxes.us.tax_return.Received} (run : us_received x q y = .ok m) :
    received m = (Returns.american (given x) (yearOf x) (paidIn x P) (carriedIn x P) P (longIn x P) (shortIn x P)).received := by
  revert run; unfold us_received; back
  rintro ⟨who, hw, wa, hwa, int, hint, di, hdi, gn, hgn, gs, hgs, no, hno, ql, hql, ds, hds, ag, hag, lo, hlo, sg, hsg, sl, hsl, rfl⟩
  rw [hq] at hw; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have hg : (given x).wrapper = wrappers x.wrappers := rfl
  have rows := h.us
  have wages := us_income P rows (by simp [kind]) hwa
  have interest := us_income P rows (by simp [kind]) hint
  have dividends := us_income P rows (by simp [kind]) hdi
  have qualified := us_qualified P rows hql
  have gains : amounts gs = fun s => if s = .us then ((longIn x P).map Int.toNat).sum else 0 := by
    exact (USA.all_at hgs).trans (by rw [gains_ hg rfl hgn]; rfl)
  have none : ∀ k s, k = .pensions ∨ k = .benefits → Returns.usIncome (Returns.items (given x) ((paidIn x P).map (·.1))) k s = 0 := by
    rintro k s (rfl | rfl) <;> simp [Returns.usIncome, Returns.amount, total]
  have nothing := USA.nothing hno
  have inc : income { wages := wa, interest := int, dividends := di, gains := gs, pensions := no, benefits := no } =
      ⟨fun k s => if k = .gains then (if s = .us then ((longIn x P).map Int.toNat).sum else 0)
        else Returns.usIncome (Returns.items (given x) ((paidIn x P).map (·.1))) k s⟩ := by
    simp only [income, Income.mk.injEq]; funext k s
    cases k <;> simp [wages, interest, dividends, gains, nothing, none, kind]
  simp only [received, Returns.american, Returns.usReceived, US.Received.mk.injEq]
  refine ⟨inc, qualified, ?_, age_ rfl hag, ?_, rfl, ?_, ?_⟩
  · rw [USA.copy_distributions hds]; exact h.distributions
  · exact losses_ hg rfl hlo
  · exact gains_ hg rfl hsg
  · exact losses_ hg rfl hsl

theorem copy_sources_ {c o : taxes.PerSource taxes.us.carryover.Carried} : copy_sources c = .ok o →
    perSource carried o = perSource carried c ∧ ∀ s, Carry.ten (perSource id c s) → Carry.ten (perSource id o s) := by
  have ten {c d : taxes.us.carryover.Carried} (h : taxes.us.carryover.copy_carried c = .ok d) : Carry.ten c → Carry.ten d := by
    revert h; unfold taxes.us.carryover.copy_carried Carry.ten; back; rintro ⟨l, hl, rfl⟩; rw [Carry.copy_list hl]; exact id
  unfold copy_sources; back; rintro ⟨a, ha, b, hb, c, hc, rfl⟩
  refine ⟨?_, fun s => ?_⟩
  · funext s; cases s; exacts [Carry.copy_carried ha, Carry.copy_carried hb, Carry.copy_carried hc]
  · cases s; exacts [ten ha, ten hb, ten hc]

theorem american_ (hn : Named x) (hq : q.val = P.val) (hy : ReportOf x y P) {o : taxes.us.year.Member} :
    american x q y = .ok o → USYear.MemberOf o (Returns.american (given x) (yearOf x) (paidIn x P) (carriedIn x P) P (longIn x P) (shortIn x P)) := by
  unfold american; back; rintro ⟨w, hw, m, hm, a, ha, b, hb, rfl⟩
  have hm := us_received_ hq hy hm
  rw [hq] at hw; have ok := (hn w (List.mem_of_getElem? hw)).foreign; have hc := carried_of hw
  obtain ⟨ha, ha'⟩ := copy_sources_ ha; obtain ⟨hb, hb'⟩ := copy_sources_ hb
  refine ⟨fun c s => ?_, (US.Member.mk.injEq ..).mpr ⟨hm, ?_⟩⟩
  · cases c; exacts [ha' s (ok .passive s), hb' s (ok .general s)]
  · rw [hc]; funext c; cases c; exacts [ha, hb]

/-! ## As Canada reads it -/

theorem canada_arising_ (hy : ReportOf x y P) {i : taxes.Income} : canada_arising y = .ok i →
    income i = Returns.caArising (Returns.items (given x) ((paidIn x P).map (Returns.included (given x)))) := by
  unfold canada_arising; back; rintro ⟨a, ha, b, hb, c, hc, n, hn, d, hd, e, he, rfl⟩
  have ha := ca_sources P hy.canada ha; have hb := ca_sources P hy.canada hb; have hc := ca_sources P hy.canada hc
  have hd := ca_sources P hy.canada hd; have he := ca_sources P hy.canada he; have hn := USA.nothing hn
  simp only [income, Returns.caArising, Income.mk.injEq]
  funext k z; cases k <;> simp [ha, hb, hc, hd, he, hn, kind] <;> rfl

theorem canada_income_ (hy : ReportOf x y P) {gain : I128} {i : taxes.canada.income_tax.Income} : canada_income y gain = .ok i →
    canadaIncome i = Returns.caIncome (Returns.items (given x) ((paidIn x P).map (Returns.included (given x)))) gain.val := by
  unfold canada_income; back
  rintro ⟨a, ha, n, hn, b, hb, c, hc, o, ho, s', hs', s, hs, r, hr, i, hi, e, he, u, hu, l, hl, m, hm, q, hq, rfl⟩
  have hl := loss hl
  simp only [canadaIncome, Returns.caIncome, Canada.Income.mk.injEq]
  have of {pick b} (h : ofIncome pick) := ca_amount P (y := b) hy.canada h
  exact ⟨of (by trivial) ha, of (by trivial) hn, of (by trivial) hb, of (by trivial) hc, of (by trivial) ho, by rw [exempt_ hs, of (by trivial) hs']; rfl, of (by trivial) hr,
    of (by trivial) hi, of (by trivial) he, hu, hl, of (by trivial) hm, of (by trivial) hq⟩

theorem canadian_ (hn : Named x) (hq : q.val = P.val) (hy : ReportOf x y P) {o : taxes.canada.year.Member} :
    canadian x q y = .ok o → canadaMember o = Returns.canadian (given x) (yearOf x) (paidIn x P) (carriedIn x P) P (gainIn x P) ∧
      o.carried.minimum.val.length = 7 := by
  unfold canadian; back
  rintro ⟨w, hw, z, hz, i, hi, ar, har, e, he, c, hc, d, hd', rfl⟩
  rw [hq] at hw
  have h5 := carried_of hw
  have ok := hn w (List.mem_of_getElem? hw)
  have hg : (given x).wrapper = wrappers x.wrappers := rfl
  have hz := net_ hg rfl hz
  have hc := premiums P hg hc
  rw [hy.paid] at hc
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have h3 : (given x).alive P = (x.people.val[P.val]).alive := rfl
  have wh : (given x).withheld P = (x.people.val[P.val]).withheld.val := rfl
  have he := age_ (rfl : (given x).born P = date (x.people.val[P.val]).born) he
  obtain ⟨hd', h7⟩ := Carry.copy_canada hd'
  refine ⟨?_, by simp [h7, ok.minimum]⟩
  simp only [canadaMember, Returns.canadian, canada_income_ hy hi, canada_arising_ hy har, hd', h3, h5, wh, hc, he, carry, gainIn, hz]
  simp; rfl

/-! ## Everyone -/

theorem from_us_ {v : alloc.vec.Vec Row} {o : alloc.vec.Vec (U128 × taxes.treaty.Item)} {L : List (Payment (Fin x.people.length) ℕ Item × CanadaUS.Item)}
    (h : v.val.map (entry P) = L) : from_us v = .ok o →
    o.val.map TreatyYear.paidItem = (L.filter fun e => CanadaUS.source e.2 = .us).map fun e => (e.1.amount, e.2) := by
  intro run
  rw [pick_loop v.val (·.2.val) (·.1.val.map TreatyYear.paidItem) (·.val.map TreatyYear.paidItem)
    ((fun e => if CanadaUS.source e.2 = .us then some (e.1.amount, e.2) else none) ∘ entry P) ?_ run]
  · rw [UScalar.ofNatCore_val_eq, List.drop_zero, ← List.filterMap_map, h]
    show [] ++ _ = _; rw [List.nil_append]; clear h run
    induction L with
    | nil => rfl
    | cons e L ih => by_cases h : CanadaUS.source e.2 = .us <;> simp_all
  · rintro ⟨out, i⟩ o; unfold from_us_loop.body; simp only [same_source]; back
    rintro (⟨h, a, t, hr, z, hz, c, rfl, out', ho, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨a, t, hr, hi, ?_⟩
      have hz := treaty_source hz
      simp only [Function.comp_apply, entry, pay, ← hz]
      revert ho; grind [source, push_inv, TreatyYear.paidItem]
    · simpa using h

theorem residents_ (hn : Named x) {rs : alloc.vec.Vec Reported}
    (hr : List.Forall₂ (ReportOf x) rs.val (List.finRange x.people.length)) {o : taxes.treaty_year.Residents} (run : residents x rs = .ok o) :
    TreatyYear.ResidentsOf o fun p => Returns.resident (given x) (yearOf x) (paidIn x p) (carriedIn x p) p (longIn x p) (shortIn x p) (gainIn x p) := by
  revert run; unfold residents; back; rintro ⟨a, b, c, run, rfl⟩
  let S := alloc.vec.Vec taxes.us.year.Member × alloc.vec.Vec taxes.canada.year.Member × alloc.vec.Vec (alloc.vec.Vec (U128 × taxes.treaty.Item)) × Usize
  have step (s : S) o (h : residents_loop.body x rs s.1 s.2.1 s.2.2.1 s.2.2.2 = .ok o) : match o with
      | .done y => (List.finRange x.people.length)[s.2.2.2.val]? = none ∧ y = (s.1, s.2.1, s.2.2.1)
      | .cont s' => ∃ (p : Fin x.people.length) (a : taxes.us.year.Member) (b : taxes.canada.year.Member) (c : alloc.vec.Vec (U128 × taxes.treaty.Item)),
          ((List.finRange x.people.length)[s.2.2.2.val]? = some p ∧ s'.2.2.2.val = s.2.2.2.val + 1) ∧
          (s'.1.val = s.1.val ++ [a] ∧ s'.2.1.val = s.2.1.val ++ [b] ∧ s'.2.2.1.val = s.2.2.1.val ++ [c]) ∧
          let R := Returns.resident (given x) (yearOf x) (paidIn x p) (carriedIn x p) p (longIn x p) (shortIn x p) (gainIn x p)
          USYear.MemberOf a R.american ∧ TreatyYear.CanadianOf b R.canadian ∧ c.val.map TreatyYear.paidItem = R.arising := by
    revert h; unfold residents_loop.body; back
    rintro (⟨h, y, hy, m, hm, a, ha, m', hm', b, hb, i, hi, c, hc, p, hp, rfl⟩ | ⟨h, rfl⟩)
    · let P : Fin x.people.length := ⟨s.2.2.2.val, h⟩
      have hy := table_at (p := P) hr hy
      exact ⟨P, m, m', i, ⟨by simp [P, h], hp⟩, ⟨ha, hb, hc⟩, american_ hn rfl hy hm, canadian_ (P := P) hn rfl hy hm', from_us_ hy.us hi⟩
    · exact ⟨by simpa using h, rfl⟩
  constructor
  · refine table_loop (List.finRange _) (·.2.2.2.val) (·.1.val) (·.1.val) _ (fun s o h => ?_) run (by simp)
    have := step s o h; cases o with
    | done => exact ⟨this.1, by rw [this.2]⟩
    | cont => obtain ⟨p, a, b, c, h, k, R⟩ := this; exact ⟨p, a, h.1, h.2, k.1, R.1⟩
  · refine table_loop (List.finRange _) (·.2.2.2.val) (·.2.1.val) (·.2.1.val) _ (fun s o h => ?_) run (by simp)
    have := step s o h; cases o with
    | done => exact ⟨this.1, by rw [this.2]⟩
    | cont => obtain ⟨p, a, b, c, h, k, R⟩ := this; exact ⟨p, b, h.1, h.2, k.2.1, R.2.1⟩
  · refine table_loop (List.finRange _) (·.2.2.2.val) (·.2.2.1.val) (·.2.2.val) _ (fun s o h => ?_) run (by simp)
    have := step s o h; cases o with
    | done => exact ⟨this.1, by rw [this.2]⟩
    | cont => obtain ⟨p, a, b, c, h, k, R⟩ := this; exact ⟨p, c, h.1, h.2, k.2.2, R.2.2⟩

end Merrillfront.Law.RustTaxes.Returned.Residents
