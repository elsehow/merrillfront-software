module

public import Merrillfront.Law.Engine.Returned.CanadaYear
public import Merrillfront.Law.Engine.Returned.Reading
public import Merrillfront.Law.Engine.Returned.US.Year
public import Merrillfront.Law.Treaty.Year

/-!
# Whatever the Rust's treaty year is, it is the law's

One lemma for each function of `treaty_year.rs`, and those of `treaty.rs`'s tax on someone who is no citizen; and `year_` for a year's returns.
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.TreatyYear

open taxes.treaty_year People
open USA (kinds)

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

/-- An item with its amount. -/
def paidItem (x : U128 × taxes.treaty.Item) : ℕ × CanadaUS.Item := (x.1.val, treatyItem x.2)

/-- `r` is `M`'s year as Canada reads it, with seven years of minimum tax and five of gifts. -/
def CanadianOf (r : Option taxes.canada_year.Member) (M : Option Canada.Member) : Prop :=
  r.map canadaMember = M ∧ ∀ m ∈ r, m.carried.minimum.val.length = 7 ∧ m.carried.gifts.val.length = 5

variable {n : ℕ}

/-- `r` holds what the treaty reads of everyone. -/
structure ResidentsOf (r : Residents) (O : Fin n → CanadaUS.Resident) : Prop where
  american : List.Forall₂ (fun m p => USYear.MemberOf m (O p).american) r.american.val (List.finRange n)
  canadian : List.Forall₂ (fun m p => CanadianOf m (O p).canadian) r.canadian.val (List.finRange n)
  arising : Table r.arising.val (·.val.map paidItem) fun p => (O p).arising
  married : Table r.married.val id fun p => (O p).married

/-- What passes from the US to Canada, and back. -/
def fromUs (u : FromUs) : CanadaUS.FromUS := ⟨kinds u.tax, kinds u.if_not_citizen⟩
def fromCanada (c : FromCanada) : CanadaUS.FromCanada := ⟨(income c.tax).amount, kinds c.deduction⟩

/-! ## What the US would tax someone who is no citizen -/

section NonCitizen

variable {xs : alloc.vec.Vec (U128 × taxes.treaty.Item)} {i : Usize} {v : U128}

theorem fixed_from : taxes.treaty.fixed_from xs i = .ok v → v.val = (((xs.val.drop i.val).map paidItem).map fun
    | (gross, .dividends _) | (gross, .pensions _ true) => min (CanadaUS.fixedRate.of gross) (CanadaUS.dividendCap.of gross)
    | (gross, .pensions _ false) => CanadaUS.fixedRate.of gross
    | _ => 0).sum := by
  generalize h : xs.val.drop i.val = l
  induction l generalizing i v with
  | nil =>
    have : xs.val.length ≤ i.val := by simpa using h
    rw [taxes.treaty.fixed_from]; back; rintro (⟨_, _⟩ | ⟨_, rfl⟩) <;> first | omega | rfl
  | cons x rest ih =>
    obtain ⟨hx, tl⟩ := drop_cons h
    rw [taxes.treaty.fixed_from]; back
    rintro (⟨_, g, k, hx', w, hw, j, hj, r, hr, hv⟩ | ⟨h, _⟩)
    · have := ih (by rw [hj]; exact tl) hr
      obtain rfl : x = (g, k) := by simp_all
      revert hw; cases k <;> back <;> grind [paidItem, treatyItem, CanadaUS.fixedRate, CanadaUS.dividendCap, Rate.of_eq]
    · have := (List.getElem?_eq_some_iff.mp hx).1; omega

theorem wages_from : taxes.treaty.wages_from xs i = .ok v → v.val = (((xs.val.drop i.val).map paidItem).map fun | (gross, .wages ..) => gross | _ => 0).sum := by
  generalize h : xs.val.drop i.val = l
  induction l generalizing i v with
  | nil =>
    have : xs.val.length ≤ i.val := by simpa using h
    rw [taxes.treaty.wages_from]; back; rintro (⟨_, _⟩ | ⟨_, rfl⟩) <;> first | omega | rfl
  | cons x rest ih =>
    obtain ⟨hx, tl⟩ := drop_cons h
    rw [taxes.treaty.wages_from]; back
    rintro (⟨_, g, k, hx', w, hw, j, hj, r, hr, hv⟩ | ⟨h, _⟩)
    · have := ih (by rw [hj]; exact tl) hr
      obtain rfl : x = (g, k) := by simp_all
      revert hw; cases k <;> back <;> grind [paidItem, treatyItem]
    · have := (List.getElem?_eq_some_iff.mp hx).1; omega

theorem non_citizen_tax {Y : US.Rates} {y : taxes.us.rates.Figures} (h : USA.FiguresOf Y y) {married : Bool} : taxes.treaty.non_citizen_tax y married xs = .ok v →
    v.val = CanadaUS.nonCitizenTax Y married (xs.val.map paidItem) := by
  unfold taxes.treaty.non_citizen_tax; back
  rintro ⟨a, ha, f, hf, S, hs, b, hb, w, hw, hv⟩
  have hf : filing f = US.nonresidentFiling married := by revert hf; cases married <;> runs taxes.us.nonresident.nonresident_filing filing, US.nonresidentFiling
  obtain ⟨ok, -, -, -, e, -⟩ := USA.fields (f := f) h
  have hs : S = perFiling id y.ordinary (filing f) := by revert hs; cases f <;> runs taxes.us.rates.filed perFiling, filing
  have ht := CA.tax (hs ▸ ok) hw; rw [hs, ← e, hf, wages_from hb] at ht
  rw [hv, fixed_from ha, ht]; rfl

end NonCitizen

/-! ## What the US tells Canada -/

theorem of_kind_ {v o : alloc.vec.Vec (U128 × taxes.treaty.Item)} {k : taxes.Kind} : of_kind v k = .ok o →
    o.val.map paidItem = (v.val.map paidItem).filter (·.2.kind = kind k) := by
  intro run
  rw [pick_loop v.val (·.2.val) (·.1.val.map paidItem) (·.val.map paidItem)
    ((fun e => if e.2.kind = kind k then some e else none) ∘ paidItem) ?_ run]
  · rw [UScalar.ofNatCore_val_eq, List.drop_zero, ← List.filterMap_map]
    show [] ++ _ = _; rw [List.nil_append]; generalize v.val.map paidItem = l
    induction l with
    | nil => rfl
    | cons e l ih => by_cases h : e.2.kind = kind k <;> simp [h, ih]
  · rintro ⟨out, i⟩ o; unfold of_kind_loop.body; simp only [Reading.same_kind]; back
    rintro (⟨h, a, b, hr, k', hk, c, rfl, out', ho, i', hi, rfl⟩ | ⟨h, rfl⟩)
    · obtain ⟨k'', hk', e⟩ := Reading.item_kind b
      obtain rfl : k'' = k' := by simp_all
      refine ⟨a, b, hr, hi, ?_⟩
      simp only [Function.comp_apply, paidItem, ← e]
      revert ho; grind [push_inv, paidItem]
    · simpa using h

theorem if_not_citizen_ {y : taxes.us.rates.Figures} {Y : US.Rates} (hf : USA.FiguresOf Y y) {b : Bool} {v : alloc.vec.Vec (U128 × taxes.treaty.Item)}
    {o : taxes.PerKind U128} : if_not_citizen y b v = .ok o →
    kinds o = fun k => CanadaUS.nonCitizenTax Y b ((v.val.map paidItem).filter (·.2.kind = k)) := by
  have one {k : taxes.Kind} {w a} (h : of_kind v k = .ok w) (ha : taxes.treaty.non_citizen_tax y b w = .ok a) :
      a.val = CanadaUS.nonCitizenTax Y b ((v.val.map paidItem).filter (·.2.kind = kind k)) := by
    rw [non_citizen_tax hf ha, ← of_kind_ h]
  unfold if_not_citizen; back; rintro ⟨a, ha, i, hi, a1, ha1, i1, hi1, a2, ha2, i2, hi2, a3, ha3, i3, hi3, a4, ha4, i4, hi4, a5, ha5, i5, hi5, rfl⟩
  funext k; cases k; exacts [one ha hi, one ha1 hi1, one ha2 hi2, one ha3 hi3, one ha4 hi4, one ha5 hi5]

section Year

variable {Y : US.Rates} {C : Canada.Rates} {y : taxes.us.rates.Figures} {c : taxes.canada.Rates} (hf : USA.FiguresOf Y y) (hc : canadaRatesOk c)
  {gs : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.rates.Filing)} {G : List (List (Fin n) × US.Filing)} (hg : gs.val.map grouped = G.map lawGroup)
  {r : Residents} {O : Fin n → CanadaUS.Resident} (hr : ResidentsOf r O)

include hr in
theorem all_totals_ {o : alloc.vec.Vec taxes.us.tax_return.Totals} (run : all_totals r.american = .ok o) :
    Table o.val totals fun p => (O p).american.received.totals := by
  refine table_loop (List.finRange n) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  have len : r.american.val.length = n := by simpa using hr.american.length_eq
  rintro ⟨out, p⟩ o; unfold all_totals_loop.body; back
  rintro (⟨h, m, hm, t, ht, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · have M := table_at (p := ⟨p.val, len ▸ h⟩) hr.american hm
    exact ⟨⟨p.val, len ▸ h⟩, t, by simp [← len, h], hp, ho, by rw [USA.member_totals M.valid ht, ← M.eq]; rfl⟩
  · exact ⟨by simpa [len] using h, rfl⟩

include hf hg hr in
theorem home_tax_ {each : alloc.vec.Vec taxes.us.tax_return.Totals} (he : Table each.val totals fun p => (O p).american.received.totals) {q : Usize} {P : Fin n}
    (hq : q.val = P.val) {o : taxes.PerKind U128} : home_tax y gs r each q = .ok o → kinds o = (CanadaUS.fromUS Y G O P).tax := by
  unfold home_tax; back; rintro ⟨w, hw, h⟩
  have hw := group_of_ hg hq hw
  unfold CanadaUS.fromUS; dsimp only
  cases hG : G.find? (P ∈ ·.1) with
  | none =>
    rw [hG, Option.map_none, Option.map_eq_none_iff] at hw; subst hw
    revert h; unfold taxes.no_kind; back; rintro rfl; funext k; cases k <;> rfl
  | some A =>
    rw [hG, Option.map_some, Option.map_eq_some_iff] at hw; obtain ⟨⟨v, w⟩, rfl, e⟩ := hw
    simp only [grouped, lawGroup, Prod.mk.injEq] at e
    revert h; back; rintro ⟨ts, hts, m, hm, h⟩
    rw [hq] at hm; have M := table_at (p := P) hr.american hm
    have hts := pick_ (table_iff.mp he).2 e.1 hts
    rw [USYear.home_tax_ hf (ms := A.1.map fun q => (O q).american.received) (by rw [hts, List.map_map]; rfl) h, e.2, ← M.eq]; rfl

include hf hg hr in
theorem from_us_ {o : alloc.vec.Vec FromUs} (run : from_us y gs r = .ok o) : Table o.val fromUs (CanadaUS.fromUS Y G O) := by
  revert run; unfold from_us; back; rintro ⟨each, he, run⟩
  have he := all_totals_ hr he
  refine table_loop (List.finRange n) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  have len : r.american.val.length = n := by simpa using hr.american.length_eq
  rintro ⟨out, p⟩ o; unfold from_us_loop.body; back
  rintro (⟨h, t, ht, b, hb, v, hv, i, hi, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · refine ⟨⟨p.val, len ▸ h⟩, _, by simp [← len, h], hp, ho, (CanadaUS.FromUS.mk.injEq ..).mpr ⟨home_tax_ hf hg hr he rfl ht, ?_⟩⟩
    have hb : b = _ := table_at (p := ⟨p.val, len ▸ h⟩) hr.married hb
    have hv : v.val.map paidItem = _ := table_at (p := ⟨p.val, len ▸ h⟩) hr.arising hv
    show kinds i = _; rw [if_not_citizen_ hf hi, hv, hb]
  · exact ⟨by simpa [len] using h, rfl⟩

/-! ## What Canada tells the US -/

include hc hr in
theorem all_canadian_ {us : alloc.vec.Vec FromUs} (hu : Table us.val fromUs (CanadaUS.fromUS Y G O)) {o : alloc.vec.Vec (Option taxes.canada_year.Assessed)}
    (run : all_canadian c r us = .ok o) : Table o.val (Option.map canadaAssessed) (CanadaUS.canadian Y (canadaRates c) G O) := by
  refine table_loop (List.finRange n) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  have len : r.canadian.val.length = n := by simpa using hr.canadian.length_eq
  rintro ⟨out, p⟩ o; unfold all_canadian_loop.body canadian; back
  rintro (⟨h, m, hm, u, hu', a, ha, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · refine ⟨⟨p.val, len ▸ h⟩, _, by simp [← len, h], hp, ho, ?_⟩
    obtain ⟨M, L⟩ := table_at (p := ⟨p.val, len ▸ h⟩) hr.canadian hm
    have hu : fromUs u = _ := table_at (p := ⟨p.val, len ▸ h⟩) hu hu'
    unfold CanadaUS.canadian; rw [← M, ← hu]
    cases m with
    | none => obtain rfl : _ = a := by simpa using ha
              rfl
    | some m =>
      revert ha; back; rintro ⟨a, ha, rfl⟩
      exact congrArg some (CanadaYear.assess_ hc (L m rfl).1 (L m rfl).2 ha)
  · exact ⟨by simpa [len] using h, rfl⟩

theorem from_canada_ {a : Option taxes.canada_year.Assessed} {o : FromCanada} : from_canada a = .ok o →
    fromCanada o = (a.map canadaAssessed).elim {} fun c => ⟨c.bears, c.credited⟩ := by
  unfold from_canada; cases a <;> back
  · rintro ⟨i, hi, k, hk, rfl⟩
    revert hi hk; unfold taxes.no_income taxes.no_kind taxes.nothing; back; rintro ⟨_, rfl, rfl⟩ rfl
    refine (CanadaUS.FromCanada.mk.injEq ..).mpr ⟨?_, ?_⟩
    · funext k s; cases k <;> cases s <;> rfl
    · funext k; cases k <;> rfl
  · rintro ⟨i, hi, rfl⟩; exact (CanadaUS.FromCanada.mk.injEq ..).mpr ⟨CanadaYear.bears_ hi, rfl⟩

/-! ## The US's credits -/

variable {a b d e : U128}

@[grind →] theorem us_credit : taxes.treaty.us_credit a b d e = .ok o → o.val = CanadaUS.usCredit a.val b.val d.val e.val := by
  runs taxes.treaty.us_credit CanadaUS.usCredit

@[grind →] theorem leftover : taxes.treaty.leftover a b d e = .ok o → o.val = CanadaUS.leftover a.val b.val d.val e.val := by
  runs taxes.treaty.leftover CanadaUS.leftover

variable {u : FromUs} {k : FromCanada}

theorem credit_ {o : U128} : taxes.treaty_year.credit u k = .ok o → o.val = (Kind.all.map (CanadaUS.credit (fromUs u) (fromCanada k))).sum := by
  unfold taxes.treaty_year.credit; back
  rintro ⟨a, ha, b, hb, s, hs, d, hd, s1, hs1, e, he, s2, hs2, f, hf, s3, hs3, g, hg, h⟩
  have ha := us_credit ha; have hb := us_credit hb; have hd := us_credit hd; have he := us_credit he; have hf := us_credit hf; have hg := us_credit hg
  simp only [Kind.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, CanadaUS.credit, fromUs, fromCanada, kinds, perKind, income, amounts, perSource,
    ← ha, ← hb, ← hd, ← he, ← hf, ← hg]
  omega

theorem left_ {o : taxes.Income} : taxes.treaty_year.left u k = .ok o → usForeign o = CanadaUS.left (fromUs u) (fromCanada k) := by
  have one {a b c e o} (h : left_on a b c e = .ok o) : amounts o = fun s => if s = .us then CanadaUS.leftover a.val b.val (amounts c .us) e.val else amounts c s := by
    revert h; unfold left_on; back; rintro ⟨t, ht, rfl⟩; have ht := leftover ht; funext s; cases s <;> simp [amounts, perSource, ht]
  unfold taxes.treaty_year.left; back; rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he, f, hf, rfl⟩
  funext k; cases k; exacts [one ha, one hb, one hc, one hd, one he, one hf]

theorem relief_ {us : alloc.vec.Vec FromUs} {ca : alloc.vec.Vec (Option taxes.canada_year.Assessed)} {U : Fin n → CanadaUS.FromUS}
    {D : Fin n → Option Canada.Assessed} (hu : Table us.val fromUs U) (hd : Table ca.val (Option.map canadaAssessed) D)
    {o : alloc.vec.Vec taxes.Income × alloc.vec.Vec U128} (run : relief us ca = .ok o) :
    let F p : CanadaUS.FromCanada := (D p).elim {} fun c => ⟨c.bears, c.credited⟩
    Table o.1.val usForeign (fun p => CanadaUS.left (U p) (F p)) ∧ Table o.2.val (·.val) fun p => (Kind.all.map (CanadaUS.credit (U p) (F p))).sum := by
  have len : us.val.length = n := by simpa using hu.length_eq
  have step (s : alloc.vec.Vec taxes.Income × alloc.vec.Vec U128 × Usize) o (h : relief_loop.body us ca s.1 s.2.1 s.2.2 = .ok o) : match o with
      | .done y => (List.finRange n)[s.2.2.val]? = none ∧ y = (s.1, s.2.1)
      | .cont s' => ∃ (p : Fin n) (a : taxes.Income) (b : U128), (List.finRange n)[s.2.2.val]? = some p ∧ s'.2.2.val = s.2.2.val + 1 ∧
          s'.1.val = s.1.val ++ [a] ∧ s'.2.1.val = s.2.1.val ++ [b] ∧ (let F : CanadaUS.FromCanada := (D p).elim {} fun c => ⟨c.bears, c.credited⟩
            usForeign a = CanadaUS.left (U p) F ∧ b.val = (Kind.all.map (CanadaUS.credit (U p) F)).sum) := by
    revert h; unfold relief_loop.body; back
    rintro (⟨h, c, hc, f, hf, u, hu', a, ha, v, hv, b, hb, w, hw, p, hp, rfl⟩ | ⟨h, rfl⟩)
    · have hu : fromUs u = _ := table_at (p := ⟨s.2.2.val, len ▸ h⟩) hu hu'
      have hd : c.map canadaAssessed = _ := table_at (p := ⟨s.2.2.val, len ▸ h⟩) hd hc
      refine ⟨⟨s.2.2.val, len ▸ h⟩, a, b, by simp [← len, h], hp, hv, hw, ?_⟩
      rw [← hu, ← hd, ← from_canada_ hf]; exact ⟨left_ ha, credit_ hb⟩
    · exact ⟨by simpa [len] using h, rfl⟩
  constructor
  · refine table_loop (List.finRange n) (·.2.2.val) (·.1.val) (·.1.val) _ (fun s o h => ?_) run (by simp)
    have := step s o h; cases o with
    | done => exact ⟨this.1, by rw [this.2]⟩
    | cont => obtain ⟨p, a, b, h1, h2, h3, h4, h5, h6⟩ := this; exact ⟨p, a, h1, h2, h3, h5⟩
  · refine table_loop (List.finRange n) (·.2.2.val) (·.2.1.val) (·.2.val) _ (fun s o h => ?_) run (by simp)
    have := step s o h; cases o with
    | done => exact ⟨this.1, by rw [this.2]⟩
    | cont => obtain ⟨p, a, b, h1, h2, h3, h4, h5, h6⟩ := this; exact ⟨p, b, h1, h2, h4, h6⟩

/-! ## The year -/

include hf hg hr in
theorem us_returns_ {paid : alloc.vec.Vec taxes.Income} {treaty : alloc.vec.Vec U128} {F : Fin n → US.Foreign} {T : Fin n → ℕ} (hp : Table paid.val usForeign F)
    (ht : Table treaty.val (·.val) T) {o : alloc.vec.Vec taxes.us.year.Assessed} (run : year_loop y gs r paid treaty (alloc.vec.Vec.new _) 0#usize = .ok o) :
    List.Forall₂ (fun a g => usAssessed n a = US.assess Y g.2 g.1 (fun p => (O p).american) F T ∧ ∀ m ∈ a.carried.val, m.1.val < n) o.val G := by
  refine table_loop G (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, i⟩ o; unfold year_loop.body; back
  rintro (⟨h, v, f, hv, a, ha, out', ho, i', hi, rfl⟩ | ⟨h, rfl⟩)
  · obtain ⟨g, hg, hn, e⟩ := group_at hg hv
    have := USYear.assess_ hr.american hp ht hf hn ha
    rw [show filing f = g.2 from e] at this
    exact ⟨g.1, g.2, a, hg, hi, ho, this⟩
  · have := congrArg List.length hg; simp only [List.length_map] at this
    exact ⟨by simpa [← this] using h, rfl⟩

include hf hc hg hr in
/-- **Whatever `year` returns is the law's**, and what each US return carries is its members'. -/
theorem year_ {o : Year} (run : taxes.treaty_year.year y c gs r = .ok o) : let law := CanadaUS.year Y (canadaRates c) G O
    o.us.val.map (usAssessed n) = law.us ∧ (∀ a ∈ o.us.val, ∀ m ∈ a.carried.val, m.1.val < n) ∧ Table o.canada.val (Option.map canadaAssessed) law.canada := by
  revert run; unfold taxes.treaty_year.year; back; rintro ⟨us, hus, ca, hca, paid, cr, hrel, out, run, rfl⟩
  have hus := from_us_ hf hg hr hus; have hca := all_canadian_ hc hr hus hca
  obtain ⟨hp, ht⟩ := relief_ hus hca hrel
  have := us_returns_ hf hg hr hp ht run
  exact ⟨rel_map (this.imp fun _ _ h => h.1), rel_left (this.imp fun _ _ h => h.2), hca⟩

end Year

end Merrillfront.Law.RustTaxes.Returned.TreatyYear
