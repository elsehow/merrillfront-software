module

public import Merrillfront.Law.Engine.Returned.Filing

/-!
# A person's year up to their sales, in the treaty's order

One lemma for each function of `returns/treaty_stage.rs`: what `member`
returns of a person is what `Returns.Stage` has of them, from `first` to
`netGain` (`MemberOf`), and `members` returns everyone's.
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.Treaty

open taxes.returns.treaty_stage taxes.returns.reading Reading Filing Returns

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

/-- An amount on each kind of income arising in the US. -/
def onKind (x : taxes.returns.FromUs) : Kind → ℕ
  | .wages => x.wages.val
  | .dividends => x.dividends.val
  | .pensions => x.pensions.val
  | _ => 0

section Member

variable {n : ℕ} {year : TaxYear} (g : Given (Fin n) ℕ) (us : TaxTreatment year (Fin n) Wrapper Status US.Rates)
  (ca : TaxTreatment year (Fin n) Wrapper Status Canada.Rates) (paid : Fin n → List (Payment (Fin n) ℕ Item))
  (gu gc : Fin n → ℤ) (cs : Fin n → Carry ℕ)

/-- `m` holds what the stages before the sales give of `p`. -/
structure MemberOf (m : Member) (p : Fin n) : Prop where
  abroad : m.abroad = g.abroad p
  taxes : m.taxes = Stage.taxes g ca p
  usGain : m.us_gain.val = gu p
  caGain : m.ca_gain.val = gc p
  short : m.short.val = g.usShort year p
  carried : losses m.carried = (cs p).usLosses
  filed : canadaReturn m.filed = Stage.filed g us ca paid gu gc cs p
  before : m.before.val = Stage.before g us ca paid gu gc cs p
  after : m.after.val = Stage.after g us ca paid gu gc cs p
  netGain : m.net_gain.val = Stage.netGain g us ca paid gu gc cs p
  base : income m.base = caBaseAt g p (Stage.xsCA g ca paid p) (Stage.xsCA g ca paid p) (Stage.netGain g us ca paid gu gc cs p)
    .canada (Stage.deducted g us ca paid gu cs p)
  usTax : ∀ k ∈ fromUS, onKind m.us_tax k = Stage.usTax g us paid gu cs p k
  atSource : ∀ k ∈ fromUS, onKind m.at_source k = Stage.atSource g us paid p k
  creditable : ∀ k ∈ fromUS, onKind m.creditable k = Stage.creditable g us ca paid gu cs p k
  valid : receivedValid m.received
  received : received m.received = Stage.received g us paid gu cs p
  totals : RustTaxes.totals m.totals = (Stage.received g us paid gu cs p).totals us.rates.limits

end Member

theorem from_us_total {f : taxes.returns.FromUs} {y : U128} : taxes.returns.from_us_total f = .ok y → y.val = total fromUS (onKind f) := by
  runs taxes.returns.from_us_total total, fromUS, onKind

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}
  {q p : Usize} {P Q : Fin x.people.length} {rs : alloc.vec.Vec Reported} {y : Reported} {k : Kind}
  {gs : alloc.vec.Vec (alloc.vec.Vec Usize × taxes.us.Filing)} {f from' : taxes.returns.FromUs}

local notation "Paid" => paidIn x
local notation "Cs" => Engine.Input.carried (input x)

/-! ## The US tax of income arising in the US -/

theorem us_from_us_ {m : taxes.us.Received} : us_from_us m = .ok f → ∀ k ∈ fromUS, onKind f k = usFromUS (received m) k := by
  unfold us_from_us; back; rintro ⟨a, ha, b, hb, rfl⟩
  have := USA.count (fun d => if d.source = .us then d.taxable else 0) (by each) ha
  simp only [fromUS, List.mem_cons, List.not_mem_nil, or_false]
  rintro k (rfl | rfl | rfl) <;> simp only [usFromUS, total_filter] <;>
    simp [onKind, received, income, amounts, perSource, hb, this, US.sumOf, total, Function.comp_def]

/-- Where a gain arises does not change what is counted of income arising in the US. -/
theorem from_us_first (k : Kind) (hk : k ∈ fromUS) :
    usFromUS (Stage.first g us Paid (usGain g us) Cs P) k = usFromUS (Stage.received g us Paid (usGain g us) Cs P) k := by
  simp only [fromUS, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> rfl

theorem totals_of_ {each : alloc.vec.Vec taxes.us.Totals} {v : alloc.vec.Vec Usize} {i : Usize} {t : taxes.us.Totals}
    {T : Fin x.people.length → US.Totals} {l : List (Fin x.people.length)}
    (he : ∀ (P : Fin x.people.length) t, each.val[P.val]? = some t → totals t = T P) (hv : Names (v.val.drop i.val) l) :
    totals_of each v i = .ok t → totals t = (l.map T).foldr US.Totals.add US.Totals.zero := by
  induction l generalizing i t with
  | nil => rw [totals_of]; back; rw [names_lt hv]; rintro (⟨h, _⟩ | ⟨_, h⟩); exacts [by simp at h, USA.zero h]
  | cons P l ih =>
    rw [totals_of]; back; rw [names_lt hv]
    rintro (⟨h, q, hq, u, hu, j, hj, w, hw, h⟩ | ⟨h, _⟩)
    · obtain ⟨e, hv⟩ := names_cons hv hq
      rw [USA.add h, he _ _ (e ▸ hu), ih (by rw [hj]; exact hv) hw]; rfl
    · simp at h

variable (hd : (input x).Describes g us ca) (hn : Named x) (hf : USA.FiguresOf us.rates x.us_figures)
  (hr : List.Forall₂ (ReportOf g us ca) rs.val (List.finRange x.people.length))
include hd hr

theorem first_totals_ {o : alloc.vec.Vec taxes.us.Totals} (run : first_totals x rs = .ok o) (P : Fin x.people.length) (t)
    (ht : o.val[P.val]? = some t) : totals t = (Stage.first g us Paid (usGain g us) Cs P).totals us.rates.limits := by
  have hl : limits x.us_figures.limits = us.rates.limits := by rw [show us.rates.limits = us.rates.toFigures.limits from rfl, hd.usFigures]; rfl
  refine table_at (R := fun t P => totals t = (Stage.first g us Paid (usGain g us) Cs P).totals us.rates.limits) ?_ ht
  refine table_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, p⟩ o; unfold first_totals_loop.body; back
  rintro (⟨h, y, hy, m, hm, t, ht, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · obtain ⟨hv, hm⟩ := us_received hd (P := ⟨p.val, h⟩) rfl (table_at (p := ⟨p.val, h⟩) hr hy) hm
    exact ⟨⟨p.val, h⟩, t, by simp [h], hp, ho, by rw [USA.member_totals hv ht, hm, hl]; rfl⟩
  · exact ⟨by simpa using h, rfl⟩

omit hr in
theorem figures_of (ok : figuresOk x.us_figures) : USA.FiguresOf us.rates x.us_figures := ⟨ok, hd.usFigures⟩

omit hr hd in
theorem us_tax_ (hf : USA.FiguresOf us.rates x.us_figures) {first : alloc.vec.Vec taxes.us.Totals}
    (hg : gs.val.map group = (Stage.groups g us Paid (usGain g us)).map lawGroup)
    (ht : ∀ (P : Fin x.people.length) t, first.val[P.val]? = some t →
      totals t = (Stage.first g us Paid (usGain g us) Cs P).totals us.rates.limits)
    (hq : q.val = P.val) (hi : ∀ k ∈ fromUS, onKind from' k = usFromUS (Stage.first g us Paid (usGain g us) Cs P) k) :
    us_tax x gs first q from' = .ok f → ∀ k ∈ fromUS, onKind f k = Stage.usTax g us Paid (usGain g us) Cs P k := by
  unfold us_tax; back; rintro ⟨o, ho, h⟩ k hk
  have ho := group_of_ hg hq ho
  unfold Stage.usTax; rw [← hi k hk]
  cases hL : (Stage.groups g us Paid (usGain g us)).find? (P ∈ ·.1) with
  | none =>
    rw [hL, Option.map_none, Option.map_eq_none_iff] at ho; subst ho
    simp only [Result.ok.injEq] at h; subst h
    simp only [fromUS, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> rfl
  | some G =>
    rw [hL, Option.map_some, Option.map_eq_some_iff] at ho; obtain ⟨⟨v, w⟩, rfl, hG⟩ := ho
    simp only [group, lawGroup, Prod.mk.injEq] at hG
    revert h; back
    rintro ⟨t, hT, r, hR, a, ha, b, hb, c, hc, i, hi, j, hj, l, hl, rfl⟩
    have hT := totals_of_ (l := G.1) ht (by simpa [Names] using hG.1) hT
    have hR := USA.regular_tax hf hR; have ha := USA.gross ha; have hb := USA.absorbed hb
    have hb : b.val = (totals t).capital.absorbed := hb
    have hT : totals t = US.totals us.rates.limits (G.1.map (Stage.first g us Paid (usGain g us) Cs)) := by
      rw [hT, US.totals, List.map_map]; rfl
    simp only [Option.elim, ← hT, ← hG.2]
    simp only [fromUS, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp only [onKind, CA.share hi, CA.share hj, CA.share hl, hR, hc, ha, hb]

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

/-! ## What the US would tax a non-citizen, and Canada's relief -/

omit hd hr in
/-- The three kinds. -/
theorem kinds {R : Kind → Prop} : (∀ k ∈ fromUS, R k) ↔ R .wages ∧ R .dividends ∧ R .pensions := by simp [fromUS]

omit hr in
theorem at_source_ (hn : Named x) (hf : USA.FiguresOf us.rates x.us_figures) (hq : q.val = P.val) (hy : ReportOf g us ca y P) :
    at_source x q y = .ok f → ∀ k ∈ fromUS, onKind f k = Stage.atSource g us Paid P k := by
  unfold at_source; back; rintro ⟨w, hw, a, ha, i, hi, b, hb, j, hj, c, hc, l, hl, rfl⟩
  rw [hq] at hw
  have ha := from_us_items_ _ hy.rowsUS ha; have hb := from_us_items_ _ hy.rowsUS hb; have hc := from_us_items_ _ hy.rowsUS hc
  have hi := USA.non_citizen_tax hf hi; have hj := USA.non_citizen_tax hf hj; have hl := USA.non_citizen_tax hf hl
  have ok : (us.view (g.facts P)).spouse.isSome = core.option.Option.is_some w.us_view.spouse := by
    rw [(of_person hd hw).1]; exact named_some (hn w (List.mem_of_getElem? hw)).us
  rw [kinds]; unfold Stage.atSource; rw [ok]
  exact ⟨by rw [ha] at hi; exact hi, by rw [hb] at hj; exact hj, by rw [hc] at hl; exact hl⟩

omit hd hr in
theorem relief_ {tax at_ from' : taxes.returns.FromUs} {d : U128} : taxes.returns.treaty_stage.relief from' tax at_ = .ok (d, f) →
    d.val = total fromUS (fun k => Canada.overFifteen k (onKind from' k) (onKind tax k)) ∧
      ∀ k ∈ fromUS, onKind f k = min (Canada.nonBusinessIncomeTax k (onKind from' k) (onKind tax k) 0) (onKind at_ k) := by
  unfold taxes.returns.treaty_stage.relief; back
  rintro ⟨a, ha, b, hb, c, hc, w, hw, d', hd', n, hn, t, ht, i, hi, j, hj, l, hl, rfl, rfl⟩
  rw [kinds, from_us_total ht]
  have := CA.over_fifteen ha; have := CA.over_fifteen hb; have := CA.over_fifteen hc
  have := CA.non_business_income_tax hw; have := CA.non_business_income_tax hd'; have := CA.non_business_income_tax hn
  simp_all [onKind, total, fromUS, kind]

/-! ## Canada's return -/

omit hd hr in
theorem canada_base_ (hy : ReportOf g us ca y P) {i : taxes.Income} : canada_base x y = .ok i →
    income i = caBaseAt g P (Stage.xsCA g ca Paid P) (Stage.xsCA g ca Paid P) 0 .canada 0 := by
  unfold canada_base; back; rintro ⟨a, ha, b, hb, c, hc, n, hn, d, hd, e, he, rfl⟩
  have ha := ca_sources P hy.rowsCA ha; have hb := ca_sources P hy.rowsCA hb; have hc := ca_sources P hy.rowsCA hc
  have hd := ca_sources P hy.rowsCA hd; have he := ca_sources P hy.rowsCA he; have hn := USA.nothing hn
  simp only [income, caBaseAt, Income.mk.injEq]
  funext k z; cases k <;> simp [ha, hb, hc, hd, he, hn, kind] <;> rfl

omit hd hr in
theorem base_with_ {i o : taxes.Income} {v d : U128} (hi : income i = caBaseAt g P (Stage.xsCA g ca Paid P) (Stage.xsCA g ca Paid P) 0 .canada 0) :
    base_with i v d = .ok o → income o = caBaseAt g P (Stage.xsCA g ca Paid P) (Stage.xsCA g ca Paid P) v.val .canada d.val := by
  unfold base_with; back; rintro ⟨a, ha, b, hb, rfl⟩
  have ha := all_at ha
  have hi := fun k z => congrFun (congrFun (congrArg Income.amount hi) k) z
  simp only [income, caBaseAt, Income.mk.injEq] at hi ⊢
  funext k z
  cases k with
  | dividends => have := hi .dividends z; cases z <;> simp_all [amounts, perSource]
  | gains => simp [ha, source]; rfl
  | _ => first | simpa using hi .wages z | simpa using hi .interest z | simpa using hi .pensions z | simpa using hi .benefits z

omit hd hr in
theorem canada_income_ (hy : ReportOf g us ca y P) {d : U128} {i : taxes.canada.Income} : canada_income x y d = .ok i →
    canadaIncome i = caIncome (Stage.xsCA g ca Paid P) (caGain g ca P) d.val := by
  unfold canada_income; back
  rintro ⟨a, ha, b, hb, c, hc, o, ho, s, hs, r, hr, i, hi, i', hi', e, he, t, ht, u, hu, l, hl, m, hm, q, hq, rfl⟩
  have hu := hu.trans (congrArg _ hy.caGain); have hl := (loss hl).trans (by rw [hy.caGain])
  simp only [canadaIncome, caIncome, Canada.Income.mk.injEq]
  have of {pick b} (h : ofIncome pick) := ca_amount P (ws := x.wrappers) (y := b) hy.rowsCA h
  exact ⟨of (by trivial) ha, rfl, of (by trivial) hb, of (by trivial) hc, of (by trivial) ho, of (by trivial) hs, of (by trivial) hr, rfl,
    hi'.trans (congrArg (· - d.val) (of (by trivial) hi)), of (by trivial) he, of (by trivial) ht, hu, hl, of (by trivial) hm, of (by trivial) hq⟩

omit hd hr in
theorem age_ {b : taxes.Date} {a : U128} (hb : g.born P = date b) : taxes.returns.age b x.year = .ok a → a.val = g.age P (input x).year := by
  unfold taxes.returns.age Given.age; back; rw [hb]; simp [input, date_year]

theorem filed_ (hn : Named x) (hq : q.val = P.val) {a b : U128} {i : taxes.canada.Income} {o : taxes.canada.Return} :
    taxes.returns.treaty_stage.filed x rs q a b i = .ok o → canadaReturn o =
      { income := canadaIncome i, aged := 65 ≤ g.age P (input x).year, deathYear := !(g.facts P).member,
        carried := (Cs P).minimum.left.sum, netCapitalLosses := (Cs P).canadaLosses, gifts := claimedGifts g ca Cs Paid P,
        donated := Returns.donated (Paid P) false,
        rrspDeduction := Canada.deduction (contributedTo g.wrapper (Paid P) .rrsp) (contributedTo g.wrapper (Paid P) .rrsp) (Cs P).rrspRoom,
        foreign := a.val, foreignTax := b.val } := by
  unfold taxes.returns.treaty_stage.filed; back
  rintro ⟨w, hw, y, hy, c, hc, e, he, d, hd', m, hm, f, hf, l, hl, rfl⟩
  rw [hq] at hw hy
  have hy := table_at hr hy; obtain ⟨-, -, h3, -, h5⟩ := of_person hd hw
  have ok := (hn w (List.mem_of_getElem? hw)).minimum
  have hf := claimed_gifts_ hd hn hr hq hf
  have hc := contributed_to P hc; have hl := Reading.donated P hl; have hd' := CA.deduction hd'; have hm := Carry.list_sum hm
  have born : g.born P = date w.born := by obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw; exact congrFun hd.born P
  have he := age_ born he
  have hg : g.wrapper = wrappers x.wrappers := hd.wrapper
  rw [hy.canadian, ← hg] at hc; rw [hy.canadian] at hl
  simp [canadaReturn, h3, h5, hf, hl, hd', hc, hm, he, carry, Carry.forward_eq ok]; rfl

omit hd hr in
theorem widen {a : U64} {b : I128} : lift (UScalar.hcast .I128 a) = .ok b → b.val = a.val := by
  simp only [lift, Result.ok.injEq]; rintro rfl
  have := a.hBounds; rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le]
  · simp
  · simp at *; omega

/-- **One person's stages.** -/
theorem member_ (hn : Named x) (ok : figuresOk x.us_figures ∧ canadaRatesOk x.canada_rates) {first : alloc.vec.Vec taxes.us.Totals}
    (hg : gs.val.map group = (Stage.groups g us Paid (usGain g us)).map lawGroup)
    (ht : ∀ (P : Fin x.people.length) t, first.val[P.val]? = some t →
      totals t = (Stage.first g us Paid (usGain g us) Cs P).totals us.rates.limits)
    (hq : q.val = P.val) {o : Member} : taxes.returns.treaty_stage.member x rs gs first q = .ok o →
    MemberOf g us ca Paid (usGain g us) (caGain g ca) Cs o P := by
  unfold taxes.returns.treaty_stage.member; back
  rintro ⟨w, hw, y, hy, r, hr', fu, hfu, ut, hut, at_, hat, b, hb, d, cr, hrel, t1, h1, t2, h2, t3, h3', i, hi, f, hf, c, hc, l, hl, ng, hng,
    s1, hs1, s2, hs2, s, hs, bf, hbf, af, haf, b', hb', t, ht', rfl⟩
  have hf0 := figures_of hd ok.1
  rw [hq] at hw hy
  have hy := table_at hr hy; obtain ⟨-, p2, -, -, p5⟩ := of_person hd hw
  obtain ⟨hv, hr'⟩ := us_received hd hq hy hr'
  have hfu := us_from_us_ hfu; rw [hr'] at hfu
  have hut := us_tax_ hf0 hg ht hq (fun k hk => (hfu k hk).trans (from_us_first k hk).symm) hut
  have hat := at_source_ hd hn hf0 hq hy hat
  have hb := canada_base_ hy hb
  have from_ : ∀ k ∈ fromUS, onKind ⟨b.wages.us, b.dividends.us, b.pensions.us⟩ k = Stage.caFromUS g ca Paid P k := by
    unfold Stage.caFromUS; rw [← hb, kinds]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hde, hcr⟩ := relief_ hrel
  have hde : d.val = Stage.deducted g us ca Paid (usGain g us) Cs P := by
    rw [hde]; exact congrArg List.sum (List.map_congr_left fun k hk => by rw [from_ k hk, hut k hk])
  have hcr : ∀ k ∈ fromUS, onKind cr k = Stage.creditable g us ca Paid (usGain g us) Cs P k := fun k hk => by
    rw [hcr k hk, from_ k hk, hut k hk, hat k hk]; rfl
  have tot {f : taxes.returns.FromUs} {F : Kind → ℕ} (h : ∀ k ∈ fromUS, onKind f k = F k) : total fromUS (onKind f) = total fromUS F :=
    congrArg List.sum (List.map_congr_left h)
  have hf : canadaReturn f = Stage.filed g us ca Paid (usGain g us) (caGain g ca) Cs P := by
    rw [filed_ hd hr hn hq hf, canada_income_ hy hi, h2, from_us_total h1, from_us_total h3', tot from_, tot hcr, hde]; rfl
  have hr0 : canadaRates x.canada_rates = ca.rates := hd.canadaRates.symm
  have hng : ng.val = Stage.netGain g us ca Paid (usGain g us) (caGain g ca) Cs P := by
    rw [hng, CA.capital hc, CA.loss_deduction hl]; unfold Stage.netGain netCapital; rw [← hf]; rfl
  refine ⟨?_, ?_, hy.usGain, hy.caGain, ?_, ?_, hf, ?_, ?_, hng, ?_, hut, hat, hcr, hv, hr', ?_⟩
  · obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw; exact (congrArg (·.status.residentInCanada) (congrFun hd.facts P)).symm
  · unfold Stage.taxes; rw [p2]; rfl
  · have := hd.shortGain P; have := hd.shortLoss P
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
    rw [hs, widen hs1, widen hs2]; simp only [input] at *; omega
  · rw [p5]; rfl
  · rw [CA.return_tax ok.2 hbf, hr0]; unfold Stage.before; rw [← hf]; rfl
  · rw [CA.return_tax ok.2 haf, hr0, hf]; rfl
  · rw [base_with_ hb hb', hng, hde]
  · rw [USA.member_totals hv ht', hr']; congr 1; exact (congrArg (·.limits) hd.usFigures).symm

/-- **Everyone's.** -/
theorem members_ (hn : Named x) (ok : figuresOk x.us_figures ∧ canadaRatesOk x.canada_rates)
    (hg : gs.val.map group = (Stage.groups g us Paid (usGain g us)).map lawGroup) {o : alloc.vec.Vec Member}
    (run : members x rs gs = .ok o) :
    List.Forall₂ (MemberOf g us ca Paid (usGain g us) (caGain g ca) Cs) o.val (List.finRange x.people.length) := by
  revert run; unfold members; back; rintro ⟨first, hf, run⟩
  refine table_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, p⟩ o; unfold members_loop.body; back
  rintro (⟨h, m, hm, out', ho, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · exact ⟨⟨p.val, h⟩, m, by simp [h], hp, ho, member_ hd hr hn ok hg (first_totals_ hd hr hf) rfl hm⟩
  · exact ⟨by simpa using h, rfl⟩

end Merrillfront.Law.RustTaxes.Returned.Treaty
