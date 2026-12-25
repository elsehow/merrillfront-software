module

public import Merrillfront.Law.Engine.Returned.US

/-!
# Whatever the Rust makes of a US return's year is the law's

One lemma for each function of `us/tax_return.rs`: a member's year
(`member_totals`), and a return's tax and credits (`owed`), as
`Law/US/Return.lean` has them of the same figures, filing and totals.
-/

@[expose] public section

open Aeneas Aeneas.Std taxes.us

namespace Merrillfront.Law.RustTaxes.Returned.USA

variable {y : rates.Figures} {f : rates.Filing} {t u : tax_return.Totals} {m : tax_return.Received}
  {c : foreign_tax_credit.Category} {s : taxes.Source} {S : taxes.schedule.Schedule} {a b v w x : U128} {o : Bool} {Y : US.Rates}

local notation "F" => filing f
local notation "T" => totals t

attribute [local grind =] UScalar.ofNatCore_val_eq

/-! ## A member's year -/

/-- **What a return counts of the distributions**, by one loop. -/
theorem count {ds : alloc.vec.Vec retirement.Distribution} {what : tax_return.Counts} (g : US.Distribution → ℕ)
    (each : ∀ d v, tax_return.counts d what = .ok v → v.val = g (distribution d)) : tax_return.count ds what = .ok v →
    v.val = US.sumOf (ds.val.map distribution) g := by
  intro run
  rw [sum_loop ds.val (·.2.val) (·.1.val) (·.val) (g ∘ distribution) ?_ run]
  · simp [US.sumOf]
  · rintro ⟨_, _⟩ o; unfold tax_return.count_loop.body; back; grind

macro "each" : tactic => `(tactic| (rintro ⟨_ | _ | _ | _ | _ | _, _, _, _, _, _⟩ v <;> unfold tax_return.counts <;>
  simp only [same_category, same_source] <;> back <;> grind [distribution, plan, source]))

theorem received_fields (m : tax_return.Received) : (received m).age = m.age.val ∧
    (received m).currencyGain = m.currency_gain.val ∧ (received m).abroad = m.abroad ∧
    (received m).shortGain = m.short_gain.val ∧
    (received m).income = income m.income ∧ (received m).distributions = m.distributions.val.map distribution := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

grind_pattern received_fields => received m

section Received

variable (hv : receivedValid m)
include hv

theorem qualified : amounts m.qualified = (received m).qualified := by
  funext s; have := hv s; simp [received, income]; omega

omit hv in
@[grind →] theorem currency_in : tax_return.currency_in m c s = .ok v → v.val = (received m).currencyIn (category c) (source s) := by
  unfold tax_return.currency_in; simp only [same_category, same_source]; back
  cases h : m.abroad <;> grind [US.Received.currencyIn, category, source]

omit hv in
@[grind →] theorem short_in : tax_return.short_in m c s = .ok v →
    v.val = if category c = .passive ∧ source s = .us then (received m).shortGain else 0 := by
  unfold tax_return.short_in; simp only [same_category, same_source]; back
  grind [category, source]

omit hv in
theorem counts_in {ds : alloc.vec.Vec retirement.Distribution} : tax_return.count ds (.In c s) = .ok v →
    v.val = US.sumOf (ds.val.map distribution) fun d => if d.category = category c ∧ d.source = source s then d.taxable else 0 :=
  count _ (by each)

omit hv in
@[grind →] theorem foreign_of : tax_return.foreign_of m c s = .ok v →
    v.val = (received m).totals.foreign (category c) (source s) := by
  unfold tax_return.foreign_of; back
  rintro ⟨a, ha, b, hb, d, hd, e, he, f, hf, hv'⟩
  grind [US.Received.totals, counts_in, category]

omit hv in
@[grind →] theorem foreign_sources {o : taxes.PerSource U128} : tax_return.foreign_sources m c = .ok o →
    amounts o = (received m).totals.foreign (category c) := by
  intro h; funext s; cases s <;> revert h <;> simp only [amounts, perSource] <;> runs tax_return.foreign_sources source

theorem ordinary_of : tax_return.ordinary_of m = .ok v → v.val = (received m).totals.ordinary := by
  simp [US.Received.totals, US.Received.qualifiedTotal, sum_kind, received_fields, income, ← qualified hv]
  have {ds a} (h : tax_return.count ds .Taxable = .ok a) := count US.Distribution.taxable (by each) h
  runs tax_return.ordinary_of source

omit hv in
theorem investment_of : tax_return.investment_of m = .ok v → v.val = (received m).totals.investment := by
  simp [US.Received.totals, US.netInvestmentIncome, sum_kind, received_fields, income]
  have {ds a} (h : tax_return.count ds .Canadian = .ok a) := count (fun d => match d.plan with | .canadian _ => d.taxable | _ => 0) (by each) h
  runs tax_return.investment_of source

theorem member_totals : tax_return.member_totals m = .ok t → T = (received m).totals := by
  unfold tax_return.member_totals; back
  rintro ⟨fp, hfp, w, hw, o, ho, q, hq, g, hg, sh, hsh, lo, hlo, inv, hinv, ea, hea, ag, hag,
    fg, hfg, pr, hpr, no, hno, cl, hcl, rfl⟩
  have hf := foreign_sources hfp; have hf' := foreign_sources hfg
  simp only [totals, US.Received.totals, US.Totals.mk.injEq, capital, US.Capital.mk.injEq]
  refine ⟨?_, ordinary_of hv ho, ?_, ⟨?_, rfl, hsh, hlo⟩, rfl, investment_of hinv,
    count US.Distribution.early (by each) hea, by grind, ?_, ?_, rfl, hcl, by simp, ?_, by simp⟩
  · rw [all_sources hw, sum_kind]; simp [received_fields, income]
  · rw [all_sources hq, qualified hv]; rfl
  · rw [all_sources hg, sum_kind]; simp [received_fields, income]
  · funext c; cases c <;> assumption
  · funext c s; cases c
    · simp only [baskets, perCategory, add_sources hpr, ← qualified hv, ite_true]
      cases s <;> simp [Income.sum, Kind.all, Source.all, received_fields, income]
    · exact congrFun (nothing hno) s
  · exact (congrFun hf .canada).trans (US.Received.totals_ownIncome (received m)).symm

end Received

/-! ## The members' years added up -/

theorem baskets_add {a b o : foreign_tax_credit.PerCategory (taxes.PerSource U128)} (h : taxes.add_sources a.passive b.passive = .ok o.passive)
    (h' : taxes.add_sources a.general b.general = .ok o.general) : baskets o = fun c s => baskets a c s + baskets b c s := by
  funext c; cases c; exacts [add_sources h, add_sources h']

theorem add {u v : tax_return.Totals} : tax_return.add t u = .ok v → totals v = (totals t).add (totals u) := by
  unfold tax_return.add; back
  rintro ⟨_, b, _, c, _, d, _, e, _, f, _, g, _, h, _, i, _, j, _, k, _, l, x, n, y, o, z, p, w, q, _, r, _, s, _, t, _, u, _, v, rfl⟩
  have fo := baskets_add (o := ⟨x, y⟩) n o; have pr := baskets_add (o := ⟨z, w⟩) p q
  simp [totals, US.Totals.add, US.Capital.add, capital, *]

theorem zero : tax_return.zero = .ok t → totals t = US.Totals.zero := by
  unfold tax_return.zero; back; rintro ⟨p, hp, rfl⟩
  have : baskets ⟨p, p⟩ = fun _ _ => 0 := by funext c; cases c <;> exact nothing hp
  simp [totals, US.Totals.zero, capital, this]

theorem total {each : alloc.vec.Vec tax_return.Totals} {i : Usize} : tax_return.total each i = .ok t →
    totals t = ((each.val.drop i.val).map totals).foldr US.Totals.add US.Totals.zero := by
  generalize h : each.val.drop i.val = l
  induction l generalizing i t with
  | nil => rw [tax_return.total]; back; have := List.drop_eq_nil_iff.mp h; rintro (⟨h, _⟩ | ⟨_, h⟩); exacts [by omega, zero h]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := drop_cons h
    rw [tax_return.total]; back; rintro (⟨_, b, hb, j, hj, u, hu, h⟩ | ⟨h, _⟩)
    · obtain rfl : a = b := by simp_all
      rw [add h, ih (hj ▸ hl) hu]; rfl
    · exact absurd (List.getElem?_eq_some_iff.mp ha).1 h

/-! ## Income -/

@[grind →] theorem preferred : tax_return.preferred t = .ok v → v.val = (T).preferred := by
  runs tax_return.preferred US.Totals.preferred, totals

@[grind →] theorem before_loss : tax_return.before_loss t = .ok v → v.val = US.beforeLoss T := by
  runs tax_return.before_loss US.beforeLoss, totals

@[grind →] theorem without_benefits : tax_return.without_benefits f t = .ok v → v.val = US.withoutBenefits F T := by
  runs tax_return.without_benefits US.withoutBenefits, totals

@[grind →] theorem benefits_included : tax_return.benefits_included f t = .ok v → v.val = US.benefitsIncluded F T := by
  runs tax_return.benefits_included US.benefitsIncluded, totals

@[grind →] theorem agi : tax_return.agi f t = .ok v → v.val = US.agi F T := by
  runs tax_return.agi US.agi, totals

@[grind →] theorem senior_from : tax_return.senior_from f = .ok v → v.val = US.seniorFrom F := by
  cases f <;> runs tax_return.senior_from US.seniorFrom, filing

@[grind →] theorem gift_cap : tax_return.gift_cap f = .ok v → v.val = US.giftCap F := by
  cases f <;> runs tax_return.gift_cap US.giftCap, filing

@[grind →] theorem charitable : tax_return.charitable f t = .ok v → v.val = US.charitable F T := by
  runs tax_return.charitable US.charitable, totals, pct_eq

@[grind →] theorem niit_on : tax_return.niit_on f t = .ok v → v.val = US.niitOn F T := by
  runs tax_return.niit_on US.niitOn, totals

@[grind →] theorem additional : tax_return.additional t = .ok v → v.val = US.additional T := by
  runs tax_return.additional US.additional, US.earlyRate, pct_eq, totals

section Figures

variable (h : FiguresOf Y y)
include h

@[grind →] theorem standard : tax_return.standard y f t = .ok v → v.val = US.standard Y F T := by
  runs tax_return.standard US.standard, totals

@[grind →] theorem senior : tax_return.senior y f t = .ok v → v.val = US.senior Y F T := by
  have six {a b v w : U128} (h : minimum_tax.allowed ⟨a, b⟩ 60000#u128 v = .ok w) :
    w.val = (US.Exemption.mk a.val b.val).allowed (US.pct 6) v.val := allowed (by simp) h
  runs tax_return.senior US.senior, totals

@[grind →] theorem taxable_income : tax_return.taxable_income y f t = .ok v → v.val = US.taxableIncome Y F T := by
  runs tax_return.taxable_income US.taxableIncome

@[grind →] theorem deemed : tax_return.deemed y f t = .ok v → v.val = US.deemed Y F T := by
  runs tax_return.deemed US.deemed, totals

theorem losses_out {r : capital_loss.Losses} : tax_return.losses_out y f t = .ok r → losses r = US.lossesOut Y F T := by
  runs tax_return.losses_out US.lossesOut, totals

@[grind →] theorem regular_base : tax_return.regular_base y f t = .ok v → v.val = US.regularBase Y F T := by
  runs tax_return.regular_base US.regularBase

/-! ## Tax -/

@[grind →] theorem regular_tax : tax_return.regular_tax y f t = .ok v → v.val = US.regularTax Y F T := by
  runs tax_return.regular_tax US.regularTax

@[grind →] theorem increase : tax_return.increase y f a = .ok v → v.val = US.increase Y F a.val := by
  runs tax_return.increase US.increase

@[grind →] theorem amti : tax_return.amti y f t = .ok v → v.val = US.amti Y F T := by
  runs tax_return.amti US.amti

@[grind →] theorem taxable_excess : tax_return.taxable_excess y f t = .ok v → v.val = US.taxableExcess Y F T := by
  runs tax_return.taxable_excess US.taxableExcess

@[grind →] theorem tentative_tax : tax_return.tentative_tax y f t = .ok v → v.val = US.tentativeTax Y F T := by
  runs tax_return.tentative_tax US.tentativeTax

end Figures

/-! ## Gross income, and what bears an amount -/

@[grind →] theorem gross_in : tax_return.gross_in f t c s = .ok v → v.val = US.grossIn F T (category c) (source s) := by
  unfold tax_return.gross_in; simp only [same_category, same_source, US.grossIn, totals]; back
  cases c <;> cases s <;> grind [category, source, totals]

@[grind →] theorem gross : tax_return.gross f t = .ok v → v.val = US.gross F T := by
  simp only [US.gross, US.sumOf, US.groupings, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  runs tax_return.gross category, source

@[grind →] theorem bears : tax_return.bears f t a c s = .ok v → v.val = US.bears F T a.val (category c) (source s) := by
  runs tax_return.bears US.bears

@[grind →] theorem bears_sources {o : taxes.PerSource U128} : tax_return.bears_sources f t a c = .ok o →
    amounts o = US.bears F T a.val (category c) := by
  intro h; funext s; cases s <;> revert h <;> simp only [amounts, perSource] <;> runs tax_return.bears_sources source

@[grind →] theorem bears_all {o : foreign_tax_credit.PerCategory (taxes.PerSource U128)} : tax_return.bears_all f t a = .ok o →
    baskets o = US.bears F T a.val := by
  intro h; funext c; cases c <;> revert h <;> simp only [baskets, perCategory] <;> runs tax_return.bears_all category

theorem sum_groupings (g : US.Category → Source → ℕ) : (US.sumOf US.groupings fun x => g x.1 x.2) =
    US.sumOf Source.all (g .passive) + US.sumOf Source.all (g .general) := by simp [US.sumOf, US.groupings, Source.all]; omega

@[grind →] theorem preferred_total : tax_return.preferred_total t = .ok v →
    v.val = US.sumOf US.groupings fun g => (T).preferredIn g.1 g.2 := by
  rw [sum_groupings]
  unfold tax_return.preferred_total; back; rintro ⟨a, ha, b, hb, h⟩
  rw [h, all_sources ha, all_sources hb]; rfl

/-! ## The credits' limits -/

@[grind →] theorem highest_gain_rate : tax_return.highest_gain_rate = .ok v → v.val = US.highestGainRate.millionths := by
  runs tax_return.highest_gain_rate US.highestGainRate, US.pct

@[grind =] theorem preferred_in (k : US.Category) (r : Source) : (T).preferredIn k r = baskets t.preferred k r := rfl

@[grind →] theorem loss_spread : tax_return.loss_spread f t a = .ok v → v.val = US.lossSpread F T a.val := by
  runs tax_return.loss_spread US.lossSpread, totals

@[grind →] theorem loss_applies : tax_return.loss_applies t = .ok o → o = decide (US.lossApplies T) := by
  runs tax_return.loss_applies US.lossApplies, totals

/-- What §1(h) taxes, by category and source. -/
local notation "P" => US.Totals.preferredIn (totals t)

@[grind →] theorem loss_offset : tax_return.loss_offset t = .ok v → v.val = US.lossOffset T P := by
  runs tax_return.loss_offset US.lossOffset, totals

@[grind →] theorem loss_uncounted (ok : scheduleOk S) (hw : w.val ≤ 1000000) : tax_return.loss_uncounted t w S a b = .ok x →
    x.val = US.lossUncounted T P (rate w) (schedule S) a.val b.val := by
  unfold tax_return.loss_uncounted; back
  rintro ⟨n, hn, g, hg, q, hq, r, hr, k, hk, i, hi, j, hj, e, he, u, hu, m, hm, p, hp, c, hc, d, hd, h⟩
  have hg := long_taxable hg
  simp only [US.lossUncounted, h, hd, hc, hp, hm, CA.owed_all ok hu, CA.owed_all ok hi, hk, he, hj, CA.share hr, hq, loss_offset hn, hg, rate, totals]
  grind

theorem basket_uncounted (k : US.Category) (r : Source) (hx : x.val = P k r) : tax_return.basket_uncounted t a b x = .ok v →
    v.val = US.basketUncounted T P a.val b.val k r := by
  runs tax_return.basket_uncounted US.basketUncounted

theorem with_loss {n o : foreign_tax_credit.PerCategory (taxes.PerSource U128)} {r g un back : U128} {A : ℕ} (hn : baskets n = US.bears F T A)
    (hr : r.val = US.lossSpread F T A) : tax_return.with_loss t n r g un back = .ok o →
    baskets o = US.withLoss F T P A g.val un.val back.val := by
  have cell c s := congrFun (congrFun hn c) s
  have n1 := cell .passive .us; have n2 := cell .passive .canada; have n3 := cell .passive .resourced
  have n4 := cell .general .us; have n5 := cell .general .canada; have n6 := cell .general .resourced
  simp only [baskets, perCategory, amounts, perSource] at n1 n2 n3 n4 n5 n6
  unfold tax_return.with_loss; back
  rintro ⟨i1, h1, i2, h2, i3, h3, i4, h4, i5, h5, i6, h6, i7, h7, i8, h8, i9, h9, i10, h10, i11, h11, i12, h12, i13, h13, i14, h14,
    i15, h15, i16, h16, i17, h17, i18, h18, i19, h19, i20, h20, i21, h21, i22, h22, i23, h23, i24, h24, i25, h25, i26, h26, i27, h27, i28, h28, rfl⟩
  have u1 := basket_uncounted .passive .canada rfl h2
  have u2 := basket_uncounted .passive .resourced rfl h10
  have u3 := basket_uncounted .general .canada rfl h14
  have u4 := basket_uncounted .general .resourced rfl h18
  funext c s; cases c <;> cases s <;> simp only [US.withLoss, US.adjustedSpread, US.beforeSpread, baskets, perCategory, amounts,
    perSource, hr, n1, n2, n3, n4, n5, n6, h1, h3, h4, h5, h6, h7, h9, h11, h13, h15, h17, h19, h20, h21, h22, h24, h26, h28,
    CA.share h8, CA.share h12, CA.share h16, CA.share h23, CA.share h25, CA.share h27, u1, u2, u3, u4]

section Figures

variable (fy : FiguresOf Y y)
include fy

@[grind →] theorem preferred_taxed : tax_return.preferred_taxed y f t = .ok v → v.val = US.preferredTaxed Y F T := by
  runs tax_return.preferred_taxed US.preferredTaxed

@[grind →] theorem differential : tax_return.differential y f t = .ok o → o = decide (US.differential Y F T) := by
  runs tax_return.differential US.differential

@[grind →] theorem gain_part : tax_return.gain_part y f t c s = .ok v → v.val = US.gainPart Y F T P (category c) (source s) := by
  runs tax_return.gain_part US.gainPart

@[grind →] theorem foreign_preferred : tax_return.foreign_preferred y f t = .ok v → v.val = US.foreignPreferred Y F T P := by
  runs tax_return.foreign_preferred US.foreignPreferred, US.baskets, category, source

@[grind →] theorem counted_part : tax_return.counted_part y f t a = .ok v → v.val = US.countedPart Y F T a.val := by
  runs tax_return.counted_part US.countedPart

@[grind →] theorem elects_out : tax_return.elects_out y f t = .ok o → o = decide (US.electsOut Y F T P) := by
  runs tax_return.elects_out US.electsOut, US.pct

@[grind →] theorem adjusts : tax_return.adjusts y f t = .ok o → o = decide (US.adjusts Y F T P) := by
  runs tax_return.adjusts US.adjusts

@[grind →] theorem amt_gain : tax_return.amt_gain y f t = .ok v → v.val = US.amtGain Y F T := by
  runs tax_return.amt_gain US.amtGain

@[grind →] theorem amt_differential : tax_return.amt_differential y f t = .ok o → o = decide (US.amtDifferential Y F T) := by
  runs tax_return.amt_differential US.amtDifferential

@[grind →] theorem amt_gain_part : tax_return.amt_gain_part y f t c s = .ok v →
    v.val = US.amtGainPart Y F T P (category c) (source s) := by
  runs tax_return.amt_gain_part US.amtGainPart

@[grind →] theorem amt_foreign_preferred : tax_return.amt_foreign_preferred y f t = .ok v → v.val = US.amtForeignPreferred Y F T P := by
  runs tax_return.amt_foreign_preferred US.amtForeignPreferred, US.baskets, category, source

@[grind →] theorem amt_counted_part : tax_return.amt_counted_part y f t a = .ok v → v.val = US.amtCountedPart Y F T a.val := by
  runs tax_return.amt_counted_part US.amtCountedPart

@[grind →] theorem amt_elects_out : tax_return.amt_elects_out y f t = .ok o → o = decide (US.amtElectsOut Y F T P) := by
  runs tax_return.amt_elects_out US.amtElectsOut, US.pct

@[grind →] theorem amt_adjusts : tax_return.amt_adjusts y f t = .ok o → o = decide (US.amtAdjusts Y F T P) := by
  runs tax_return.amt_adjusts US.amtAdjusts

variable {n : foreign_tax_credit.PerCategory (taxes.PerSource U128)} {l' : tax_return.Limit} {r : taxes.PerSource U128}

@[grind →] theorem less_uncounted : tax_return.less_uncounted y f t n c s = .ok v →
    v.val = baskets n (category c) (source s) - (US.gainPart Y F T P (category c) (source s) -
      US.countedPart Y F T (US.gainPart Y F T P (category c) (source s))) := by
  runs tax_return.less_uncounted

theorem less_uncounted_sources : tax_return.less_uncounted_sources y f t n c = .ok r →
    amounts r = fun s => baskets n (category c) s - (US.gainPart Y F T P (category c) s -
      US.countedPart Y F T (US.gainPart Y F T P (category c) s)) := by
  intro h; funext s; cases s <;> revert h <;> simp only [amounts, perSource] <;> runs tax_return.less_uncounted_sources source

@[grind →] theorem amt_less_uncounted : tax_return.amt_less_uncounted y f t n c s = .ok v →
    v.val = baskets n (category c) (source s) - (US.amtGainPart Y F T P (category c) (source s) -
      US.amtCountedPart Y F T (US.amtGainPart Y F T P (category c) (source s))) := by
  runs tax_return.amt_less_uncounted

theorem amt_less_uncounted_sources : tax_return.amt_less_uncounted_sources y f t n c = .ok r →
    amounts r = fun s => baskets n (category c) s - (US.amtGainPart Y F T P (category c) s -
      US.amtCountedPart Y F T (US.amtGainPart Y F T P (category c) s)) := by
  intro h; funext s; cases s <;> revert h <;> simp only [amounts, perSource] <;> runs tax_return.amt_less_uncounted_sources source

theorem limit : tax_return.limit y f t = .ok l' → l'.whole.val = US.limitWhole Y F T P ∧ baskets l'.income = US.limitIncome Y F T P := by
  unfold tax_return.limit; back
  rintro ⟨x, hx, n, hn, b, hb, h⟩
  replace hx := taxable_income fy hx; replace hn := bears_all hn; have hb := adjusts fy hb; rw [hx] at hn
  rcases h with ⟨hb', g, hg, m, hm, r, hr, w, hw, b, hl, h⟩ | ⟨hb', rfl⟩
  · replace hl := loss_applies hl; have hg' := preferred_taxed fy hg; have hm' := counted_part fy hm
    rcases h with ⟨hl', e, he, S, hS, C, hC, r', hr', k, hk, u, hu, o, ho, rfl⟩ | ⟨hl', o, ho, o', ho', rfl⟩
    · refine ⟨by grind [US.limitWhole], ?_⟩
      funext c s; rw [with_loss hn ((loss_spread he).trans (by rw [hx])) ho]
      grind [US.limitIncome]
    · refine ⟨by grind [US.limitWhole], ?_⟩
      have ho := less_uncounted_sources fy ho; have ho' := less_uncounted_sources fy ho'; rw [hn] at ho ho'
      funext c s; cases c <;> simp only [baskets, perCategory, ho, ho', category] <;> grind [US.limitIncome]
  · exact ⟨by grind [US.limitWhole], by funext c s; rw [hn]; grind [US.limitIncome]⟩

theorem amt_limit : tax_return.amt_limit y f t = .ok l' →
    l'.whole.val = US.amtLimitWhole Y F T P ∧ baskets l'.income = US.amtLimitIncome Y F T P := by
  unfold tax_return.amt_limit; back
  rintro ⟨x, hx, n, hn, b, hb, h⟩
  replace hx := amti fy hx; replace hn := bears_all hn; have hb := amt_adjusts fy hb; rw [hx] at hn
  rcases h with ⟨hb', g, hg, m, hm, r, hr, w, hw, b, hl, h⟩ | ⟨hb', rfl⟩
  · replace hl := loss_applies hl; have hg' := amt_gain fy hg; have hm' := amt_counted_part fy hm
    rcases h with ⟨hl', e, he, S, hS, C, hC, r', hr', k, hk, o, ho, rfl⟩ | ⟨hl', o, ho, o', ho', rfl⟩
    · refine ⟨by grind [US.amtLimitWhole], ?_⟩
      funext c s; rw [with_loss hn ((loss_spread he).trans (by rw [hx])) ho]
      grind [US.amtLimitIncome]
    · refine ⟨by grind [US.amtLimitWhole], ?_⟩
      have ho := amt_less_uncounted_sources fy ho; have ho' := amt_less_uncounted_sources fy ho'; rw [hn] at ho ho'
      funext c s; cases c <;> simp only [baskets, perCategory, ho, ho', category] <;> grind [US.amtLimitIncome]
  · exact ⟨by grind [US.amtLimitWhole], by funext c s; rw [hn]; grind [US.amtLimitIncome]⟩

theorem owed {q : tax_return.Owed} {p : foreign_tax_credit.PerCategory (taxes.PerSource U128)} : tax_return.owed y f t p a = .ok q →
    RustTaxes.owed q = US.owedOn Y F T (baskets p) a.val := by
  unfold tax_return.owed tax_return.amt_credit tax_return.regular_credit; back
  rintro ⟨g, hg, l, hl, x, ⟨x', hx', hx⟩, i1, h1, i2, h2, i3, h3, e, he, m, hm, x2, ⟨x2', hx2', hx2⟩, i4, h4, i5, h5, i6, h6, n, hn, d, hd, rfl⟩
  have := limit fy hl; have := amt_limit fy hm; have := credit_on hx'; have := credit_on hx2'
  have := regular_tax fy hg; have := tentative_tax fy he
  simp only [RustTaxes.owed, US.owedOn, US.Owed.mk.injEq, US.regularCredit, US.amtCredit]
  grind

end Figures

theorem owed_total {q : tax_return.Owed} : tax_return.owed_total q = .ok v → v.val = (RustTaxes.owed q).total := by
  runs tax_return.owed_total US.Owed.total, RustTaxes.owed

end Merrillfront.Law.RustTaxes.Returned.USA
