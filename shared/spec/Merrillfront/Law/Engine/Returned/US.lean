module

public import Merrillfront.Law.Engine.Returned.Canada
public import Merrillfront.Law.US.Death
public import Merrillfront.Law.US.Paying

/-!
# Whatever the Rust US return returns is the law's

One lemma for each function of `us.rs`: a distribution, a member's year
(`member_totals`), and a return's tax and credits (`owed`), as `Law/US/*` has
them of the same figures (`figures`), filing and totals. The figures' rates
are at most 100% (`figuresOk`). Nothing is assumed of any amount.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned.USA

variable {y : taxes.us.Figures} {f : taxes.us.Filing} {t u : taxes.us.Totals} {m : taxes.us.Received} {l : taxes.us.Limits}
  {d : taxes.us.Distribution} {c : taxes.us.Category} {s : taxes.Source} {k : taxes.us.Deferring} {i : taxes.Income}
  {e : taxes.us.Exemption} {S C : taxes.schedule.Schedule} {a b v w z x : U128} {o : Bool} {Y : US.Rates}

local notation "F" => filing f
local notation "T" => totals t

attribute [local grind =] UScalar.ofNatCore_val_eq

/-! ## Tables -/

theorem perFiling_eq {α β : Type} (g : α → β) (x : taxes.us.PerFiling α) (f : US.Filing) : perFiling g x f = g (perFiling id x f) := by
  cases f <;> rfl

@[grind →] theorem filed {α : Type} {x : taxes.us.PerFiling α} {r : α} : taxes.us.filed x f = .ok r → r = perFiling id x F := by
  cases f <;> simp [taxes.us.filed, perFiling, filing, eq_comm]

/-- `y` holds the year's US figures, each rate at most 100%. -/
structure FiguresOf (Y : US.Rates) (y : taxes.us.Figures) : Prop where
  ok : figuresOk y
  eq : Y.toFigures = figures y

theorem fields (h : FiguresOf Y y) : let on {α} (x : taxes.us.PerFiling α) := perFiling id x F
    scheduleOk (on y.ordinary) ∧ scheduleOk (on y.capital_gains) ∧ scheduleOk (on y.minimum) ∧ y.phase_out.val ≤ 1000000 ∧
    Y.ordinary F = schedule (on y.ordinary) ∧ Y.capitalGains F = schedule (on y.capital_gains) ∧ Y.minimum F = schedule (on y.minimum) ∧
    Y.basicDeduction F = (on y.basic_deduction).val ∧ Y.agedDeduction F = (on y.aged_deduction).val ∧ Y.senior = y.senior.val ∧
    Y.exemption F = exemption (on y.exemption) ∧ Y.phaseOut = rate y.phase_out := by
  obtain ⟨a, b, c⟩ := h.ok.1 F
  simp only [h.eq, figures, perFiling_eq schedule, perFiling_eq exemption, perFiling_eq UScalar.val]
  exact ⟨a, b, c, h.ok.2, by simp⟩

grind_pattern fields => FiguresOf Y y, filing f

@[grind →] theorem at_ {α : Type} {x : taxes.PerSource α} {r : α} : taxes.at x s = .ok r → r = perSource id x (source s) := by
  cases s <;> simp [taxes.at, perSource, source, eq_comm]

@[grind =] theorem amounts_eq (x : taxes.PerSource U128) (s : Source) : amounts x s = (perSource id x s).val := by cases s <;> rfl

@[grind →] theorem basket {x : taxes.us.PerCategory (taxes.PerSource U128)} : taxes.us.basket x c s = .ok v →
    v.val = baskets x (category c) (source s) := by
  cases c <;> cases s <;> simp only [taxes.us.basket, taxes.us.in_category, taxes.at, bind_ok, Result.ok.injEq] <;> rintro rfl <;> rfl

theorem same_category {c c' : taxes.us.Category} : taxes.us.same_category c c' = .ok (decide (category c = category c')) := by
  cases c <;> cases c' <;> simp [taxes.us.same_category, category]

theorem same_source (z z' : taxes.Source) : taxes.same_source z z' = .ok (decide (source z = source z')) := by
  cases z <;> cases z' <;> simp [taxes.same_source, taxes.source_index, source]

@[grind =] theorem sum_all (f : Source → ℕ) : US.sumOf Source.all f = f .us + f .canada + f .resourced := by
  simp [US.sumOf, Source.all]; omega

theorem sum_kind (i : Income) (p : Kind → Bool) : (i.sum fun k _ => p k) =
    let on k := if p k then US.sumOf Source.all (i.amount k) else 0
    on .wages + on .interest + on .dividends + on .gains + on .pensions + on .benefits := by
  simp only [Income.sum, US.sumOf, Kind.all, Source.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  split_ifs <;> omega

@[grind →] theorem all_sources {t : taxes.PerSource U128} : taxes.all_sources t = .ok v → v.val = US.sumOf Source.all (amounts t) := by
  simp only [sum_all, amounts, perSource]; runs taxes.all_sources

theorem add_sources {a b o : taxes.PerSource U128} : taxes.us.add_sources a b = .ok o → amounts o = fun s => amounts a s + amounts b s := by
  intro h; funext s; cases s <;> revert h <;> simp only [amounts, perSource] <;> runs taxes.us.add_sources source

theorem nothing {o : taxes.PerSource U128} : taxes.nothing = .ok o → amounts o = fun _ => 0 := by
  intro h; funext s; cases s <;> revert h <;> simp only [amounts, perSource] <;> runs taxes.nothing source

@[grind →] theorem income_total : taxes.income_total i = .ok v → v.val = (income i).total := by
  simp only [Income.total, Income.sum, Kind.all, income, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_true]
  runs taxes.income_total Source.all

@[grind →] theorem foreign_in : taxes.us.foreign_in i c s = .ok v →
    v.val = US.foreignIn (income i) (category c) (source s) := by
  cases c <;> cases s <;> simp [US.foreignIn, Income.sum, Kind.all, Source.all, US.category, category, source, income,
    amounts, perSource] <;>
    runs taxes.us.foreign_in taxes.at

@[grind →] theorem tax_on : taxes.us.tax_on a i c s = .ok v →
    v.val = US.taxOn a.val (income i) (category c) (source s) := by
  runs taxes.us.tax_on US.taxOn

@[grind →] theorem is_separate : taxes.us.is_separate f = .ok o → (o = true ↔ F = .separate) := by
  cases f <;> runs taxes.us.is_separate filing

/-! ## A distribution -/

@[grind →] theorem excluded : taxes.us.excluded d = .ok v → v.val = (distribution d).excluded := by
  rcases d with ⟨(_ | _) | _ | _ | _ | _ | _, _, _, _, _, _⟩ <;> simp only [US.Distribution.excluded, distribution, plan, recovery] <;>
    runs taxes.us.excluded US.pct

@[grind →] theorem taxable : taxes.us.taxable d = .ok v → v.val = (distribution d).taxable := by
  runs taxes.us.taxable US.Distribution.taxable, distribution

@[grind →] theorem early : taxes.us.early d = .ok v → v.val = (distribution d).early := by
  have : (distribution d).early = if (match d.plan with | .Employer _ | .Ira _ | .Roth _ => true | _ => false) &&
      !(match d.exception, d.plan with | none, _ => false | some .SeparatedAt55, .Ira _ | some .SeparatedAt55, .Roth _ => false | _, _ => true)
      then (distribution d).taxable else 0 := by
    rcases d with ⟨_ | _ | _ | _ | _ | _, _, _, _ | _ | _ | _ | _, _, _⟩ <;> rfl
  rw [this]
  rcases d with ⟨_ | _ | _ | _ | _ | _, _, _, _ | _ | _ | _ | _, _, _⟩ <;>
    runs taxes.us.early taxes.us.qualified_retirement, taxes.us.applies

/-- **What a return counts of the distributions**, by one loop. -/
theorem count {ds : alloc.vec.Vec taxes.us.Distribution} {what : taxes.us.Counts} (g : US.Distribution → ℕ)
    (each : ∀ d v, taxes.us.counts d what = .ok v → v.val = g (distribution d)) : taxes.us.count ds what = .ok v →
    v.val = US.sumOf (ds.val.map distribution) g := by
  intro run
  rw [sum_loop ds.val (·.2.val) (·.1.val) (·.val) (g ∘ distribution) ?_ run]
  · simp [US.sumOf]
  · rintro ⟨_, _⟩ o; unfold taxes.us.count_loop.body; back; grind

macro "each" : tactic => `(tactic| (rintro ⟨_ | _ | _ | _ | _ | _, _, _, _, _, _⟩ v <;> unfold taxes.us.counts <;>
  simp only [same_category, same_source] <;> back <;> grind [distribution, plan, source]))

/-! ## A member's year -/

@[grind →] theorem deferral_at : taxes.us.deferral_at l k a b = .ok v → v.val = (limits l).deferralAt (deferring k) a.val b.val := by
  cases k <;> unfold taxes.us.deferral_at taxes.us.catch_up_at <;> back <;>
    grind [limits, US.Limits.deferralAt, US.Limits.catchUpAt, deferring]

theorem received_fields (m : taxes.us.Received) : (received m).age = m.age.val ∧ (received m).sponsorWages = m.sponsor_wages.val ∧
    (received m).currencyGain = m.currency_gain.val ∧ (received m).currencyAbroad = m.currency_abroad ∧
    (received m).shortGain = m.short_gain.val ∧ (received m).gainAt = source m.gain_at ∧
    (received m).income = income m.income ∧ (received m).distributions = m.distributions.val.map distribution := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

grind_pattern received_fields => received m

section Received

variable (hv : receivedValid m)
include hv

@[grind →] theorem deferred {p : taxes.PerSource U128} : taxes.us.deferred m k = .ok p → amounts p = (received m).deferred (deferring k) := by
  cases k <;> simp only [taxes.us.deferred, Result.ok.injEq] <;> rintro rfl <;> funext s <;>
    have := (hv s).2 <;> simp [received, income, deferring] <;> omega

theorem qualified : amounts m.qualified = (received m).qualified := by
  funext s; have := (hv s).1; simp [received, income]; omega

@[grind →] theorem excluded_at : taxes.us.excluded_at l m k s = .ok v →
    v.val = (received m).excludedAt (limits l) (deferring k) (source s) := by
  unfold taxes.us.excluded_at; back
  rintro ⟨p, hp, a, ha, b, hb, c, hc, d, hd, h⟩
  rw [h, US.Received.excludedAt, ← deferred hv hp, CA.share hd, deferral_at hb, all_sources hc, at_ ha, ← amounts_eq]; rfl

@[grind →] theorem excluded_from : taxes.us.excluded_from l m s = .ok v →
    v.val = (received m).excludedFrom (limits l) (source s) := by
  runs taxes.us.excluded_from US.Received.excludedFrom, deferring

omit hv in
@[grind →] theorem currency_in : taxes.us.currency_in m c s = .ok v → v.val = (received m).currencyIn (category c) (source s) := by
  unfold taxes.us.currency_in; simp only [same_category, same_source]; back
  cases h : m.currency_abroad <;> grind [US.Received.currencyIn, category, source]

omit hv in
@[grind →] theorem short_in : taxes.us.short_in m c s = .ok v →
    v.val = if category c = .passive ∧ source s = (received m).gainAt then (received m).shortGain else 0 := by
  unfold taxes.us.short_in; simp only [same_category, same_source]; back
  grind [category]

omit hv in
theorem counts_in {ds : alloc.vec.Vec taxes.us.Distribution} : taxes.us.count ds (.In c s) = .ok v →
    v.val = US.sumOf (ds.val.map distribution) fun d => if d.category = category c ∧ d.source = source s then d.taxable else 0 :=
  count _ (by each)

@[grind →] theorem foreign_of : taxes.us.foreign_of l m c s = .ok v →
    v.val = ((received m).totals (limits l)).foreign (category c) (source s) := by
  unfold taxes.us.foreign_of; simp only [same_category]; back
  rintro ⟨a, ha, _, rfl, b, hb, d, hd, e, he, f, hf, g, hg, h, hh, k, hk, hv'⟩
  grind [US.Received.totals, counts_in, category]

@[grind →] theorem foreign_sources {o : taxes.PerSource U128} : taxes.us.foreign_sources l m c = .ok o →
    amounts o = ((received m).totals (limits l)).foreign (category c) := by
  intro h; funext s; cases s <;> revert h <;> simp only [amounts, perSource] <;> runs taxes.us.foreign_sources source

theorem wages_of : taxes.us.wages_of l m = .ok v → v.val = ((received m).totals (limits l)).wages := by
  simp [US.Received.totals, sum_kind, received_fields, income]
  runs taxes.us.wages_of source

theorem ordinary_of : taxes.us.ordinary_of m = .ok v → v.val = ((received m).totals (limits l)).ordinary := by
  simp [US.Received.totals, US.Received.qualifiedTotal, sum_kind, received_fields, income, ← qualified hv]
  have {ds a} (h : taxes.us.count ds .Taxable = .ok a) := count US.Distribution.taxable (by each) h
  runs taxes.us.ordinary_of source

omit hv in
theorem investment_of : taxes.us.investment_of m = .ok v → v.val = ((received m).totals (limits l)).investment := by
  simp [US.Received.totals, US.netInvestmentIncome, sum_kind, received_fields, income]
  have {ds a} (h : taxes.us.count ds .Canadian = .ok a) := count (fun d => match d.plan with | .canadian _ => d.taxable | _ => 0) (by each) h
  runs taxes.us.investment_of source

theorem member_totals : taxes.us.member_totals l m = .ok t → T = (received m).totals (limits l) := by
  unfold taxes.us.member_totals; back
  rintro ⟨fp, hfp, w, hw, o, ho, q, hq, g, hg, sg, hsg, sl, hsl, sh, hsh, lo, hlo, ira, hira, co, hco, inv, hinv, ea, hea, ag, hag,
    fg, hfg, pr, hpr, no, hno, cl, hcl, rfl⟩
  have hf := foreign_sources hv hfp; have hf' := foreign_sources hv hfg
  simp only [totals, US.Received.totals, US.Totals.mk.injEq, capital, US.Capital.mk.injEq]
  refine ⟨wages_of hv hw, ordinary_of (l := l) hv ho, ?_, ⟨?_, hsg, hsh.trans (by rw [hsl]; rfl), hlo⟩, rfl, rfl, ?_, investment_of (l := l) hinv,
    count US.Distribution.early (by each) hea, by grind, ?_, ?_, rfl, hcl, by simp, ?_, by simp⟩
  · rw [all_sources hq, qualified hv]; rfl
  · rw [all_sources hg, sum_kind]; simp [received_fields, income]
  · rw [hco]; revert hira; runs taxes.us.ira_at US.Limits.iraAt, limits, received
  · funext c; cases c <;> assumption
  · funext c s; cases c
    · simp only [baskets, perCategory, add_sources hpr, ← qualified hv, ite_true]
      cases s <;> simp [Income.sum, Kind.all, Source.all, received_fields, income]
    · exact congrFun (nothing hno) s
  · exact (congrFun hf .canada).trans (US.Received.totals_ownIncome (limits l) (received m)).symm

end Received

/-! ## Schedules -/

theorem rate_at_from {j : Usize} (ok : scheduleOk S) : taxes.schedule.rate_at S.bands j S.top a = .ok v →
    v.val = US.rateAt ((S.bands.val.drop j.val).map band) (rate S.top) a.val := by
  generalize h : S.bands.val.drop j.val = l
  induction l generalizing j a v with
  | nil => have : S.bands.val[j.val]? = none := by simpa using h
           runs taxes.schedule.rate_at US.rateAt, rate, scheduleOk
  | cons b rest ih =>
    have := drop_cons h; have := ok.1 b (List.mem_of_getElem? this.1)
    runs taxes.schedule.rate_at US.rateAt, rate, band

@[grind →] theorem rate_at {n : Usize} (ok : scheduleOk S) (hn : n.val = 0) : taxes.schedule.rate_at S.bands n S.top a = .ok v →
    v.val = US.rateAt (schedule S).bands (schedule S).top a.val := by
  intro h; simpa [schedule, hn] using rate_at_from ok h

@[grind →] theorem stacked (ok : scheduleOk S) (ok' : scheduleOk C) : taxes.us.stacked S C a b v = .ok w →
    w.val = US.stacked (schedule S) (schedule C) a.val b.val v.val := by
  runs taxes.us.stacked US.stacked

@[grind →] theorem gains_tax (ok : scheduleOk S) (ok' : scheduleOk C) : taxes.us.gains_tax S C a b = .ok w →
    w.val = US.gainsTax (schedule S) (schedule C) a.val b.val := by
  runs taxes.us.gains_tax US.gainsTax

@[grind →] theorem tentative (ok : scheduleOk S) (ok' : scheduleOk C) : taxes.us.tentative S C a b v = .ok w →
    w.val = US.tentative (schedule S) (schedule C) a.val b.val v.val := by
  runs taxes.us.tentative US.tentative

@[grind →] theorem allowed (ok : a.val ≤ 1000000) : taxes.us.allowed e a b = .ok v → v.val = (exemption e).allowed (rate a) b.val := by
  runs taxes.us.allowed US.Exemption.allowed, exemption, rate, Rate.of_eq

@[grind →] theorem nil_from (ok : a.val ≤ 1000000) : taxes.us.nil_from e a = .ok v → v.val = (exemption e).nilFrom (rate a) := by
  runs taxes.us.nil_from US.Exemption.nilFrom, exemption, rate

@[grind →] theorem separate (ok : a.val ≤ 1000000) : taxes.us.separate e a b = .ok v → v.val = (exemption e).separate (rate a) b.val := by
  runs taxes.us.separate US.Exemption.separate, exemption, rate, Rate.of_eq

/-! ## Taxable income -/

@[grind →] theorem loss_limit : taxes.us.loss_limit f = .ok v → v.val = US.lossLimit F := by
  cases f <;> runs taxes.us.loss_limit US.lossLimit, filing

variable {q : taxes.us.Capital}

@[grind →] theorem long_taxable : taxes.us.long_taxable q = .ok v → v.val = (capital q).netGain := by
  runs taxes.us.long_taxable US.Capital.netGain, capital

@[grind →] theorem short_taxable : taxes.us.short_taxable q = .ok v → v.val = (capital q).ordinaryGain := by
  runs taxes.us.short_taxable US.Capital.ordinaryGain, capital

@[grind →] theorem capital_excess : taxes.us.capital_excess q = .ok v → v.val = (capital q).excess := by
  runs taxes.us.capital_excess US.Capital.excess, US.Capital.gains, capital

@[grind →] theorem absorbed : taxes.us.absorbed q = .ok v → v.val = (capital q).absorbed := by
  runs taxes.us.absorbed US.Capital.absorbed, US.Capital.gains, capital

@[grind →] theorem capital_allowed : taxes.us.capital_allowed f q = .ok v → v.val = (capital q).allowed F := by
  runs taxes.us.capital_allowed US.Capital.allowed

@[grind →] theorem deducted : taxes.us.deducted t = .ok v → v.val = US.deducted T := by
  runs taxes.us.deducted US.deducted, totals

@[grind →] theorem preferred : taxes.us.preferred t = .ok v → v.val = (T).preferred := by
  runs taxes.us.preferred US.Totals.preferred, totals

@[grind →] theorem before_loss : taxes.us.before_loss t = .ok v → v.val = US.beforeLoss T := by
  runs taxes.us.before_loss US.beforeLoss, totals

@[grind →] theorem without_benefits : taxes.us.without_benefits f t = .ok v → v.val = US.withoutBenefits F T := by
  runs taxes.us.without_benefits US.withoutBenefits, totals

@[grind →] theorem base_amount : taxes.us.base_amount f = .ok v → v.val = US.baseAmount F := by
  cases f <;> runs taxes.us.base_amount US.baseAmount, filing

@[grind →] theorem adjusted_base : taxes.us.adjusted_base f = .ok v → v.val = US.adjustedBase F := by
  cases f <;> runs taxes.us.adjusted_base US.adjustedBase, filing

@[grind →] theorem inclusion : taxes.us.inclusion a b v w = .ok x → x.val = US.inclusion a.val b.val v.val w.val := by
  runs taxes.us.inclusion US.inclusion

@[grind →] theorem included : taxes.us.included f a b = .ok v → v.val = US.included F a.val b.val := by
  runs taxes.us.included US.included

@[grind →] theorem benefits_included : taxes.us.benefits_included f t = .ok v → v.val = US.benefitsIncluded F T := by
  runs taxes.us.benefits_included US.benefitsIncluded, totals

@[grind →] theorem agi : taxes.us.agi f t = .ok v → v.val = US.agi F T := by
  runs taxes.us.agi US.agi, totals

section Figures

variable (h : FiguresOf Y y)
include h

@[grind →] theorem standard : taxes.us.standard y f t = .ok v → v.val = US.standard Y F T := by
  runs taxes.us.standard US.standard, totals

omit h in
@[grind →] theorem senior_from : taxes.us.senior_from f = .ok v → v.val = US.seniorFrom F := by
  cases f <;> runs taxes.us.senior_from US.seniorFrom, filing

omit h in
@[grind →] theorem gift_cap : taxes.us.gift_cap f = .ok v → v.val = US.giftCap F := by
  cases f <;> runs taxes.us.gift_cap US.giftCap, filing

omit h in
theorem pct_eq {p : ℕ} (h : p ≤ 100) (a : ℕ) : (US.pct p h).of a = p * 10000 * a / 1000000 := by simp [Rate.of_eq, US.pct]

@[grind →] theorem senior : taxes.us.senior y f t = .ok v → v.val = US.senior Y F T := by
  have six {a b v w : U128} (h : taxes.us.allowed ⟨a, b⟩ 60000#u128 v = .ok w) :
    w.val = (US.Exemption.mk a.val b.val).allowed (US.pct 6) v.val := allowed (by simp) h
  runs taxes.us.senior US.senior, totals

omit h in
@[grind →] theorem charitable : taxes.us.charitable f t = .ok v → v.val = US.charitable F T := by
  runs taxes.us.charitable US.charitable, totals, pct_eq

@[grind →] theorem taxable_income : taxes.us.taxable_income y f t = .ok v → v.val = US.taxableIncome Y F T := by
  runs taxes.us.taxable_income US.taxableIncome

@[grind →] theorem deemed : taxes.us.deemed y f t = .ok v → v.val = US.deemed Y F T := by
  runs taxes.us.deemed US.deemed, totals

omit h in
@[grind →] theorem carried_out {r : taxes.us.Losses} : taxes.us.carried_out q a = .ok r → losses r = (capital q).carriedOut a.val := by
  runs taxes.us.carried_out US.Capital.carriedOut, capital, losses

theorem losses_out {r : taxes.us.Losses} : taxes.us.losses_out y f t = .ok r → losses r = US.lossesOut Y F T := by
  runs taxes.us.losses_out US.lossesOut, totals

@[grind →] theorem regular_base : taxes.us.regular_base y f t = .ok v → v.val = US.regularBase Y F T := by
  runs taxes.us.regular_base US.regularBase

/-! ## Tax -/

@[grind →] theorem regular_tax : taxes.us.regular_tax y f t = .ok v → v.val = US.regularTax Y F T := by
  runs taxes.us.regular_tax US.regularTax

@[grind →] theorem increase : taxes.us.increase y f a = .ok v → v.val = US.increase Y F a.val := by
  runs taxes.us.increase US.increase

@[grind →] theorem amti : taxes.us.amti y f t = .ok v → v.val = US.amti Y F T := by
  runs taxes.us.amti US.amti

@[grind →] theorem taxable_excess : taxes.us.taxable_excess y f t = .ok v → v.val = US.taxableExcess Y F T := by
  runs taxes.us.taxable_excess US.taxableExcess

@[grind →] theorem tentative_tax : taxes.us.tentative_tax y f t = .ok v → v.val = US.tentativeTax Y F T := by
  runs taxes.us.tentative_tax US.tentativeTax

end Figures

@[grind →] theorem threshold : taxes.us.threshold f = .ok v → v.val = US.threshold F := by
  cases f <;> runs taxes.us.threshold US.threshold, filing

@[grind →] theorem niit : taxes.us.niit f a b = .ok v → v.val = US.niit F a.val b.val := by
  runs taxes.us.niit US.niit, US.niitRate, Rate.of_eq

@[grind →] theorem niit_on : taxes.us.niit_on f t = .ok v → v.val = US.niitOn F T := by
  runs taxes.us.niit_on US.niitOn, totals

@[grind →] theorem additional : taxes.us.additional t = .ok v → v.val = US.additional T := by
  runs taxes.us.additional US.additional, US.earlyRate, pct_eq, totals

/-! ## Gross income, and what bears an amount -/

@[grind →] theorem gross_in : taxes.us.gross_in f t c s = .ok v → v.val = US.grossIn F T (category c) (source s) := by
  unfold taxes.us.gross_in; simp only [same_category, same_source, US.grossIn, totals]; back
  cases c <;> cases s <;> grind [category, source, totals]

@[grind →] theorem gross : taxes.us.gross f t = .ok v → v.val = US.gross F T := by
  simp only [US.gross, US.sumOf, US.groupings, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  runs taxes.us.gross category, source

@[grind →] theorem bears : taxes.us.bears f t a c s = .ok v → v.val = US.bears F T a.val (category c) (source s) := by
  runs taxes.us.bears US.bears

@[grind →] theorem bears_sources {o : taxes.PerSource U128} : taxes.us.bears_sources f t a c = .ok o →
    amounts o = US.bears F T a.val (category c) := by
  intro h; funext s; cases s <;> revert h <;> simp only [amounts, perSource] <;> runs taxes.us.bears_sources source

@[grind →] theorem bears_all {o : taxes.us.PerCategory (taxes.PerSource U128)} : taxes.us.bears_all f t a = .ok o →
    baskets o = US.bears F T a.val := by
  intro h; funext c; cases c <;> revert h <;> simp only [baskets, perCategory] <;> runs taxes.us.bears_all category

theorem sum_groupings (g : US.Category → Source → ℕ) : (US.sumOf US.groupings fun x => g x.1 x.2) =
    US.sumOf Source.all (g .passive) + US.sumOf Source.all (g .general) := by simp [US.sumOf, US.groupings, Source.all]; omega

@[grind →] theorem preferred_total : taxes.us.preferred_total t = .ok v →
    v.val = US.sumOf US.groupings fun g => (T).preferredIn g.1 g.2 := by
  rw [sum_groupings]
  unfold taxes.us.preferred_total; back; rintro ⟨a, ha, b, hb, h⟩
  rw [h, all_sources ha, all_sources hb]; rfl

/-! ## The credits' limits -/

@[grind →] theorem counted (ok : scheduleOk S) (hw : w.val ≤ 1000000) : taxes.us.counted w S a b v = .ok x →
    x.val = US.counted (rate w) (schedule S) a.val b.val v.val := by
  runs taxes.us.counted US.counted, rate

@[grind →] theorem top_ok (ok : scheduleOk S) : S.top.val ≤ 1000000 := ok.2

@[grind =] theorem schedule_top : (schedule S).top = rate S.top := rfl

@[grind →] theorem highest_gain_rate : taxes.us.highest_gain_rate = .ok v → v.val = US.highestGainRate.millionths := by
  runs taxes.us.highest_gain_rate US.highestGainRate, US.pct

@[grind =] theorem preferred_in (k : US.Category) (r : Source) : (T).preferredIn k r = baskets t.preferred k r := rfl

@[grind →] theorem loss_spread : taxes.us.loss_spread f t a = .ok v → v.val = US.lossSpread F T a.val := by
  runs taxes.us.loss_spread US.lossSpread, totals

@[grind →] theorem loss_applies : taxes.us.loss_applies t = .ok o → o = decide (US.lossApplies T) := by
  runs taxes.us.loss_applies US.lossApplies, totals

/-- What §1(h) taxes, by category and source. -/
local notation "P" => US.Totals.preferredIn (totals t)

@[grind →] theorem loss_offset : taxes.us.loss_offset t = .ok v → v.val = US.lossOffset T P := by
  runs taxes.us.loss_offset US.lossOffset, totals

@[grind →] theorem loss_uncounted (ok : scheduleOk S) (hw : w.val ≤ 1000000) : taxes.us.loss_uncounted t w S a b = .ok x →
    x.val = US.lossUncounted T P (rate w) (schedule S) a.val b.val := by
  unfold taxes.us.loss_uncounted; back
  rintro ⟨n, hn, g, hg, q, hq, r, hr, k, hk, i, hi, j, hj, e, he, u, hu, m, hm, p, hp, c, hc, d, hd, h⟩
  have hg := long_taxable hg
  simp only [US.lossUncounted, h, hd, hc, hp, hm, CA.owed_all ok hu, CA.owed_all ok hi, hk, he, hj, CA.share hr, hq, loss_offset hn, hg, rate, totals]
  grind

theorem basket_uncounted (k : US.Category) (r : Source) (hx : x.val = P k r) : taxes.us.basket_uncounted t a b x = .ok v →
    v.val = US.basketUncounted T P a.val b.val k r := by
  runs taxes.us.basket_uncounted US.basketUncounted

theorem with_loss {n o : taxes.us.PerCategory (taxes.PerSource U128)} {r g un back : U128} {A : ℕ} (hn : baskets n = US.bears F T A)
    (hr : r.val = US.lossSpread F T A) : taxes.us.with_loss t n r g un back = .ok o →
    baskets o = US.withLoss F T P A g.val un.val back.val := by
  have cell c s := congrFun (congrFun hn c) s
  have n1 := cell .passive .us; have n2 := cell .passive .canada; have n3 := cell .passive .resourced
  have n4 := cell .general .us; have n5 := cell .general .canada; have n6 := cell .general .resourced
  simp only [baskets, perCategory, amounts, perSource] at n1 n2 n3 n4 n5 n6
  unfold taxes.us.with_loss; back
  rintro ⟨i1, h1, i2, h2, i3, h3, i4, h4, i5, h5, i6, h6, i7, h7, i8, h8, i9, h9, i10, h10, i11, h11, i12, h12, i13, h13, i14, h14,
    i15, h15, i16, h16, i17, h17, i18, h18, i19, h19, i20, h20, i21, h21, i22, h22, i23, h23, i24, h24, i25, h25, i26, h26, i27, h27, i28, h28, rfl⟩
  have u1 := basket_uncounted .passive .canada rfl h2
  have u2 := basket_uncounted .passive .resourced rfl h10
  have u3 := basket_uncounted .general .canada rfl h14
  have u4 := basket_uncounted .general .resourced rfl h18
  funext c s; cases c <;> cases s <;> simp only [US.withLoss, US.adjustedSpread, US.beforeSpread, baskets, perCategory, amounts,
    perSource, hr, n1, n2, n3, n4, n5, n6, h1, h3, h4, h5, h6, h7, h9, h11, h13, h15, h17, h19, h20, h21, h22, h24, h26, h28,
    CA.share h8, CA.share h12, CA.share h16, CA.share h23, CA.share h25, CA.share h27, u1, u2, u3, u4]

@[grind →] theorem credit_on {n p : taxes.us.PerCategory (taxes.PerSource U128)} : taxes.us.credit_on a w n p = .ok v →
    v.val = US.creditOn a.val w.val (baskets n) (baskets p) := by
  simp [US.creditOn, US.baskets, baskets, perCategory, amounts, perSource]
  runs taxes.us.credit_on

section Figures

variable (fy : FiguresOf Y y)
include fy

@[grind →] theorem preferred_taxed : taxes.us.preferred_taxed y f t = .ok v → v.val = US.preferredTaxed Y F T := by
  runs taxes.us.preferred_taxed US.preferredTaxed

@[grind →] theorem differential : taxes.us.differential y f t = .ok o → o = decide (US.differential Y F T) := by
  runs taxes.us.differential US.differential

@[grind →] theorem gain_part : taxes.us.gain_part y f t c s = .ok v → v.val = US.gainPart Y F T P (category c) (source s) := by
  runs taxes.us.gain_part US.gainPart

@[grind →] theorem foreign_preferred : taxes.us.foreign_preferred y f t = .ok v → v.val = US.foreignPreferred Y F T P := by
  runs taxes.us.foreign_preferred US.foreignPreferred, US.baskets, category, source

@[grind →] theorem counted_part : taxes.us.counted_part y f t a = .ok v → v.val = US.countedPart Y F T a.val := by
  runs taxes.us.counted_part US.countedPart

@[grind →] theorem elects_out : taxes.us.elects_out y f t = .ok o → o = decide (US.electsOut Y F T P) := by
  runs taxes.us.elects_out US.electsOut, US.pct

@[grind →] theorem adjusts : taxes.us.adjusts y f t = .ok o → o = decide (US.adjusts Y F T P) := by
  runs taxes.us.adjusts US.adjusts

@[grind →] theorem amt_gain : taxes.us.amt_gain y f t = .ok v → v.val = US.amtGain Y F T := by
  runs taxes.us.amt_gain US.amtGain

@[grind →] theorem amt_differential : taxes.us.amt_differential y f t = .ok o → o = decide (US.amtDifferential Y F T) := by
  runs taxes.us.amt_differential US.amtDifferential

@[grind →] theorem amt_gain_part : taxes.us.amt_gain_part y f t c s = .ok v →
    v.val = US.amtGainPart Y F T P (category c) (source s) := by
  runs taxes.us.amt_gain_part US.amtGainPart

@[grind →] theorem amt_foreign_preferred : taxes.us.amt_foreign_preferred y f t = .ok v → v.val = US.amtForeignPreferred Y F T P := by
  runs taxes.us.amt_foreign_preferred US.amtForeignPreferred, US.baskets, category, source

@[grind →] theorem amt_counted_part : taxes.us.amt_counted_part y f t a = .ok v → v.val = US.amtCountedPart Y F T a.val := by
  runs taxes.us.amt_counted_part US.amtCountedPart

@[grind →] theorem amt_elects_out : taxes.us.amt_elects_out y f t = .ok o → o = decide (US.amtElectsOut Y F T P) := by
  runs taxes.us.amt_elects_out US.amtElectsOut, US.pct

@[grind →] theorem amt_adjusts : taxes.us.amt_adjusts y f t = .ok o → o = decide (US.amtAdjusts Y F T P) := by
  runs taxes.us.amt_adjusts US.amtAdjusts

variable {n o' : taxes.us.PerCategory (taxes.PerSource U128)} {l' : taxes.us.Limit} {r : taxes.PerSource U128}

@[grind →] theorem less_uncounted : taxes.us.less_uncounted y f t n c s = .ok v →
    v.val = baskets n (category c) (source s) - (US.gainPart Y F T P (category c) (source s) -
      US.countedPart Y F T (US.gainPart Y F T P (category c) (source s))) := by
  runs taxes.us.less_uncounted

theorem less_uncounted_sources : taxes.us.less_uncounted_sources y f t n c = .ok r →
    amounts r = fun s => baskets n (category c) s - (US.gainPart Y F T P (category c) s -
      US.countedPart Y F T (US.gainPart Y F T P (category c) s)) := by
  intro h; funext s; cases s <;> revert h <;> simp only [amounts, perSource] <;> runs taxes.us.less_uncounted_sources source

@[grind →] theorem amt_less_uncounted : taxes.us.amt_less_uncounted y f t n c s = .ok v →
    v.val = baskets n (category c) (source s) - (US.amtGainPart Y F T P (category c) (source s) -
      US.amtCountedPart Y F T (US.amtGainPart Y F T P (category c) (source s))) := by
  runs taxes.us.amt_less_uncounted

theorem amt_less_uncounted_sources : taxes.us.amt_less_uncounted_sources y f t n c = .ok r →
    amounts r = fun s => baskets n (category c) s - (US.amtGainPart Y F T P (category c) s -
      US.amtCountedPart Y F T (US.amtGainPart Y F T P (category c) s)) := by
  intro h; funext s; cases s <;> revert h <;> simp only [amounts, perSource] <;> runs taxes.us.amt_less_uncounted_sources source

theorem limit : taxes.us.limit y f t = .ok l' → l'.whole.val = US.limitWhole Y F T P ∧ baskets l'.income = US.limitIncome Y F T P := by
  unfold taxes.us.limit; back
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

theorem amt_limit : taxes.us.amt_limit y f t = .ok l' →
    l'.whole.val = US.amtLimitWhole Y F T P ∧ baskets l'.income = US.amtLimitIncome Y F T P := by
  unfold taxes.us.amt_limit; back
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

theorem owed {q : taxes.us.Owed} {p : taxes.us.PerCategory (taxes.PerSource U128)} : taxes.us.owed y f t p a = .ok q →
    RustTaxes.owed q = US.owedOn Y F T (baskets p) a.val := by
  unfold taxes.us.owed taxes.us.amt_credit taxes.us.regular_credit; back
  rintro ⟨g, hg, l, hl, x, ⟨x', hx', hx⟩, i1, h1, i2, h2, i3, h3, e, he, m, hm, x2, ⟨x2', hx2', hx2⟩, i4, h4, i5, h5, i6, h6, n, hn, d, hd, rfl⟩
  have := limit fy hl; have := amt_limit fy hm; have := credit_on hx'; have := credit_on hx2'
  have := regular_tax fy hg; have := tentative_tax fy he
  simp only [RustTaxes.owed, US.owedOn, US.Owed.mk.injEq, US.regularCredit, US.amtCredit]
  grind

end Figures

/-! ## Totals added up, and losses split -/

theorem baskets_add {a b o : taxes.us.PerCategory (taxes.PerSource U128)} (h : taxes.us.add_sources a.passive b.passive = .ok o.passive)
    (h' : taxes.us.add_sources a.general b.general = .ok o.general) : baskets o = fun c s => baskets a c s + baskets b c s := by
  funext c; cases c; exacts [add_sources h, add_sources h']

theorem add {u v : taxes.us.Totals} : taxes.us.add t u = .ok v → totals v = (totals t).add (totals u) := by
  unfold taxes.us.add; back
  rintro ⟨_, a, _, b, _, c, _, d, _, e, _, f, _, g, _, h, _, i, _, j, _, k, _, l, _, m, x, n, y, o, z, p, w, q, _, r, _, s, _, t, _, u, _, v, rfl⟩
  have fo := baskets_add (o := ⟨x, y⟩) n o; have pr := baskets_add (o := ⟨z, w⟩) p q
  simp [totals, US.Totals.add, US.Capital.add, capital, *]

theorem zero : taxes.us.zero = .ok t → totals t = US.Totals.zero := by
  unfold taxes.us.zero; back; rintro ⟨p, hp, rfl⟩
  have : baskets ⟨p, p⟩ = fun _ _ => 0 := by funext c; cases c <;> exact nothing hp
  simp [totals, US.Totals.zero, capital, this]

theorem split {o a b : taxes.us.Losses} {q r : taxes.us.Capital} : taxes.us.split o q r = .ok (a, b) →
    (losses a, losses b) = (losses o).split (capital q) (capital r) := by
  unfold taxes.us.split taxes.us.limit_shares; back
  rintro ⟨a, b, ⟨i, h1, j, h2, k, h3, rfl, rfl⟩, c, d, ⟨i', h1', j', h2', k', h3', rfl, rfl⟩, rfl, rfl⟩
  have := CA.share h2; have := CA.share h2'
  simp [losses, US.Losses.split, US.limitShares, capital, *]

/-! ## The tax of someone who is no citizen -/

section NonCitizen

variable {xs : alloc.vec.Vec (U128 × taxes.treaty.Item)} {i : Usize}

/-- What the treaty lets the US tax. -/
def taxedHere (xs : List (U128 × taxes.treaty.Item)) : List (ℕ × CanadaUS.Item) :=
  (xs.map fun x => (x.1.val, treatyItem x.2)).filter fun x => CanadaUS.usMayTax x.1 x.2

theorem may_tax {k : taxes.treaty.Item} {o : Bool} : taxes.treaty.us_may_tax a k = .ok o → o = CanadaUS.usMayTax a.val (treatyItem k) := by
  cases k <;> runs taxes.treaty.us_may_tax treatyItem, CanadaUS.usMayTax

theorem fixed_from : taxes.treaty.fixed_from xs i = .ok v → v.val = ((taxedHere (xs.val.drop i.val)).map fun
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
    rintro (⟨_, g, k, hx', b, hb, w, hw, j, hj, r, hr, hv⟩ | ⟨h, _⟩)
    · have := ih (by rw [hj]; exact tl) hr
      obtain rfl : x = (g, k) := by simp_all
      have hb := may_tax hb
      simp only [taxedHere, List.map_cons, List.filter_cons, ← hb]
      revert hw; cases b <;> cases k <;> simp only [Bool.false_eq_true, false_and, true_and, false_or, not_true, not_false_eq_true, or_false] <;> back <;>
        grind [taxedHere, treatyItem, CanadaUS.fixedRate, CanadaUS.dividendCap, Rate.of_eq]
    · have := (List.getElem?_eq_some_iff.mp hx).1; omega

theorem wages_from : taxes.treaty.wages_from xs i = .ok v →
    v.val = ((taxedHere (xs.val.drop i.val)).map fun | (gross, .wages ..) => gross | _ => 0).sum := by
  generalize h : xs.val.drop i.val = l
  induction l generalizing i v with
  | nil =>
    have : xs.val.length ≤ i.val := by simpa using h
    rw [taxes.treaty.wages_from]; back; rintro (⟨_, _⟩ | ⟨_, rfl⟩) <;> first | omega | rfl
  | cons x rest ih =>
    obtain ⟨hx, tl⟩ := drop_cons h
    rw [taxes.treaty.wages_from]; back
    rintro (⟨_, g, k, hx', b, hb, w, hw, j, hj, r, hr, hv⟩ | ⟨h, _⟩)
    · have := ih (by rw [hj]; exact tl) hr
      obtain rfl : x = (g, k) := by simp_all
      have hb := may_tax hb
      simp only [taxedHere, List.map_cons, List.filter_cons, ← hb]
      revert hw; cases b <;> cases k <;> back <;> grind [taxedHere, treatyItem]
    · have := (List.getElem?_eq_some_iff.mp hx).1; omega

theorem non_citizen_tax (h : FiguresOf Y y) {married : Bool} : taxes.treaty.non_citizen_tax y married xs = .ok v →
    v.val = CanadaUS.nonCitizenTax Y married (xs.val.map fun x => (x.1.val, treatyItem x.2)) := by
  unfold taxes.treaty.non_citizen_tax; back
  rintro ⟨a, ha, f, hf, S, hs, b, hb, w, hw, hv⟩
  have hf : filing f = US.nonresidentFiling married := by revert hf; cases married <;> runs taxes.treaty.nonresident_filing filing, US.nonresidentFiling
  obtain ⟨ok, -, -, -, e, -⟩ := fields (f := f) h
  have hs : S = perFiling id y.ordinary (filing f) := by revert hs; cases f <;> runs taxes.us.filed perFiling, filing
  have ht := CA.tax (hs ▸ ok) hw; rw [hs, ← e, hf, wages_from hb] at ht
  rw [hv, fixed_from ha, ht]; rfl

end NonCitizen

theorem owed_total {q : taxes.us.Owed} : taxes.us.owed_total q = .ok v → v.val = (RustTaxes.owed q).total := by
  runs taxes.us.owed_total US.Owed.total, RustTaxes.owed

/-- What the next year's instalments read of this year's tax (§6654(d)(1)(C)). -/
theorem prior_year {t a : U128} {s : Bool} : taxes.us.prior_year t a s = .ok v → v.val = US.priorYear t.val a.val s := by
  cases s <;> runs taxes.us.prior_year US.priorYear, US.priorThreshold

/-- What a death does to a cost (IRC §1014(a)). -/
theorem at_death {died : taxes.Status} {spouse : Option taxes.Status} {b : Bool} : taxes.us.at_death died spouse = .ok b →
    b = decide (US.atDeath (status died) (spouse.map status) = .stepUp) := by
  unfold taxes.us.at_death; back; rintro rfl; rfl

end Merrillfront.Law.RustTaxes.Returned.USA
