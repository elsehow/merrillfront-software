module

public import Merrillfront.Law.Engine.Returned.Canada
public import Merrillfront.Law.US.Paying

/-!
# Whatever the Rust's rules of the US's tax return is the law's

One lemma for each function of `taxes/src/us/`, page by page, but for those with
a file here under their own name. The figures' rates are at most 100%
(`figuresOk`). Nothing is assumed of any amount.
-/

@[expose] public section

open Aeneas Aeneas.Std taxes.us

namespace Merrillfront.Law.RustTaxes.Returned.USA

variable {f : rates.Filing} {d : retirement.Distribution} {c : foreign_tax_credit.Category} {s : taxes.Source} {i : taxes.Income}
  {e : rates.Exemption} {q : capital_loss.Capital} {S C : taxes.schedule.Schedule} {a b v w x : U128} {o : Bool} {Y : US.Rates}
  {y : rates.Figures}

local notation "F" => filing f

attribute [local grind =] UScalar.ofNatCore_val_eq

/-! ## Amounts by source and by kind -/

@[grind →] theorem at_ {α : Type} {x : taxes.PerSource α} {r : α} : taxes.at x s = .ok r → r = perSource id x (source s) := by
  cases s <;> simp [taxes.at, perSource, source, eq_comm]

@[grind =] theorem amounts_eq (x : taxes.PerSource U128) (s : Source) : amounts x s = (perSource id x s).val := by cases s <;> rfl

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

theorem add_sources {a b o : taxes.PerSource U128} : taxes.add_sources a b = .ok o → amounts o = fun s => amounts a s + amounts b s := by
  intro h; funext s; cases s <;> revert h <;> simp only [amounts, perSource] <;> runs taxes.add_sources source

theorem all_at {z : taxes.Source} {t : taxes.PerSource U128} : taxes.all_at a z = .ok t →
    amounts t = fun s => if s = source z then a.val else 0 := by
  cases z <;> unfold taxes.all_at <;> back <;> rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩ <;> funext s <;>
    cases s <;> simp [amounts, perSource, source]

/-- An amount on each kind of income. -/
abbrev kinds (x : taxes.PerKind U128) : Kind → ℕ := perKind (·.val) x

theorem by_kind {a w : U128} {f o : taxes.PerKind U128} : taxes.schedule.by_kind a f w = .ok o → kinds o = fun k => share a.val (kinds f k) w.val := by
  unfold taxes.schedule.by_kind; back; rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he, f, hf, rfl⟩
  funext k; cases k; exacts [CA.share ha, CA.share hb, CA.share hc, CA.share hd, CA.share he, CA.share hf]

theorem nothing {o : taxes.PerSource U128} : taxes.nothing = .ok o → amounts o = fun _ => 0 := by
  intro h; funext s; cases s <;> revert h <;> simp only [amounts, perSource] <;> runs taxes.nothing source

@[grind →] theorem income_total : taxes.income_total i = .ok v → v.val = (income i).total := by
  simp only [Income.total, Income.sum, Kind.all, income, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_true]
  runs taxes.income_total Source.all

/-! ## Rates -/

theorem perFiling_eq {α β : Type} (g : α → β) (x : rates.PerFiling α) (f : US.Filing) : perFiling g x f = g (perFiling id x f) := by
  cases f <;> rfl

@[grind →] theorem filed {α : Type} {x : rates.PerFiling α} {r : α} : rates.filed x f = .ok r → r = perFiling id x F := by
  cases f <;> simp [rates.filed, perFiling, filing, eq_comm]

/-- `y` holds the year's US figures, each rate at most 100%. -/
structure FiguresOf (Y : US.Rates) (y : rates.Figures) : Prop where
  ok : figuresOk y
  eq : Y = figures y

theorem fields (h : FiguresOf Y y) : let on {α} (x : rates.PerFiling α) := perFiling id x F
    scheduleOk (on y.ordinary) ∧ scheduleOk (on y.capital_gains) ∧ scheduleOk (on y.minimum) ∧ y.phase_out.val ≤ 1000000 ∧
    Y.ordinary F = schedule (on y.ordinary) ∧ Y.capitalGains F = schedule (on y.capital_gains) ∧ Y.minimum F = schedule (on y.minimum) ∧
    Y.basicDeduction F = (on y.basic_deduction).val ∧ Y.agedDeduction F = (on y.aged_deduction).val ∧ Y.senior = y.senior.val ∧
    Y.exemption F = exemption (on y.exemption) ∧ Y.phaseOut = rate y.phase_out := by
  obtain ⟨a, b, c⟩ := h.ok.1 F
  simp only [h.eq, figures, perFiling_eq schedule, perFiling_eq exemption, perFiling_eq UScalar.val]
  exact ⟨a, b, c, h.ok.2, by simp⟩

grind_pattern fields => FiguresOf Y y, filing f

@[grind →] theorem is_separate : rates.is_separate f = .ok o → (o = true ↔ F = .separate) := by
  cases f <;> runs rates.is_separate filing

theorem rate_at_from {j : Usize} (ok : scheduleOk S) : rates.rate_at S.bands j S.top a = .ok v →
    v.val = US.rateAt ((S.bands.val.drop j.val).map band) (rate S.top) a.val := by
  generalize h : S.bands.val.drop j.val = l
  induction l generalizing j a v with
  | nil => have : S.bands.val[j.val]? = none := by simpa using h
           runs rates.rate_at US.rateAt, rate, scheduleOk
  | cons b rest ih =>
    have := drop_cons h; have := ok.1 b (List.mem_of_getElem? this.1)
    runs rates.rate_at US.rateAt, rate, band

@[grind →] theorem rate_at {n : Usize} (ok : scheduleOk S) (hn : n.val = 0) : rates.rate_at S.bands n S.top a = .ok v →
    v.val = US.rateAt (schedule S).bands (schedule S).top a.val := by
  intro h; simpa [schedule, hn] using rate_at_from ok h

@[grind →] theorem top_ok (ok : scheduleOk S) : S.top.val ≤ 1000000 := ok.2

@[grind =] theorem schedule_top : (schedule S).top = rate S.top := rfl

theorem pct_eq {p : ℕ} (h : p ≤ 100) (a : ℕ) : (US.pct p h).of a = p * 10000 * a / 1000000 := by simp [Rate.of_eq, US.pct]

/-! ## The foreign tax credit -/

@[grind →] theorem basket {x : foreign_tax_credit.PerCategory (taxes.PerSource U128)} : foreign_tax_credit.basket x c s = .ok v →
    v.val = baskets x (category c) (source s) := by
  cases c <;> cases s <;> simp only [foreign_tax_credit.basket, foreign_tax_credit.in_category, taxes.at, bind_ok, Result.ok.injEq] <;> rintro rfl <;> rfl

theorem in_category {α : Type} {t : foreign_tax_credit.PerCategory α} {r : α} : foreign_tax_credit.in_category t c = .ok r → r = perCategory id t (category c) := by
  cases c <;> simp [foreign_tax_credit.in_category, perCategory, category, eq_comm]

theorem same_category {c c' : foreign_tax_credit.Category} : foreign_tax_credit.same_category c c' = .ok (decide (category c = category c')) := by
  cases c <;> cases c' <;> simp [foreign_tax_credit.same_category, category]

@[grind →] theorem foreign_in : foreign_tax_credit.foreign_in i c s = .ok v →
    v.val = US.foreignIn (income i) (category c) (source s) := by
  cases c <;> cases s <;> simp [US.foreignIn, Income.sum, Kind.all, Source.all, US.category, category, source, income,
    amounts, perSource] <;>
    runs foreign_tax_credit.foreign_in taxes.at

@[grind →] theorem credit_on {n p : foreign_tax_credit.PerCategory (taxes.PerSource U128)} : foreign_tax_credit.credit_on a w n p = .ok v →
    v.val = US.creditOn a.val w.val (baskets n) (baskets p) := by
  simp [US.creditOn, US.baskets, baskets, perCategory, amounts, perSource]
  runs foreign_tax_credit.credit_on

@[grind →] theorem counted (ok : scheduleOk S) (hw : w.val ≤ 1000000) : foreign_tax_credit.counted w S a b v = .ok x →
    x.val = US.counted (rate w) (schedule S) a.val b.val v.val := by
  runs foreign_tax_credit.counted US.counted, rate

/-! ## Retirement -/

@[grind →] theorem excluded : retirement.excluded d = .ok v → v.val = (distribution d).excluded := by
  rcases d with ⟨_ | _ | _ | _ | _ | _, _, _, _, _, _⟩ <;> simp only [US.Distribution.excluded, distribution, plan] <;>
    runs retirement.excluded US.pct

@[grind →] theorem taxable : retirement.taxable d = .ok v → v.val = (distribution d).taxable := by
  runs retirement.taxable US.Distribution.taxable, distribution

@[grind →] theorem early : retirement.early d = .ok v → v.val = (distribution d).early := by
  rcases d with ⟨_ | _ | _ | _ | _ | _, _, _, _, _, _⟩ <;> runs retirement.early retirement.qualified_retirement, US.Distribution.early, US.Plan.qualifiedRetirement, distribution, plan

theorem copy_distributions {v w : alloc.vec.Vec retirement.Distribution} (run : retirement.copy_distributions v = .ok w) : w = v := by
  have := push_loop v.val (·.2.val) (·.1.val) (·.val) id (by rintro ⟨_, _⟩ o; runs retirement.copy_distributions_loop.body) run
  exact alloc.vec.Vec.ext _ _ (by simpa using this)

/-! ## Capital losses and gains -/

@[grind →] theorem loss_limit : capital_loss.loss_limit f = .ok v → v.val = US.lossLimit F := by
  cases f <;> runs capital_loss.loss_limit US.lossLimit, filing

@[grind →] theorem long_taxable : capital_loss.long_taxable q = .ok v → v.val = (capital q).netGain := by
  runs capital_loss.long_taxable US.Capital.netGain, capital

@[grind →] theorem short_taxable : capital_loss.short_taxable q = .ok v → v.val = (capital q).ordinaryGain := by
  runs capital_loss.short_taxable US.Capital.ordinaryGain, capital

@[grind →] theorem capital_excess : capital_loss.capital_excess q = .ok v → v.val = (capital q).excess := by
  runs capital_loss.capital_excess US.Capital.excess, US.Capital.gains, capital

@[grind →] theorem absorbed : capital_loss.absorbed q = .ok v → v.val = (capital q).absorbed := by
  runs capital_loss.absorbed US.Capital.absorbed, US.Capital.gains, capital

@[grind →] theorem capital_allowed : capital_loss.capital_allowed f q = .ok v → v.val = (capital q).allowed F := by
  runs capital_loss.capital_allowed US.Capital.allowed

@[grind →] theorem carried_out {r : capital_loss.Losses} : capital_loss.carried_out q a = .ok r → losses r = (capital q).carriedOut a.val := by
  runs capital_loss.carried_out US.Capital.carriedOut, capital, losses

theorem split {o a b : capital_loss.Losses} {q r : capital_loss.Capital} : capital_loss.split o q r = .ok (a, b) →
    (losses a, losses b) = (losses o).split (capital q) (capital r) := by
  unfold capital_loss.split carryover.limit_shares; back
  rintro ⟨a, b, ⟨i, h1, j, h2, k, h3, rfl, rfl⟩, c, d, ⟨i', h1', j', h2', k', h3', rfl, rfl⟩, rfl, rfl⟩
  have := CA.share h2; have := CA.share h2'
  simp [losses, US.Losses.split, US.limitShares, capital, *]

@[grind →] theorem stacked (ok : scheduleOk S) (ok' : scheduleOk C) : capital_gains.stacked S C a b v = .ok w →
    w.val = US.stacked (schedule S) (schedule C) a.val b.val v.val := by
  runs capital_gains.stacked US.stacked

@[grind →] theorem gains_tax (ok : scheduleOk S) (ok' : scheduleOk C) : capital_gains.gains_tax S C a b = .ok w →
    w.val = US.gainsTax (schedule S) (schedule C) a.val b.val := by
  runs capital_gains.gains_tax US.gainsTax

/-! ## Social security, the minimum tax and net investment income -/

@[grind →] theorem base_amount : social_security.base_amount f = .ok v → v.val = US.baseAmount F := by
  cases f <;> runs social_security.base_amount US.baseAmount, filing

@[grind →] theorem adjusted_base : social_security.adjusted_base f = .ok v → v.val = US.adjustedBase F := by
  cases f <;> runs social_security.adjusted_base US.adjustedBase, filing

@[grind →] theorem inclusion : social_security.inclusion a b v w = .ok x → x.val = US.inclusion a.val b.val v.val w.val := by
  runs social_security.inclusion US.inclusion

@[grind →] theorem included : social_security.included f a b = .ok v → v.val = US.included F a.val b.val := by
  runs social_security.included US.included

@[grind →] theorem allowed (ok : a.val ≤ 1000000) : minimum_tax.allowed e a b = .ok v → v.val = (exemption e).allowed (rate a) b.val := by
  runs minimum_tax.allowed US.Exemption.allowed, exemption, rate, Rate.of_eq

@[grind →] theorem nil_from (ok : a.val ≤ 1000000) : minimum_tax.nil_from e a = .ok v → v.val = (exemption e).nilFrom (rate a) := by
  runs minimum_tax.nil_from US.Exemption.nilFrom, exemption, rate

@[grind →] theorem separate (ok : a.val ≤ 1000000) : minimum_tax.separate e a b = .ok v → v.val = (exemption e).separate (rate a) b.val := by
  runs minimum_tax.separate US.Exemption.separate, exemption, rate, Rate.of_eq

@[grind →] theorem tentative (ok : scheduleOk S) (ok' : scheduleOk C) : minimum_tax.tentative S C a b v = .ok w →
    w.val = US.tentative (schedule S) (schedule C) a.val b.val v.val := by
  runs minimum_tax.tentative US.tentative

@[grind →] theorem threshold : net_investment_income.threshold f = .ok v → v.val = US.threshold F := by
  cases f <;> runs net_investment_income.threshold US.threshold, filing

@[grind →] theorem niit : net_investment_income.niit f a b = .ok v → v.val = US.niit F a.val b.val := by
  runs net_investment_income.niit US.niit, US.niitRate, Rate.of_eq

/-! ## Paying -/

/-- What the next year's instalments read of this year's tax (§6654(d)(1)(C)). -/
theorem prior_year {t a : U128} {s : Bool} : paying.prior_year t a s = .ok v → v.val = US.priorYear t.val a.val s := by
  cases s <;> runs paying.prior_year US.priorYear, US.priorThreshold

end Merrillfront.Law.RustTaxes.Returned.USA
