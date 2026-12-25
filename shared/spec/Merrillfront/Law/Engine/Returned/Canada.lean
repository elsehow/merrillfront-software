module

public import Merrillfront.Law.Engine.Returned

/-!
# Whatever the Rust Canadian return returns is the law's

One lemma for each function of `canada.rs` and of the schedules it reads: if
it returned `y`, `y` is what `Law/Canada/*` says of the same return
(`canadaReturn`) and figures (`canadaRates`), up to the return's tax
(`return_tax`). The figures' rates are at most 100% (`canadaRatesOk`), which
the law's own type of a rate says. Nothing is assumed of any amount.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned.CA

open Canada

variable {r : taxes.canada.Rates} {x : taxes.canada.Return} {p : taxes.canada.Part} {i : taxes.canada.Income}
  {f : taxes.canada.Fraction} {t : taxes.canada.Tapered} {q : taxes.canada.Payroll} {s : taxes.schedule.Schedule}
  {k : taxes.Kind} {a b c d y : U128}

local notation "R" => canadaRates r
local notation "X" => canadaReturn x

attribute [local grind =] UScalar.ofNatCore_val_eq

/-- Every payroll rate is at most 100%. -/
def PayrollOk (q : taxes.canada.Payroll) : Prop :=
  q.base.val ≤ 1000000 ∧ q.first.val ≤ 1000000 ∧ q.second.val ≤ 1000000 ∧ q.ei.val ≤ 1000000

@[grind →] theorem rates_ok (ok : canadaRatesOk r) : PayrollOk r.payroll ∧ partOk r.federal ∧ partOk r.province := by
  grind [canadaRatesOk, PayrollOk]

@[grind =] theorem share_none {a w : ℕ} : _root_.Merrillfront.share a 0 w = 0 := by simp [_root_.Merrillfront.share]

theorem share_whole {a t : ℕ} (h : t ≤ a) : _root_.Merrillfront.share a t a = t := by
  rw [_root_.Merrillfront.share, min_eq_left h]; rcases a.eq_zero_or_pos with rfl | ha
  · simp_all
  · exact Nat.mul_div_cancel_left t ha

/-! ## Schedules and shares -/

@[grind →] theorem rate_of : taxes.schedule.rate_of a b = .ok y → y.val = a.val * b.val / 1000000 := by
    runs taxes.schedule.rate_of

@[grind →] theorem share :
    taxes.schedule.share a b c = .ok y → y.val = _root_.Merrillfront.share a.val b.val c.val := by
    runs taxes.schedule.share _root_.Merrillfront.share

@[grind →] theorem credit :
    taxes.schedule.credit a b c d = .ok y → y.val = _root_.Merrillfront.credit a.val b.val c.val d.val := by
    runs taxes.schedule.credit _root_.Merrillfront.credit

@[grind →] theorem owed_from {i : Usize} (ok : scheduleOk s) : taxes.schedule.owed s.bands i s.top a = .ok y →
    y.val = Schedule.owed ((s.bands.val.drop i.val).map band) (rate s.top) a.val := by
  generalize h : s.bands.val.drop i.val = l
  induction l generalizing i a y with
  | nil => have : s.bands.val[i.val]? = none := by simpa using h
           runs taxes.schedule.owed Schedule.owed, rate, scheduleOk
  | cons b rest ih =>
    have := drop_cons h; have := ok.1 b (List.mem_of_getElem? this.1)
    runs taxes.schedule.owed Schedule.owed, rate, band

@[grind →] theorem owed_all (ok : scheduleOk s) :
    taxes.schedule.owed_all s a = .ok y → y.val = Schedule.owed (schedule s).bands (schedule s).top a.val := by
    runs taxes.schedule.owed_all schedule

@[grind →] theorem tax (ok : scheduleOk s) : taxes.schedule.tax s a = .ok y → y.val = (schedule s).tax a.val := by
    runs taxes.schedule.tax Schedule.tax

/-! ## A level of tax -/

@[grind →] theorem millionths : taxes.canada.millionths f a = .ok y → y.val = (fraction f).millionths a.val := by
    runs taxes.canada.millionths Fraction.millionths, fraction

@[grind →] theorem amount_at (ok : t.rate.val ≤ 1000000) :
    taxes.canada.amount_at t a = .ok y → y.val = (tapered t).amountAt a.val := by
    runs taxes.canada.amount_at Tapered.amountAt, tapered, rate, Rate.of_eq

@[grind →] theorem basic_amount : taxes.canada.basic_amount p a = .ok y → y.val = (part p).basicAmount a.val := by
    runs taxes.canada.basic_amount Part.basicAmount, part

@[grind →] theorem dividend_credit :
    taxes.canada.dividend_credit p a b = .ok y → y.val = (part p).dividendCredit a.val b.val := by
    runs taxes.canada.dividend_credit Part.dividendCredit, part

@[grind →] theorem lowest (ok : partOk p) : taxes.canada.lowest p = .ok y → y.val = (part p).lowest.millionths := by
    cases h : p.schedule.bands.val <;> runs taxes.canada.lowest Part.lowest, part, schedule, band, rate, partOk,
    scheduleOk

theorem top_from (run : taxes.canada.top_from p = .ok y) : y.val = (part p).topFrom := by
  rw [sum_loop p.schedule.bands.val (·.2.val) (·.1.val) (·.val) (·.width.val) ?_ run]
  · simp [Part.topFrom, part, schedule, band, Function.comp_def]
  · rintro ⟨_, _⟩ o; runs taxes.canada.top_from_loop.body

/-! ## Wages -/

@[grind →] theorem credited (ok : PayrollOk q) :
    taxes.canada.credited q a b = .ok y → y.val = (payroll q).credited a.val b.val := by
    runs taxes.canada.credited Payroll.credited, Payroll.baseCpp, Payroll.premium, Canada.contribution, Schedule.tax,
    Schedule.owed, Canada.nil, payroll, rate, PayrollOk

@[grind →] theorem contribution (ok : c.val ≤ 1000000) : taxes.canada.contribution a b c = .ok s →
    schedule s = Canada.contribution a.val b.val (rate c) ∧ scheduleOk s := by
  runs taxes.canada.contribution Canada.contribution, Canada.nil, schedule, scheduleOk, band, rate

@[grind →] theorem enhanced_schedule (ok : PayrollOk q) : taxes.canada.enhanced_schedule q = .ok s →
    schedule s = (payroll q).enhanced ∧ scheduleOk s := by
  runs taxes.canada.enhanced_schedule Payroll.enhanced, Canada.nil, payroll, PayrollOk, schedule, scheduleOk, band, rate

theorem contributions (ok : PayrollOk q) : taxes.canada.contributions q a b = .ok y →
    y.val = (payroll q).baseCpp.tax a.val + (payroll q).enhanced.tax a.val +
      (payroll q).premium.tax (a.val - b.val) := by
  runs taxes.canada.contributions taxes.canada.base_cpp, taxes.canada.premium, Payroll.baseCpp, Payroll.premium,
    payroll, PayrollOk, Schedule.tax_zero

/-! ## Income -/

@[grind →] theorem received : taxes.canada.received i = .ok y → y.val = (canadaIncome i).received := by
    runs taxes.canada.received Income.received, canadaIncome

@[grind →] theorem other_up : taxes.canada.other_up i = .ok y → y.val = (canadaIncome i).otherUp := by
    runs taxes.canada.other_up Income.otherUp, Income.grossUpOther, Rate.of_eq, canadaIncome

@[grind →] theorem eligible_up : taxes.canada.eligible_up i = .ok y → y.val = (canadaIncome i).eligibleUp := by
    runs taxes.canada.eligible_up Income.eligibleUp, Income.grossUpEligible, Rate.of_eq, canadaIncome

@[grind →] theorem taxable_capital_gain :
    taxes.canada.taxable_capital_gain a = .ok y → y.val = taxableCapitalGain a.val := by
    runs taxes.canada.taxable_capital_gain taxableCapitalGain

@[grind →] theorem capital : taxes.canada.capital i = .ok y → y.val = (canadaIncome i).capital := by
    runs taxes.canada.capital Income.capital, canadaIncome

@[grind →] theorem enhanced (ok : canadaRatesOk r) : taxes.canada.enhanced r x = .ok y → y.val = (X).enhanced R := by
    runs taxes.canada.enhanced Return.enhanced, Payroll.enhanced, Schedule.tax, Schedule.owed, Canada.nil,
    canadaRates, canadaReturn, canadaIncome, payroll, rate, PayrollOk

@[grind →] theorem adjusted (ok : canadaRatesOk r) : taxes.canada.adjusted r x = .ok y → y.val = (X).adjusted R := by
    runs taxes.canada.adjusted Return.adjusted, canadaReturn

theorem recovery_from (ha : a.val = (X).adjusted R) : taxes.canada.recovery_from_adjusted r x a = .ok y →
    y.val = (X).recovery R := by
  runs taxes.canada.recovery_from_adjusted Return.recovery, Rate.of_eq, fifteen, canadaRates, canadaReturn, canadaIncome

@[grind →] theorem recovery (ok : canadaRatesOk r) : taxes.canada.recovery r x = .ok y → y.val = (X).recovery R := by
    runs taxes.canada.recovery Return.recovery, recovery_from, canadaReturn, canadaIncome

@[grind →] theorem net (ok : canadaRatesOk r) : taxes.canada.net r x = .ok y → y.val = (X).net R := by
    runs taxes.canada.net Return.net, Return.recovery, recovery_from, canadaReturn, canadaIncome

@[grind →] theorem exempt : taxes.canada.exempt x = .ok y → y.val = (X).exempt := by
    runs taxes.canada.exempt Return.exempt, Rate.of_eq, fifteen, canadaReturn, canadaIncome

@[grind →] theorem loss_deduction : taxes.canada.loss_deduction x = .ok y → y.val = (X).lossDeduction := by
    runs taxes.canada.loss_deduction Return.lossDeduction, canadaReturn

@[grind →] theorem net_capital_loss : taxes.canada.net_capital_loss x = .ok y → y.val = (X).netCapitalLoss := by
    runs taxes.canada.net_capital_loss Return.netCapitalLoss, canadaReturn, canadaIncome

theorem losses_out : taxes.canada.losses_out x = .ok y → y.val = (X).lossesOut := by
    runs taxes.canada.losses_out Return.lossesOut, canadaReturn

@[grind →] theorem taxable (ok : canadaRatesOk r) : taxes.canada.taxable r x = .ok y → y.val = (X).taxable R := by
    runs taxes.canada.taxable Return.taxable

@[grind →] theorem pension_income : taxes.canada.pension_income x = .ok y → y.val = (X).pensionIncome := by
    runs taxes.canada.pension_income Return.pensionIncome, canadaReturn, canadaIncome

/-! ## Tax -/

@[grind →] theorem amounts (ok : canadaRatesOk r) (okp : partOk p) :
    taxes.canada.amounts r x p = .ok y → y.val = (X).amounts R (part p) := by
    runs taxes.canada.amounts Return.amounts, Return.applicable, canadaReturn, canadaIncome, canadaRates, part, partOk

@[grind →] theorem reduction (ok : canadaRatesOk r) (okp : partOk p) :
    taxes.canada.reduction r x p = .ok y → y.val = (X).reduction R (part p) := by
    runs taxes.canada.reduction Return.reduction, Return.applicable, canadaReturn, part, partOk

@[grind →] theorem total_gifts (ok : canadaRatesOk r) :
    taxes.canada.total_gifts r x = .ok y → y.val = (X).totalGifts R := by
    runs taxes.canada.total_gifts Return.totalGifts, Return.threeQuarters, Rate.of_eq, canadaReturn

@[grind →] theorem gift_credit (ok : canadaRatesOk r) (okp : partOk p) :
    taxes.canada.gift_credit r x p = .ok y → y.val = (X).giftCredit R (part p) := by
    runs taxes.canada.gift_credit Return.giftCredit, Return.totalGifts, top_from, canadaReturn, part, schedule, rate,
    partOk, scheduleOk

@[grind →] theorem otherwise (ok : canadaRatesOk r) (okp : partOk p) :
    taxes.canada.otherwise r x p = .ok y → y.val = (X).otherwise R (part p) := by
    runs taxes.canada.otherwise Return.otherwise, Part.owed, part, partOk

@[grind →] theorem foreign_credit (ok : canadaRatesOk r) (okp : partOk p) :
    taxes.canada.foreign_credit r x p a = .ok y → y.val = (X).foreignCredit R (part p) a.val := by
    runs taxes.canada.foreign_credit Return.foreignCredit, _root_.Merrillfront.credit, canadaReturn

theorem regular_tax (okp : partOk p) : taxes.canada.regular_tax p a b c d = .ok y →
    y.val = ((part p).owed a.val - (part p).lowest.millionths * b.val - c.val - d.val) / 1000000 := by
  runs taxes.canada.regular_tax Part.owed, part, partOk

@[grind →] theorem before_foreign (ok : canadaRatesOk r) (okp : partOk p) :
    taxes.canada.before_foreign r x p = .ok y → y.val = (X).beforeForeign R (part p) := by
  unfold taxes.canada.before_foreign; back
  rintro ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, h⟩
  rw [regular_tax okp h, taxable ok h1, amounts ok okp h2, gift_credit ok okp h3, dividend_credit h6, other_up h4,
    eligible_up h5]; rfl

@[grind →] theorem regular (ok : canadaRatesOk r) (okp : partOk p) :
    taxes.canada.regular r x p a = .ok y → y.val = (X).regular R (part p) a.val := by
    runs taxes.canada.regular Return.regular

@[grind →] theorem federal_credit (ok : canadaRatesOk r) :
    taxes.canada.federal_credit r x = .ok y → y.val = (X).federalCredit R := by
    runs taxes.canada.federal_credit Return.federalCredit, canadaRates, canadaReturn

@[grind →] theorem adjusted_taxable (ok : canadaRatesOk r) :
    taxes.canada.adjusted_taxable r x = .ok y → y.val = (X).adjustedTaxable R := by
    runs taxes.canada.adjusted_taxable Return.adjustedTaxable, Rate.of_eq, Return.threeTenths, canadaReturn,
    canadaIncome

@[grind →] theorem minimum_amount (ok : canadaRatesOk r) :
    taxes.canada.minimum_amount r x = .ok y → y.val = (X).minimumAmount R := by
    runs taxes.canada.minimum_amount Return.minimumAmount, minimumRate, canadaRates

@[grind →] theorem special_credit (ok : canadaRatesOk r) :
    taxes.canada.special_credit r x = .ok y → y.val = (X).specialCredit R := by
    runs taxes.canada.special_credit Return.specialCredit, minimumRate, Rate.of_eq, canadaReturn

@[grind →] theorem minimum_tax (ok : canadaRatesOk r) :
    taxes.canada.minimum_tax r x = .ok y → y.val = (X).minimumTax R := by
    runs taxes.canada.minimum_tax Return.minimumTax, canadaReturn

@[grind →] theorem federal_regular (ok : canadaRatesOk r) :
    taxes.canada.federal_regular r x = .ok y → y.val = (X).federalRegular R := by
    runs taxes.canada.federal_regular Return.federalRegular, canadaRates, canadaReturn

@[grind →] theorem carry_room (ok : canadaRatesOk r) :
    taxes.canada.carry_room r x = .ok y → y.val = (X).carryRoom R := by
    runs taxes.canada.carry_room Return.carryRoom, canadaRates

@[grind →] theorem carryover (ok : canadaRatesOk r) :
    taxes.canada.carryover r x = .ok y → y.val = (X).carryover R := by
    runs taxes.canada.carryover Return.carryover, canadaReturn

@[grind →] theorem additional_tax (ok : canadaRatesOk r) :
    taxes.canada.additional_tax r x = .ok y → y.val = (X).additionalTax R := by
    runs taxes.canada.additional_tax Return.additionalTax, canadaRates, canadaReturn

@[grind →] theorem federal (ok : canadaRatesOk r) : taxes.canada.federal r x = .ok y → y.val = (X).federal R := by
    runs taxes.canada.federal Return.federal, canadaRates

@[grind →] theorem provincial_share (ok : canadaRatesOk r) :
    taxes.canada.provincial_share r = .ok y → y.val = Return.provincialShare R := by
    runs taxes.canada.provincial_share Return.provincialShare, canadaRates

@[grind →] theorem provincial_minimum (ok : canadaRatesOk r) :
    taxes.canada.provincial_minimum r x = .ok y → y.val = (X).provincialMinimum R := by
    runs taxes.canada.provincial_minimum Return.provincialMinimum

@[grind →] theorem provincial_carryover (ok : canadaRatesOk r) :
    taxes.canada.provincial_carryover r x = .ok y → y.val = (X).provincialCarryover R := by
    runs taxes.canada.provincial_carryover Return.provincialCarryover

@[grind →] theorem provincial (ok : canadaRatesOk r) :
    taxes.canada.provincial r x = .ok y → y.val = (X).provincial R := by
    runs taxes.canada.provincial Return.provincial, canadaRates, canadaReturn

/-- **The return's tax**: whatever the Rust returns is the law's. -/
@[grind →] theorem return_tax (ok : canadaRatesOk r) : taxes.canada.return_tax r x = .ok y → y.val = (X).tax R := by
    runs taxes.canada.return_tax Return.tax

/-! ## Foreign tax and registered plans -/

@[grind →] theorem over_fifteen :
    taxes.canada.over_fifteen k a b = .ok y → y.val = overFifteen (kind k) a.val b.val := by
    cases k <;> runs taxes.canada.over_fifteen taxes.canada.from_property, overFifteen, fromProperty, kind,
    Rate.of_eq, fifteen

@[grind →] theorem deducts :
    taxes.canada.deducts k a b c = .ok y → y.val = Canada.deducts (kind k) a.val b.val c.val := by
    runs taxes.canada.deducts Canada.deducts

@[grind →] theorem non_business_income_tax :
    taxes.canada.non_business_income_tax k a b c = .ok y →
      y.val = nonBusinessIncomeTax (kind k) a.val b.val c.val := by
    runs taxes.canada.non_business_income_tax nonBusinessIncomeTax

theorem new_room : taxes.canada.new_room a b c = .ok y → y.val = newRoom a.val b.val c.val := by
    runs taxes.canada.new_room newRoom, Rate.of_eq, eighteen

theorem deduction : taxes.canada.deduction a b c = .ok y → y.val = Canada.deduction a.val b.val c.val := by
    runs taxes.canada.deduction Canada.deduction

end Merrillfront.Law.RustTaxes.Returned.CA
