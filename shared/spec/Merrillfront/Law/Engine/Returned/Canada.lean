module

public import Merrillfront.Law.Engine.Returned

/-!
# Whatever the Rust Canadian return returns is the law's

One lemma for each function of `taxes/src/canada/`, page by page, but for
`year.rs`, and of the schedules they read: if it returned `y`, `y` is what
`Law/Canada/*` says of the same return (`canadaReturn`) and figures
(`canadaRates`), up to the return's tax (`return_tax`). The figures' rates are
at most 100% (`canadaRatesOk`), which the law's own type of a rate says.
Nothing is assumed of any amount.
-/

@[expose] public section

open Aeneas Aeneas.Std taxes.canada

namespace Merrillfront.Law.RustTaxes.Returned.CA

open Canada

variable {r : income_tax.Rates} {x : income_tax.Return} {p : income_tax.Part} {i : income_tax.Income}
  {f : income_tax.Fraction} {t : income_tax.Tapered} {q : payroll.Payroll} {s : taxes.schedule.Schedule}
  {k : taxes.Kind} {a b c d y : U128}

local notation "R" => canadaRates r
local notation "X" => canadaReturn x

attribute [local grind =] UScalar.ofNatCore_val_eq

/-- Every payroll rate is at most 100%. -/
def PayrollOk (q : payroll.Payroll) : Prop :=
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

/-! ## Payroll -/

@[grind →] theorem credited (ok : PayrollOk q) :
    payroll.credited q a b = .ok y → y.val = (payroll q).credited a.val b.val := by
  runs payroll.credited Payroll.credited, Payroll.baseCpp, Payroll.premium, Canada.contribution, Schedule.tax, Schedule.owed, Canada.nil,
    payroll, rate, PayrollOk

@[grind →] theorem enhanced (ok : PayrollOk q) : payroll.enhanced q a = .ok y → y.val = (payroll q).enhanced.tax a.val := by
  runs payroll.enhanced Payroll.enhanced, Schedule.tax, Schedule.owed, Canada.nil, payroll, rate, PayrollOk

theorem contributions (ok : PayrollOk q) : payroll.contributions q a b = .ok y →
    y.val = (payroll q).baseCpp.tax a.val + (payroll q).enhanced.tax a.val + (payroll q).premium.tax (a.val - b.val) := by
  runs payroll.contributions Payroll.credited

/-! ## The foreign tax credit -/

@[grind →] theorem taxable_capital_gain :
    foreign_tax_credit.taxable_capital_gain a = .ok y → y.val = taxableCapitalGain a.val := by
    runs foreign_tax_credit.taxable_capital_gain taxableCapitalGain

@[grind →] theorem over_fifteen :
    foreign_tax_credit.over_fifteen k a b = .ok y → y.val = overFifteen (kind k) a.val b.val := by
    cases k <;> runs foreign_tax_credit.over_fifteen foreign_tax_credit.from_property, overFifteen, fromProperty, kind,
    Rate.of_eq, fifteen

@[grind →] theorem non_business_income_tax :
    foreign_tax_credit.non_business_income_tax k a b = .ok y →
      y.val = nonBusinessIncomeTax (kind k) a.val b.val := by
    runs foreign_tax_credit.non_business_income_tax nonBusinessIncomeTax

/-! ## Registered plans -/

theorem new_room : registered.new_room a b c = .ok y → y.val = newRoom a.val b.val c.val := by
    runs registered.new_room newRoom, Rate.of_eq, eighteen

theorem deduction : registered.deduction a b c = .ok y → y.val = Canada.deduction a.val b.val c.val := by
    runs registered.deduction Canada.deduction

/-! ## Instalments -/

theorem net_tax_owing : paying.net_tax_owing a b = .ok y → y.val = netTaxOwing a.val b.val := by
  runs paying.net_tax_owing netTaxOwing

theorem exempt {o : Bool} : paying.exempt r a b = .ok o → o = Canada.exempt R a.val b.val := by
  runs paying.exempt Canada.exempt, canadaRates

/-! ## A level of tax -/

@[grind →] theorem millionths : income_tax.millionths f a = .ok y → y.val = (fraction f).millionths a.val := by
    runs income_tax.millionths Fraction.millionths, fraction

@[grind →] theorem amount_at (ok : t.rate.val ≤ 1000000) :
    income_tax.amount_at t a = .ok y → y.val = (tapered t).amountAt a.val := by
    runs income_tax.amount_at Tapered.amountAt, tapered, rate, Rate.of_eq

@[grind →] theorem basic_amount : income_tax.basic_amount p a = .ok y → y.val = (part p).basicAmount a.val := by
    runs income_tax.basic_amount Part.basicAmount, part

@[grind →] theorem dividend_credit :
    income_tax.dividend_credit p a b = .ok y → y.val = (part p).dividendCredit a.val b.val := by
    runs income_tax.dividend_credit Part.dividendCredit, part

@[grind →] theorem lowest (ok : partOk p) : income_tax.lowest p = .ok y → y.val = (part p).lowest.millionths := by
    cases h : p.schedule.bands.val <;> runs income_tax.lowest Part.lowest, part, schedule, band, rate, partOk,
    scheduleOk

theorem top_from (run : income_tax.top_from p = .ok y) : y.val = (part p).topFrom := by
  rw [sum_loop p.schedule.bands.val (·.2.val) (·.1.val) (·.val) (·.width.val) ?_ run]
  · simp [Part.topFrom, part, schedule, band, Function.comp_def]
  · rintro ⟨_, _⟩ o; runs income_tax.top_from_loop.body

/-! ## Income -/

@[grind →] theorem received : income_tax.received i = .ok y → y.val = (canadaIncome i).received := by
    runs income_tax.received Income.received, canadaIncome

@[grind →] theorem other_up : income_tax.other_up i = .ok y → y.val = (canadaIncome i).otherUp := by
    runs income_tax.other_up Income.otherUp, Income.grossUpOther, Rate.of_eq, canadaIncome

@[grind →] theorem eligible_up : income_tax.eligible_up i = .ok y → y.val = (canadaIncome i).eligibleUp := by
    runs income_tax.eligible_up Income.eligibleUp, Income.grossUpEligible, Rate.of_eq, canadaIncome

@[grind →] theorem capital : income_tax.capital i = .ok y → y.val = (canadaIncome i).capital := by
    runs income_tax.capital Income.capital, canadaIncome

@[grind →] theorem adjusted (ok : canadaRatesOk r) : income_tax.adjusted r x = .ok y → y.val = (X).adjusted R := by
    runs income_tax.adjusted Return.adjusted, Return.enhanced, canadaRates, canadaReturn, canadaIncome

theorem recovery_from (ha : a.val = (X).adjusted R) : income_tax.recovery_from r x a = .ok y → y.val = (X).recovery R := by
  runs income_tax.recovery_from Return.recovery, Rate.of_eq, fifteen, canadaRates, canadaReturn, canadaIncome

@[grind →] theorem recovery (ok : canadaRatesOk r) : income_tax.recovery r x = .ok y → y.val = (X).recovery R := by
    runs income_tax.recovery Return.recovery, recovery_from, canadaReturn, canadaIncome

@[grind →] theorem net (ok : canadaRatesOk r) : income_tax.net r x = .ok y → y.val = (X).net R := by
    runs income_tax.net Return.net, Return.recovery, recovery_from, canadaReturn, canadaIncome

@[grind →] theorem loss_deduction : income_tax.loss_deduction x = .ok y → y.val = (X).lossDeduction := by
    runs income_tax.loss_deduction Return.lossDeduction, canadaReturn

@[grind →] theorem net_capital_loss : income_tax.net_capital_loss x = .ok y → y.val = (X).netCapitalLoss := by
    runs income_tax.net_capital_loss Return.netCapitalLoss, canadaReturn, canadaIncome

@[grind →] theorem taxable (ok : canadaRatesOk r) : income_tax.taxable r x = .ok y → y.val = (X).taxable R := by
    runs income_tax.taxable Return.taxable, canadaReturn, canadaIncome

@[grind →] theorem pension_income : income_tax.pension_income x = .ok y → y.val = (X).pensionIncome := by
    runs income_tax.pension_income Return.pensionIncome, canadaReturn, canadaIncome

/-! ## Tax -/

@[grind →] theorem amounts (ok : canadaRatesOk r) (okp : partOk p) :
    income_tax.amounts r x p = .ok y → y.val = (X).amounts R (part p) := by
    runs income_tax.amounts Return.amounts, Return.applicable, canadaReturn, canadaIncome, canadaRates, part, partOk

@[grind →] theorem reduction (ok : canadaRatesOk r) (okp : partOk p) :
    income_tax.reduction r x p = .ok y → y.val = (X).reduction R (part p) := by
    runs income_tax.reduction Return.reduction, Return.applicable, canadaReturn, part, partOk

@[grind →] theorem total_gifts (ok : canadaRatesOk r) :
    income_tax.total_gifts r x = .ok y → y.val = (X).totalGifts R := by
    runs income_tax.total_gifts Return.totalGifts, Return.threeQuarters, Rate.of_eq, canadaReturn

@[grind →] theorem gift_credit (ok : canadaRatesOk r) (okp : partOk p) :
    income_tax.gift_credit r x p = .ok y → y.val = (X).giftCredit R (part p) := by
    runs income_tax.gift_credit Return.giftCredit, Return.totalGifts, top_from, canadaReturn, part, schedule, rate,
    partOk, scheduleOk

@[grind →] theorem after_credits (ok : canadaRatesOk r) (okp : partOk p) : income_tax.after_credits r x p a = .ok y →
    y.val = ((part p).owed ((X).taxable R) - (part p).lowest.millionths * (X).amounts R (part p) - (X).giftCredit R (part p) - a.val) / 1000000 := by
  runs income_tax.after_credits Part.owed, part, partOk

@[grind →] theorem otherwise (ok : canadaRatesOk r) (okp : partOk p) :
    income_tax.otherwise r x p = .ok y → y.val = (X).otherwise R (part p) := by
    runs income_tax.otherwise Return.otherwise

@[grind →] theorem foreign_credit (ok : canadaRatesOk r) (okp : partOk p) :
    income_tax.foreign_credit r x p a = .ok y → y.val = (X).foreignCredit R (part p) a.val := by
    runs income_tax.foreign_credit Return.foreignCredit, _root_.Merrillfront.credit, canadaReturn

@[grind →] theorem before_foreign (ok : canadaRatesOk r) (okp : partOk p) :
    income_tax.before_foreign r x p = .ok y → y.val = (X).beforeForeign R (part p) := by
    runs income_tax.before_foreign Return.beforeForeign, canadaReturn

@[grind →] theorem regular (ok : canadaRatesOk r) (okp : partOk p) :
    income_tax.regular r x p a = .ok y → y.val = (X).regular R (part p) a.val := by
    runs income_tax.regular Return.regular

@[grind →] theorem federal_credit (ok : canadaRatesOk r) :
    income_tax.federal_credit r x = .ok y → y.val = (X).federalCredit R := by
    runs income_tax.federal_credit Return.federalCredit, canadaRates, canadaReturn

@[grind →] theorem adjusted_taxable (ok : canadaRatesOk r) :
    income_tax.adjusted_taxable r x = .ok y → y.val = (X).adjustedTaxable R := by
    runs income_tax.adjusted_taxable Return.adjustedTaxable, Return.enhanced, canadaRates, canadaReturn, canadaIncome

@[grind →] theorem minimum_amount (ok : canadaRatesOk r) :
    income_tax.minimum_amount r x = .ok y → y.val = (X).minimumAmount R := by
    runs income_tax.minimum_amount Return.minimumAmount, minimumRate, canadaRates

@[grind →] theorem special_credit (ok : canadaRatesOk r) :
    income_tax.special_credit r x = .ok y → y.val = (X).specialCredit R := by
    runs income_tax.special_credit Return.specialCredit, minimumRate, Rate.of_eq, canadaReturn

@[grind →] theorem minimum_tax (ok : canadaRatesOk r) :
    income_tax.minimum_tax r x = .ok y → y.val = (X).minimumTax R := by
    runs income_tax.minimum_tax Return.minimumTax, canadaReturn

@[grind →] theorem federal_regular (ok : canadaRatesOk r) :
    income_tax.federal_regular r x = .ok y → y.val = (X).federalRegular R := by
    runs income_tax.federal_regular Return.federalRegular, canadaRates, canadaReturn

@[grind →] theorem carry_room (ok : canadaRatesOk r) :
    income_tax.carry_room r x = .ok y → y.val = (X).carryRoom R := by
    runs income_tax.carry_room Return.carryRoom, canadaRates

@[grind →] theorem carryover (ok : canadaRatesOk r) :
    income_tax.carryover r x = .ok y → y.val = (X).carryover R := by
    runs income_tax.carryover Return.carryover, canadaReturn

@[grind →] theorem additional_tax (ok : canadaRatesOk r) :
    income_tax.additional_tax r x = .ok y → y.val = (X).additionalTax R := by
    runs income_tax.additional_tax Return.additionalTax, canadaRates, canadaReturn

@[grind →] theorem federal (ok : canadaRatesOk r) : income_tax.federal r x = .ok y → y.val = (X).federal R := by
    runs income_tax.federal Return.federal, canadaRates

@[grind →] theorem provincial_share (ok : canadaRatesOk r) :
    income_tax.provincial_share r = .ok y → y.val = Return.provincialShare R := by
    runs income_tax.provincial_share Return.provincialShare, canadaRates

@[grind →] theorem provincial_minimum (ok : canadaRatesOk r) :
    income_tax.provincial_minimum r x = .ok y → y.val = (X).provincialMinimum R := by
    runs income_tax.provincial_minimum Return.provincialMinimum

@[grind →] theorem provincial_carryover (ok : canadaRatesOk r) :
    income_tax.provincial_carryover r x = .ok y → y.val = (X).provincialCarryover R := by
    runs income_tax.provincial_carryover Return.provincialCarryover

@[grind →] theorem provincial (ok : canadaRatesOk r) :
    income_tax.provincial r x = .ok y → y.val = (X).provincial R := by
    runs income_tax.provincial Return.provincial, canadaRates, canadaReturn

/-- **The return's tax**: whatever the Rust returns is the law's. -/
@[grind →] theorem return_tax (ok : canadaRatesOk r) : income_tax.return_tax r x = .ok y → y.val = (X).tax R := by
    runs income_tax.return_tax Return.tax

/-! ## Losses carried -/

theorem losses_out : carryover.losses_out x = .ok y → y.val = (X).lossesOut := by
    runs carryover.losses_out Return.lossesOut, canadaReturn

end Merrillfront.Law.RustTaxes.Returned.CA
