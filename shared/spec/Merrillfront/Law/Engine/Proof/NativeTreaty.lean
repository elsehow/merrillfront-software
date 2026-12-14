module

public import Merrillfront.Law.CurrencyReturns
public import Merrillfront.Law.Engine.Proof.Canada
public import Merrillfront.Law.Engine.Proof.Currency
public import Merrillfront.Law.Engine.Proof.Year
public import Merrillfront.Law.Engine.Proof.Treaty

/-!
# The treaty's currency boundaries

The existing return assembler supplies an income base and tax on each kind
for a member. The native stages take those prepared amounts and the two
selected quotes. They cover the Canadian deduction and creditable amount
before Canada's return, and the US treaty credit and §904 remainder after
it. Each allocation of Canadian tax precedes translation. Dates and the
classification of each payment, including the US-dollar wage test, are
inputs to these stages through the prepared bases and quotes.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes

private theorem convert_some {C : Type} {c d : C} (q : Quote c d)
    (fx : taxes.currency.Quote) (a : U64) (num : fx.numerator.val = q.num) (den : fx.denominator.val = q.den) :
    taxes.currency.convert a fx.numerator fx.denominator ⦃ r =>
      ∃ value, r = some value ∧ value.val = (q.convert ⟨a.val⟩).cents ⦄ := by
  step with convert_spec ⟨a.val⟩ q a fx.numerator fx.denominator rfl num den as ⟨r, eq⟩
  cases r <;> simp_all

/-- A translated annual credit amount uses the same quote and rounding as
an individual amount. The common-unit entry point uses identity. -/
theorem credit_amount_native {C : Type} {c d : C} (q : Quote c d) (fx : taxes.currency.Quote) (amount : U128)
    (num : fx.numerator.val = q.num) (den : fx.denominator.val = q.den)
    (fits : 2 * amount.val * fx.numerator.val + fx.denominator.val ≤ U128.max) :
    taxes.returns.credit_amount amount (some fx) ⦃ r => r.val = (q.convert ⟨amount.val⟩).cents ⦄ := by
  unfold taxes.returns.credit_amount
  exact convert_positive_spec ⟨amount.val⟩ q amount fx.numerator fx.denominator rfl num den fits

private theorem native_credit_fits (amount : U128) (quote : taxes.currency.Quote)
    (bound : amount.val ≤ 2 ^ 75) :
    2 * amount.val * quote.numerator.val + quote.denominator.val ≤ U128.max := by
  have total : 2 * amount.val * quote.numerator.val + quote.denominator.val ≤
      2 * 2 ^ 75 * U32.max + U32.max :=
    Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 bound) (by scalar_tac)) (by scalar_tac)
  exact total.trans (by simp [U32.max_eq, U128.max_eq])

/-- Aligned, typed quotes select the two translations for each member. -/
theorem nativeCreditView (x : taxes.returns.Input) (view : Stages.Views x.people.length)
    (quotes : alloc.vec.Vec taxes.returns.CreditQuotes) (length : quotes.length = x.people.length)
    (toCA : Fin x.people.length → Quote Currency.usd Currency.cad)
    (toUS : Fin x.people.length → Quote Currency.cad Currency.usd)
    (selected : ∀ p : Fin x.people.length, ∃ row : taxes.returns.CreditQuotes,
      quotes.val[p.val]? = some row ∧ row.usd_to_cad.numerator.val = (toCA p).num ∧
        row.usd_to_cad.denominator.val = (toCA p).den ∧ row.cad_to_usd.numerator.val = (toUS p).num ∧
        row.cad_to_usd.denominator.val = (toUS p).den)
    (caView : ∀ p a, view.toCA p a = ((toCA p).convert ⟨a⟩).cents)
    (usView : ∀ p a, view.toUS p a = ((toUS p).convert ⟨a⟩).cents) :
    CreditView x view (some quotes) := by
  intro p i index
  have lt : i.val < quotes.length := by rw [length, index]; exact p.isLt
  step with alloc.vec.Vec.index_usize_spec quotes i lt as ⟨row, row_eq⟩
  obtain ⟨expected, atIndex, caNum, caDen, usNum, usDen⟩ := selected p
  have atRow : quotes.val[p.val]? = some row := by
    rw [← index, List.getElem?_eq_getElem lt, row_eq]
  have equal := Option.some.inj (atRow.symm.trans atIndex)
  subst expected
  refine ⟨?_, ?_⟩
  · intro a bound
    rw [caView]
    apply credit_amount_native (toCA p) row.usd_to_cad a caNum caDen
    apply native_credit_fits
    exact bound.trans (by simp [big_eq])
  · intro a bound
    rw [usView]
    exact credit_amount_native (toUS p) row.cad_to_usd a usNum usDen (native_credit_fits a _ bound)

def paymentRelatedAmount {P : Type} (x : Payment P ℕ Item) : ℕ :=
  match x.flow with
  | .income _ (some deferral) => deferral.amount
  | .withdrawn value => value
  | _ => 0

/-- If the supplied CAD cents were read on the payment date, the assembler's
second view is exactly the Canadian payment in `CurrencyReturns.assess`. -/
theorem canadian_payment_dated {P : Type} (who : Usize → P) (usd : taxes.Payment)
    (amounts : taxes.returns.CanadaAmounts) (x : CurrencyReturns.Paid P ℕ) (r : Rates)
    (first : paymentAs who usd = x.read r .usd) (amount : amounts.amount.val = (x.read r .cad).amount)
    (related : amounts.deferral_or_account_value.val = paymentRelatedAmount (x.read r .cad)) :
    taxes.returns.canadian_payment usd amounts ⦃ result => paymentAs who result = x.read r .cad ⦄ := by
  have views : paymentWithAmounts (x.read r .usd) (x.read r .cad).amount (paymentRelatedAmount (x.read r .cad)) =
      x.read r .cad := by
    cases x with
    | mk person date account currency amount flow =>
      cases flow <;> simp [CurrencyReturns.Paid.read, paymentRelatedAmount, paymentWithAmounts]
      rename_i d
      cases d <;> simp
  step with canadian_payment_spec who usd amounts as ⟨out, eq⟩
  rw [eq, first, amount, related, views]

/-- The paired input loop preserves the order and identity of every USD
row while making its CAD view available to the Canadian return. -/
theorem canadian_payment_rows_spec {P : Type} (who : Usize → P) (usd : alloc.vec.Vec taxes.Payment)
    (cad : alloc.vec.Vec taxes.returns.CanadaAmounts) (aligned : usd.length = cad.length) :
    let rows := List.zipWith (fun (p : taxes.Payment) (ca : taxes.returns.CanadaAmounts) => paymentWithAmounts (paymentAs who p) ca.amount.val
      ca.deferral_or_account_value.val) usd.val cad.val
    taxes.returns.assemble_native_loop0_loop0 usd cad (alloc.vec.Vec.new _) 0#usize ⦃ r =>
      r.val.map (paymentAs who) = rows ⦄ := by
  let rows := List.zipWith (fun (p : taxes.Payment) (ca : taxes.returns.CanadaAmounts) => paymentWithAmounts (paymentAs who p) ca.amount.val
    ca.deferral_or_account_value.val) usd.val cad.val
  change taxes.returns.assemble_native_loop0_loop0 usd cad (alloc.vec.Vec.new _) 0#usize ⦃ r =>
    r.val.map (paymentAs who) = rows ⦄
  have rows_len : rows.length = cad.length := by
    simp [rows, alloc.vec.Vec.length, show usd.val.length = cad.val.length from aligned]
  unfold taxes.returns.assemble_native_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => cad.length - i.val)
    (inv := fun (out, i) => i.val ≤ cad.length ∧ out.length = i.val ∧
      out.val.map (paymentAs who) = rows.take i.val)
  · rintro ⟨out, i⟩ ⟨le, out_len, mapped⟩
    simp only
    unfold taxes.returns.assemble_native_loop0_loop0.body
    dsimp only
    split
    · have lt : i.val < cad.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec usd i (by omega) as ⟨p, at_usd⟩
      step with alloc.vec.Vec.index_usize_spec cad i lt as ⟨ca, at_cad⟩
      step with canadian_payment_spec who p ca as ⟨paid, projection⟩
      have room : out.length < Usize.max := by have := cad.property; scalar_tac
      step with alloc.vec.Vec.push_spec out _ room as ⟨out', pushed⟩
      step as ⟨next, next_eq⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · simpa [alloc.vec.Vec.length, pushed, next_eq] using out_len
      · have row_lt : i.val < rows.length := by omega
        rw [pushed, List.map_append, mapped, List.map_singleton, projection, next_eq,
          List.take_succ_eq_append_getElem row_lt]
        simp [rows, at_usd, at_cad]
    · have all : i.val = cad.length := by scalar_tac
      rw [all, ← rows_len, List.take_length] at mapped
      simpa only [WP.spec_ok] using mapped
  · simp

/-- Both USD tax amounts are translated before applying the CAD deduction and
credit ceiling in `Returns.assembleAt`. -/
theorem canada_credit_at_spec (q : Quote Currency.usd Currency.cad) (fx : taxes.currency.Quote)
    (k : taxes.Kind) (income usTax atSource : U64) (num : fx.numerator.val = q.num) (den : fx.denominator.val = q.den)
    (small : income.val ≤ big) :
    taxes.treaty.canada_credit_at k income usTax atSource fx ⦃ r =>
      r.map (fun x => (x.1.val, x.2.val)) = some (Returns.canadaTreatyCredit
        (fun a => (q.convert ⟨a⟩).cents) (kind k) income.val usTax.val atSource.val) ⦄ := by
  unfold taxes.treaty.canada_credit_at
  step with convert_some q fx usTax num den as ⟨paidResult, paid, paid_some, paid_eq⟩
  simp only [paid_some]
  step with convert_some q fx atSource num den as ⟨ceilingResult, ceiling, ceiling_some, ceiling_eq⟩
  simp only [ceiling_some]
  step with UScalar.cast_inBounds_spec .U128 income (by scalar_tac) as ⟨gross, gross_eq⟩
  step with canada_over_fifteen_spec k gross paid (by omega) as ⟨deducted, ded_eq⟩
  step with canada_non_business_income_tax_spec k gross paid 0#u128 (by omega) as ⟨eligible, eligible_eq⟩
  step as ⟨cap, cap_eq⟩
  simp [Returns.canadaTreatyCredit, gross_eq, paid_eq, ceiling_eq, ded_eq, eligible_eq, cap_eq]

private theorem tax_share_at_wp (fx : taxes.currency.Quote) (tax : U64) (weight : taxes.treaty.TaxShare)
    (P : Option U128 → Prop)
    (convert_allocated : ∀ allocated : U64, allocated.val = share tax.val weight.part.val weight.whole.val →
      taxes.currency.convert allocated fx.numerator fx.denominator ⦃ r => P r ⦄) :
    taxes.treaty.tax_share_at tax weight fx ⦃ r => P r ⦄ := by
  unfold taxes.treaty.tax_share_at
  step with UScalar.cast_inBounds_spec .U128 tax (by scalar_tac) as ⟨wideTax, tax_eq⟩
  step with UScalar.cast_inBounds_spec .U128 weight.part (by scalar_tac) as ⟨part, part_eq⟩
  step with UScalar.cast_inBounds_spec .U128 weight.whole (by scalar_tac) as ⟨whole, whole_eq⟩
  have fits : wideTax.val * min part.val whole.val ≤ U128.max := by
    have bound : wideTax.val * min part.val whole.val ≤ U64.max * U64.max := by
      exact Nat.mul_le_mul (by scalar_tac) ((min_le_left _ _).trans (by scalar_tac))
    exact bound.trans (by simp [U64.max_eq, U128.max_eq])
  step with share_spec wideTax part whole fits as ⟨allocated, allocated_eq⟩
  have small : allocated.val ≤ tax.val := by rw [allocated_eq, tax_eq]; exact share_le _ _ _
  step with UScalar.cast_inBounds_spec .U64 allocated (by scalar_tac) as ⟨cents, cents_eq⟩
  exact convert_allocated cents (by rw [cents_eq, allocated_eq, tax_eq, part_eq, whole_eq])

/-- An amount is apportioned in its original currency before the rounded
translation. No intermediate amount is truncated by the scalar casts. -/
theorem tax_share_at_spec {C : Type} {c d : C} (q : Quote c d) (fx : taxes.currency.Quote)
    (tax : U64) (weight : taxes.treaty.TaxShare) (num : fx.numerator.val = q.num) (den : fx.denominator.val = q.den) :
    taxes.treaty.tax_share_at tax weight fx ⦃ r =>
      ∃ value, r = some value ∧ value.val = Returns.translatedTaxShare
        (fun a => (q.convert ⟨a⟩).cents) tax.val weight.part.val weight.whole.val ⦄ := by
  apply tax_share_at_wp
  intro allocated share_eq
  simpa [share_eq, Returns.translatedTaxShare] using convert_some q fx allocated num den

/-- Both Canadian allocations enter the treaty in USD. The amount left for
§904 is therefore already in the US return's currency. -/
theorem us_credit_at_spec (q : Quote Currency.cad Currency.usd) (fx : taxes.currency.Quote)
    (usTax atSource before after : U64) (income creditable : taxes.treaty.TaxShare)
    (num : fx.numerator.val = q.num) (den : fx.denominator.val = q.den) :
    taxes.treaty.us_credit_at usTax atSource before after income creditable fx ⦃ r =>
      r.map (fun x => (x.1.val, x.2.val)) = some (Returns.usTreatyCredit
        (fun a => (q.convert ⟨a⟩).cents) usTax.val atSource.val before.val after.val
        income.part.val income.whole.val creditable.part.val creditable.whole.val) ⦄ := by
  unfold taxes.treaty.us_credit_at
  step with tax_share_at_spec q fx before income num den as ⟨onResult, on, on_some, on_eq⟩
  simp only [on_some]
  step with UScalar.cast_inBounds_spec .U128 before (by scalar_tac) as ⟨b, b_eq⟩
  step with UScalar.cast_inBounds_spec .U128 after (by scalar_tac) as ⟨a, a_eq⟩
  step as ⟨allowed, allowed_eq⟩
  step with UScalar.cast_inBounds_spec .U64 allowed (by scalar_tac) as ⟨cents, cents_eq⟩
  step with tax_share_at_spec q fx cents creditable num den as ⟨creditedResult, credited, credited_some, credited_eq⟩
  simp only [credited_some]
  step with UScalar.cast_inBounds_spec .U128 usTax (by scalar_tac) as ⟨paid, paid_eq⟩
  step with UScalar.cast_inBounds_spec .U128 atSource (by scalar_tac) as ⟨ceiling, ceiling_eq⟩
  step as ⟨credit, credit_eq⟩
  step with UScalar.cast_inBounds_spec .U128 usTax (by scalar_tac) as ⟨paid', paid'_eq⟩
  step with UScalar.cast_inBounds_spec .U128 atSource (by scalar_tac) as ⟨ceiling', ceiling'_eq⟩
  step as ⟨left, left_eq⟩
  simp [Returns.usTreatyCredit, on_eq, credited_eq, allowed_eq, cents_eq, b_eq, a_eq,
    paid_eq, ceiling_eq, paid'_eq, ceiling'_eq, credit_eq, left_eq]

/-- The US-source remainder is already USD. For other sources the annual
assembler allocates Canadian tax in CAD and translates the allocated share. -/
theorem canada_paid_sources_native_spec (left : taxes.returns.FromUs) (before : U128) (base : taxes.Income)
    (c : taxes.us.Category) (q : Quote Currency.cad Currency.usd) (fx : taxes.currency.Quote)
    (num : fx.numerator.val = q.num) (den : fx.denominator.val = q.den)
    (conversionFits : 2 * before.val * fx.numerator.val + fx.denominator.val ≤ U128.max)
    (L : Kind → ℕ) (hw : left.wages.val = L .wages) (hd : left.dividends.val = L .dividends)
    (hp : left.pensions.val = L .pensions) (small : usIncomeWithin big base)
    (fits : before.val * (income base).total ≤ U128.max) (leftSmall : left.dividends.val + left.pensions.val ≤ U128.max) :
    taxes.returns.canada_paid_sources left before base c (some fx) ⦃ r => ∀ s, amounts r s =
      if s = .us then total (Returns.fromUS.filter (US.category · = category c)) L
      else Returns.translatedTaxShare (fun a => (q.convert ⟨a⟩).cents)
        before.val (US.foreignIn (income base) (category c) s) (income base).total ⦄ := by
  apply canada_paid_sources_at_spec left before base c (some fx) (fun a => (q.convert ⟨a⟩).cents)
    _ L hw hd hp small fits leftSmall
  intro a bound
  apply credit_amount_native q fx a num den
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 bound)) _).trans conversionFits

/-- A zero quote term refuses both stages before a tax result is produced. -/
theorem canada_credit_at_invalid (fx : taxes.currency.Quote) (k : taxes.Kind) (income usTax atSource : U64)
    (invalid : fx.numerator.val = 0 ∨ fx.denominator.val = 0) :
    taxes.treaty.canada_credit_at k income usTax atSource fx ⦃ r => r = none ⦄ := by
  unfold taxes.treaty.canada_credit_at
  step with convert_invalid usTax fx.numerator fx.denominator invalid as ⟨r, rejected⟩
  simp [rejected]

theorem tax_share_at_invalid (fx : taxes.currency.Quote) (tax : U64) (weight : taxes.treaty.TaxShare)
    (invalid : fx.numerator.val = 0 ∨ fx.denominator.val = 0) :
    taxes.treaty.tax_share_at tax weight fx ⦃ r => r = none ⦄ := by
  exact tax_share_at_wp fx tax weight _ (fun allocated _ =>
    convert_invalid allocated fx.numerator fx.denominator invalid)

theorem us_credit_at_invalid (fx : taxes.currency.Quote) (usTax atSource before after : U64)
    (income creditable : taxes.treaty.TaxShare) (invalid : fx.numerator.val = 0 ∨ fx.denominator.val = 0) :
    taxes.treaty.us_credit_at usTax atSource before after income creditable fx ⦃ r => r = none ⦄ := by
  unfold taxes.treaty.us_credit_at
  step with tax_share_at_invalid fx before income invalid as ⟨r, rejected⟩
  simp [rejected]


/-- The selected Canadian rate is the spot quote on the US tax payment date. -/
theorem canada_credit_at_dates (dates : CurrencyReturns.TaxDates) (r : Rates) (y : TaxYear)
    (fx : taxes.currency.Quote) (k : taxes.Kind) (income usTax atSource : U64)
    (num : fx.numerator.val = (r.spot dates.us .usd .cad).num)
    (den : fx.denominator.val = (r.spot dates.us .usd .cad).den) (small : income.val ≤ big) :
    taxes.treaty.canada_credit_at k income usTax atSource fx ⦃ result =>
      result.map (fun x => (x.1.val, x.2.val)) = some (Returns.canadaTreatyCredit
        (fun a => (dates.toCanada r y ⟨a⟩).cents) (kind k) income.val usTax.val atSource.val) ⦄ := by
  simpa [CurrencyReturns.TaxDates.toCanada, Canada.quote, Quotes.translate] using
    canada_credit_at_spec (r.spot dates.us .usd .cad) fx k income usTax atSource num den small

/-- The selected US rate follows §986(a), including the payment-rate election. -/
theorem us_credit_at_dates (dates : CurrencyReturns.TaxDates) (r : Rates) (y : TaxYear)
    (fx : taxes.currency.Quote) (usTax atSource before after : U64) (income creditable : taxes.treaty.TaxShare)
    (num : fx.numerator.val = (US.quote r dates.electsPaymentRate (.foreignTax y dates.canada) .cad .usd).num)
    (den : fx.denominator.val = (US.quote r dates.electsPaymentRate (.foreignTax y dates.canada) .cad .usd).den) :
    taxes.treaty.us_credit_at usTax atSource before after income creditable fx ⦃ result =>
      result.map (fun x => (x.1.val, x.2.val)) = some (Returns.usTreatyCredit
        (fun a => (dates.toUS r y ⟨a⟩).cents) usTax.val atSource.val before.val after.val
        income.part.val income.whole.val creditable.part.val creditable.whole.val) ⦄ := by
  simpa [CurrencyReturns.TaxDates.toUS, Quotes.translate] using
    us_credit_at_spec (US.quote r dates.electsPaymentRate (.foreignTax y dates.canada) .cad .usd)
      fx usTax atSource before after income creditable num den

private theorem convert_parity {C : Type} {c d : C} (amount : Money c) :
    ((⟨1, 1, by decide, by decide⟩ : Quote c d).convert amount).cents = amount.cents := by
  change (2 * amount.cents * 1 + 1) / (2 * 1) = amount.cents
  omega

/-- At parity the native Canadian stage gives the deduction and ceiling of
`returns::year1` in the common-unit engine. -/
theorem canada_credit_at_parity (k : taxes.Kind) (income usTax atSource : U64) (small : income.val ≤ big) :
    taxes.treaty.canada_credit_at k income usTax atSource ⟨1#u32, 1#u32⟩ ⦃ r =>
      r.map (fun x => (x.1.val, x.2.val)) = some
        (Canada.overFifteen (kind k) income.val usTax.val,
          min (Canada.nonBusinessIncomeTax (kind k) income.val usTax.val 0) atSource.val) ⦄ := by
  simpa [Returns.canadaTreatyCredit, convert_parity] using
    canada_credit_at_spec ⟨1, 1, by decide, by decide⟩ ⟨1#u32, 1#u32⟩ k income usTax atSource (by decide) (by decide) small

/-- At parity the native US stage gives the treaty credit and remainder of
`returns::year1` in the common-unit engine. -/
theorem us_credit_at_parity (usTax atSource before after : U64) (income creditable : taxes.treaty.TaxShare) :
    let canadaOn := share before.val income.part.val income.whole.val
    let credited := share (before.val - after.val) creditable.part.val creditable.whole.val
    taxes.treaty.us_credit_at usTax atSource before after income creditable ⟨1#u32, 1#u32⟩ ⦃ r =>
      r.map (fun x => (x.1.val, x.2.val)) = some
        (CanadaUS.usCredit usTax.val atSource.val canadaOn credited,
          CanadaUS.leftover usTax.val atSource.val canadaOn credited) ⦄ := by
  simpa [Returns.usTreatyCredit, Returns.translatedTaxShare, convert_parity] using
    us_credit_at_spec ⟨1, 1, by decide, by decide⟩ ⟨1#u32, 1#u32⟩ usTax atSource before after income creditable (by decide) (by decide)

section Examples

open CurrencyReturns.Example

private def dates : CurrencyReturns.TaxDates := ⟨nextYear, nextYear, false⟩

/-- US$24 regular tax and a US$9 ceiling on C$100 dividends. At the payment
rate Canada reads C$32 and C$12, deducts C$17 and admits C$12 as creditable. -/
example : taxes.treaty.canada_credit_at .Dividends 10_000#u64 2_400#u64 900#u64 ⟨100#u32, 75#u32⟩ ⦃ r =>
    r.map (fun x => (x.1.val, x.2.val)) = some (1_700, 1_200) ⦄ := by
  have result := canada_credit_at_dates dates rates 2026 ⟨100#u32, 75#u32⟩ .Dividends
    10_000#u64 2_400#u64 900#u64 (by decide) (by decide) (by simp [big_eq])
  have exactAmounts : Returns.canadaTreatyCredit (fun a => (dates.toCanada rates 2026 ⟨a⟩).cents)
      .dividends 10_000 2_400 900 = (1_700, 1_200) := by decide
  simpa [kind, exactAmounts] using result

/-- Canada assesses C$100 before the credit and C$80 after it. The kind
bears C$40 of the tax and C$12 of the credit. At the US annual-average quote
these become US$28 and US$8.40, leaving US$15 treaty credit and US$4.60 for §904. -/
example : taxes.treaty.us_credit_at 2_400#u64 900#u64 10_000#u64 8_000#u64
    ⟨4_000#u64, 10_000#u64⟩ ⟨1_200#u64, 2_000#u64⟩ ⟨70#u32, 100#u32⟩ ⦃ r =>
    r.map (fun x => (x.1.val, x.2.val)) = some (1_500, 460) ⦄ := by
  have result := us_credit_at_dates dates rates 2026 ⟨70#u32, 100#u32⟩
    2_400#u64 900#u64 10_000#u64 8_000#u64 ⟨4_000#u64, 10_000#u64⟩ ⟨1_200#u64, 2_000#u64⟩
    (by decide) (by decide)
  have exactAmounts : Returns.usTreatyCredit (fun a => (dates.toUS rates 2026 ⟨a⟩).cents)
      2_400 900 10_000 8_000 4_000 10_000 1_200 2_000 = (1_500, 460) := by decide
  simpa [exactAmounts] using result

/-- At parity the same gross and US tax amounts yield the common-unit
Canadian deduction and ceiling. -/
example : taxes.treaty.canada_credit_at .Dividends 10_000#u64 2_400#u64 900#u64 ⟨1#u32, 1#u32⟩ ⦃ r =>
    r.map (fun x => (x.1.val, x.2.val)) = some (900, 900) ⦄ := by
  have result := canada_credit_at_parity .Dividends 10_000#u64 2_400#u64 900#u64 (by simp [big_eq])
  have amounts : (Canada.overFifteen .dividends 10_000 2_400,
      min (Canada.nonBusinessIncomeTax .dividends 10_000 2_400 0) 900) = (900, 900) := by decide
  simpa [kind, amounts] using result

end Examples


/-- The payment rows supplied to the CAD return, before its tax treatment
reads them. Keeping the original Rust person index here also covers an
empty household. -/
def nativePaymentRows (usd : alloc.vec.Vec taxes.Payment) (cad : alloc.vec.Vec taxes.returns.CanadaAmounts) :
    List (Payment Usize ℕ Item) :=
  List.zipWith (fun (p : taxes.Payment) (ca : taxes.returns.CanadaAmounts) =>
    paymentWithAmounts (paymentAs id p) ca.amount.val ca.deferral_or_account_value.val) usd.val cad.val

/-- The native entry point projects aligned rows, checks every member's
quotes, and gives the currency-aware returns and carries. The contract
identifies the prepared rows and quotes and supplies the same arithmetic
bounds used by the annual calculations. -/
theorem assemble_native_spec {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
    {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
    {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}
    (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    (amounts : alloc.vec.Vec taxes.returns.CanadaAmounts) (quotes : alloc.vec.Vec taxes.returns.CreditQuotes)
    (paidLength : x.paid.length = amounts.length) (quoteLength : x.people.length = quotes.length)
    (positive : ∀ q ∈ quotes.val, 0 < q.usd_to_cad.numerator.val ∧ 0 < q.usd_to_cad.denominator.val ∧
      0 < q.cad_to_usd.numerator.val ∧ 0 < q.cad_to_usd.denominator.val)
    (view : Stages.Views x.people.length) (caGain : Fin x.people.length → ℤ)
    (prepared : ∀ cad : alloc.vec.Vec taxes.Payment,
      cad.val.map (paymentAs id) = nativePaymentRows x.paid amounts →
      ∃ ctx : AssemblyView x g ca, ctx.cad = cad ∧ ctx.views = view ∧ ctx.caGain = caGain ∧
        AssemblyInputs ctx (some quotes)) :
    taxes.returns.assemble_native x amounts quotes ⦃ r => r.map (returns x.people.length) =
      some (Returns.assembleAt g us ca view.us view.canada (usGainS x g us) caGain (input x).carried
        view.toUS view.toCA) ⦄ := by
  unfold taxes.returns.assemble_native
  have pLen : x.paid.len = amounts.len := by scalar_tac
  have qLen : x.people.len = quotes.len := by scalar_tac
  simp only [pLen, qLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold taxes.returns.assemble_native_loop0
  apply loop.spec_decr_nat (measure := fun i => quotes.length - i.val) (inv := fun i => i.val ≤ quotes.length)
  · intro i iler
    unfold taxes.returns.assemble_native_loop0.body
    dsimp only
    split
    · have lt : i.val < quotes.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec quotes i lt as ⟨q, q_eq⟩
      have mem : q ∈ quotes.val := by rw [q_eq]; exact List.getElem_mem _
      obtain ⟨uN, uD, cN, cD⟩ := positive q mem
      have un : q.usd_to_cad.numerator ≠ 0#u32 := by scalar_tac
      have ud : q.usd_to_cad.denominator ≠ 0#u32 := by scalar_tac
      have cn : q.cad_to_usd.numerator ≠ 0#u32 := by scalar_tac
      have cd : q.cad_to_usd.denominator ≠ 0#u32 := by scalar_tac
      simp only [un, ud, cn, cd, ite_false]
      have room : i.val < Usize.max := by have := quotes.property; scalar_tac
      step as ⟨next, next_eq⟩
      exact ⟨by omega, by omega⟩
    · step with canadian_payment_rows_spec id x.paid amounts paidLength as ⟨cad, rows⟩
      obtain ⟨ctx, cad_eq, view_eq, gain_eq, ready⟩ := prepared cad rows
      subst cad view caGain
      step with year1_at_spec hv hs hd ctx.cad ctx.views ctx.usd ctx.caGain ctx.gainLaw ready.sameLength (some quotes)
        ready.chosen ready.smallUS ready.smallCA ready.smallCap ready.boundGift ready.boundGain ready.selectCA
        ready.boundPaid ready.sourceRead as ⟨y, rep, pr⟩
      step with assemble_from_at_spec hv hs hd rep pr as ⟨r, native, _⟩
      simp [native]
  · simp

open CurrencyReturns in
/-- Each country reads the same transactions at its own rates. Only the
tax-credit quotes may use an annual average. -/
def datedViews {n : ℕ} (report : Report (Fin n) ℕ) (rates : Rates)
    (year : TaxYear) : Stages.Views n where
  us := Returns.paidTo year (report.paid.map (·.read rates .usd))
  canada := Returns.paidTo year (report.paid.map (·.read rates .cad))
  toUS p amount := ((report.dates p).toUS rates year ⟨amount⟩).cents
  toCA p amount := ((report.dates p).toCanada rates year ⟨amount⟩).cents

/-- Sufficient quote checks for the three conversion bounds in
`AssemblyInputs`. Check the rates selected by the two laws separately.
For example, USD 0.70 per CAD on average and CAD 4/3 per USD at payment
satisfy these checks even though the quotes are not reciprocals. -/
theorem dated_credit_bounds {n : ℕ} (report : CurrencyReturns.Report (Fin n) ℕ)
    (rates : Rates) (year : TaxYear)
    (usd : ∀ p, let d := report.dates p
                let q := US.quote rates d.electsPaymentRate (.foreignTax year d.canada) .cad .usd
                q.num ≤ q.den)
    (cad : ∀ p, let q := rates.spot (report.dates p).us .usd .cad
                q.num ≤ 2 * q.den) :
    let view := datedViews report rates year
    (∀ p a, a ≤ 2 ^ 75 → view.toUS p a ≤ 2 ^ 75) ∧
    (∀ p a, a ≤ 4 * big → view.toCA p a ≤ 8 * big) ∧
    (∀ p a, a ≤ 2 * 2 ^ 50 → view.toCA p a ≤ 4 * 2 ^ 50) := by
  have us (p : Fin n) (a : ℕ) : (datedViews report rates year).toUS p a ≤ a := by
    let d := report.dates p
    let q := US.quote rates d.electsPaymentRate (.foreignTax year d.canada) .cad .usd
    simpa [datedViews, CurrencyReturns.TaxDates.toUS, Quotes.translate, q, d] using
      q.convert_le_mul 1 (by simpa only [one_mul] using usd p) ⟨a⟩
  have ca (p : Fin n) (a : ℕ) : (datedViews report rates year).toCA p a ≤ 2 * a :=
    (rates.spot (report.dates p).us .usd .cad).convert_le_mul 2 (cad p) ⟨a⟩
  exact ⟨fun p a h => (us p a).trans h,
    fun p a h => (ca p a).trans (by omega), fun p a h => (ca p a).trans (by omega)⟩

/-- On prepared inputs for a dated report, reading the extracted Rust
returns with the report's withholding yields the entire tagged assessment.
The assumptions identify the cash gains, carried amounts, paired rows and
selected rates. They are obligations on the adapter. The conversion from
completed returns to bills here is Lean's `Report.bills`. -/
theorem assemble_native_dated {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
    {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
    {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}
    (hv : InputValid x) (hs : (input x).Small) (hd : (input x).Describes g us ca)
    (amounts : alloc.vec.Vec taxes.returns.CanadaAmounts) (quotes : alloc.vec.Vec taxes.returns.CreditQuotes)
    (paidLength : x.paid.length = amounts.length) (quoteLength : x.people.length = quotes.length)
    (positive : ∀ q ∈ quotes.val, 0 < q.usd_to_cad.numerator.val ∧ 0 < q.usd_to_cad.denominator.val ∧
      0 < q.cad_to_usd.numerator.val ∧ 0 < q.cad_to_usd.denominator.val)
    (report : CurrencyReturns.Report (Fin x.people.length) ℕ) (rates : Rates)
    (ordinary : g.usCurrency = fun _ p => CurrencyReturns.usNet us g.wrapper (report.usCash p) .investment)
    (usGains : ∀ p, us.taxed g.wrapper ((report.usShares p).map CurrencyReturns.Gain.record) +
      CurrencyReturns.usNet us g.wrapper (report.usCash p) .personal = usGainS x g us p)
    (carry : report.carried = (input x).carried)
    (prepared : ∀ cad : alloc.vec.Vec taxes.Payment,
      cad.val.map (paymentAs id) = nativePaymentRows x.paid amounts →
      ∃ ctx : AssemblyView x g ca, ctx.cad = cad ∧ ctx.views = datedViews report rates (input x).year ∧
        ctx.caGain = (fun p => ca.taxed g.wrapper ((report.caShares p).map CurrencyReturns.Gain.record) +
          CurrencyReturns.canadaNet ca g.wrapper (report.caCash p) -
          Returns.donated ((datedViews report rates (input x).year).canada p) true) ∧
        AssemblyInputs ctx (some quotes)) :
    taxes.returns.assemble_native x amounts quotes ⦃ r =>
      r.map (fun v => report.bills ca.rates (returns x.people.length v)) =
        some (CurrencyReturns.assess g us ca rates report) ⦄ := by
  step with assemble_native_spec hv hs hd amounts quotes paidLength quoteLength positive _ _ prepared as ⟨r, result⟩
  rw [← Function.comp_def (report.bills ca.rates) (returns x.people.length), ← Option.map_map, result]
  simp only [Option.map_some, CurrencyReturns.assess, datedViews, usGains, ← ordinary, carry]

end Merrillfront.Law.RustTaxes
