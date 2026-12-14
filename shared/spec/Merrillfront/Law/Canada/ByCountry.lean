module

public import Merrillfront.Law.Canada.Rates

/-!
# Non-business foreign tax credits by country

ITA s. 126(1) and BC ITA s. 4.71(1)–(2) both limit relief country by
country. For a BC resident, the provincial credit starts from the tax
left after the federal limit **for that country**. A third country's
unused room cannot absorb US withholding.

Supply one row per foreign country. Each row has the net qualifying
income from that country (floored at zero) and the creditable tax after
ss. 20(11), 20(12) and 126(7), in Canadian cents. Both amounts must
already reflect sourcing, recoverable withholding and any treaty relief.
The regular return supplies the worldwide denominator and taxes before
foreign credits. The rows replace its two scalar US fields.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

structure CountryTax where
  income : ℕ
  paid : ℕ

namespace CountryTax

variable (r : Rates) (x : Return) (c : CountryTax)

def federal : ℕ :=
  credit (x.otherwise r r.federal) (x.taxable r) c.income c.paid

def bc : ℕ :=
  credit (x.otherwise r r.province) (x.taxable r) c.income (c.paid - c.federal r x)

/-- A US-only return gets the two credits it got before. -/
theorem us_only :
    let us : CountryTax := ⟨x.foreign, x.foreignTax⟩
    us.federal r x = x.federalCredit r ∧ us.bc r x = x.provincialCredit r := by
  exact ⟨rfl, rfl⟩

theorem no_double_use : c.federal r x + c.bc r x ≤ c.paid := by
  have hf : c.federal r x ≤ c.paid := (credit_le _ _ _ _).1
  have hb : c.bc r x ≤ c.paid - c.federal r x := (credit_le _ _ _ _).1
  omega

variable (countries : List CountryTax)

/-- Credits for all countries, in federal then provincial order. -/
def credits : ℕ × ℕ :=
  ((countries.map (federal r x)).sum, (countries.map (bc r x)).sum)

/-- Neither level uses room from domestic income. -/
theorem domestic_protected (home : ℕ)
    (fits : home + (countries.map income).sum ≤ x.taxable r) :
    (credits r x countries).1 + share (x.otherwise r r.federal) home (x.taxable r) ≤
      x.otherwise r r.federal ∧
    (credits r x countries).2 + share (x.otherwise r r.province) home (x.taxable r) ≤
      x.otherwise r r.province :=
  ⟨sum_credit_le _ _ home income paid countries fits,
   sum_credit_le _ _ home income (fun row => row.paid - row.federal r x) countries fits⟩

/-- Pooling US and third-country income would weakly raise the federal
credit. Check the separate limits before combining the results. -/
theorem pooling_bound (fits : (countries.map income).sum ≤ x.taxable r) :
    (credits r x countries).1 ≤
      federal r x ⟨(countries.map income).sum, (countries.map paid).sum⟩ := by
  change (countries.map (federal r x)).sum ≤ _
  induction countries with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons] at fits ⊢
    exact (Nat.add_le_add_left (ih (by omega)) _).trans (credit_split_le fits)

/-- At $50,000 of interest the federal and BC taxes otherwise payable are
$4,696.72 and $2,059.90. Two countries each account for 2% of the income.
Only one withheld $150. Its two limits leave $14.88 uncredited. Pooling
would wrongly give a federal credit for all $150. -/
example :
    let t : Return := { income := { interest := 50_000_00 } }
    t.otherwise rates2026 rates2026.federal = 4_696_72 ∧
    t.otherwise rates2026 rates2026.province = 2_059_90 ∧
    credits rates2026 t [⟨1_000_00, 150_00⟩, ⟨1_000_00, 0⟩] = (93_93, 41_19) ∧
    credits rates2026 t [⟨2_000_00, 150_00⟩] = (150_00, 0) := by decide

end CountryTax
end Merrillfront.Law.Canada
