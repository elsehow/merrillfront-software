module

public import Merrillfront.Program.Proof.Note
public import Merrillfront.Law.Engine.Returned.Enacted

/-! # A year's figures are the page's

Whatever `figures.rs` returns for a year is `indexed`, at the prices the household has seen: what is enacted (`Enacted.us_`, `Enacted.canada_`), grown. -/

@[expose] public section

namespace Domain.Tax.Proof
open Aeneas.Std Merrillfront.Law Merrillfront.Law.RustTaxes.Returned household

variable {f : Facts} {g : household.Facts} {r : household.Household} {h : Household}

/-- A price the Rust reads is that of the page's market at the end of the year. -/
theorem price_is {year : U32} {x : Usize} {n : U128} (is : Is f r h) (told : Told g f) (run : law.price r g year x = .ok n) :
    f.first ≤ year.val ∧ (Facts.prices h year.val).sell (asset x.val) = price n := by
  revert run; unfold law.price; back'; rintro ⟨i, hi, _, rfl, y, hy, run⟩
  rw [size] at hy
  have now := (is.years i.val).prices
  rw [hy, Option.getD_some, told.first, show g.first.val + i.val = year.val by omega] at now
  refine ⟨by rw [told.first]; omega, ?_⟩
  unfold Facts.prices
  revert now run; generalize (h.history.filter (·.month / 12 = year.val)).getLast? = last
  cases y.prices <;> back <;> intro run now <;> cases now
  · exact is.sell _ _ run
  · exact ‹Prices _ _› _ _ run

namespace Figures
open Merrillfront.Law.Canada (atRate scheduleAt)
open Currency (nearest_ at_rate schedule_at part_at payroll_at canada_at)

variable {grown bc n : U128} {year : U32}

/-- Growth, in millionths. -/
def growing (n : U128) : ℚ := n.val / 1000000

/-! ## What is enacted, grown -/

theorem schedules_ {x y : taxes.us.rates.PerFiling taxes.schedule.Schedule} (run : figures.schedules x grown = .ok y) (f : US.Filing) :
    RustTaxes.perFiling RustTaxes.schedule y f = scheduleAt (growing grown) (RustTaxes.perFiling RustTaxes.schedule x f) := by
  revert run; unfold figures.schedules figures.ONE; back; rintro ⟨a, ha, b, hb, c, hc, rfl⟩; cases f <;> [exact schedule_at ha; exact schedule_at hb; exact schedule_at hc]

theorem amounts_ {x y : taxes.us.rates.PerFiling U128} (run : figures.amounts x grown = .ok y) (f : US.Filing) :
    RustTaxes.perFiling (·.val) y f = atRate (growing grown) (RustTaxes.perFiling (·.val) x f) := by
  revert run; unfold figures.amounts figures.ONE; back; rintro ⟨a, ha, b, hb, c, hc, rfl⟩; cases f <;> [exact at_rate ha; exact at_rate hb; exact at_rate hc]

theorem exemption_ {x y : taxes.us.rates.Exemption} (run : figures.exemption x grown = .ok y) :
    RustTaxes.exemption y = ⟨atRate (growing grown) x.amount.val, atRate (growing grown) x.phase_out_from.val⟩ := by
  revert run; unfold figures.exemption figures.ONE; back; rintro ⟨a, ha, b, hb, rfl⟩; exact (US.Exemption.mk.injEq ..).mpr ⟨at_rate ha, at_rate hb⟩

theorem american_ {y o : taxes.us.rates.Figures} (run : figures.american y grown year = .ok o) :
    RustTaxes.figures o = (american (growing grown) (RustTaxes.figures y)).inForce ⟨year.val⟩ := by
  revert run; unfold figures.american; back'
  rintro ⟨_, h₁, _, h₂, _, h₃, _, h₄, senior, h₅, _, a, _, b, _, c, _, h₈, rfl⟩
  have : US.Rates.inForce ⟨year.val⟩ (american (growing grown) (RustTaxes.figures y)) = { american (growing grown) (RustTaxes.figures y) with senior := senior.val } := by
    unfold US.Rates.inForce US.seniorThrough; split <;> simp [american, RustTaxes.figures] <;> grind
  rw [this]
  exact Enacted.rates_ext (schedules_ h₁) (schedules_ h₂) (amounts_ h₃) (amounts_ h₄) rfl (fun f => by cases f <;> [exact exemption_ a; exact exemption_ b; exact exemption_ c]) rfl
    (schedules_ h₈)

theorem part_ {p q : taxes.canada.income_tax.Part} (run : figures.part p grown = .ok q) :
    RustTaxes.part q = { (RustTaxes.part p).at (growing grown) with pension := p.pension.val, giftFirst := p.gift_first.val } := by
  revert run; unfold figures.part figures.ONE; back; rintro ⟨_, h, rfl⟩
  rw [show growing grown = grown.val / (1000000#u128).val from rfl, ← part_at h]; rfl

theorem canadian_ {r o : taxes.canada.income_tax.Rates} (run : figures.canadian r grown bc = .ok o) :
    RustTaxes.canadaRates o = canadian (growing grown) (growing bc) (RustTaxes.canadaRates r) := by
  revert run; unfold figures.canadian figures.ONE; back
  rintro ⟨sum, hs, ceiling, hc, _, h₁, _, federal, _, province, _, less, pay, h, _, h₂, _, h₃, rfl⟩
  have h := payroll_at h
  have contributory := less.trans (congrArg (· - r.payroll.exemption.val) ((at_rate hc).trans (congrArg _ hs)))
  refine (Canada.Rates.mk.injEq ..).mpr ⟨at_rate h₁, part_ federal, part_ province, ?_, at_rate h₂, at_rate h₃, rfl⟩
  exact (Canada.Payroll.mk.injEq ..).mpr ⟨rfl, contributory, congrArg (·.additional) h, congrArg (·.insurable) h, congrArg (·.base) h, congrArg (·.first) h,
    congrArg (·.second) h, congrArg (·.ei) h⟩

/-! ## The year's prices -/

section Prices
variable (is : Is f r h) (told : Told g f)
include is told

/-- What living costs in a country, in its own currency. -/
def cost (h : Household) (c : household.Country) (year : ℕ) : ℚ :=
  let price := fun x => (Facts.prices h year).sell (asset x)
  match c with
  | .Us => price 2
  | .Canada => price 3 / price 1

/-- What Rust says costs have grown, they have. -/
theorem growth_ {c : household.Country} {set year : U32} (run : figures.growth r g c set year = .ok n) :
    growing n = growth (cost h c) set.val year.val := by
  have at_ {year : U32} {x : Usize} {n : U128} (run : law.price r g year x = .ok n) : (Facts.prices h year.val).sell (asset x.val) = price n := (price_is is told run).2
  have whole : (10 : ℚ) ^ 12 ≠ 0 := by norm_num
  revert run; unfold figures.growth growth figures.ONE; back'
  rintro (⟨le, rfl⟩ | ⟨lt, now, before, ends, i, hi, run⟩)
  · simp [growing, le]
  · rw [ite_eq_right lt, growing, nearest_ run, hi]; congr 3
    revert ends; unfold cost; cases c <;> back'
    · rintro ⟨a, ha, b, hb, rfl, rfl⟩
      have ha := at_ ha; have hb := at_ hb; rw [figures.US_PRICES] at ha hb
      change _ = (Facts.prices h year.val).sell (asset 2) / (Facts.prices h set.val).sell (asset 2) * 1000000
      erw [ha, hb]; rw [price, price, div_div_div_cancel_right₀ whole]; push_cast; ring
    · rintro ⟨a, ha, b, hb, _, e₁, c, hc, d, hd, _, e₂, rfl, rfl⟩
      have ha := at_ ha; have hb := at_ hb; have hc := at_ hc; have hd := at_ hd; rw [figures.CANADIAN_PRICES] at ha hc; rw [LOONIE] at hb hd
      change _ = (Facts.prices h year.val).sell (asset 3) / (Facts.prices h year.val).sell (asset 1) / ((Facts.prices h set.val).sell (asset 3) / (Facts.prices h set.val).sell (asset 1)) * 1000000
      erw [ha, hb, hc, hd]; rw [price, price, price, price, div_div_div_cancel_right₀ whole, div_div_div_cancel_right₀ whole, div_div_div_eq, e₁, e₂]; push_cast; ring

/-- **Whatever Rust returns for a year's figures are the page's.** -/
theorem figures_is {year : U32} {o : taxes.us.rates.Figures × taxes.canada.income_tax.Rates} (run : figures.figures r g year = .ok o) :
    f.figures h year.val = ⟨RustTaxes.figures o.1, RustTaxes.canadaRates o.2⟩ := by
  revert run; unfold figures.figures; back'
  rintro ⟨us, hu, canada, hc, bc, hb, _, enacted, rates, hr, _, enacted', _, ha, p, hp, _, at_, rfl⟩
  rw [Facts.figures, told.loonie, told.usPrices, told.canadaPrices, american_ ha, canada_at at_, canadian_ hr, Enacted.us_ enacted', Enacted.canada_ enacted,
    growth_ is told hu, growth_ is told hc, growth_ is told hb]
  have loonie : (Facts.prices h year.val).sell (asset 1) = p.val / SCALE.val := by
    have := (price_is is told hp).2; rw [LOONIE] at this; rw [SCALE]; exact this.trans (by rw [price]; norm_num)
  rw [← loonie, taxes.enacted.LAST, figures.FROZEN]; rfl
end Prices

end Figures
end Domain.Tax.Proof
