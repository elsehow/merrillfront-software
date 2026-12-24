module

public import Merrillfront.Simulator.Ledger.RealYearExample

/-!
# A household from October to March, through the real tax calculation

Invented figures: the household of `Ledger/RealWinterExample.lean`, whose months the ledger runs there. Ada is
paid $3,650.00 US on the 15th of each month of 2028 and early 2029, $150.00 of it withheld toward Canada; on
September 12, 2028 she sold at the long-term gain of `RealYearExample.sale`, $30,000.00 US ($41,095.89
Canadian); she carries in a short-term loss of $2,000.00 US; Canada taxed 2027 at $5,000.00 US, the base of
2028's instalments, three of them demanded by October. She and Ben spend $2,000.00 a month.

Each month's household is written out by its fields (`H`), and the forecast's engine is evaluated only on
account years written out (`figs27` to `figs29`), once each: 2027, 2028 after eleven pays, after twelve, and as
March reads it on what 2028 carried out, and 2029 after two pays. The step reads the engine nowhere else
(`before_eq`, `open_eq`, `estimates_eq`), so each month of `step` is evaluated on a table of those assessments
(`table`) and gives the next month's household (`step_eq`):

* December demands Canada's last instalment of 2028, $1,250.00 (`dues`);
* February assesses 2028 at $13,169.15 US of Canadian tax (`V28`);
* March demands Canada's first instalment of 2029, $98.26, held down by the year's estimate.

The years the ledger's engine is asked for fit its bounds (`fitted`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.RealWinterExample

open Merrillfront Merrillfront.Law Merrillfront.Law.Engine Merrillfront.Law.RustTaxes Merrillfront.Cast
open Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.AccountReturn
  Merrillfront.Simulator.Ledger.HouseholdYear Merrillfront.Simulator.Ledger.RealEngine
  Merrillfront.Simulator.Ledger.ForecastTax Merrillfront.Simulator.Ledger.RealPair
  Merrillfront.Simulator.Ledger.RealClose Merrillfront.Simulator.Ledger.RealCloseExample
  Merrillfront.Simulator.Ledger.RealYearExample Merrillfront.HouseholdExamples
open Merrillfront.Monthly Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.TieState Merrillfront.Simulator.Ledger.TieMonth
  Merrillfront.Simulator.Ledger.TieAny Merrillfront.Simulator.Ledger.Lots Merrillfront.RustBooks
open Merrillfront.Simulator.Ledger.TieExamples (spec identical)

/-! ## 1. The household, month by month -/

/-- The run of `RealYearExample`, Ada born on March 2: its month 9 is October 2028. -/
abbrev win : Run Country Person ℕ 2 Item := RealYearExample.run false

/-- The 15th of the run's month `n`. -/
def day (n : ℕ) : Date :=
  ⟨2028 + n / 12, n % 12 + 1, 15, by omega, by unfold daysIn; split_ifs <;> omega⟩

/-- Ada's pay of the run's month `n`: $3,650.00, $150.00 of it withheld toward Canada. -/
def pay (n : ℕ) : Pay Country Person (Fin 2) Item :=
  { person := .ada, date := day n, account := 0, amount := 3_650_00, item := .wages false false,
    withheld := [(.canada, 150_00)] }

/-- Ada's sale of September 12, 2028, at `RealYearExample.sale`'s gain. -/
def sold : Books.Sold Country (Fin 2) := { RealYearExample.sale with date := Date.mk 2028 9 12 }

abbrev House := Household Country Person (Fin 2) ℕ Wrapper Status Item CarryN

/-- The ledger's place of each country. -/
def country : Country → Fin 2 | .us => 0 | .canada => 1

/-- The forecast's engine, of the run at the law of 2026 continued. -/
abbrev eng : Assess Country Person (Fin 2) ℕ Wrapper Status Item CarryN Unit Rates := assessOf win law country

/-- What the opening states of the years before: $5,000.00 US of Canadian tax for 2027, none of it withheld,
the base of 2028's instalments, and nothing else. -/
def stated (j : Country) (Y : TaxYear) : Option Assessment :=
  if Y.year < 2028 then some (if j = .canada ∧ Y.year = 2027 then ⟨5_000_00, 0, 5_000_00⟩ else ⟨0, 0, 0⟩) else none

/-- The month `i` months after October 2028. -/
def mo (i : ℕ) : Month := ⟨24345 + i⟩

def out (i : ℕ) : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item :=
  { quote := fun _ _ => 0, events := [], pays := [pay (9 + i)] }

/-- What the household does in the month: $2,000.00 of flexible spending from the taxable account. -/
def act (i : ℕ) : Action Country (Fin 2) ℕ Unit :=
  { date := day (9 + i), flexible := 2_000_00, funding := ⟨[0], by simp⟩, refundTo := 0, feeFrom := 0,
    elections := () }

def yearOf (Y : ℕ) (a : AccountOwner) : AccountYear :=
  ⟨Y, [a, ben], none, fx, books.postings.RATE.val, canadaRates ca2026⟩

/-- What the opening carries: Ada's short-term loss of $2,000.00 US and her tax owing to Canada of 2027, $5,000.00. -/
def opened : CarryN := (((2_000_00, 0, 0), (0, 0, 0)), (5_000_00, 0))

/-- Ada's 2028 after `n` pays. -/
def ada28 (n : ℕ) : AccountOwner :=
  { ada false with wages := (n * 3_650_00, n * 5_000_00), withheld := n * 150_00, owing := 5_000_00 }

/-! ## 2. The engine, year by year -/

/-- Ada's 2027, of which the run has no record: nothing but what the opening carries. -/
def ada27 : AccountOwner := { ada28 0 with usLong := 0, canadaGain := 0, sales := [] }
/-- Ada's 2029 after January's and February's pays, in the prices of 2028. -/
def ada29 : AccountOwner := { ada27 with wages := (7_156_86, 9_803_92), withheld := 294_12, shortLoss := 0, owing := 8_040_33 }
/-- Ada's 2028 as March would read it, on what the year carried out. -/
def ada28m : AccountOwner := { ada28 12 with shortLoss := 0, owing := 8_201_14 }

/-- 2027 as the engine reads it: no tax, the loss carried on. The household's assessments of 2027 are the
opening's. -/
def V27 : Assessed Country CarryN := ⟨fun _ => ⟨0, 0, 0⟩, (((2_000_00, 0, 0), (0, 0, 0)), (0, 0))⟩

/-- 2028 as December begins, after eleven pays: Canada's tax so far. -/
def V28o : Assessed Country CarryN :=
  ⟨fun | .us => ⟨0, 0, 0⟩ | .canada => ⟨11_920_55, 0, 7_379_21⟩, (((0, 0, 0), (0, 0, 0)), (7_379_21, 0))⟩

/-- **2028 assessed**: $13,169.15 US of Canadian tax, the loss used, $8,201.14 the base of 2029's instalments. -/
def V28 : Assessed Country CarryN :=
  ⟨fun | .us => ⟨0, 0, 0⟩ | .canada => ⟨13_169_15, 0, 8_201_14⟩, (((0, 0, 0), (0, 0, 0)), (8_201_14, 0))⟩

/-- 2029 as March begins, after two pays, in dollars of 2029. -/
def V29 : Assessed Country CarryN :=
  ⟨fun | .us => ⟨0, 0, 0⟩ | .canada => ⟨398_26, 0, 0⟩, (((0, 0, 0), (0, 0, 0)), (0, 0))⟩

set_option maxRecDepth 100000 in
theorem figs27 : figuresOf law (yearOf 2027 ada27) = (0, 0, 0, 0, 0) ∧
    keptBy law (yearOf 2027 ada27) = [(0, 2_000_00, 0, 0), (0, 0, 0, 0)] := by decide +kernel

set_option maxRecDepth 100000 in
theorem figs28o : figuresOf law (yearOf 2028 (ada28 11)) = (0, 11_920_55, 4_038_40, 0, 7_379_21) ∧
    keptBy law (yearOf 2028 (ada28 11)) = [(7_379_21, 0, 0, 0), (0, 0, 0, 0)] := by decide +kernel

set_option maxRecDepth 100000 in
theorem figs28 : figuresOf law (yearOf 2028 (ada28 12)) = (0, 13_169_15, 4_230_00, 0, 8_201_14) ∧
    keptBy law (yearOf 2028 (ada28 12)) = [(8_201_14, 0, 0, 0), (0, 0, 0, 0)] := by decide +kernel

set_option maxRecDepth 100000 in
theorem figs28m : figuresOf law (yearOf 2028 ada28m) = (0, 13_169_15, 4_230_00, 0, 8_201_14) ∧
    keptBy law (yearOf 2028 ada28m) = [(8_201_14, 0, 0, 0), (0, 0, 0, 0)] := by decide +kernel

set_option maxRecDepth 100000 in
theorem figs29 : figuresOf law (yearOf 2029 ada29) = (0, 390_45, 0, 0, 0) ∧
    keptBy law (yearOf 2029 ada29) = [(0, 0, 0, 0), (0, 0, 0, 0)] := by decide +kernel
/-- A year's assessment by the engine, from the year written out and its figures. -/
theorem eng_eq {h : House} {Y : TaxYear} {a : AccountOwner} {F : ℤ × ℤ × ℤ × ℕ × ℕ} {K : List (ℕ × ℕ × ℕ × ℕ)}
    {V : Assessed Country CarryN} (hy : householdYear win h Y = some (yearOf Y.year a))
    (figs : figuresOf law (yearOf Y.year a) = F ∧ keptBy law (yearOf Y.year a) = K)
    (tax : ∀ j, forecastTax F (win.level Y) (country j) = some (V.tax j))
    (car : (taxOf F K (win.level Y)).map (fun T => (T.banks, T.owing)) = some V.carried)
    (L : Laws Country Person Wrapper Status Rates Y) (el : Unit) : eng Y L h el = V := by
  show assessOf win law country Y L h el = V
  unfold assessOf
  rw [hy]
  simp only [figs.1, figs.2, tax]
  cases hT : taxOf F K (win.level Y) with
  | none => rw [hT] at car; cases car
  | some T =>
    rw [hT] at car
    simp only [Option.map_some, Option.some.injEq] at car
    simp only [Option.getD_some, car]

/-- The household's year is one written out, when its two owners' are. -/
theorem year_of {h : House} {Y : TaxYear} {a : AccountOwner} (h0 : ownerH win h Y 0 = some a)
    (h1 : ownerH win h Y 1 = some ben) : householdYear win h Y = some (yearOf Y.year a) := by
  unfold householdYear
  rw [h0, h1]
  rfl

/-! ## 3. A year written out fits -/

/-- **A Rust year that reads as one written out is within the engine's bounds**, of any return with the
run's dates (as `RealYearExample.bounds`, for Ada's year `a`): no one dead, and either no sale of hers or the
one of `RealCloseExample.ada`. -/
theorem bounds_of {h : House} {Y : TaxYear} {a : AccountOwner} (r : books.ledger.Return)
    (y : books.taxes.account.Year) (alive : ∀ k, diedOf win h Y k = none)
    (sold : a.sales = [] ∨ a.sales = (ada false).sales)
    (small : a.wages.2 ≤ big ∧ a.interest.2 ≤ big ∧ a.dividends.2 ≤ big ∧ a.canadaLoss ≤ big ∧
      a.usShort.natAbs ≤ big ∧ a.usLong.natAbs ≤ big ∧ a.canadaGain.natAbs ≤ big)
    (hb : r.born = win.calendar.born)
    (hd : ∀ k : Fin 2, r.died.val[k.val]'(by simpa using k.isLt) = diedOf win h Y k)
    (hy : books.ledger.account_year r = .ok (.Ok y)) (hr : yearRead ca2026 y = yearOf Y.year a) :
    YearFits ca2026 (Bridge.year y) ∧ RowsFit (Bridge.year y) := by
  have k := account_year_keeps r
  rw [hy, WP.spec_ok] at k
  have dates := k y rfl
  have own := congrArg AccountYear.owners hr
  obtain ⟨o0, o1, ho⟩ : ∃ o0 o1, y.owners.val = [o0, o1] := by
    refine List.length_eq_two.mp ?_
    have := congrArg List.length own
    simpa [yearRead, accountYear, Bridge.year, Bridge.vmap_val, yearOf] using this
  have own' : ownerRead o0 = a ∧ ownerRead o1 = ben := by
    simpa [yearRead, accountYear, Bridge.year, Bridge.vmap_val, ho, yearOf, ownerRead] using own
  have born : ∀ o ∈ y.owners.val, dateValid (Bridge.date o.born) ∧ o.died = none := by
    intro o m
    obtain ⟨b, d⟩ := dates o m
    rw [hb] at b
    constructor
    · have all : ∀ x ∈ win.calendar.born.val, dateValid (Bridge.date x) := by decide +kernel
      exact all _ b
    · obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp d
      rw [← e]
      exact (hd ⟨k, by simpa using hk⟩).trans (alive _)
  have sales : ∀ o ∈ y.owners.val, ∀ w, ownerRead o = w → w.sales = [] ∨ w.sales = (ada false).sales →
      (∀ s ∈ (Bridge.owner o).sales.val, RowOk s) ∧ rowsSize (Bridge.owner o) ≤ 9_000_000 := by
    intro o _ w e hs
    have hm : (Bridge.owner o).sales.val.map disposition = w.sales := by rw [← e]; rfl
    rcases hs with hs | hs
    · rw [hs] at hm
      have := List.map_eq_nil_iff.mp hm
      simp [this, rowsSize]
    · rw [hs] at hm
      obtain ⟨s, l, h1, hs2, h3⟩ := List.map_eq_cons_iff.mp hm
      have hs1 : (Bridge.owner o).sales.val = [s] := by rw [h1, List.map_eq_nil_iff.mp h3]
      simp only [disposition, StockSales.Disposition.mk.injEq, Option.map_eq_none_iff] at hs2
      obtain ⟨a, b, c, d, -, f⟩ := hs2
      rw [rowsSize, hs1]
      simp [RowOk, rowSize, a, b, c, d, f]
  have hfx : y.fx.val = fx := congrArg AccountYear.fx hr
  have hper : y.per.val = books.postings.RATE.val := congrArg AccountYear.per hr
  have rate_eq : books.postings.RATE.val = 10 ^ 12 := by decide +kernel
  have m0 : o0 ∈ y.owners.val := by simp [ho]
  have m1 : o1 ∈ y.owners.val := by simp [ho]
  have s0 := sales o0 m0 _ own'.1 sold
  have s1 := sales o1 m1 _ own'.2 (.inl rfl)
  have os : (Bridge.year y).owners.val = [Bridge.owner o0, Bridge.owner o1] := by
    simp [Bridge.year, Bridge.vmap_val, ho]
  refine ⟨⟨by simp [alloc.vec.Vec.length, os], ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [os]
    intro o m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact owner_fits own'.1 small (born o0 m0).1 (born o0 m0).2
    · exact owner_fits own'.2 (by decide +kernel) (born o1 m1).1 (born o1 m1).2
  · show 0 < y.fx.val ∧ y.fx.val ≤ 2 ^ 64
    rw [hfx]; decide
  · show 0 < y.per.val ∧ y.per.val ≤ 2 ^ 64
    rw [hper, rate_eq]; decide
  · show AtFits y.fx.val ca2026
    rw [hfx]
    unfold AtFits PartFits fitsAt
    rw [show U128.max = 2 ^ 128 - 1 by scalar_tac]
    decide +kernel
  · rw [os]
    intro o m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact s0.1
    · exact s1.1
  · rw [os, sales_bound_val]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := s0.2
    have := s1.2
    omega

/-- **The household's year fits** (`RealPair.YearFit`), when it is a year written out whose input is small
and whose figures are the ledger's. -/
theorem fit_of {h : House} {Y : TaxYear} {a : AccountOwner} {F : ℤ × ℤ × ℤ × ℕ × ℕ}
    (hy : householdYear win h Y = some (yearOf Y.year a)) (figs : figuresOf law (yearOf Y.year a) = F)
    (few : ∀ k : Fin 2, (rowsH win h Y 0 k).length + (rowsH win h Y 1 k).length ≤ 1)
    (alive : ∀ k, diedOf win h Y k = none) (sold : a.sales = [] ∨ a.sales = (ada false).sales)
    (bounded : a.wages.2 ≤ big ∧ a.interest.2 ≤ big ∧ a.dividends.2 ≤ big ∧ a.canadaLoss ≤ big ∧
      a.usShort.natAbs ≤ big ∧ a.usLong.natAbs ≤ big ∧ a.canadaGain.natAbs ≤ big)
    (bases : F.2.2.2.1 < 2 ^ 63 ∧ F.2.2.2.2 < 2 ^ 63) (tax : ∀ k, (forecastTax F (win.level Y) k).isSome)
    (small : ((yearOf Y.year a).toInput (figures us2026)).Small) : YearFit win law h Y := by
  refine ⟨fun k hk => le_trans (few ⟨k, hk⟩) (by scalar_tac), fun Yh hYh => ?_⟩
  rw [hy] at hYh
  obtain rfl := Option.some.inj hYh
  rw [figs]
  refine ⟨bases.1, bases.2, tax, fun Y' al => ?_⟩
  obtain rfl := alike_eq al (by
    intro o m
    simp only [yearOf, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rcases sold with e | e <;> rw [e] <;> decide
    · decide)
  exact ⟨small, fun r y hb hd hy' hr => bounds_of r y alive sold bounded hb hd hy' hr⟩

/-! ## 4. The household, at the start of each month -/

/-- The month's fresh dues: Canada's last instalment of 2028, in January the US's of 2028, of nothing, and in
March Canada's first of 2029. -/
def dues : ℕ → List (TaxDue Country)
  | 2 => [⟨.canada, ⟨2028⟩, Date.mk 2028 12 15, false, 1_250_00⟩]
  | 3 => [⟨.us, ⟨2028⟩, Date.mk 2029 1 15, false, 0⟩]
  | 5 => [⟨.canada, ⟨2029⟩, Date.mk 2029 3 15, false, 98_26⟩]
  | _ => []

/-- What was demanded before the month: Canada's first three instalments of 2028, and the months' dues. -/
def demanded (i : ℕ) : List (TaxDue Country) :=
  [⟨.canada, ⟨2028⟩, Date.mk 2028 3 15, false, 1_250_00⟩, ⟨.canada, ⟨2028⟩, Date.mk 2028 6 15, false, 1_250_00⟩,
    ⟨.canada, ⟨2028⟩, Date.mk 2028 9 15, false, 1_250_00⟩] ++ (List.range i).flatMap dues

/-- The taxable account's cash as the month begins: each month leaves $1,500.00 less its dues. -/
def cash : ℕ → ℕ
  | 0 => 1_000_00 | 1 => 2_500_00 | 2 => 4_000_00 | 3 => 4_250_00 | 4 => 5_750_00 | 5 => 7_250_00 | _ => 8_651_74

/-- A withdrawal from the joint taxable account, of `worth` before it, is each spouse's in halves. -/
def halves (i amount worth : ℕ) : List (Payment Person (Fin 2) Item) :=
  [⟨.ada, day (9 + i), 0, amount / 2, .withdrawn worth⟩, ⟨.ben, day (9 + i), 0, amount / 2, .withdrawn worth⟩]

/-- What the month `mo i` pays out: its dues, if any, then the spending. -/
def spent : ℕ → List (Payment Person (Fin 2) Item)
  | 0 => halves 0 2_000_00 4_500_00
  | 1 => halves 1 2_000_00 6_000_00
  | 2 => halves 2 1_250_00 7_500_00 ++ halves 2 2_000_00 6_250_00
  | 3 => halves 3 2_000_00 7_750_00
  | 4 => halves 4 2_000_00 9_250_00
  | _ => halves 5 98_26 10_750_00 ++ halves 5 2_000_00 10_651_74

/-- What is assessed as the month begins: from March, 2028 too. -/
def assessed (i : ℕ) : Country → TaxYear → Option Assessment :=
  if i < 5 then stated else fun j Y => if Y = ⟨2028⟩ then some (V28.tax j) else stated j Y

/-- **The household at the start of the month `mo i`**, in its records. -/
def H (i : ℕ) : House :=
  { TieExamples.house (cash i) 0 with
    paid := ((List.range 9).map fun n => (pay n).payment) ++
      (List.range i).flatMap fun n => (pay (9 + n)).payment :: spent n
    withheld := (List.range (9 + i)).flatMap fun n => (pay n).withholdings
    register := { Books.Register.empty with
      realized := fun j p => if p = .ada then [⟨sold.date, 0, sold.gain j⟩] else []
      sold := fun p => if p = .ada then [sold] else [] }
    assessed := assessed i
    demanded := demanded i
    carried := if i < 5 then opened else V28.carried }

theorem cash_of (i : ℕ) : (H i).books.holdings.cash 0 = cash i := by
  show (TieExamples.openBooks (cash i) 0).holdings.cash 0 = _
  rw [(TieExamples.open_fields _ _).2.2.1]
  rfl

/-- What the engine assesses in the months that ask it. -/
def table (i : ℕ) : Assess Country Person (Fin 2) ℕ Wrapper Status Item CarryN Unit Rates := fun Y _ _ _ =>
  if Y.year = 2027 then V27 else if Y.year = 2029 then V29 else if i = 2 then V28o else V28

theorem year27 (i : Fin 3) : householdYear win (H i) ⟨2027⟩ = some (yearOf 2027 ada27) :=
  year_of (by revert i; decide +kernel) (by revert i; decide +kernel)
theorem year28o : householdYear win (H 2) ⟨2028⟩ = some (yearOf 2028 (ada28 11)) :=
  year_of (by decide +kernel) (by decide +kernel)
theorem year28 (i : Fin 2) : householdYear win (H (3 + i)) ⟨2028⟩ = some (yearOf 2028 (ada28 12)) :=
  year_of (by revert i; decide +kernel) (by revert i; decide +kernel)
theorem year28m : householdYear win (H 5) ⟨2028⟩ = some (yearOf 2028 ada28m) :=
  year_of (by decide +kernel) (by decide +kernel)
theorem year29 : householdYear win (H 5) ⟨2029⟩ = some (yearOf 2029 ada29) :=
  year_of (by decide +kernel) (by decide +kernel)

/-- The figures' tax and what they carry on are the assessment `V`, at the year's price level. -/
abbrev Gives (F : ℤ × ℤ × ℤ × ℕ × ℕ) (K : List (ℕ × ℕ × ℕ × ℕ)) (Y : TaxYear) (V : Assessed Country CarryN) : Prop :=
  (∀ j, forecastTax F (win.level Y) (country j) = some (V.tax j)) ∧
    (taxOf F K (win.level Y)).map (fun T => (T.banks, T.owing)) = some V.carried

theorem gives27 : Gives (0, 0, 0, 0, 0) [(0, 2_000_00, 0, 0), (0, 0, 0, 0)] ⟨2027⟩ V27 := by decide +kernel
theorem gives28o : Gives (0, 11_920_55, 4_038_40, 0, 7_379_21) [(7_379_21, 0, 0, 0), (0, 0, 0, 0)] ⟨2028⟩ V28o := by
  decide +kernel
theorem gives28 : Gives (0, 13_169_15, 4_230_00, 0, 8_201_14) [(8_201_14, 0, 0, 0), (0, 0, 0, 0)] ⟨2028⟩ V28 := by
  decide +kernel
theorem gives29 : Gives (0, 390_45, 0, 0, 0) [(0, 0, 0, 0), (0, 0, 0, 0)] ⟨2029⟩ V29 := by decide +kernel

/-- **The year before, as each month reads the engine's assessment of it.** -/
theorem before_eq (i : Fin 6) (L : Laws Country Person Wrapper Status Rates (mo i).taxYear.before) (el : Unit) :
    eng (mo i).taxYear.before L (H i) el = table i (mo i).taxYear.before L (H i) el := by
  fin_cases i
  · exact eng_eq (year27 0) figs27 gives27.1 gives27.2 L el
  · exact eng_eq (year27 1) figs27 gives27.1 gives27.2 L el
  · exact eng_eq (year27 2) figs27 gives27.1 gives27.2 L el
  · exact eng_eq (year28 0) figs28 gives28.1 gives28.2 L el
  · exact eng_eq (year28 1) figs28 gives28.1 gives28.2 L el
  · exact eng_eq year28m figs28m gives28.1 gives28.2 L el

/-- **The open year, in the months that estimate it.** -/
theorem open_eq (i : Fin 6) (f : i = 2 ∨ i = 5) (L : Laws Country Person Wrapper Status Rates (mo i).taxYear) (el : Unit) :
    eng (mo i).taxYear L (H i) el = table i (mo i).taxYear L (H i) el := by
  rcases f with rfl | rfl
  · exact eng_eq year28o figs28o gives28o.1 gives28o.2 L el
  · exact eng_eq year29 figs29 gives29.1 gives29.2 L el

/-- **The household's estimates read the engine as its table.** -/
theorem estimates_eq (i : Fin 6) (el : Unit) :
    Household.estimates eng (mo i) (StepExamples.law (mo i).taxYear) (StepExamples.law (mo i).taxYear.before) (H i) el =
      Household.estimates (table i) (mo i) (StepExamples.law (mo i).taxYear) (StepExamples.law (mo i).taxYear.before)
        (H i) el := by
  have idle : ¬ (i = 2 ∨ i = 5) → ∀ j, (StepExamples.law (mo i).taxYear j).paying.fallsIn (mo i).taxYear (mo i) = false := by
    revert i; decide +kernel
  funext j Y
  unfold Household.estimates Household.estimate
  rw [before_eq i]
  by_cases f : i = 2 ∨ i = 5
  · rw [open_eq i f]
  · simp only [idle f j, Bool.false_eq_true, ↓reduceIte]

/-- **The month's fresh dues.** -/
theorem dues_eq (i : Fin 6) : freshDues eng (mo i) (StepExamples.law (mo i).taxYear)
    (StepExamples.law (mo i).taxYear.before) (H i) (act i) (out i) = dues i := by
  have e : freshDues eng (mo i) (StepExamples.law (mo i).taxYear) (StepExamples.law (mo i).taxYear.before) (H i)
      (act i) (out i) = freshDues (table i) (mo i) (StepExamples.law (mo i).taxYear)
        (StepExamples.law (mo i).taxYear.before) (H i) (act i) (out i) := by
    unfold freshDues knownIn assessedIn
    rw [estimates_eq, before_eq]
  rw [e]
  clear e
  revert i
  decide +kernel

/-- Two households with the same fields are the same. -/
theorem house_ext {g h : House} (facts : g.facts = h.facts) (heirs : g.heirs = h.heirs) (books : g.books = h.books)
    (register : g.register = h.register) (plan : g.plan = h.plan) (paid : g.paid = h.paid)
    (carried : g.carried = h.carried) (assessed : g.assessed = h.assessed) (demanded : g.demanded = h.demanded)
    (owed : g.owed = h.owed) (withheld : g.withheld = h.withheld) : g = h := by
  cases g; cases h
  subst facts heirs books register plan paid carried assessed demanded owed withheld
  rfl

/-- The step on what the engine's table assesses. -/
def next (i : ℕ) : House := (Merrillfront.step StepExamples.plans identical (table i) (mo i)
  (StepExamples.law (mo i).taxYear) (StepExamples.law (mo i).taxYear.before) (H i) (act i) (out i)).1

theorem next_books (i : Fin 6) : (next i).books = (H (i + 1)).books := by
  refine books_ext ?_ ?_ ?_
  · have w : (next i).books.holdings.wrapper = (H (i + 1)).books.holdings.wrapper := by
      funext a; revert a; revert i; decide +kernel
    have c : (next i).books.holdings.cash = (H (i + 1)).books.holdings.cash := by
      funext a; revert a; revert i; decide +kernel
    have o : (next i).books.holdings.holding = (H (i + 1)).books.holdings.holding := by
      funext a; fin_cases i <;> fin_cases a <;> rfl
    have l : (next i).books.holdings.lots = (H (i + 1)).books.holdings.lots := by
      funext a; fin_cases i <;> fin_cases a <;> rfl
    generalize (next i).books.holdings = g at *
    generalize (H (i + 1)).books.holdings = h at *
    cases g; cases h
    subst w c o l
    rfl
  · funext j w; fin_cases i <;> rfl
  · fin_cases i <;> rfl

theorem next_register (i : Fin 6) : (next i).register = (H (i + 1)).register := by
  have a : ∀ j, (next i).register.acquisitions j = (H (i + 1)).register.acquisitions j := by
    intro j; fin_cases i <;> cases j <;> rfl
  have l : ∀ j, (next i).register.losses j = (H (i + 1)).register.losses j := by
    intro j; fin_cases i <;> cases j <;> rfl
  have r : ∀ j p, (next i).register.realized j p = (H (i + 1)).register.realized j p := by
    intro j p; fin_cases i <;> cases j <;> cases p <;> rfl
  have s : ∀ p, (next i).register.sold p = (H (i + 1)).register.sold p := by
    intro p; fin_cases i <;> cases p <;> rfl
  generalize (next i).register = g at *
  generalize (H (i + 1)).register = h at *
  cases g; cases h
  obtain rfl := funext a
  obtain rfl := funext l
  obtain rfl := funext fun j => funext (r j)
  obtain rfl := funext s
  rfl

theorem next_assessed (i : Fin 6) : (next i).assessed = (H (i + 1)).assessed := by
  funext j Y
  fin_cases i <;> rfl

/-- **Each month takes the household to the next one's.** -/
theorem step_eq (i : Fin 6) : (Merrillfront.step StepExamples.plans identical eng (mo i)
    (StepExamples.law (mo i).taxYear) (StepExamples.law (mo i).taxYear.before) (H i) (act i) (out i)).1 = H (i + 1) := by
  have e : (Merrillfront.step StepExamples.plans identical eng (mo i) (StepExamples.law (mo i).taxYear)
      (StepExamples.law (mo i).taxYear.before) (H i) (act i) (out i)).1 = next i := by
    unfold next Merrillfront.step
    simp only [estimates_eq, before_eq]
  rw [e]
  have k := Merrillfront.step_household StepExamples.plans identical (table i) (mo i)
    (StepExamples.law (mo i).taxYear) (StepExamples.law (mo i).taxYear.before) (H i) (act i) (out i)
  exact house_ext k.1 k.2.1 (next_books i) (next_register i) k.2.2.1 (by clear k e; revert i; decide +kernel)
    (by clear k e; revert i; decide +kernel) (next_assessed i) (by clear k e; revert i; decide +kernel)
    (by clear k e; revert i; decide +kernel) (by clear k e; revert i; decide +kernel)

/-- The three years the ledger's engine assesses have a small input. -/
theorem small_years {Y : ℕ} {a : AccountOwner} (h : (Y, a) ∈ [(2028, ada28 11), (2028, ada28 12), (2029, ada29)]) :
    ((yearOf Y a).toInput (figures us2026)).Small := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  all_goals exact
    { size := by decide +kernel
      us := by
        intro f
        unfold Input.scheduleSmall
        cases f <;> decide +kernel
      canada := by
        unfold Input.canadaSmall Input.partSmall Input.scheduleSmall Input.fractionSmall
        decide +kernel
      investment := fun _ _ => Nat.zero_le _
      people := by decide +kernel
      payments := by decide +kernel
      sales := by decide +kernel
      year := by decide +kernel
      born := by decide +kernel
      dates := by decide +kernel }

/-- What a month that asks the engine to assess the year `Y` of `H i` is told of it: the year fits, its tax
is within the close's bound, and its gains the tallies'. -/
abbrev Fitted (i : ℕ) (Y : TaxYear) : Prop :=
  YearFit win law (H i) Y ∧
    (∃ Yh, householdYear win (H i) Y = some Yh ∧ Within (figuresOf law Yh) (keptBy law Yh)) ∧
    TieGains.YearFits TieExamples.reading Y (H i).register

/-- **The open 2028 as December begins, 2028 as it closes, and the open 2029 as March begins fit.** -/
theorem fitted {i : ℕ} {Y : TaxYear}
    (h : (i, Y) = (2, ⟨2028⟩) ∨ (i, Y) = (3, ⟨2028⟩) ∨ (i, Y) = (5, ⟨2029⟩)) : Fitted i Y := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact ⟨fit_of year28o figs28o.1 (by decide +kernel) (by decide +kernel) (.inr rfl) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (small_years (by simp)),
      ⟨_, year28o, by rw [figs28o.1, figs28o.2]; decide⟩, by unfold TieGains.YearFits; decide +kernel⟩
  · exact ⟨fit_of (year28 0) figs28.1 (by decide +kernel) (by decide +kernel) (.inr rfl) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (small_years (by simp)),
      ⟨_, year28 0, by rw [figs28.1, figs28.2]; decide⟩, by unfold TieGains.YearFits; decide +kernel⟩
  · exact ⟨fit_of year29 figs29.1 (by decide +kernel) (by decide +kernel) (.inl rfl) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (small_years (by simp)),
      ⟨_, year29, by rw [figs29.1, figs29.2]; decide⟩, by unfold TieGains.YearFits; decide +kernel⟩

end Merrillfront.Simulator.Ledger.RealWinterExample
