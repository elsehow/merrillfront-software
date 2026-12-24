module

public import Merrillfront.Simulator.Tax.Spec
public import Merrillfront.Household.SaleExamples

/-!
# Each sale paired, read from what the household keeps

Ada of `Household/SaleExamples.lean`, single, resident in British Columbia
and paid $60,000 of wages for work in Canada, with stock sales in the
brokerage on September 1, 2026, read as the household keeps them: each
country's record of her gains (`Books.Register.realized`) and her part of
each sale, with what each country realized on it and whether its shares were
held long-term (`Books.Register.sold`). Her 2026 returns are the household's
(`Household.returns`): the US's short-term net is what it taxes of her
short-term sales, its long-term record the rest of its record, and each sale
is one disposition, sourced on its own.

* **A short-term gain is taxed as one** (`shortTerm`). A $5,000 gain on
  shares held under a year is taxed at ordinary rates: the US return owes
  $87.89 after its credit. Read as a long-term gain, as the record alone
  read it before the sales were paired, it would owe $41.74.
* **Each sale sourced on its own** (`gainAndLoss`). A $30,000 long-term gain
  and an $8,000 long-term loss on another sale: the gain fails §865(g)(2)'s
  test and is re-sourced whole, and the loss is a foreign loss, so the US
  return owes $121.15. Read as one net gain of $22,000, the residual of a record
  with no sales paired, the treaty would re-source $22,000 and no loss would
  be foreign: $0.01.

Amounts are cents. Each figure is the specification's, read by `decide`.
-/

@[expose] public section

namespace Merrillfront.TaxSaleExamples

open Merrillfront Merrillfront.Law Merrillfront.HouseholdExamples Merrillfront.Cast Merrillfront.SaleExamples

set_option maxRecDepth 4000

/-- Ada's part of a sale on September 1, 2026, in the brokerage, with a gain
of `gain` in both countries, `long` whether its shares were held long-term. -/
def part (gain : ℤ) (long : Bool) : Books.Sold Country Acct := ⟨Date.mk 2026 9 1, .brokerage, long, fun _ => gain⟩

/-- Ada, single, with her wages and the sales `sold`, as the household keeps
them: each country's record of their gains, and her part of each. -/
def keeping (sold : List (Books.Sold Country Acct)) : House :=
  { unmarried with
    paid := [wages]
    register := { Books.Register.empty with
      realized := fun _ => ada (realized (sold.map fun s => s.gain .us))
      sold := ada sold } }

/-- The household's 2026 returns, Ada filing alone. -/
def returnsOf (sold : List (Books.Sold Country Acct)) : Returns Person Acct :=
  (keeping sold).returns .us .canada born (fun _ => false) (fun _ => {}) (law2026 .us) (law2026 .canada)

/-! ## A short-term gain -/

def shortTerm : Returns Person Acct := returnsOf [part 5_000_00 false]

/-- **A short-term gain is taxed at ordinary rates.** The US regular tax is
$5,620.00, the credit $5,532.11, and $87.89 is due; Canada's tax is $5,850.79
federal and $2,759.89 in British Columbia. Read as a long-term gain, the US
regular tax would be $5,020.00 and $41.74 due. -/
example : usFigures shortTerm = [([.ada], 5_620_00, 5_532_11, 87_89)] ∧
    canadaFigures shortTerm = [(.ada, 5_850_79, 2_759_89)] ∧
    usFigures (year (given unmarried false) (ada [5_000_00]) (ada [5_000_00]) fun _ => []) =
      [([.ada], 5_020_00, 4_978_26, 41_74)] := by
  decide

/-! ## A gain and a loss on two sales -/

def gainAndLoss : Returns Person Acct := returnsOf [part 30_000_00 true, part (-8_000_00) true]

/-- **Why each sale is paired.** Each sale sourced on its own: the $30,000
gain re-sourced by the treaty and the $8,000 loss foreign, as
`SaleExamples.withLoss` has it; the US return owes $121.15. Read as one net gain
of $22,000, as a record with no sales paired is, the treaty re-sources the
net gain and the return owes $0.01. -/
example : sourcedOf gainAndLoss .ada = (0, 30_000_00, 0, 8_000_00, 0) ∧
    usFigures gainAndLoss = [([.ada], 7_487_50, 7_366_35, 121_15)] ∧
    canadaFigures gainAndLoss = [(.ada, 7_593_29, 3_414_39)] ∧
    sourcedOf (year (given unmarried false) (ada [30_000_00, -8_000_00]) (ada [30_000_00, -8_000_00]) fun _ => []) .ada =
      (0, 22_000_00, 0, 0, 0) ∧
    usFigures (year (given unmarried false) (ada [30_000_00, -8_000_00]) (ada [30_000_00, -8_000_00]) fun _ => []) =
      [([.ada], 7_487_50, 7_487_49, 1)] := by
  decide

end Merrillfront.TaxSaleExamples
