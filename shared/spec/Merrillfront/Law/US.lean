module

public import Merrillfront.Law.US.Shelters
public import Merrillfront.Law.US.Taxpayers
public import Merrillfront.Law.US.Basis
public import Merrillfront.Law.US.Death
public import Merrillfront.Law.US.WashSale
public import Merrillfront.Law.US.Rates
public import Merrillfront.Law.US.Paying

/-!
# The US

The US's treatment for each tax year written down: 2025, 2026 and 2027, put together
from its statute modules (`US/Taxpayers.lean`, from Pub. 54 and the treaty;
`US/Shelters.lean`, our reading; `US/Basis.lean`,
from Pub. 550; `US/Death.lean`,
from IRC §1014 and §2040; `US/WashSale.lean`, from IRC §1091). A later year,
enacted or assumed, is another `TaxTreatment` for that year, built from these
modules where its law is the same.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **The US for the 2026 tax year.** -/
def y2026 {Person : Type} [DecidableEq Person] : TaxTreatment 2026 Person Wrapper Status Rates where
  standing := .enacted
  rates := rates2026
  view := view
  moment := moment
  shelters := shelters
  pools := pools
  counts := counts
  atDeath := atDeath
  replacing := replacing
  paying := paying
  lapse := Rates.inForce

/-- A later year's law is assumed until it is enacted. Here 2027 is assumed to
keep 2026's rules; nothing marks it as the law. -/
example : ((y2026 (Person := Unit)).assume 2027 "2026 rules continue unchanged").standing
    = .assumed "2026 rules continue unchanged" := rfl

/-- 2026's rules assumed for 2028 keep §151(d)(5)(C)'s $6,000; assumed for
2029 they do not, the deduction having ended with 2028. -/
example : ((y2026 (Person := Unit)).assume 2028 "2026 rules continue").rates.senior = 600000 ∧
    ((y2026 (Person := Unit)).assume 2029 "2026 rules continue").rates.senior = 0 := by
  decide

example : (y2026 (Person := Unit)).standing = .enacted ∧ (y2026 (Person := Unit)).rates = rates2026 := ⟨rfl, rfl⟩

/-- **The US for the 2027 tax year**, enacted (`rates2027`). -/
def y2027 {Person : Type} [DecidableEq Person] : TaxTreatment 2027 Person Wrapper Status Rates where
  standing := .enacted
  rates := rates2027
  view := view
  moment := moment
  shelters := shelters
  pools := pools
  counts := counts
  atDeath := atDeath
  replacing := replacing
  paying := paying
  lapse := Rates.inForce

/-- 2027's rules assumed for 2028 keep §151(d)(5)(C)'s $6,000 and every other
2027 figure; assumed for 2029 they do not keep the deduction. -/
example : ((y2027 (Person := Unit)).assume 2028 "2027 rules continue").rates = rates2027 ∧
    ((y2027 (Person := Unit)).assume 2029 "2027 rules continue").rates.senior = 0 ∧
    (y2027 (Person := Unit)).standing = .enacted :=
  ⟨(assume_ends y2027 rfl 2028 _).2 (by decide), (assume_ends y2027 rfl 2029 _).1 (by decide), rfl⟩

/-- **The US for the 2025 tax year**, a year already past, assessed on its own
figures (`rates2025`). Its supplied sources do not state all its retirement
limits, which are a parameter; nothing it assesses reads them. -/
def y2025 {Person : Type} [DecidableEq Person] (limits : Limits) :
    TaxTreatment 2025 Person Wrapper Status Rates where
  standing := .enacted
  rates := rates2025 limits
  view := view
  moment := moment
  shelters := shelters
  pools := pools
  counts := counts
  atDeath := atDeath
  replacing := replacing
  paying := paying
  lapse := Rates.inForce

/-- 2025 keeps §151(d)(5)(C)'s $6,000 for seniors, which took effect with it. -/
example (limits : Limits) : (y2025 (Person := Unit) limits).standing = .enacted ∧
    (y2025 (Person := Unit) limits).rates.senior = 600000 := ⟨rfl, rfl⟩

end Merrillfront.Law.US
