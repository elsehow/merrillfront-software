module

public import Merrillfront.Household.OneBasketCash
public import Mathlib.Algebra.BigOperators.Fin

/-!
# An invented review sets cash aside

Its order brought 5,000 cents and cost 100, and 1,200 of it are for bonds: 3,700 are set
aside for the purchase of stock.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice
open books.broker_cash (Charges)

namespace Merrillfront.OneBasketCashExample

open Merrillfront.OneBasket

/-- A hundred cents an order at least, ten units to a share. -/
def charges : Charges := ⟨100#u128, 0#u128, 2#u32, 0#u128, 0#u32, 10#u64⟩

/-- An order that brought 5,000 cents and cost 100, 1,200 of them for bonds, sets 3,700
aside. -/
theorem sets_aside :
    aside (fun _ : Fin 1 => ⟨10#u64, 5000000000000000000000000#u128⟩) charges
      1200000000000000000000000 = 3700 := by
  simp [aside, gross, charge, charges, nearest, cent]

end Merrillfront.OneBasketCashExample
