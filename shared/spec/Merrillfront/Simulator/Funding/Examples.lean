module

public import Merrillfront.Simulator.Funding.Sales
public import Merrillfront.Household.Examples

/-!
# Worked examples of funding

The invented household of `Household/Examples.lean` pays for its needs from
its books. Each `example` is checked when the file builds.
-/

@[expose] public section

namespace Merrillfront.FundingExamples

open Merrillfront Merrillfront.Law Merrillfront.HouseholdExamples Merrillfront.Cast

/-- What the household holds at the start of a month: $600.00 in checking,
$3,000.00 and 10 shares in the brokerage, and $1,000.00 in the RRSP. -/
def start : Books Country Person Acct Fund Wrapper :=
  let opening := (household inCanada held fun
    | .checking => 60000
    | .brokerage => 300000
    | .rrsp => 100000
    | .tfsa => 0).books
  ((opening.acquire .brokerage .index (Date.mk 2026 1 2) 10 0 fun _ => 60000).map (·.1)).getD opening

/-- Spending is paid from checking, then the brokerage. The RRSP is reserved. -/
def spending : FundingOrder Acct := ⟨[.checking, .brokerage], by decide⟩

/-- A tax bill may also be paid from the RRSP, last. -/
def taxes : FundingOrder Acct := ⟨[.checking, .brokerage, .rrsp], by decide⟩

/-- A funding's withdrawals, as the account and amount of each, and what it
leaves unpaid. -/
def draws (funded : List (Books.Op Country Person Acct Fund) × ℕ) : List (Acct × ℕ) × ℕ :=
  (funded.1.filterMap fun | .withdraw account amount => some (account, amount) | _ => none, funded.2)

/-- Every account's cash after a funding's withdrawals run. -/
def cashAfter (b : Books Country Person Acct Fund Wrapper) (draws : List (Books.Op Country Person Acct Fund)) :
    Option (ℕ × ℕ × ℕ) :=
  (b.run draws).map fun (b, _) => (b.holdings.cash .checking, b.holdings.cash .brokerage, b.holdings.cash .rrsp)

/-! ## Ordinary spending -/

/-- $1,000.00 of spending: checking gives all its $600.00 and the brokerage
the other $400.00. Nothing is left unpaid. -/
example : draws (start.fund spending.accounts 100000)
    = ([(.checking, 60000), (.brokerage, 40000)], 0) := by decide

/-- The books accept the withdrawals. The RRSP keeps its $1,000.00. -/
example : cashAfter start (start.fund spending.accounts 100000).1 = some (0, 260000, 100000) := by
  decide

/-- No share and no record moves. -/
example : (start.run (start.fund spending.accounts 100000).1).map (fun (b, _) => b.holdings.lots .brokerage)
    = some (start.holdings.lots .brokerage) := by decide

example : (start.run (start.fund spending.accounts 100000).1).map (fun (b, _) => (b.records .canada .ben).get (.pool .index))
    = some ((start.records .canada .ben).get (.pool .index)) := by decide

/-- Nothing due, nothing drawn. -/
example : draws (start.fund spending.accounts 0) = ([], 0) := by decide

/-- The order is the policy's. With the brokerage first, it pays the whole
$1,000.00 and checking gives nothing. -/
example : draws (start.fund [.brokerage, .checking] 100000) = ([(.brokerage, 100000)], 0) := by
  decide

/-- An empty account gives nothing and has no withdrawal. Once checking is
spent, the next $500.00 comes from the brokerage alone. -/
example : ((start.run (start.fund spending.accounts 100000).1).map fun (b, _) =>
      draws (b.fund spending.accounts 50000))
    = some ([(.brokerage, 50000)], 0) := by decide

/-! ## More than the listed accounts hold -/

/-- $5,000.00 of spending. Checking and the brokerage hold $3,600.00 between
them and give all of it; $1,400.00 is left unpaid. The RRSP's $1,000.00 is
not touched, though the household as a whole holds $4,600.00. -/
example : draws (start.fund spending.accounts 500000)
    = ([(.checking, 60000), (.brokerage, 300000)], 140000) := by decide

example : cashAfter start (start.fund spending.accounts 500000).1 = some (0, 0, 100000) := by decide

/-- So the household consumes $3,600.00, not $5,000.00. The run is not
refused: the household's cash falls from $4,600.00 to $1,000.00, and with the
$1,400.00 reported unpaid that is the $5,000.00 due (`fund_consumed`). -/
example : (start.run (start.fund spending.accounts 500000).1).map (fun (b, _) => b.holdings.totalCash + 500000)
    = some (460000 + 140000) := by decide

/-- Claiming it consumed all $5,000.00 fails. -/
example : (start.run (start.fund spending.accounts 500000).1).map (fun (b, _) => b.holdings.totalCash + 500000)
    ≠ some 460000 := by decide

/-- Exactly what they hold is paid in full; a cent more leaves a cent unpaid. -/
example : (start.fund spending.accounts 360000).2 = 0 := by decide
example : (start.fund spending.accounts 360001).2 = 1 := by decide

/-- A tax bill of $5,000.00 may draw on the RRSP too, after the others. $400.00
is left unpaid, and every account is empty. -/
example : draws (start.fund taxes.accounts 500000)
    = ([(.checking, 60000), (.brokerage, 300000), (.rrsp, 100000)], 40000) := by
  decide

example : cashAfter start (start.fund taxes.accounts 500000).1 = some (0, 0, 0) := by decide

/-! ## Selling shares for spending -/

/-- To pay $4,000.00 from $3,600.00 of eligible cash, the brokerage sells five
shares for $500.00. The second offered sale is unnecessary. The brokerage
keeps $100.00 in cash, and the sale gives Ada a $40.00 gain and Ben a
$160.00 gain on its trade date. If only that first sale is offered toward a
$4,500.00 need, the same sale leaves $400.00 unpaid. -/
example :
    let date := Date.mk 2026 1 5
    let sale : FundingSale Acct := ⟨.brokerage, 0, 5, 500_00⟩
    ((start.fundWithSales .empty spending 4000_00 date law2026 [sale, sale]).map fun (b, r, _, unpaid) =>
      ((b.holdings.cash .checking, b.holdings.cash .brokerage, b.holdings.cash .rrsp),
        (r.realized .us .ada, r.realized .us .ben), unpaid)) =
      some ((0, 100_00, 1000_00), ([⟨date, .brokerage, 40_00⟩], [⟨date, .brokerage, 160_00⟩]), 0) ∧
    ((start.fundWithSales .empty spending 4500_00 date law2026 [sale]).map fun (_, _, _, unpaid) => unpaid) =
      some 400_00 := by
  dsimp only
  constructor <;> decide

/-! ## False claims fail -/

/-- Claiming the RRSP pays for spending fails. -/
example : draws (start.fund spending.accounts 500000)
    ≠ ([(.checking, 60000), (.brokerage, 300000), (.rrsp, 100000)], 40000) := by
  decide

/-- Claiming the brokerage pays before checking is spent fails. -/
example : draws (start.fund spending.accounts 100000)
    ≠ ([(.checking, 50000), (.brokerage, 50000)], 0) := by decide

/-- Claiming nothing is left unpaid when too much is due fails, and so does
claiming something is left unpaid when the accounts hold enough. Paying nothing
would leave the RRSP alone too, but here it would leave $1,000.00 unpaid. -/
example : (start.fund spending.accounts 500000).2 ≠ 0 := by decide
example : (start.fund spending.accounts 100000).2 ≠ 100000 := by decide

/-! ## Each account is listed once -/

/-- A policy cannot list an account twice. -/
example : ¬ [Acct.checking, .checking].Nodup := by decide

/-- If it could, the account's cash would be counted twice. Checking would be
asked for its $600.00 twice, and the books refuse the second withdrawal.
That is why `fund_accepted` needs each account listed once. -/
example : draws (start.fund [.checking, .checking] 100000)
    = ([(.checking, 60000), (.checking, 40000)], 0) := by decide

example : (start.run (start.fund [.checking, .checking] 100000).1).isNone := by decide

end Merrillfront.FundingExamples
