module

public import Merrillfront.Core.Books.Spec
public import Merrillfront.Law.Canada.Shelters

/-!
# Identical properties, in Canada

ITA s. 47(1): when a taxpayer who owns identical properties acquires more,
each is deemed disposed of for its adjusted cost base and acquired again at
the average, the total cost over the number owned (47(1)(a), (b)). So a
taxpayer's identical properties are one pool: how many are owned and their
total cost. Canada's records key a taxpayer's shares by their security's pool
in every account Canada does not shelter (`pools`, `Key.of`), so each pool is
one entry of the taxpayer's record, a `Lot`. An acquisition adds to both its
number and its cost (47(1)(b), `Record.put`), and a disposition takes its
proportion of the cost, rounded down to a cent, the rest staying with the
pool (`Record.take`), as a sale out of a lot does (`Lot.basisOf`,
`Lot.less`). T4037: "Dispositions of identical properties do not affect the
ACB."

What is proved, for all books kept with Canada's pools:

1. **Which lot a sale takes does not change Canada's gain** (`sell_pooled`):
   two sales a taxpayer might make out of lots of one security in accounts
   Canada does not shelter, selling them as many shares for the same part of
   the proceeds, give them the same gain.

Whose pool a jointly held lot enters, and what the text leaves open, are in
`Law/README.md` ("ACB averaging").

## Examples

From T4037 (Rev. 25), Chapter 3, "Identical properties", with the guide's
numbers, in cents, on a record with one pool.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **s. 47(1): Canada pools a taxpayer's identical properties** in every
account it does not shelter: the property of "a taxpayer who owns" it,
whatever account holds it. In an account it shelters, each lot keeps its own
cost, which nothing Canada taxes reads. -/
def pools (wrapper : Wrapper) : Bool := !shelters wrapper

/-- **Which lot a sale takes does not change Canada's gain.** In books whose
records in country `j` are kept with Canada's pools, two sales a member might
make out of lots of one security in accounts Canada does not shelter, selling
them as many shares for the same part of the proceeds there, give them the same
gain there: both take the cost of the same shares of the member's pool. -/
theorem sell_pooled {Jurisdiction Person Account Security : Type} [DecidableEq Person] [DecidableEq Account]
    [DecidableEq Security] [Fintype Account] (b after after' : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (canada : b.pools j = pools) (account account' : Account)
    (slot slot' shares shares' paid paid' : ℕ) (proceeds proceeds' : Jurisdiction → ℕ → ℕ)
    (changes changes' : Jurisdiction → Person → Change)
    (sold : b.sell account slot shares paid proceeds = some (after, changes))
    (sold' : b.sell account' slot' shares' paid' proceeds' = some (after', changes')) (member : Person)
    (held held' : Block Person Security) (found : (b.holdings.lots account)[slot]? = some (some held))
    (found' : (b.holdings.lots account')[slot']? = some (some held')) (security : held.security = held'.security)
    (taxed : shelters (b.holdings.wrapper account) = false) (taxed' : shelters (b.holdings.wrapper account') = false)
    (same_shares : held.owners.partOf shares member = held'.owners.partOf shares' member)
    (same_proceeds : ∀ pos pos', proceeds j ((held.owners.apportion shares pos).partOf paid member)
      = proceeds' j ((held'.owners.apportion shares' pos').partOf paid' member)) :
    (changes j member).gain = (changes' j member).gain :=
  Books.sell_pooled b after after' account account' slot slot' shares shares' paid paid' proceeds proceeds' changes changes'
    sold sold' j member held held' found found' security (by simp [canada, pools, taxed])
    (by simp [canada, pools, taxed']) same_shares same_proceeds

/-! ## Examples, from official guidance -/

/-- A taxpayer's pool of one property. -/
def pool : Key Unit Unit := .pool ()

/-- T4037, Example 1: 100 shares of STU Ltd. bought for $1,500, then 150 for
$3,000: $4,500 for 250, an average of $18.00. -/
def stu : Record (Key Unit Unit) := (Record.empty.put pool ⟨100, 1_500_00, by decide⟩).put pool ⟨150, 3_000_00, by decide⟩

example : stu.get pool = some ⟨250, 4_500_00, by decide⟩ ∧ 4_500_00 / 250 = 18_00 := by decide

/-- "Sale in 2008: 200 shares at $18 per share": $3,600 of cost goes, and $900
stays for the 50 left, still $18.00. Then 350 bought for $7,350: $8,250 for
400, "20.63", which is $20.625 rounded. -/
example : (stu.take pool 200).map (fun (r, cost) => (cost, r.get pool)) = some (3_600_00, some ⟨50, 900_00, by decide⟩) ∧
    (stu.take pool 200).map (fun (r, _) => (r.put pool ⟨350, 7_350_00, by decide⟩).get pool)
      = some (some ⟨400, 8_250_00, by decide⟩) ∧
    8_250_00 * 10 / 400 = 20_625 := by
  decide

/-- T4037, Example 2: units of a mutual fund trust, in ten-thousandths of a
unit, as the guide gives them. 833.3333 units for $15,000.00; 59.8466 more
reinvested for $1,170.00: $16,170.00 for 893.1799; 70.5429 more for
$1,455.30: $17,625.30 for 963.7228, which the guide shows as $18.29 a unit. -/
def fund2002 : Record (Key Unit Unit) :=
  ((Record.empty.put pool ⟨8_333_333, 15_000_00, by decide⟩).put pool ⟨598_466, 1_170_00, by decide⟩).put pool
    ⟨705_429, 1_455_30, by decide⟩

example : ((Record.empty.put pool ⟨8_333_333, 15_000_00, by decide⟩).put pool ⟨598_466, 1_170_00, by decide⟩).get pool
      = some ⟨8_931_799, 16_170_00, by decide⟩ ∧
    fund2002.get pool = some ⟨9_637_228, 17_625_30, by decide⟩ := by
  decide

/-- "Sale in 2008: 400 units at $18.29 per unit", $7,316.00. The guide takes
the average rounded to a cent first; s. 47(1)(b) gives the quotient itself, and
the pool's proportion of it, rounded down once, is $7,315.50. So the cost left
is $10,309.80, not the guide's $10,309.30, and after the 2025 reinvestment
$11,031.45 for 600.0049 units, $18.39 a unit, not $18.38. Which rounding s. 47
means is open (`Law/README.md`). -/
example : (fund2002.take pool 4_000_000).map (fun (r, cost) => (cost, r.get pool))
      = some (7_315_50, some ⟨5_637_228, 10_309_80, by decide⟩) ∧
    (fund2002.take pool 4_000_000).map (fun (r, _) => (r.put pool ⟨362_821, 721_65, by decide⟩).get pool)
      = some (some ⟨6_000_049, 11_031_45, by decide⟩) := by
  decide

/-- Claiming the guide's $7,316.00 comes out of the pool fails. -/
example : (fund2002.take pool 4_000_000).map (·.2) ≠ some 7_316_00 := by decide

/-- Canada pools in an ordinary account, a 529 plan and an HSA, and not in an
account it shelters. -/
example : pools .ordinary ∧ pools .plan529 ∧ pools .hsa ∧ pools .tfsa = false ∧ pools .rrsp = false := by decide

end Merrillfront.Law.Canada
