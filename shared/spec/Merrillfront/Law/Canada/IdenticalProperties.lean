module

public import Merrillfront.Law.Canada.Shelters

/-!
# Identical properties, in Canada

ITA s. 47(1): when a taxpayer who owns identical properties acquires more,
each is deemed disposed of for its adjusted cost base and acquired again at
the average, the total cost over the number owned (47(1)(a), (b)). So a
taxpayer's identical properties are one pool: how many are owned and their
total cost, over every account Canada does not shelter (`pools`). An
acquisition adds to both its number and its cost (47(1)(b)), and a disposition
takes its proportion of the cost, the rest staying with the pool. T4037:
"Dispositions of identical properties do not affect the ACB."
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **s. 47(1): Canada pools a taxpayer's identical properties** in every
account it does not shelter: the property of "a taxpayer who owns" it,
whatever account holds it. In an account it shelters, each lot keeps its own
cost, which nothing Canada taxes reads. -/
def pools (wrapper : Wrapper) : Bool := !shelters wrapper

/-! ## Example -/

/-- Canada pools in an ordinary account, a 529 plan and an HSA, and not in an
account it shelters. -/
example : pools .ordinary ∧ pools .plan529 ∧ pools .hsa ∧ pools .tfsa = false ∧ pools .rrsp = false := by decide

end Merrillfront.Law.Canada
