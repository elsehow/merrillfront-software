module

public import Merrillfront.Simulator.Death.Examples
public import Merrillfront.Simulator.Ledger.TieDeath

/-!
# Two cases the specification's death and the ledger's pass now agree on

The specification's death builds the ledger's shape of script: each amount is worked out once for the key
(a pool's deemed value, a lot's step-up by the law's one formula, `Passing.stepped`, the function the
ledger's `Year.stepUp` computes), set on whole records, and the shares then pass at their cost. These
two cases once differed by a cent, the specification valuing each block or each member's part on its own.

The invented household is the death examples' (`Merrillfront.DeathExamples`): Ada and Ben hold a block of
10 shares of the index fund in the brokerage, costing 600.01 dollars in the US, a quarter hers; she dies
and Ben survives her; the US counts half the block, and the quote is 91.2345678918 dollars a share.
Ben's basis after the death is 756.18 dollars in the specification and in the ledger's formula.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Merrillfront Merrillfront.Law Merrillfront.HouseholdExamples Merrillfront.Cast Merrillfront.DeathExamples

/-- The household with its block of 10 index shares costing 600.01 dollars in the US. -/
def oddStocked (h : House) : House :=
  { h with books := ((h.books.run [.acquire .brokerage .index (Date.mk 2020 1 2) (10 * Share.unit) 0
      (cost 600_01 800_00)]).map (·.1)).getD h.books }

/-- The quote, in the specification's fine units a share. -/
def oddQuote : Fund → ℕ
  | .index => 912_345_678_918
  | _ => 0

/-- Ben's US basis of the block after Ada's death, in the specification. -/
def specBasis : Option ℕ :=
  (((oddStocked house).die law2026 oddQuote (fun _ c => c) (Date.mk 2026 3 1) .ada).bind fun (h', _) =>
    (h'.books.records .us .ben).get (.lot .brokerage 0)).map (·.basis)

/-- What the ledger's `pass` makes of the same block: the combined cost 600.01 moved toward the value of
the 10 shares at the quote by the counted half. -/
def ledgerBasis : Option ℕ :=
  (worthV (10 * Share.unit) 912_345_678_918).map fun value => Year.stepUp 600_01 value 500_000_000_000


/-- **The specification and the ledger's formula agree on the US basis of the survivor's block.** The
value of the block is 912.35 dollars and the half step-up adds 156.17 to the cost, rounded once. -/
theorem us_step_up_agrees : specBasis = some 756_18 ∧ ledgerBasis = some 756_18 := by
  refine ⟨by decide, by decide⟩

/-! ## A deemed sale over two lots of one pool

The ledger deems the decedent's whole pool at once: one `worth` of the pool's units, one conversion
(`Year.deemed`). So does the specification's deemed sale, one amount for the key. Here Ada's Canadian
shares are deemed sold (Ben is resident in the US), the household holds two blocks of 10 index shares,
a quarter hers, at the same quote. -/

/-- Two blocks of 10 index shares, each costing 600.00 dollars in the US and 800.00 in Canada. -/
def twoBlocks : House :=
  let h := household (fun | .ben => usCitizenInUS | _ => usCitizenInCanada) held fun _ => 0
  { h with books := ((h.books.run [
      .acquire .brokerage .index (Date.mk 2020 1 2) (10 * Share.unit) 0 (cost 600_00 800_00),
      .acquire .brokerage .index (Date.mk 2020 1 2) (10 * Share.unit) 0 (cost 600_00 800_00)]).map (·.1)).getD h.books }

/-- What the specification values Ada's Canadian shares at: the sum of the values its death gives each
deemed sale. -/
def specDeemed : Option ℕ :=
  ((twoBlocks.die law2026 oddQuote (fun _ c => c) (Date.mk 2026 3 1) .ada).map fun (_, ops) =>
    (ops.map fun (op : Books.Op Country Person HouseholdExamples.Acct Fund) => match op with
      | Books.Op.deemSale j _ _ _ value => if j = Country.canada then value else 0
      | _ => 0).sum)

/-- What the ledger values them at: her 5 shares as one pool, at par. -/
def ledgerDeemed : Option ℕ := Year.deemed (5 * Share.unit) 912_345_678_918 par

/-- **The specification and the ledger deem Ada's pool at 456.17 dollars**: two blocks of 2.5 shares,
valued once together. -/
theorem pool_deemed_agrees : specDeemed = some 456_17 ∧ ledgerDeemed = some 456_17 := by
  refine ⟨by decide, by decide⟩

end Merrillfront.Simulator.Ledger.Tie
