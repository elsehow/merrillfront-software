module

public import Merrillfront.Law.Treaty.CanadaUS

/-!
# Ordinary portfolio stock held by a US citizen in Canada

Source is decided for **each disposition before netting**. IRC §865(g)(2)
asks what was actually paid on the gain. Treas. Reg. §1.865-2(a)(3)(i)
asks whether the hypothetical gain was taxable at a sufficiently high top
rate. We assume a foreign loss belongs in ordinary passive income under
(a)(5). Special stock, offices and paragraph (b) exceptions are outside
this model. Amounts are cents, rates are millionths.

The forecast allocates estimated Canadian tax on the net inclusion by
positive Canadian gains. This is a planning choice. It does not establish
the tax actually paid on a particular gain.
-/

@[expose] public section

namespace Merrillfront.Law.StockSales

/-- A gain qualifying under US domestic law goes to the ordinary Canadian
basket. For a Canadian resident Article XXIV re-sources the other gains.
The domestic stock gain of a US resident stays in the US. -/
def gainSource (abroad : Bool) (gain paid : ℕ) : Source :=
  if abroad then CanadaUS.source true gain (.gains paid) else .us

theorem ordinary_iff (abroad : Bool) (gain paid : ℕ) :
    gainSource abroad gain paid = .canada ↔ abroad ∧ gain ≤ 10 * paid :=
  by
    cases abroad
    · simp [gainSource]
    · exact CanadaUS.source_gains true gain paid

/-- The loss test takes no payment amount. -/
def foreignLoss (abroad taxable : Bool) (highest : ℕ) : Bool :=
  abroad && taxable && decide (100000 ≤ highest)

theorem foreignLoss_iff (abroad taxable : Bool) (highest : ℕ) :
    foreignLoss abroad taxable highest ↔ abroad ∧ taxable ∧ 100000 ≤ highest := by
  simp [foreignLoss, and_assoc]

/-- Estimated payments cannot spend the same cent twice. -/
theorem estimated_payments_le (pool : ℕ) (gains : List ℕ) :
    (gains.map fun g => share pool g gains.sum).sum ≤ pool := by
  have h := sum_share_le pool gains.sum id gains (by simp)
  exact (by simpa using h.trans (share_le _ _ _))

/-- §1.904(b)-1(a)(1) and (2), before rate adjustments. The losses
are currently allowable and the domestic loss is net of domestic gains. -/
def reduction (gains foreignLosses domesticLoss : ℕ) : ℕ :=
  min (gains - foreignLosses) domesticLoss

theorem reduction_is_excess (gains foreignLosses domesticLoss : ℕ) :
    reduction gains foreignLosses domesticLoss =
      (gains - foreignLosses) - (gains - foreignLosses - domesticLoss) := by
  unfold reduction
  omega

/-- Net same-category losses first. Split the remaining eligible gain
between two positive categories, assigning the last cent to the second. -/
def split (first second cut : ℕ) : ℕ × ℕ :=
  let total := first + second
  let admitted := total - cut
  let part := share admitted first total
  (part, admitted - part)

theorem split_conserves (first second cut : ℕ) :
    (split first second cut).1 + (split first second cut).2 = first + second - cut := by
  exact Nat.add_sub_of_le (share_le _ _ _)

/-- Allowable losses first reduce ordinary gains in their own category.
The domestic limitation applies only to the excess of gains over foreign
losses. The last two amounts are losses still to apply to other income. -/
def capitalWeights (ordinary treaty foreignLoss domesticLoss : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let cut := reduction (ordinary + treaty) foreignLoss domesticLoss
  let gains := split (ordinary - foreignLoss) treaty cut
  (gains.1, gains.2, foreignLoss - ordinary, domesticLoss - cut)

/-- A cent of loss either reduces a capital weight or remains to apply.
In particular an excess foreign loss cannot also reduce the treaty gain. -/
theorem capital_accounted (ordinary treaty foreignLoss domesticLoss : ℕ) :
    let w := capitalWeights ordinary treaty foreignLoss domesticLoss
    w.1 + w.2.1 + foreignLoss + domesticLoss =
      ordinary + treaty + w.2.2.1 + w.2.2.2 := by
  simp only [capitalWeights, split_conserves, reduction]
  omega

-- §1.904(b)-1(a)(4), Examples 1–3. These test just the capital limitation.
-- Example 1 keeps 4,000 in passive and a separate 3,000 general loss.
example : 6000 - reduction 6000 3000 2000 = 4000 := by decide
example : split 300 200 (reduction 500 0 (150 - 50)) = (240, 160) := by decide
-- Example 3 allows only 6,000 of the 10,000 loss this year.
example : 4000 - reduction 4000 6000 0 = 4000 := by decide

-- A foreign loss can coexist with a gain failing the payment test.
example : foreignLoss true true 100000 = true ∧ gainSource true 15000 1499 = .resourced := by
  decide
example : gainSource true 15000 1500 = .canada ∧ gainSource true 45000 4425 = .resourced := by
  decide

end Merrillfront.Law.StockSales
