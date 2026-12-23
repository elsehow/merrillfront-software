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

/-- A recognized disposition. Each gain uses the units of its own book.
An observed payment is in US cents. -/
structure Disposition where
  us : ℤ
  canada : ℤ
  /-- The part of the US gain held long-term (§1222). -/
  long : ℤ
  paidUS : Option ℕ
  taxableAbroad : Bool
  highestRate : ℕ

/-- Gains and allowable-loss candidates before annual netting, with the
positive Canadian gain supporting the ordinary passive basket, the
number of gains whose source uses an estimated payment, and the long-term
part of each source's gains (§1222). -/
structure Classification where
  canadianGain : ℕ := 0
  treatyGain : ℕ := 0
  domesticGain : ℕ := 0
  foreignLoss : ℕ := 0
  domesticLoss : ℕ := 0
  canadianWeight : ℕ := 0
  estimated : ℕ := 0
  canadianLong : ℕ := 0
  treatyLong : ℕ := 0
  domesticLong : ℕ := 0

def Classification.add (a b : Classification) : Classification where
  canadianGain := a.canadianGain + b.canadianGain
  treatyGain := a.treatyGain + b.treatyGain
  domesticGain := a.domesticGain + b.domesticGain
  foreignLoss := a.foreignLoss + b.foreignLoss
  domesticLoss := a.domesticLoss + b.domesticLoss
  canadianWeight := a.canadianWeight + b.canadianWeight
  estimated := a.estimated + b.estimated
  canadianLong := a.canadianLong + b.canadianLong
  treatyLong := a.treatyLong + b.treatyLong
  domesticLong := a.domesticLong + b.domesticLong

/-- The long-term part of each source's gains is within them. -/
def Classification.LongsFit (c : Classification) : Prop :=
  c.canadianLong ≤ c.canadianGain ∧ c.treatyLong ≤ c.treatyGain ∧ c.domesticLong ≤ c.domesticGain

theorem Classification.LongsFit.add {a b : Classification} (ha : a.LongsFit) (hb : b.LongsFit) :
    (a.add b).LongsFit := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  simp only [LongsFit, Classification.add]
  omega

def Classification.usTotal (a : Classification) : ℕ :=
  a.canadianGain + a.treatyGain + a.domesticGain + a.foreignLoss + a.domesticLoss

theorem Classification.usTotal_add (a b : Classification) :
    (a.add b).usTotal = a.usTotal + b.usTotal := by
  simp only [Classification.usTotal, Classification.add]
  omega

/-- Decide a single disposition's source. Gains in the CAD book weight the
estimated payment, which apportions the pool. A gain's long-term part, at
most the gain, goes with it. -/
def classify (abroad : Bool) (pool positive : ℕ)
    (sale : Disposition) : Classification :=
  let weight := sale.canada.toNat
  if sale.us ≤ 0 then
    let lost := (-sale.us).toNat
    if foreignLoss abroad sale.taxableAbroad sale.highestRate then
      { foreignLoss := lost, canadianWeight := weight }
    else
      { domesticLoss := lost, canadianWeight := weight }
  else
    let gain := sale.us.toNat
    let long := min gain sale.long.toNat
    let paid := sale.paidUS.getD (share pool weight positive)
    let estimated := if abroad && sale.paidUS.isNone then 1 else 0
    match gainSource abroad gain paid with
    | .canada => { canadianGain := gain, canadianWeight := weight, estimated, canadianLong := long }
    | .resourced => { treatyGain := gain, estimated, treatyLong := long }
    | .us => { domesticGain := gain, estimated, domesticLong := long }

theorem classify_longsFit (abroad : Bool) (pool positive : ℕ) (sale : Disposition) :
    (classify abroad pool positive sale).LongsFit := by
  simp only [classify]
  split
  · split <;> simp [Classification.LongsFit]
  · split <;> simp [Classification.LongsFit]

theorem classify_bounds (abroad : Bool) (pool positive : ℕ)
    (sale : Disposition) :
    let c := classify abroad pool positive sale
    c.usTotal = sale.us.natAbs ∧ c.canadianWeight ≤ sale.canada.toNat ∧ c.estimated ≤ 1 := by
  simp only [classify]
  split
  · split <;> simp [Classification.usTotal] <;> omega
  · split <;> simp [Classification.usTotal] <;>
      constructor
      <;> first | omega | split <;> omega

def classifyAll (abroad : Bool) (pool positive : ℕ)
    (sales : List Disposition) (start : Classification := {}) : Classification :=
  sales.foldl (fun c sale => c.add (classify abroad pool positive sale)) start

theorem classifyAll_longsFit (abroad : Bool) (pool positive : ℕ) :
    ∀ (sales : List Disposition) (start : Classification), start.LongsFit →
      (classifyAll abroad pool positive sales start).LongsFit
  | [], _, h => h
  | sale :: sales, _, h =>
    classifyAll_longsFit abroad pool positive sales _ (h.add (classify_longsFit abroad pool positive sale))

theorem classifyAll_bounds (abroad : Bool) (pool positive : ℕ)
    (sales : List Disposition) (start : Classification) :
    let c := classifyAll abroad pool positive sales start
    c.usTotal = start.usTotal + (sales.map (·.us.natAbs)).sum ∧
    c.canadianWeight ≤ start.canadianWeight + (sales.map (·.canada.toNat)).sum ∧
    c.estimated ≤ start.estimated + sales.length := by
  induction sales generalizing start with
  | nil => simp [classifyAll]
  | cons sale sales ih =>
    let c := classify abroad pool positive sale
    obtain ⟨singleUS, singleCA, singleCount⟩ := classify_bounds abroad pool positive sale
    obtain ⟨restUS, restCA, restCount⟩ := ih (start.add c)
    rw [Classification.usTotal_add] at restUS
    change (classifyAll abroad pool positive sales (start.add c)).canadianWeight ≤
      start.canadianWeight + c.canadianWeight + (sales.map (·.canada.toNat)).sum at restCA
    change (classifyAll abroad pool positive sales (start.add c)).estimated ≤
      start.estimated + c.estimated + sales.length at restCount
    simp only [classifyAll, List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
    change (classifyAll abroad pool positive sales (start.add c)).usTotal = _ ∧
      (classifyAll abroad pool positive sales (start.add c)).canadianWeight ≤ _ ∧
      (classifyAll abroad pool positive sales (start.add c)).estimated ≤ _
    change c.usTotal = _ at singleUS
    change c.canadianWeight ≤ _ at singleCA
    change c.estimated ≤ _ at singleCount
    exact ⟨by omega, by omega, by omega⟩

/-- Allocate one balance's share of a reduction. The next balance sees
the remaining reduction and the total of the balances still to visit. -/
def reduceBalance (cell left total : ℕ) : ℕ × ℕ × ℕ :=
  let take := share (min left total) cell total
  (cell - take, left - take, total - cell)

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
