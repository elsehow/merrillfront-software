module

public import Merrillfront.Law.Treaty.CanadaUS
public import Merrillfront.Law.US.CapitalLoss

/-!
# Ordinary portfolio stock held by a US citizen in Canada

Source is decided for **each disposition before netting**. IRC §865(g)(2)
asks what was actually paid on the gain. Treas. Reg. §1.865-2(a)(3)(i)
asks whether the hypothetical gain was taxable at a sufficiently high top
rate. (a)(5) puts the loss in the category the gain would have had: a gain
so taxed is foreign under the Code itself, and Treas. Reg.
§1.904-4(k)(1)(i)-(ii) keeps a separate category for income foreign only by
treaty, so a foreign loss is ordinary passive. Special stock, offices and paragraph (b) exceptions are outside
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

/-- **The order of a person's dispositions does not matter**: each is sourced on its own, and the
classification adds them up. -/
theorem classifyAll_perm (abroad : Bool) (pool positive : ℕ) {sales sales' : List Disposition}
    (h : sales.Perm sales') (start : Classification) :
    classifyAll abroad pool positive sales start = classifyAll abroad pool positive sales' start := by
  unfold classifyAll
  refine h.foldl_eq' (fun x _ y _ z => ?_) start
  simp only [Classification.add, Nat.add_right_comm]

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

/-! ## A person's sales, for their return -/

/-- **What a person's dispositions come to for the year**: the gains each
source takes, the losses that are candidates against them, foreign and
domestic, how many gains used an estimated payment, and the long-term part of
each source's gains (§1222). -/
structure Sourced where
  canadianGain : ℕ
  treatyGain : ℕ
  domesticGain : ℕ
  foreignLoss : ℕ
  domesticLoss : ℕ
  estimated : ℕ
  canadianLong : ℕ
  treatyLong : ℕ
  domesticLong : ℕ

/-- The gains a person's sales source in each place. -/
def Sourced.gainAt (r : Sourced) : Source → ℕ
  | .us => r.domesticGain
  | .canada => r.canadianGain
  | .resourced => r.treatyGain

/-- The long-term part of the gains a person's sales source in each place. -/
def Sourced.longAt (r : Sourced) : Source → ℕ
  | .us => r.domesticLong
  | .canada => r.canadianLong
  | .resourced => r.treatyLong

/-- All the gains a person's sales source. -/
def Sourced.gains (r : Sourced) : ℕ := r.canadianGain + r.treatyGain + r.domesticGain

/-- A person's classified dispositions, with the capital losses they carry in
(§1212(b)) among the candidate losses: foreign if their tax home is abroad,
domestic otherwise. The forecast does not keep a carried loss's source. -/
def Classification.withCarried (c : Classification) (abroad : Bool) (carried : ℕ) : Sourced :=
  ⟨c.canadianGain, c.treatyGain, c.domesticGain, c.foreignLoss + (if abroad then carried else 0),
    c.domesticLoss + (if abroad then 0 else carried), c.estimated, c.canadianLong, c.treatyLong, c.domesticLong⟩

/-- **The annual record's gains no disposition accounts for**, as one
disposition: the US gain, the Canadian gain and the US long-term part left
over. It has no payment, and is taken as ordinary taxable stock at the
planning rate of half inclusion at the 53.5% top combined British Columbia
rate. A record wholly accounted for leaves none. -/
def residual (us ca long : ℤ) : List Disposition :=
  if us = 0 ∧ ca = 0 then [] else [⟨us, ca, long, none, true, 267500⟩]

/-! ## A return's sales together

The loss limitation, then the restoration of the gains it admits, then
§904(f)(5) on what is left of the losses, for the members of one return. -/

/-- A category's income from a source, for each member. -/
abbrev Basket := US.Category → Source → ℕ

/-- A basket with one cell set. -/
def Basket.put (b : Basket) (cell : US.Category × Source) (v : ℕ) : Basket :=
  fun c s => if cell = (c, s) then v else b c s

/-- Reduce one cell by its share of what is left to apply (`reduceBalance`). -/
def reduceCell (state : Basket × ℕ × ℕ) (cell : US.Category × Source) : Basket × ℕ × ℕ :=
  let (row, left, total) := state
  let (net, left', total') := reduceBalance (row cell.1 cell.2) left total
  (row.put cell net, left', total')

/-- Reduce a basket's cells in `columns`, in order. -/
def reduceRow (columns : List (US.Category × Source)) (row : Basket) (left total : ℕ) : Basket × ℕ × ℕ :=
  columns.foldl reduceCell (row, left, total)

/-- What a basket holds in `columns`. -/
def capacity (columns : List (US.Category × Source)) (row : Basket) : ℕ :=
  (columns.map fun cell => row cell.1 cell.2).sum

section Group

variable {Person : Type} [DecidableEq Person]

/-- **Apply `left` against the members' cells in `columns`** in proportion to
them, visiting the household in its order (`order`) so the last cent always
falls in the same place; with what is left to apply after. -/
def reduceAcross (order members : List Person) (columns : List (US.Category × Source))
    (basis : Person → Basket) (left : ℕ) : (Person → Basket) × ℕ :=
  let total := ((order.filter (· ∈ members)).map fun p => capacity columns (basis p)).sum
  let r := order.foldl (fun (st : (Person → Basket) × ℕ × ℕ) p =>
    if p ∈ members then
      let row := reduceRow columns (st.1 p) st.2.1 st.2.2
      (Function.update st.1 p row.1, row.2.1, row.2.2)
    else st) (basis, left, total)
  (r.1, r.2.1)

/-- **Restore the admitted gains** to the members' passive baskets in
proportion to the gains their sales source in each place, the last member in
`members` taking the last cent. -/
def restore (rows : Person → Sourced) : List Person → (Person → Basket) → (Source → ℕ) → Person → Basket
  | [], b, _ => b
  | p :: rest, b, left =>
    let admit := fun s => share (left s) ((rows p).gainAt s) ((rows p).gainAt s + (rest.map fun q => (rows q).gainAt s).sum)
    restore rows rest (Function.update b p fun c s => b p c s + if c = .passive then admit s else 0)
      (fun s => left s - admit s)

/-- **The members' baskets after their sales' losses** (`allocate`): the
losses allowable this year (§1211(b): the gains and the loss limit), used
foreign and domestic in proportion to the candidates; a domestic loss first
against domestic gains, then the capital limitation of §1.904(b)-1(a)
(`capitalWeights`); the admitted gains restored; and the losses left reduce,
under §904(f)(5), first the ordinary Canadian passive income, then the other
foreign income, then US income. A return whose sales have no loss keeps its
baskets. The forecast keeps no recapture accounts for later years. -/
def allocate (order members : List Person) (filing : US.Filing) (rows : Person → Sourced)
    (basis : Person → Basket) : Person → Basket :=
  let sum := fun f : Sourced → ℕ => (members.map fun p => f (rows p)).sum
  let candidates := sum (·.foreignLoss) + sum (·.domesticLoss)
  if candidates = 0 then basis else
  let used := min candidates (sum Sourced.gains + US.lossLimit filing)
  let foreign := share used (sum (·.foreignLoss)) candidates
  let domestic := used - foreign
  let gross := fun s => sum (·.gainAt s)
  let w := capitalWeights (gross .canada) (gross .resourced) foreign (domestic - gross .us)
  let admitted : Source → ℕ := fun
    | .us => gross .us - domestic
    | .canada => w.1
    | .resourced => w.2.1
  let stripped : Person → Basket := fun p c s =>
    if c = .passive ∧ p ∈ members then basis p c s - (rows p).gainAt s else basis p c s
  let restored := restore rows members stripped admitted
  let ordinary := reduceAcross order members [(.passive, .canada)] restored w.2.2.1
  let other := reduceAcross order members [(.passive, .resourced), (.general, .canada), (.general, .resourced)]
    ordinary.1 ordinary.2
  (reduceAcross order members [(.passive, .us), (.general, .us)] other.1 (other.2 + w.2.2.2)).1

end Group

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
