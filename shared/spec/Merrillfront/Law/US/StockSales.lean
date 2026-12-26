module

public import Merrillfront.Law.US.CapitalLoss
public import Merrillfront.Law.US.ForeignTaxCredit

/-!
# A return's sales of stock, in the limit on its foreign tax credit

The losses of a year's sales come off its gains by where each arises (`US/Year.lean` places them), and what is left of
them off other income: `allocate`. Ordinary portfolio stock alone: special stock, offices and the exceptions of Treas. Reg.
§1.865-2(b) are outside this model.
-/

@[expose] public section

namespace Merrillfront.Law.StockSales

/-- Allocate one balance's share of a reduction. The next balance sees
the remaining reduction and the total of the balances still to visit. -/
def reduceBalance (cell left total : ℕ) : ℕ × ℕ × ℕ :=
  let take := share (min left total) cell total
  (cell - take, left - take, total - cell)

/-- **A person's gains and losses of a year by where they arise**: the gains, the long-term ones among them (§1222), and the losses, which
all arise abroad (`US.Member.sourced`). -/
structure Sourced where
  gain : Source → ℕ
  long : Source → ℕ
  loss : ℕ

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

/-- **Apply `left` against the members' cells in `columns`**, in proportion to them, the last member taking the last cent; with what is left to
apply after. -/
def reduceAcross (columns : List (US.Category × Source)) : List Basket → ℕ → List Basket × ℕ
  | [], left => ([], left)
  | b :: rest, left =>
    let row := reduceRow columns b left ((b :: rest).map (capacity columns)).sum
    let others := reduceAcross columns rest row.2.1
    (row.1 :: others.1, others.2)

/-- **The members' baskets with the gains the limitation admits**, `left`, in place of all their sales source: in proportion to these, the last
member taking the last cent. -/
def restore : List (Sourced × Basket) → (Source → ℕ) → List Basket
  | [], _ => []
  | (r, b) :: rest, left =>
    let admit := fun s => share (left s) (r.gain s) (((r, b) :: rest).map (·.1.gain s)).sum
    (fun c s => if c = .passive then b c s - r.gain s + admit s else b c s) :: restore rest fun s => left s - admit s

/-- **The baskets of a return's `members` after their sales' losses**: the
losses allowable this year (§1211(b): the gains and the loss limit) come first
off the gains sourced in Canada (Treas. Reg. §1.904(b)-1(a)); the gains left are
restored; and the losses left reduce, under §904(f)(5), first the ordinary
Canadian passive income, then the other foreign income, then US income. The
forecast keeps no recapture accounts for later years. -/
def allocate (members : List (Sourced × Basket)) : List Basket :=
  let sum := fun f : Sourced → ℕ => (members.map (f ·.1)).sum
  let gross := fun s => sum (·.gain s)
  let used := min (sum (·.loss)) (gross .canada + gross .resourced + gross .us + US.lossLimit)
  let admitted := fun s => if s = .canada then gross .canada - used else gross s
  let ordinary := reduceAcross [(.passive, .canada)] (restore members admitted) (used - gross .canada)
  let other := reduceAcross [(.passive, .resourced), (.general, .canada), (.general, .resourced)] ordinary.1 ordinary.2
  (reduceAcross [(.passive, .us), (.general, .us)] other.1 other.2).1

end Merrillfront.Law.StockSales
