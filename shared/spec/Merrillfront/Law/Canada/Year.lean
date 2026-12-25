module

public import Merrillfront.Law.Canada.IncomeTax
public import Merrillfront.Law.Canada.Carryover
public import Merrillfront.Law.Canada.Paying

/-!
# A Canadian return for a year: the one thing anyone asks Canada

`assess` reads one person's year (`Member`) and the tax another country charges on it (`Foreign`), and gives their return and what
they carry into the next year.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **What one person carries from year to year in Canada**: the minimum tax of the 7 preceding years (s. 120.2), and the gifts of the 5
preceding years not yet claimed (s. 118.1(1), "total charitable gifts"). -/
structure Carry where
  minimum : Forward 7
  /-- The RRSP deduction limit for the year (s. 146(1); T4040, Chart 3): the
  room left, with what the year before's earned income adds. -/
  rrspRoom : ℕ
  /-- Their net capital losses of earlier years not yet deducted (s. 111(1)(b)). -/
  losses : ℕ
  gifts : Forward 5
  /-- Their net tax owing for the year before (s. 156.1(1)), which the next
  year's instalments read (s. 156.1(2)(b)). -/
  owing : ℕ

/-- Nothing carried. -/
def Carry.none : Carry := ⟨.none 7, 0, 0, .none 5, 0⟩

/-- **One person's year as Canada reads it.** -/
structure Member where
  /-- Their income, line by line, before what s. 20(11) deducts. -/
  income : Income
  /-- What is taxed of it, by kind and by where it arises, but for gains. -/
  arising : Law.Income
  /-- 65 or older before the end of the year (s. 118(2)). -/
  aged : Bool
  deathYear : Bool
  /-- What they gave in the year (s. 118.1(1)). -/
  given : ℕ
  /-- What they paid into an RRSP (s. 146(5)). -/
  premiums : ℕ
  /-- What was withheld from them toward the year's tax (s. 153). -/
  withheld : ℕ
  carried : Carry

/-- **Tax another country charges** on each kind of income arising there: what was `paid`, and the most Canada need credit of it. -/
structure Foreign where
  paid : Kind → ℕ
  most : Kind → ℕ

/-- **A Canadian return for the year.** -/
structure Assessed where
  filed : Return
  federal : ℕ
  provincial : ℕ
  /-- The OAS recovery tax. -/
  recovery : ℕ
  /-- CPP, CPP2 and EI on wages (`Canada/Payroll.lean`). -/
  contributions : ℕ
  /-- The tax before the credit for foreign tax, and what it is on, by kind and source. -/
  before : ℕ
  base : Law.Income
  /-- That credit (s. 126(1)), which is one for the country, divided among the kinds of income by what may be credited of the tax on each:
  **our reading**. -/
  credited : Kind → ℕ
  /-- What the year did with the minimum tax and the gifts carried. -/
  minimum : Forward.Moved
  gifts : Forward.Moved
  /-- What they carry out. -/
  carries : Carry

namespace Assessed

/-- What the return owes for the year. -/
def due (a : Assessed) : ℕ := a.federal + a.provincial + a.recovery + a.contributions

/-- The tax each kind of income from each source bears, by taxable income, before the credit for foreign tax. -/
def bears (a : Assessed) (k : Kind) (s : Source) : ℕ := share a.before (a.base.amount k s) a.base.total

end Assessed

section
variable (r : Rates) (x : Member) (foreign : Foreign)

namespace Member

/-- s. 20(11): the foreign tax over 15% of income from property, which is deducted from the income. -/
def deducted : ℕ := (Kind.all.map fun k => overFifteen k (x.arising.amount k .us) (foreign.paid k)).sum

/-- s. 126(7): the rest of it, up to the most Canada need credit. -/
def creditable (k : Kind) : ℕ := min (nonBusinessIncomeTax k (x.arising.amount k .us) (foreign.paid k)) (foreign.most k)

/-- **The return**, with everything claimed that may be. -/
def filed : Return :=
  { income := { x.income with interest := x.income.interest - x.deducted foreign }
    aged := x.aged, deathYear := x.deathYear, carried := x.carried.minimum.left.sum, netCapitalLosses := x.carried.losses
    gifts := x.carried.gifts.left.sum + x.given
    rrspDeduction := deduction x.premiums x.premiums x.carried.rrspRoom
    foreign := (Kind.all.map fun k => x.arising.amount k .us).sum - x.deducted foreign
    foreignTax := (Kind.all.map (x.creditable foreign)).sum }

/-- What is taxed, by kind and source: gains arise in Canada, net of losses (ss. 38(a), 111(1)(b)), and what s. 20(11) deducts comes off
dividends. -/
def base : Law.Income :=
  let f := x.filed foreign
  ⟨fun k s => if k = .gains then (if s = .canada then f.income.capital - f.lossDeduction else 0)
    else x.arising.amount k s - if k = .dividends ∧ s = .us then x.deducted foreign else 0⟩

end Member

/-- **A Canadian return for the year**, with its credit for the tax another country charges. -/
def assess : Assessed :=
  let f := x.filed foreign
  let before := Return.tax r { f with foreignTax := 0 }
  let minimum := x.carried.minimum.year (f.carryRoom r) (f.additionalTax r)
  let gifts := x.carried.gifts.year (f.totalGifts r) x.given
  let wages := f.income.employment
  { filed := f, federal := f.federal r, provincial := f.provincial r, recovery := f.recovery r
    contributions := r.payroll.baseCpp.tax wages + r.payroll.enhanced.tax wages + r.payroll.premium.tax (wages - f.income.topUp)
    before, base := x.base foreign
    credited := fun k => share (before - Return.tax r f) (x.creditable foreign k) f.foreignTax
    minimum := minimum.2, gifts := gifts.2
    carries :=
      { minimum := minimum.1, rrspRoom := x.carried.rrspRoom - f.rrspDeduction + newRoom r.rrspLimit wages 0
        losses := f.lossesOut, gifts := gifts.1, owing := netTaxOwing (Return.tax r f) x.withheld } }

end

end Merrillfront.Law.Canada
