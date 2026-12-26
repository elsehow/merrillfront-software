module

public import Merrillfront.Law.Returns
public import Merrillfront.Law.US.Paying
public import Merrillfront.Law.Canada.Paying

/-!
# What a year's returns set for the next year

The tax engine, the Rust in `taxes`, returns a year's returns (`Returns.of`) and
what follows from them (`Assessed`): the US tax of the year before that they
refund, by carrying back (`Returns.refund`); the base of the next year's US
instalments, each return's tax, at 110 percent above the adjusted gross income
§6654(d)(1)(C) sets (`usBase`); and the base of Canada's, each person's net tax
owing, or nothing if it and the year before's were each at most the threshold
(`canadaBase`). It is proved to in `RustTaxes.Returned.assess_`.
-/

@[expose] public section

namespace Merrillfront.Law.Engine

variable {Person Account : Type}

/-- **The base of the next year's US instalments**: each return's tax, at 110
percent if its adjusted gross income was over §6654(d)(1)(C)'s threshold
(`US.priorYear`). -/
def usBase (r : Returns Person Account) : ℕ :=
  total r.us fun u => US.priorYear u.due u.agi

/-- **The base of the next year's Canadian instalments**: each person's net tax
owing (`Canada.Carry.owing`), or nothing if it and the year before's, which
they carried in, were each at most the threshold of the year's amounts
`rates` (s. 156.1(2)(b); `Canada.exempt`). -/
def canadaBase [FinEnum Person] (rates : Canada.Rates) (r : Returns Person Account) (carried : Person → Carry) : ℕ :=
  total (FinEnum.toList Person) fun p =>
    let owing := (r.canada p).carries.owing
    if Canada.exempt rates owing (carried p).canada.owing then 0 else owing

/-- **What the engine returns for a year**: the returns, what they refund of
the year before's US tax, and the bases of the next year's instalments. -/
structure Assessed (Person : Type) where
  returns : Returns Person ℕ
  refund : ℕ
  usBase : ℕ
  canadaBase : ℕ

end Merrillfront.Law.Engine
