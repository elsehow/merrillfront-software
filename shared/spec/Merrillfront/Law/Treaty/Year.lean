module

public import Merrillfront.Law.Treaty.CanadaUS
public import Merrillfront.Law.US.Year
public import Merrillfront.Law.Canada.Year

/-!
# The treaty between the two returns

Art. XXIV(4) to (6), for US citizens resident in Canada. Neither country's law knows the other's; what each must know of the other's tax
passes here, in one of two records.
-/

@[expose] public section

namespace Merrillfront.Law.CanadaUS

/-- **What the US tells Canada** of a person's income of each kind that arises in the US (XXIV(3)). -/
structure FromUS where
  /-- The US tax on it, paid or accrued. -/
  tax : Kind → ℕ
  /-- "the amount of the tax that would be paid to the United States if the resident were not a United States citizen". -/
  ifNotCitizen : Kind → ℕ

/-- **What Canada tells the US** of a person: nothing but noughts, if it does not tax them. -/
structure FromCanada where
  /-- The Canadian tax on their income of each kind, by where it arises. -/
  tax : Kind → Source → ℕ := fun _ _ => 0
  /-- "the deduction referred to in subparagraph (a)" from it: for the US tax on income of each kind that arises in the US. -/
  deduction : Kind → ℕ := fun _ => 0

section
variable (us : FromUS) (canada : FromCanada) (k : Kind)

/-- **The credit the US allows on income arising in the US** (XXIV(4)(b), (5)(c), (6)). -/
def credit : ℕ := usCredit (us.tax k) (us.ifNotCitizen k) (canada.tax k .us) (canada.deduction k)

/-- **"the income tax paid or accrued to Canada after the deduction"**, less what that credit relieves: to the US, a foreign tax like
any other. -/
def left (s : Source) : ℕ :=
  if s = .us then leftover (us.tax k) (us.ifNotCitizen k) (canada.tax k .us) (canada.deduction k) else canada.tax k s

end

/-- **What the treaty reads of a person**: their year as each country reads it (as Canada does, if it taxes them); and the items that
arise in the US, with whether they are married, for what a non-citizen would pay. -/
structure Resident where
  american : US.Member
  canadian : Option Canada.Member
  arising : List (ℕ × Item)
  married : Bool

/-- **A year's returns**: the US's, and each person's Canadian one. -/
structure Year (Person : Type) where
  us : List (US.Assessed Person)
  canada : Person → Option Canada.Assessed

section
variable {Person : Type} [DecidableEq Person] (us : US.Rates) (ca : Canada.Rates) (returns : List (List Person × US.Filing))
  (of : Person → Resident) (p : Person)

/-- The US taxes its citizens as if there were no treaty (XXIX(2)(a)). -/
def fromUS : FromUS where
  tax k := (returns.find? (p ∈ ·.1)).elim 0 fun r => US.homeTax us r.2 (r.1.map fun q => (of q).american.received) (of p).american.received k
  ifNotCitizen k := nonCitizenTax us (of p).married ((of p).arising.filter (·.2.kind = k))

/-- Canada deducts that tax from its own, but no more than a non-citizen would pay ((4)(a), (5)(a), (b)). -/
def canadian : Option Canada.Assessed :=
  (of p).canadian.map fun x => Canada.assess ca x ⟨(fromUS us returns of p).tax, (fromUS us returns of p).ifNotCitizen⟩

def fromCanada : FromCanada := (canadian us ca returns of p).elim {} fun c => ⟨c.bears, c.credited⟩

/-- **A year under both countries' law, in the treaty's order**, of the people `of` on the US returns `returns`. The US credits Canada's tax
after that deduction, but not against what Canada deducted ((4)(b), (5)(c), (6)). -/
def year : Year Person where
  us := returns.map fun r => US.assess us r.2 r.1 (fun p => (of p).american)
    (fun p => left (fromUS us returns of p) (fromCanada us ca returns of p))
    fun p => (Kind.all.map (credit (fromUS us returns of p) (fromCanada us ca returns of p))).sum
  canada := canadian us ca returns of

end

end Merrillfront.Law.CanadaUS
