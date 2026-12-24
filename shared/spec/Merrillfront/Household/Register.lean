module

public import Merrillfront.Core.Books.Spec
public import Merrillfront.Law.Taxed

/-!
# What was realized, beside the books

Each country's records keep the cost of each member's shares (`Books`).
Beside them the household keeps, for taxing what is realized:

* each member's gains realized in each country, where and when (`Realized`,
  `Law/Taxed.lean`); and
* each member's part of every sale, with the gain each country realized on
  it and whether it was held long-term (`Sold`), so that a year's returns
  source each sale on its own and tax the short-term gains as such, and so
  that a later purchase can be refused when it would bar a sale's loss.
-/

@[expose] public section

namespace Merrillfront.Books

/-- One member's part of one sale: its date, account and security, whether
the shares were held long-term by the US holding period (§1222), and the gain
each country realized on them. -/
structure Sold (Jurisdiction Account Security : Type) where
  date : Date
  account : Account
  security : Security
  long : Bool
  gain : Jurisdiction → ℤ

/-- What was realized: each member's gains in each country, and each member's
sales, in the order made. -/
structure Register (Jurisdiction Person Account Security : Type) where
  realized : Jurisdiction → Person → List (Realized Account)
  sold : Person → List (Sold Jurisdiction Account Security)

/-- A register that holds nothing. -/
def Register.empty {Jurisdiction Person Account Security : Type} : Register Jurisdiction Person Account Security :=
  ⟨fun _ _ => [], fun _ => []⟩

end Merrillfront.Books
