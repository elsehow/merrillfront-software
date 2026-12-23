module

public import Merrillfront.Core.Books.Spec
public import Merrillfront.Law.Taxed

/-!
# What each country keeps beside the books

Each country's records keep the cost of each member's shares (`Books`).
Beside them each country keeps, for matching a loss to the shares that
replace it and for taxing what is realized:

* each taxpayer's part of every block acquired, in the order made, with how
  many of its shares have replaced a loss (`Acquisition`);
* every taxpayer's sale at a loss still to be matched, in the order made
  (`Loss`, `Law/WashSale.lean`); and
* each member's gains realized, where and when (`Realized`,
  `Law/Taxed.lean`); and
* each member's part of every sale, with the gain each country realized on
  it and whether it was held long-term (`Sold`), so that a year's returns
  source each sale on its own and tax the short-term gains as such.

A loss and an acquisition are each one taxpayer's. The matching rules
(`matchAll`) read them through the account they name: for this register, a
holder (`Holder`), the taxpayer with the account and the security. So whose
acquisitions count against whose losses is said of taxpayers and their
spouses (`Matching.ofSpouses`), and the order of matching is the regulation's, over
every taxpayer's losses in the order of their sales.
-/

@[expose] public section

namespace Merrillfront.Books

/-- Who holds a lot, as the matching rules read it: the taxpayer, the account,
and the security. -/
abbrev Holder (Person Account Security : Type) := Person × Account × Security

/-- One taxpayer's part of a block as acquired: the block's account and slot,
its security and trade date, the taxpayer, the shares of it they acquired,
and how many of those have replaced a loss in this country, never more than
they acquired. -/
structure Acquisition (Person Account Security : Type) where
  account : Account
  slot : ℕ
  security : Security
  acquired : Date
  member : Person
  shares : ℕ
  used : ℕ
  used_le : used ≤ shares

/-- One member's part of one sale: its date and account, whether the shares
were held long-term by the US holding period (§1222), and the gain each
country realized on them. -/
structure Sold (Jurisdiction Account : Type) where
  date : Date
  account : Account
  long : Bool
  gain : Jurisdiction → ℤ

/-- What each country keeps beside its records: each taxpayer's acquisitions
and losses still to be matched, each in the order made, each member's gains
realized, and each member's sales in the order made. -/
structure Register (Jurisdiction Person Account Security Wrapper : Type) where
  acquisitions : Jurisdiction → List (Acquisition Person Account Security)
  losses : Jurisdiction → List (Loss (Holder Person Account Security) Security Wrapper)
  realized : Jurisdiction → Person → List (Realized Account)
  sold : Person → List (Sold Jurisdiction Account)

/-- A register that holds nothing. -/
def Register.empty {Jurisdiction Person Account Security Wrapper : Type} :
    Register Jurisdiction Person Account Security Wrapper :=
  ⟨fun _ => [], fun _ => [], fun _ _ => [], fun _ => []⟩

end Merrillfront.Books

namespace Merrillfront

/-- What the matching rules are told, said of taxpayers: which securities are
identical, and whose acquisitions count against a taxpayer's loss: their own,
and their spouse's (s. 251.1(1)(a): a spouse or common-law partner; Pub. 550:
a spouse), whatever account holds them. Who is whose spouse is read from the
facts, as each country's law reads them. -/
def Matching.ofSpouses {Person Account Security : Type} [DecidableEq Person] (identical : Security → Security → Bool)
    (spouse : Person → Option Person) : Matching (Books.Holder Person Account Security) Security :=
  ⟨identical, fun sold bought => sold.1 == bought.1 || spouse sold.1 == some bought.1⟩

end Merrillfront
