/-!
# Jurisdictions

Whose tax rules apply. The types here are transcriptions of Rust enums:

* `Country`, `UsState`, `CaProvince` — `shared/crates/domain/src/country.rs`
* `Jurisdiction` — `shared/crates/domain/src/jurisdiction.rs`
* `TaxJurisdiction` — `shared/crates/tax/src/annual.rs` (`Jurisdiction`) and its
  hand-kept copy in `shared/crates/cashflow/src/event.rs` (`TaxJurisdiction`)

The functions `country`, `federal` and `toJurisdiction`, and every theorem, are
new. The Rust has no counterpart for them; they say out loud what the enum
names only suggest.
-/

namespace Merrillfront

/-- The country a piece of income comes from. `international` is everywhere
that is neither the United States nor Canada. -/
inductive Country where
  | unitedStates
  | canada
  | international
deriving DecidableEq, Repr

/-- The fifty states and the District of Columbia, by postal code. Upper case
so that California (`UsState.CA`) cannot be read as Canada. -/
inductive UsState where
  | AL | AK | AZ | AR | CA | CO | CT | DE | FL | GA | HI | ID | IL | IN | IA | KS | KY
  | LA | ME | MD | MA | MI | MN | MS | MO | MT | NE | NV | NH | NJ | NM | NY | NC | ND
  | OH | OK | OR | PA | RI | SC | SD | TN | TX | UT | VT | VA | WA | WV | WI | WY | DC
deriving DecidableEq, Repr

/-- The ten provinces and three territories, by postal code. -/
inductive CaProvince where
  | AB | BC | MB | NB | NL | NS | NT | NU | ON | PE | QC | SK | YT
deriving DecidableEq, Repr

/-- A government that levies tax: a federal one, or one state or province. -/
inductive Jurisdiction where
  | usFederal
  | caFederal
  | usState (state : UsState)
  | caProvince (province : CaProvince)
deriving DecidableEq, Repr

namespace Jurisdiction

/-- The country a jurisdiction belongs to. -/
def country : Jurisdiction → Country
  | usFederal | usState _ => .unitedStates
  | caFederal | caProvince _ => .canada

/-- The federal jurisdiction above this one. A federal jurisdiction is its own. -/
def federal : Jurisdiction → Jurisdiction
  | usFederal | usState _ => usFederal
  | caFederal | caProvince _ => caFederal

/-- Going up to the federal level twice is the same as going up once.

How to read the proof: `cases j` splits into the four ways a jurisdiction can
be built, and `<;> rfl` closes each one by computing both sides and seeing
that they are the same term. -/
theorem federal_federal (j : Jurisdiction) : j.federal.federal = j.federal := by
  cases j <;> rfl

/-- A state or province is in the same country as its federal jurisdiction. -/
theorem country_federal (j : Jurisdiction) : j.federal.country = j.country := by
  cases j <;> rfl

/-- No jurisdiction we model is "international": we only know US and Canadian
tax rules. -/
theorem country_ne_international (j : Jurisdiction) : j.country ≠ .international := by
  cases j <;> simp [country]

/-- Each country has exactly one federal jurisdiction: two jurisdictions share
a federal level exactly when they are in the same country. -/
theorem federal_eq_iff_country_eq (j k : Jurisdiction) :
    j.federal = k.federal ↔ j.country = k.country := by
  cases j <;> cases k <;> simp [federal, country]

end Jurisdiction

/-- The jurisdictions the tax engine computes a return for today. -/
inductive TaxJurisdiction where
  | us
  | ca
  | bc
deriving DecidableEq, Repr

namespace TaxJurisdiction

/-- Where each computed return sits among all jurisdictions. -/
def toJurisdiction : TaxJurisdiction → Jurisdiction
  | us => .usFederal
  | ca => .caFederal
  | bc => .caProvince .BC

/-- Different computed returns belong to different jurisdictions. -/
theorem toJurisdiction_injective (a b : TaxJurisdiction)
    (h : a.toJurisdiction = b.toJurisdiction) : a = b := by
  cases a <;> cases b <;> simp [toJurisdiction] at h <;> rfl

/-- The Rust says this in a comment: "`Bc`, provincial sub-jurisdiction of
`Ca`". Here it is a checked fact. -/
theorem bc_federal : bc.toJurisdiction.federal = ca.toJurisdiction := rfl

end TaxJurisdiction

end Merrillfront
