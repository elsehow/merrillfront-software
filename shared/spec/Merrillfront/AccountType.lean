/-!
# Account types

The tax wrapper an account sits in. `AccountType` transcribes the Rust enum in
`shared/crates/domain/src/account_type.rs`.

The Rust classifies account types in many places, each with its own `match`.
This file transcribes four of those classifiers, then proves how they relate.
Nothing in the Rust checks those relationships today: each `match` could
change without the others noticing.

`Member` is whatever type names a household member. The spec never looks
inside it, so it is a parameter, like `σ` and `α` in the NFA exercise.
-/

namespace Merrillfront

/-- The tax wrapper an account sits in. -/
inductive AccountType (Member : Type) where
  /-- US non-registered brokerage account. -/
  | taxable
  | traditionalIra
  | rothIra
  | plan401k
  | plan457b
  /-- University of California Retirement Plan. -/
  | ucrp
  | hsa
  /-- US 529 college savings, for one named beneficiary. -/
  | plan529 (beneficiary : Member)
  | rrsp
  | tfsa
  /-- Cash value of a permanent life-insurance policy. -/
  | insuranceCashValue
  /-- Canadian non-registered brokerage account. -/
  | caNonRegistered
  /-- Bank cash: checking, savings, money market. -/
  | cash
deriving DecidableEq, Repr

namespace AccountType

variable {Member : Type}

/-! ## Four classifiers, as the Rust has them -/

/-- A brokerage account whose gains are taxed when realized.
Rust: `taxable` in `tax/src/ca/acb_book.rs`, and again in `strategy/src/funding.rs`. -/
def IsTaxable : AccountType Member → Prop
  | taxable | caNonRegistered => True
  | _ => False

/-- The household can spend from it with no retirement or qualified-use condition.
Rust: `AccountType::is_unrestricted_funding`. -/
def IsUnrestrictedFunding : AccountType Member → Prop
  | cash | taxable | caNonRegistered => True
  | _ => False

/-- When a dividend paid inside the account is taxed. -/
inductive DividendTax where
  /-- In the year it is paid. -/
  | current
  /-- Not until money leaves the wrapper. -/
  | deferred
deriving DecidableEq, Repr

/-- How a dividend paid inside the account is taxed. `none` means the model has
no treatment for that wrapper yet.
Rust: `account_tax` in `sim/src/foreign_dividend.rs`. -/
def dividendTax : AccountType Member → Option DividendTax
  | taxable | caNonRegistered | cash => some .current
  | traditionalIra | rothIra | plan401k | plan457b | ucrp | rrsp => some .deferred
  | tfsa | hsa | plan529 _ | insuranceCashValue => none

/-- The order in which accounts are drained to pay tax, lowest first.
Rust: `tax_drain_tier` in `sim/src/portfolio_state/funding.rs`. -/
def drainTier : AccountType Member → Nat
  | cash => 0
  | taxable | caNonRegistered => 1
  | tfsa => 2
  | traditionalIra | plan401k | plan457b | rrsp | ucrp | hsa | insuranceCashValue => 3
  | rothIra => 4
  | plan529 _ => 5

/-! ## Deciding the propositions

`IsTaxable t` is a proposition (`Prop`): a statement, which one proves. It is
not a `Bool`, which one computes. For a statement this simple the two meet:
the instances below tell Lean how to compute whether it holds, which is what
lets `decide` prove it and `#eval decide (...)` print it. -/

instance : DecidablePred (IsTaxable (Member := Member)) := fun t => by
  cases t <;> unfold IsTaxable <;> infer_instance

instance : DecidablePred (IsUnrestrictedFunding (Member := Member)) := fun t => by
  cases t <;> unfold IsUnrestrictedFunding <;> infer_instance

/-! ## How the classifiers relate -/

/-- The unrestricted accounts are the taxable brokerage accounts, plus cash. -/
theorem isUnrestrictedFunding_iff (t : AccountType Member) :
    t.IsUnrestrictedFunding ↔ t.IsTaxable ∨ t = cash := by
  cases t <;> simp [IsUnrestrictedFunding, IsTaxable]

/-- The household can spend freely from exactly the accounts whose dividends
are taxed as they are paid. Two Rust crates each hold one side of this. -/
theorem isUnrestrictedFunding_iff_dividendTax_current (t : AccountType Member) :
    t.IsUnrestrictedFunding ↔ t.dividendTax = some .current := by
  cases t <;> simp [IsUnrestrictedFunding, dividendTax]

/-- The unrestricted accounts are exactly the first two drain tiers. -/
theorem isUnrestrictedFunding_iff_drainTier (t : AccountType Member) :
    t.IsUnrestrictedFunding ↔ t.drainTier ≤ 1 := by
  cases t <;> simp [IsUnrestrictedFunding, drainTier]

/-- So tax is paid from every unrestricted account before any restricted one. -/
theorem drainTier_lt_of_unrestricted (a b : AccountType Member)
    (ha : a.IsUnrestrictedFunding) (hb : ¬ b.IsUnrestrictedFunding) :
    a.drainTier < b.drainTier := by
  rw [isUnrestrictedFunding_iff_drainTier] at ha hb
  omega

end AccountType

end Merrillfront
