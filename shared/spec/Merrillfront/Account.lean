import Merrillfront.AccountType

/-!
# Accounts

`Account` and `TaxAttribution` transcribe the Rust in
`shared/crates/portfolio/src/state.rs` and
`shared/crates/domain/src/tax_attribution.rs`.

The Rust `Account` is plain data with public fields, so nothing stops a
program from building one with no owner, or one that closed before it opened.
`Account.WellFormed` says which accounts make sense. `close` and `retitle`
mirror what the Rust account projection does on `Closed` and `Retitled`
events, and the theorems say exactly when they keep an account well formed.

Two parts of `WellFormed` are proposals, not transcriptions: the Rust neither
states nor checks them. They are marked below.
-/

namespace Merrillfront

/-- A calendar day, as a day number. The spec only ever compares dates. -/
abbrev Date := Nat

/-- The currency an account holds. Rust: `CurrencyFacet`. -/
inductive Currency where
  | usd
  | cad
deriving DecidableEq, Repr

/-- Who reports an account's income, and on which return.

The Rust uses sets and maps here. This spec uses lists and never depends on
their order; `WellFormed` rules out repeats. -/
inductive TaxAttribution (Member : Type) where
  /-- One person reports all of it. -/
  | soleOwner (member : Member)
  /-- Each contributor reports the given fraction of it. -/
  | splitByContribution (shares : List (Member × Rat))
  /-- The members report all of it together on a joint return. -/
  | jointAndSeveral (members : List Member)
deriving DecidableEq, Repr

namespace TaxAttribution

variable {Member : Type}

/-- An attribution makes sense when no member is listed twice and, if the
income is split, each share is a fraction between 0 and 1 and the shares add
up to the whole.

The Rust accepts a sum within 0.000001 of 1. The spec asks for exactly 1. -/
def WellFormed : TaxAttribution Member → Prop
  | soleOwner _ => True
  | splitByContribution shares =>
      (shares.map (·.1)).Nodup
      ∧ (∀ share ∈ shares, 0 ≤ share.2 ∧ share.2 ≤ 1)
      ∧ (shares.map (·.2)).sum = 1
  | jointAndSeveral members => members.Nodup

end TaxAttribution

/-- An account, as the account projection reports it.

`AccountId`, `Member` and `BrokerageId` are whatever types name those things. -/
structure Account (AccountId Member BrokerageId : Type) where
  id : AccountId
  /-- Who holds title at the brokerage. Separate from who reports the income. -/
  legalOwners : List Member
  taxAttribution : TaxAttribution Member
  accountType : AccountType Member
  brokerage : Option BrokerageId
  openedAt : Date
  /-- `none` while the account is open. -/
  closedAt : Option Date
  currency : Currency
deriving DecidableEq, Repr

namespace Account

variable {AccountId Member BrokerageId : Type}

/-- Which accounts make sense. -/
structure WellFormed (a : Account AccountId Member BrokerageId) : Prop where
  /-- Proposal: somebody owns the account. -/
  has_owner : a.legalOwners ≠ []
  /-- Nobody is listed as an owner twice. -/
  owners_distinct : a.legalOwners.Nodup
  attribution : a.taxAttribution.WellFormed
  /-- Proposal: an account does not close before it opens. -/
  closed_after_opened : ∀ closed, a.closedAt = some closed → a.openedAt ≤ closed

/-- Record that the account closed on `date`. Rust: `AccountEvent::Closed`. -/
def close (a : Account AccountId Member BrokerageId) (date : Date) :
    Account AccountId Member BrokerageId :=
  { a with closedAt := some date }

/-- Hand the account to new owners, for example a surviving spouse.
Rust: `AccountEvent::Retitled`. -/
def retitle (a : Account AccountId Member BrokerageId)
    (owners : List Member) (attribution : TaxAttribution Member) :
    Account AccountId Member BrokerageId :=
  { a with legalOwners := owners, taxAttribution := attribution }

/-- Closing a well-formed account leaves it well formed exactly when the
closing date is not before the opening date. -/
theorem close_wellFormed_iff (a : Account AccountId Member BrokerageId) (date : Date)
    (h : a.WellFormed) : (a.close date).WellFormed ↔ a.openedAt ≤ date := by
  constructor
  · intro closed
    exact closed.closed_after_opened date rfl
  · intro not_before
    refine ⟨h.has_owner, h.owners_distinct, h.attribution, ?_⟩
    intro closed is_closed
    cases is_closed
    exact not_before

/-- Retitling a well-formed account leaves it well formed when the new owners
and the new attribution make sense. -/
theorem retitle_wellFormed (a : Account AccountId Member BrokerageId)
    (owners : List Member) (attribution : TaxAttribution Member)
    (h : a.WellFormed) (has_owner : owners ≠ []) (distinct : owners.Nodup)
    (attribution_ok : attribution.WellFormed) :
    (a.retitle owners attribution).WellFormed :=
  ⟨has_owner, distinct, attribution_ok, h.closed_after_opened⟩

/-- Retitling changes who owns the account and who reports its income, and
nothing else. -/
theorem retitle_keeps (a : Account AccountId Member BrokerageId)
    (owners : List Member) (attribution : TaxAttribution Member) :
    (a.retitle owners attribution).id = a.id
    ∧ (a.retitle owners attribution).accountType = a.accountType
    ∧ (a.retitle owners attribution).brokerage = a.brokerage
    ∧ (a.retitle owners attribution).openedAt = a.openedAt
    ∧ (a.retitle owners attribution).closedAt = a.closedAt
    ∧ (a.retitle owners attribution).currency = a.currency :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Account

end Merrillfront
