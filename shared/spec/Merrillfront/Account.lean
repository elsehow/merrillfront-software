import Merrillfront.AccountType

/-!
# Accounts

What an account is. The types here are well formed by construction: each
carries proofs of its own rules, so a value that breaks a rule cannot be
built. There is no separate "is this account valid?" property to check.

A rule looks like a field whose type is a statement:

    nonempty : members ≠ [] := by decide

To build the value you must supply a proof of the statement. The part after
`:=` is a default: Lean tries that tactic for you, so for concrete values you
usually write nothing.

Because outputs are valid by their type, "this update keeps the account valid"
is not a theorem here. It is the return type of the update. What still needs
a theorem is which updates are accepted: see `close_isSome_iff`.
-/

namespace Merrillfront

/-- A calendar day, as a day number. The spec only ever compares dates. -/
abbrev Date := Nat

/-- The currency an account holds. -/
inductive Currency where
  | usd
  | cad
deriving DecidableEq, Repr

/-- A fraction of an account's income: a number from 0 to 1. -/
structure ContributionShare where
  value : Rat
  nonneg : 0 ≤ value := by grind
  le_one : value ≤ 1 := by grind
deriving DecidableEq, Repr

/-- The people who hold title to an account: at least one, none listed twice.
The order of the list means nothing. -/
structure Owners (Member : Type) where
  members : List Member
  nonempty : members ≠ [] := by decide
  distinct : members.Nodup := by decide
deriving DecidableEq, Repr

/-- Who reports an account's income, and on which return. -/
inductive TaxAttribution (Member : Type) where
  /-- One person reports all of it. -/
  | soleOwner (member : Member)
  /-- Each contributor reports their share. Nobody is listed twice, and the
  shares add up to the whole. -/
  | splitByContribution (shares : List (Member × ContributionShare))
      (distinct : (shares.map (·.1)).Nodup := by decide)
      (whole : (shares.map (·.2.value)).sum = 1 := by grind)
  /-- The members report all of it together on a joint return. -/
  | jointAndSeveral (members : List Member)
      (distinct : members.Nodup := by decide)
deriving DecidableEq, Repr

/-- An account. `AccountId`, `Member` and `BrokerageId` are whatever types
name those things; the spec never looks inside an id. -/
structure Account (AccountId Member BrokerageId : Type) where
  id : AccountId
  /-- Who holds title at the brokerage. Separate from who reports the income. -/
  legalOwners : Owners Member
  taxAttribution : TaxAttribution Member
  accountType : AccountType Member
  brokerage : Option BrokerageId
  openedAt : Date
  /-- `none` while the account is open. -/
  closedAt : Option Date
  /-- An account does not close before it opens. -/
  closed_after_opened : ∀ closed, closedAt = some closed → openedAt ≤ closed := by simp
  currency : Currency
deriving DecidableEq, Repr

namespace Account

variable {AccountId Member BrokerageId : Type}

/-- Record that the account closed on `date`. Refused (`none`) when `date` is
before the account opened, because no such account exists. -/
def close (a : Account AccountId Member BrokerageId) (date : Date) :
    Option (Account AccountId Member BrokerageId) :=
  if not_before : a.openedAt ≤ date then
    some { a with
      closedAt := some date
      closed_after_opened := by
        intro closed is_closed
        cases is_closed
        exact not_before }
  else
    none

/-- Hand the account to new owners, for example a surviving spouse. This
cannot fail: `Owners` and `TaxAttribution` values are already valid. -/
def retitle (a : Account AccountId Member BrokerageId)
    (owners : Owners Member) (attribution : TaxAttribution Member) :
    Account AccountId Member BrokerageId :=
  { a with legalOwners := owners, taxAttribution := attribution }

/-- Closing is accepted exactly when the date is not before the opening date.
Without this, a `close` that refused every date would satisfy its type. -/
theorem close_isSome_iff (a : Account AccountId Member BrokerageId) (date : Date) :
    (a.close date).isSome ↔ a.openedAt ≤ date := by
  unfold close
  split <;> simp [*]

/-- When closing is accepted, the result is closed on that date and is
otherwise the same account. -/
theorem close_eq_some (a b : Account AccountId Member BrokerageId) (date : Date)
    (h : a.close date = some b) :
    b.closedAt = some date
    ∧ b.id = a.id
    ∧ b.legalOwners = a.legalOwners
    ∧ b.taxAttribution = a.taxAttribution
    ∧ b.accountType = a.accountType
    ∧ b.brokerage = a.brokerage
    ∧ b.openedAt = a.openedAt
    ∧ b.currency = a.currency := by
  unfold close at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- Retitling changes who owns the account and who reports its income, and
nothing else. -/
theorem retitle_keeps (a : Account AccountId Member BrokerageId)
    (owners : Owners Member) (attribution : TaxAttribution Member) :
    (a.retitle owners attribution).id = a.id
    ∧ (a.retitle owners attribution).accountType = a.accountType
    ∧ (a.retitle owners attribution).brokerage = a.brokerage
    ∧ (a.retitle owners attribution).openedAt = a.openedAt
    ∧ (a.retitle owners attribution).closedAt = a.closedAt
    ∧ (a.retitle owners attribution).currency = a.currency :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Account

end Merrillfront
