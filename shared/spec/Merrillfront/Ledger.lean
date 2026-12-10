module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The cash ledger

The smallest ledger that can lose or invent money: accounts hold cash, and
three operations move it. The claims this file exists to prove:

* `total_deposit`, `total_withdraw`, `total_transfer` — the household's total
  cash changes only by money that crosses its boundary. A transfer never
  changes it.
* `withdraw_isSome`, `transfer_isSome` — an operation is refused exactly when
  the account it draws on is short.

A third claim needs no theorem. Balances are natural numbers (`ℕ`), so no
balance is ever negative: such a ledger cannot be written down.
-/

@[expose] public section

namespace Merrillfront

-- `Account` is whatever type names an account. All we ask of it is that we
-- can tell two accounts apart (`DecidableEq`).
variable {Account : Type} [DecidableEq Account]

/-- How much cash each account holds, in cents. -/
abbrev Balances (Account : Type) := Account → ℕ

namespace Balances

/-- Add cash from outside the household to one account. -/
def deposit (b : Balances Account) (account : Account) (amount : ℕ) : Balances Account :=
  Function.update b account (b account + amount)

/-- Take cash out of the household from one account, or `none` if the account
does not hold that much. -/
def withdraw (b : Balances Account) (account : Account) (amount : ℕ) :
    Option (Balances Account) :=
  if amount ≤ b account then some (Function.update b account (b account - amount)) else none

/-- Move cash between two accounts: a withdrawal followed by a deposit. -/
def transfer (b : Balances Account) (source target : Account) (amount : ℕ) :
    Option (Balances Account) :=
  (b.withdraw source amount).map (·.deposit target amount)

/-! ## Which operations are accepted -/

/-- A withdrawal is accepted exactly when the account holds enough. -/
theorem withdraw_isSome (b : Balances Account) (account : Account) (amount : ℕ) :
    (b.withdraw account amount).isSome ↔ amount ≤ b account := by
  unfold withdraw
  split <;> simp [*]

/-- A transfer is accepted exactly when the source account holds enough. -/
theorem transfer_isSome (b : Balances Account) (source target : Account) (amount : ℕ) :
    (b.transfer source target amount).isSome ↔ amount ≤ b source := by
  simp [transfer, withdraw_isSome]

/-! ## Total cash is conserved -/

-- Adding up every account needs the household to have finitely many (`Fintype`).
variable [Fintype Account]

/-- All the cash the household holds. -/
def total (b : Balances Account) : ℕ := ∑ account, b account

/-- Setting one account's balance moves the total by exactly that change. -/
theorem total_update (b : Balances Account) (account : Account) (amount : ℕ) :
    total (Function.update b account amount) + b account = total b + amount := by
  unfold total
  rw [Finset.sum_update_of_mem (Finset.mem_univ account), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ b (Finset.mem_univ account)]
  omega

/-- A deposit raises the total by the amount deposited. -/
theorem total_deposit (b : Balances Account) (account : Account) (amount : ℕ) :
    (b.deposit account amount).total = b.total + amount := by
  have := total_update b account (b account + amount)
  unfold deposit
  omega

/-- An accepted withdrawal lowers the total by the amount withdrawn. -/
theorem total_withdraw (b after : Balances Account) (account : Account) (amount : ℕ)
    (accepted : b.withdraw account amount = some after) :
    after.total + amount = b.total := by
  unfold withdraw at accepted
  split at accepted
  · cases accepted
    have := total_update b account (b account - amount)
    omega
  · cases accepted

/-- An accepted transfer leaves the total unchanged. -/
theorem total_transfer (b after : Balances Account) (source target : Account) (amount : ℕ)
    (accepted : b.transfer source target amount = some after) :
    after.total = b.total := by
  simp only [transfer, Option.map_eq_some_iff] at accepted
  obtain ⟨debited, withdrawn, rfl⟩ := accepted
  have := total_withdraw b debited source amount withdrawn
  have := total_deposit debited target amount
  omega

end Balances

end Merrillfront
