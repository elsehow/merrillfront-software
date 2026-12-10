module

public import Merrillfront.Ledger.Spec
public import Aeneas

/-!
# What it means to implement the ledger

`LedgerImpl` is the request we make of whoever writes the real code. They
choose how a ledger and an account are represented (`RustLedger`,
`RustAccount`) and supply the three operations. They must also say how a
ledger from the specification is written in their representation (`encode`,
`account`), and prove that their operations do exactly what the specification
does. Lean accepts no `LedgerImpl` without the proofs.

Rust code translated by Aeneas returns a `Result`, because Rust can panic.
`f x ⦃ r => P r ⦄` reads "running `f x` finishes without panicking and returns
an `r` for which `P r` holds".

Rust's `u64` is bounded and the specification's `ℕ` is not, so each claim
holds while the household's total cash fits in a `u64` (`U64.max`). That is
about 184 quadrillion dollars.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront

/-- An implementation of the ledger for the accounts in `Account`. -/
structure LedgerImpl (Account : Type) [Fintype Account] [DecidableEq Account]
    (RustLedger RustAccount : Type) where
  deposit : RustLedger → RustAccount → U64 → Result RustLedger
  withdraw : RustLedger → RustAccount → U64 → Result (Option RustLedger)
  transfer : RustLedger → RustAccount → RustAccount → U64 → Result (Option RustLedger)
  /-- How a ledger from the specification is represented. -/
  encode : Balances Account → RustLedger
  /-- How an account is represented. -/
  account : Account → RustAccount
  /-- Depositing never panics while the new total fits, and matches the specification. -/
  deposit_spec : ∀ (b : Balances Account) (a : Account) (amount : U64),
    b.total + amount.val ≤ U64.max →
    deposit (encode b) (account a) amount ⦃ r => r = encode (b.deposit a amount.val) ⦄
  /-- Withdrawing never panics, and accepts, refuses and returns what the
  specification does. -/
  withdraw_spec : ∀ (b : Balances Account) (a : Account) (amount : U64),
    b.total ≤ U64.max →
    withdraw (encode b) (account a) amount
      ⦃ r => r = (b.withdraw a amount.val).map encode ⦄
  /-- Transferring never panics, and accepts, refuses and returns what the
  specification does. -/
  transfer_spec : ∀ (b : Balances Account) (source target : Account) (amount : U64),
    b.total ≤ U64.max →
    transfer (encode b) (account source) (account target) amount
      ⦃ r => r = (b.transfer source target amount.val).map encode ⦄

end Merrillfront
