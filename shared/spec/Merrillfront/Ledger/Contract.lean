module

public import Merrillfront.Ledger.Spec
public import Aeneas

/-!
# What it means to implement the ledger

`LedgerImpl` is the request we make of whoever writes the real code. They
choose how a ledger and an account are represented (`RustLedger`,
`RustAccount`) and supply the six operations. They must also say when one of
their ledgers stands for a ledger from the specification (`Represents`), and
prove that their operations do exactly what the specification does. Lean
accepts no `LedgerImpl` without the proofs.

Rust code translated by Aeneas returns a `Result`, because Rust can panic.
`f x ⦃ r => P r ⦄` reads "running `f x` finishes without panicking and returns
an `r` for which `P r` holds".

Rust's integers are bounded and the specification's `ℕ` is not, so some claims
carry a condition: the household's cash still fits in a `u64` (`U64.max`,
about 184 quadrillion dollars), or an account's slots can still be counted by
a `usize`.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront

/-- Two optional results agree: both refuse, or both accept and what they
return corresponds. -/
@[simp] def Agree {α β : Type} (corresponds : α → β → Prop) : Option α → Option β → Prop
  | some a, some b => corresponds a b
  | none, none => True
  | _, _ => False

/-- An implementation of the ledger for the accounts in `Account`. -/
structure LedgerImpl (Account : Type) [Fintype Account] [DecidableEq Account]
    (RustLedger RustAccount : Type) where
  deposit : RustLedger → RustAccount → U64 → Result RustLedger
  withdraw : RustLedger → RustAccount → U64 → Result (Option RustLedger)
  transfer : RustLedger → RustAccount → RustAccount → U64 → Result (Option RustLedger)
  receive : RustLedger → RustAccount → U64 → U64 → Result (Option RustLedger)
  buy : RustLedger → RustAccount → U64 → U64 → Result (Option RustLedger)
  sell : RustLedger → RustAccount → Usize → U64 → U64 → Result (Option (RustLedger × U64))
  /-- When a Rust ledger stands for a ledger from the specification. -/
  Represents : RustLedger → Ledger Account → Prop
  /-- How an account is represented. -/
  account : Account → RustAccount
  /-- The empty ledger can be represented. Every other claim starts from a
  represented ledger and ends at one, so everything reachable from empty can
  be too. -/
  represents_empty : ∃ r, Represents r .empty
  /-- Depositing never panics while the new total fits, and matches the specification. -/
  deposit_spec : ∀ r l (a : Account) (amount : U64),
    Represents r l → l.totalCash + amount.val ≤ U64.max →
    deposit r (account a) amount ⦃ out => Represents out (l.deposit a amount.val) ⦄
  /-- Withdrawing never panics, and accepts, refuses and returns what the
  specification does. -/
  withdraw_spec : ∀ r l (a : Account) (amount : U64),
    Represents r l →
    withdraw r (account a) amount ⦃ out => Agree Represents out (l.withdraw a amount.val) ⦄
  /-- So does transferring, while the household's cash fits. -/
  transfer_spec : ∀ r l (source target : Account) (amount : U64),
    Represents r l → l.totalCash ≤ U64.max →
    transfer r (account source) (account target) amount
      ⦃ out => Agree Represents out (l.transfer source target amount.val) ⦄
  /-- So does receiving a lot, while the account has room for one more slot. -/
  receive_spec : ∀ r l (a : Account) (shares basis : U64),
    Represents r l → (l.lots a).length < Usize.max →
    receive r (account a) shares basis
      ⦃ out => Agree Represents out (l.receive a shares.val basis.val) ⦄
  /-- So does buying, under the same condition. -/
  buy_spec : ∀ r l (a : Account) (shares cost : U64),
    Represents r l → (l.lots a).length < Usize.max →
    buy r (account a) shares cost
      ⦃ out => Agree Represents out (l.buy a shares.val cost.val) ⦄
  /-- So does selling, while the new total fits. It also reports the same
  basis for the shares sold. -/
  sell_spec : ∀ r l (a : Account) (lot : Usize) (shares proceeds : U64),
    Represents r l → l.totalCash + proceeds.val ≤ U64.max →
    sell r (account a) lot shares proceeds
      ⦃ out => Agree (fun out want => Represents out.1 want.1 ∧ out.2.val = want.2) out
        (l.sell a lot.val shares.val proceeds.val) ⦄

end Merrillfront
