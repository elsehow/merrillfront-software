module

public import Merrillfront.Core.Books.Proof.Rules

/-!
# The Rust books meet the specification

`Core/Extracted/Books.lean` is the Aeneas translation of `rust/src/lib.rs`:
accounts in a `Vec`, each with its cash, owners, the countries that pool in
it and its slots of blocks, and for each country a `Vec` of each person's
record. The files under `Proof/` prove each of its functions does what the
specification's does; this one packages them as a `BooksImpl` for any number
of countries and any type of wrapper.

* `Proof/Owners.lean`: dividing among owners (`Ownership.divide`, `less`,
  `passShares`), list for list.
* `Proof/Records.lean`: what a Rust record holds under each key, and the
  abstraction from it to the specification's `Record` (`RecordRep`); reading,
  replacing, taking and putting an entry (`Record.get`, `set`, `take`,
  `put`).
* `Proof/Books.lean`: when Rust books stand for specification books
  (`Represents`), and one person's record, or each owner's in turn, leaving
  or entering a key.
* `Proof/Accounts.lean`, `Proof/Trades.lean`, `Proof/Rules.lean`: each
  operation and reader of the books.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.RustBooks

/-- The Rust books, as an implementation of the specification's with `J`
countries. -/
def impl (J : ℕ) (W : Type) :
    BooksImpl J W books.Books (alloc.vec.Vec books.Part) (alloc.vec.Vec Bool) (alloc.vec.Vec U64) books.Key
      books.Sale where
  people := parts
  flags := fun v => v.val
  amounts := fun v => v.val.map (·.val)
  key := key
  saleProceeds := fun s => parts s.proceeds
  saleCosts := fun s => s.costs.val.map parts
  new := books.Books.new
  openAccount := books.Books.open_account
  retitle := books.Books.retitle
  deposit := books.Books.deposit
  withdraw := books.Books.withdraw
  transfer := books.Books.transfer
  acquire := books.Books.acquire
  sell := books.Books.sell
  split := books.Books.split
  pass := books.Books.pass
  defer := books.Books.defer
  rebase := books.Books.rebase
  accounts := books.Books.impl.accounts
  pooled := books.Books.pooled
  cash := books.Books.cash
  slots := books.Books.slots
  shares := books.Books.shares
  ownerShares := books.Books.owner_shares
  entry := books.Books.entry
  Represents := Represents J
  opened := fun r => r.accounts.length
  unopened _ _ rep := rep.1
  new_spec countries fits wrapper holding pools := by
    have := new_spec (W := W) countries fits wrapper holding pools
    exact WP.spec_mono this fun r ⟨length, rep⟩ => ⟨rep, length⟩
  openAccount_spec _ _ pooled owners wrapper holding rep room flags same small :=
    openAccount_spec rep room pooled owners wrapper holding flags same small
  retitle_spec _ _ a owners holding rep lt same small := by
    have := retitle_spec rep a lt owners holding same small
    exact WP.spec_mono this fun out ⟨length, out_rep⟩ => ⟨length, out_rep⟩
  deposit_spec _ _ a amount rep lt fits := deposit_spec rep a lt amount fits
  withdraw_spec _ _ a amount rep lt := withdraw_spec rep a lt amount
  transfer_spec _ _ source target amount rep lt_s lt_t fits := transfer_spec rep source target lt_s lt_t amount fits
  acquire_spec _ _ a security acquired day shares paid cost costs rep lt room day_eq costs_eq rooms :=
    acquire_spec rep a lt security acquired day shares paid cost costs room day_eq costs_eq rooms
  sell_spec _ _ a slot shares proceeds rep lt fits := sell_spec rep a slot lt shares proceeds fits
  split_spec _ _ a slot shares rep lt room rooms := split_spec rep a slot lt shares room rooms
  pass_spec _ _ a slot died successors heirs reached values valued rep lt same small reached_eq values_eq rooms :=
    pass_spec rep a slot died lt successors heirs same small reached values valued reached_eq values_eq rooms
  defer_spec _ _ j c acquirer k amount seller rep at_j fits := by
    have := defer_spec rep j c acquirer at_j k amount seller fits
    exact WP.spec_mono this fun out ⟨accounts, rel⟩ => ⟨by simp [accounts], rel⟩
  rebase_spec _ _ j c member k shares value rep at_j fits := by
    have := rebase_spec rep j c member at_j k shares value fits
    exact WP.spec_mono this fun out ⟨accounts, rel⟩ => ⟨by simp [accounts], rel⟩
  accounts_spec r _ _ := accounts_spec r
  pooled_spec _ _ j c a rep at_j lt := pooled_spec rep j c a at_j lt
  cash_spec _ _ a rep lt := cash_spec rep a lt
  slots_spec _ _ a rep lt := slots_spec rep a lt
  shares_spec _ _ a slot rep lt := shares_spec rep a slot lt
  ownerShares_spec _ _ a slot person rep lt := owner_shares_spec rep a slot person lt
  entry_spec _ _ j c person k rep at_j := entry_spec rep j c person at_j k

end Merrillfront.RustBooks
