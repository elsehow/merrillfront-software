module

public import Merrillfront.Core.Books.Spec
public import Aeneas

/-!
# What it means to implement the books

`BooksImpl` is the request we make of whoever writes the real code. They
choose how books are represented (`RustBooks`) and how Rust names what the
operations are given and report: a list of people with amounts
(`RustParts`), each country's flag or amount (`RustFlags`, `RustAmounts`), a
key (`RustKey`) and what a sale reports (`RustSale`). They supply the
operations of `Books/Spec.lean` and ways to read what the books hold, say
when Rust books stand for specification books (`Represents`), and prove that
each operation does exactly what the specification does. Lean accepts no
`BooksImpl` without the proofs.

The specification books here have `J` countries (`Fin J`), people and
securities named by numbers, and accounts named by the indices Rust can hold
(`Acct`). Agreement of the records with the holdings is a field of the
specification's `Books`, so it is carried by `Represents`: Rust never checks
it.

`f x ⦃ r => P r ⦄` reads "running `f x` finishes without panicking and returns
an `r` for which `P r` holds". An operation changes the books in place, as a
Rust method on `&mut self` does: Aeneas translates it to a function that
returns the changed books beside what the method returns. One that can be
refused says whether it was accepted, and when it is refused the books it
leaves must be exactly the ones it was given.

Rust's integers are bounded and the specification's `ℕ` is not, so claims
carry conditions a caller can check before calling: an account's cash still
fits in a `u64` after money comes into it; a record's shares and cost under a
key still fit after shares come into it, and the record has room for another
entry; an account has room for another slot, and there is room for another
account; the weights of the people an account or a death names add up to no
more than a `u64` holds, and Rust can count past each person.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront

namespace Books

variable {Jurisdiction Person Account Security Wrapper : Type} [DecidableEq Person] [DecidableEq Account]
  [DecidableEq Security] [Fintype Account]

/-- Holdings that differ only in how an account that holds no blocks is
registered hold the same shares under every key. -/
theorem sharesUnder_wrapper (h : Holdings Person Account Security Wrapper) (account : Account) (w : Wrapper)
    (empty : h.lots account = []) :
    ({ h with wrapper := Function.update h.wrapper account w } : Holdings Person Account Security Wrapper).sharesUnder
      = h.sharesUnder := by
  funext pools member key
  simp only [Holdings.sharesUnder, Holdings.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases same : a = account
  · subst same; simp [empty, Holdings.slotsSum]
  · congr 1
    funext slot blk
    simp only [Holdings.under, Key.of, Function.update_of_ne same]
    rfl

/-- An account opened in books that hold nothing in it yet: registered with
`wrapper` and held as `holding`. Nothing else changes. -/
def «open» (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (wrapper : Wrapper)
    (holding : Holding Person) (empty : b.holdings.lots account = []) :
    Books Jurisdiction Person Account Security Wrapper where
  holdings := { b.holdings with wrapper := Function.update b.holdings.wrapper account wrapper,
                                holding := Function.update b.holdings.holding account holding }
  pools := b.pools
  records := b.records
  agrees := fun j member key => by
    rw [b.agrees]
    have := sharesUnder_wrapper b.holdings account wrapper empty
    exact (congrFun (congrFun (congrFun this (b.pools j)) member) key).symm

end Books

/-- An account named by any index Rust can hold. -/
abbrev Acct := Fin (Aeneas.Std.Usize.max + 1)

/-- A Rust index as an account. -/
def Acct.of (a : Usize) : Acct := ⟨a.val, Nat.lt_succ_of_le (by scalar_tac)⟩

/-- The books the Rust stands for: `J` countries, people and securities named
by numbers, and accounts by Rust's indices. -/
abbrev RustSpecBooks (J : ℕ) (W : Type) := Books (Fin J) ℕ Acct ℕ W

/-- An ownership Rust can hold: its weights add up to no more than a `u64`
holds, and Rust can count past each of its people. -/
def Ownership.Small (o : Ownership ℕ) : Prop :=
  (o.owners.map (·.2)).sum ≤ U64.max ∧ ∀ x ∈ o.owners, x.1 < Usize.max

/-- A record has room for `shares` more and their `cost` under `key`, and for
one more entry. -/
def Record.Room (r : Record (Key Acct ℕ)) (key : Key Acct ℕ) (shares cost : ℕ) : Prop :=
  sharesIn (r.get key) + shares ≤ U64.max ∧ basisIn (r.get key) + cost ≤ U64.max ∧ r.entries.length < Usize.max

/-- What an operation that changes Rust books in place, and says whether it
was accepted, must leave: when the specification accepts, `true` and books
that stand for the specification's; when it refuses, `false` and the books it
was given. -/
@[simp] def InPlace {RustBooks SpecBooks : Type} (Represents : RustBooks → SpecBooks → Prop)
    (before : RustBooks) : Option SpecBooks → Bool × RustBooks → Prop
  | some want, (accepted, out) => accepted = true ∧ Represents out want
  | none, (accepted, out) => accepted = false ∧ out = before

/-- The same, for an operation that reports something when it accepts: it
reports what `Reports` says the specification's result means. -/
@[simp] def InPlaceReporting {RustBooks SpecBooks Report SpecReport : Type}
    (Represents : RustBooks → SpecBooks → Prop) (Reports : Report → SpecReport → Prop) (before : RustBooks) :
    Option (SpecBooks × SpecReport) → Option Report × RustBooks → Prop
  | some (want, wanted), (reported, out) => (∃ report, reported = some report ∧ Reports report wanted) ∧
      Represents out want
  | none, (reported, out) => reported = none ∧ out = before

/-- A sale's report stands for the specification's changes: for each country
and member, the gain is their part of the proceeds less the cost their record
gave up, and what left the record fetched their part of the proceeds. -/
def SaleReports {J : ℕ} (proceeds : List (ℕ × ℕ)) (costs : List (List (ℕ × ℕ))) (changes : Fin J → ℕ → Change) :
    Prop :=
  costs.length = J ∧ ∀ (j : Fin J) (member : ℕ),
    changes j member = { gain := (Ownership.amountOf member proceeds : ℤ)
                                  - Ownership.amountOf member (costs.getD j.val []),
                         left := Ownership.amountOf member proceeds }

/-- An implementation of the books with `J` countries. -/
structure BooksImpl (J : ℕ) (W : Type) (RustBooks RustParts RustFlags RustAmounts RustKey RustSale : Type) where
  /-- What Rust's arguments and reports mean. -/
  people : RustParts → List (ℕ × ℕ)
  flags : RustFlags → List Bool
  amounts : RustAmounts → List ℕ
  key : RustKey → Key Acct ℕ
  saleProceeds : RustSale → List (ℕ × ℕ)
  saleCosts : RustSale → List (List (ℕ × ℕ))
  new : Usize → Result RustBooks
  openAccount : RustBooks → RustFlags → RustParts → Result (Usize × RustBooks)
  retitle : RustBooks → Usize → RustParts → Result RustBooks
  deposit : RustBooks → Usize → U64 → Result RustBooks
  withdraw : RustBooks → Usize → U64 → Result (Bool × RustBooks)
  transfer : RustBooks → Usize → Usize → U64 → Result (Bool × RustBooks)
  acquire : RustBooks → Usize → Usize → U64 → U64 → U64 → RustAmounts → Result (Bool × RustBooks)
  sell : RustBooks → Usize → Usize → U64 → U64 → Result (Option RustSale × RustBooks)
  split : RustBooks → Usize → Usize → U64 → Result (Bool × RustBooks)
  pass : RustBooks → Usize → Usize → Usize → RustParts → RustAmounts → RustAmounts → Result RustBooks
  defer : RustBooks → Usize → Usize → RustKey → U64 → Result (Bool × RustBooks)
  rebase : RustBooks → Usize → Usize → RustKey → U64 → U64 → Result (Option U64 × RustBooks)
  /-- The number of accounts opened. -/
  accounts : RustBooks → Result Usize
  /-- Whether a country pools in an account. -/
  pooled : RustBooks → Usize → Usize → Result Bool
  /-- An account's cash and its number of slots. -/
  cash : RustBooks → Usize → Result U64
  slots : RustBooks → Usize → Result Usize
  /-- The shares in an account's slot, and one person's part of them. -/
  shares : RustBooks → Usize → Usize → Result U64
  ownerShares : RustBooks → Usize → Usize → Usize → Result U64
  /-- The shares and cost one country's record of one person holds under a key. -/
  entry : RustBooks → Usize → Usize → RustKey → Result (U64 × U64)
  /-- When Rust books stand for specification books, and how many accounts
  they have opened. -/
  Represents : RustBooks → RustSpecBooks J W → Prop
  opened : RustBooks → ℕ
  /-- An account not yet opened holds nothing. -/
  unopened : ∀ r b, Represents r b → ∀ a : Acct, opened r ≤ a.val →
    b.holdings.cash a = 0 ∧ b.holdings.lots a = []
  /-- New books stand for books with no cash, no shares and empty records,
  whatever the wrappers, holdings and pools. -/
  new_spec : ∀ (countries : Usize), countries.val = J → ∀ wrapper holding pools,
    new countries ⦃ r => Represents r (Books.opening wrapper holding (fun _ => 0) pools) ∧ opened r = 0 ⦄
  /-- Opening an account gives the next index, registered with a wrapper each
  country pools in as `pooled` says and held as `owners` say. -/
  openAccount_spec : ∀ r b (pooled : RustFlags) (owners : RustParts) (wrapper : W) (holding : Holding ℕ),
    Represents r b → opened r < Usize.max → flags pooled = List.ofFn (fun j => b.pools j wrapper) →
    people owners = holding.ownership.owners → holding.ownership.Small →
    openAccount r pooled owners ⦃ a out => a.val = opened r ∧ opened out = opened r + 1 ∧
      ∃ empty, Represents out (b.open (Acct.of a) wrapper holding empty) ⦄
  retitle_spec : ∀ r b (a : Usize) (owners : RustParts) (holding : Holding ℕ),
    Represents r b → a.val < opened r → people owners = holding.ownership.owners → holding.ownership.Small →
    retitle r a owners ⦃ out => opened out = opened r ∧
      Represents out (b.retitle (Function.update b.holdings.holding (Acct.of a) holding)) ⦄
  deposit_spec : ∀ r b (a : Usize) (amount : U64),
    Represents r b → a.val < opened r → b.holdings.cash (Acct.of a) + amount.val ≤ U64.max →
    deposit r a amount ⦃ out => opened out = opened r ∧ Represents out (b.deposit (Acct.of a) amount.val) ⦄
  withdraw_spec : ∀ r b (a : Usize) (amount : U64),
    Represents r b → a.val < opened r →
    withdraw r a amount ⦃ out => opened out.2 = opened r ∧
      InPlace Represents r (b.withdraw (Acct.of a) amount.val) out ⦄
  transfer_spec : ∀ r b (source target : Usize) (amount : U64),
    Represents r b → source.val < opened r → target.val < opened r →
    b.holdings.cash (Acct.of target) + amount.val ≤ U64.max →
    transfer r source target amount ⦃ out => opened out.2 = opened r ∧
      InPlace Represents r (b.transfer (Acct.of source) (Acct.of target) amount.val) out ⦄
  /-- Acquiring is accepted exactly when the specification accepts, under the
  date `acquired` counts the days to. -/
  acquire_spec : ∀ r b (a security : Usize) (acquired : Date) (day shares paid : U64) (cost : RustAmounts)
      (costs : Fin J → ℕ),
    Represents r b → a.val < opened r → (b.holdings.lots (Acct.of a)).length < Usize.max →
    day.val = acquired.days → amounts cost = List.ofFn costs →
    (∀ j member, (b.records j member).Room
      (b.keyOf (Acct.of a) (b.holdings.lots (Acct.of a)).length security.val j) shares.val (costs j)) →
    acquire r a security day shares paid cost ⦃ out => opened out.2 = opened r ∧
      InPlace Represents r ((b.acquire (Acct.of a) security.val acquired shares.val paid.val costs).map (·.1)) out ⦄
  /-- Selling is accepted exactly when the specification accepts, and reports
  each owner's part of the proceeds and the cost each record gave up. -/
  sell_spec : ∀ r b (a slot : Usize) (shares proceeds : U64),
    Represents r b → a.val < opened r → b.holdings.cash (Acct.of a) + proceeds.val ≤ U64.max →
    sell r a slot shares proceeds ⦃ out => opened out.2 = opened r ∧
      InPlaceReporting Represents (fun s changes => SaleReports (saleProceeds s) (saleCosts s) changes) r
        (b.sell (Acct.of a) slot.val shares.val proceeds.val) out ⦄
  /-- Splitting is accepted exactly when the specification accepts, while each
  record has room for the shares under the old key to move to the new. -/
  split_spec : ∀ r b (a slot : Usize) (shares : U64),
    Represents r b → a.val < opened r → (b.holdings.lots (Acct.of a)).length < Usize.max →
    (∀ held, (b.holdings.lots (Acct.of a))[slot.val]? = some (some held) → ∀ j member,
      (b.records j member).Room (b.keyOf (Acct.of a) (b.holdings.lots (Acct.of a)).length held.security j)
        (sharesIn ((b.records j member).get (b.keyOf (Acct.of a) slot.val held.security j)))
        (basisIn ((b.records j member).get (b.keyOf (Acct.of a) slot.val held.security j)))) →
    split r a slot shares ⦃ out => opened out.2 = opened r ∧
      InPlace Represents r (b.split (Acct.of a) slot.val shares.val) out ⦄
  /-- Passing a block at a death, each country's valuation of the dead owner's
  shares given as the shares it reaches, none if it gives none, and their
  value, while each successor's record has room for what the dead owner's
  holds under the block's key and that value. -/
  pass_spec : ∀ r b (a slot died : Usize) (successors : RustParts) (heirs : Ownership ℕ)
      (reached values : RustAmounts) (valued : Fin J → Option Valued),
    Represents r b → a.val < opened r → people successors = heirs.owners → heirs.Small →
    amounts reached = List.ofFn (fun j => (valued j).elim 0 (·.shares)) →
    amounts values = List.ofFn (fun j => (valued j).elim 0 (·.value)) →
    (∀ held, (b.holdings.lots (Acct.of a))[slot.val]? = some (some held) → ∀ j member,
      (b.records j member).Room (b.keyOf (Acct.of a) slot.val held.security j)
        (sharesIn ((b.records j died.val).get (b.keyOf (Acct.of a) slot.val held.security j)))
        (basisIn ((b.records j died.val).get (b.keyOf (Acct.of a) slot.val held.security j))
          + (valued j).elim 0 (·.value))) →
    pass r a slot died successors reached values ⦃ out => opened out = opened r ∧
      Represents out (b.pass (Acct.of a) slot.val died.val heirs valued).1 ⦄
  defer_spec : ∀ r b (j : Fin J) (country acquirer : Usize) (k : RustKey) (amount : U64) (seller : ℕ),
    Represents r b → country.val = j.val → basisIn ((b.records j acquirer.val).get (key k)) + amount.val ≤ U64.max →
    defer r country acquirer k amount ⦃ out => opened out.2 = opened r ∧
      InPlace Represents r ((b.defer j seller acquirer.val (key k) amount.val).map (·.1)) out ⦄
  /-- Giving shares a value as their cost reports the cost they had. -/
  rebase_spec : ∀ r b (j : Fin J) (country member : Usize) (k : RustKey) (shares value : U64),
    Represents r b → country.val = j.val → basisIn ((b.records j member.val).get (key k)) + value.val ≤ U64.max →
    rebase r country member k shares value ⦃ out => opened out.2 = opened r ∧
      InPlaceReporting Represents (fun (c : U64) (c' : ℕ) => c.val = c') r
        (b.rebase j member.val (key k) shares.val value.val) out ⦄
  accounts_spec : ∀ r b, Represents r b → accounts r ⦃ n => n.val = opened r ⦄
  pooled_spec : ∀ r b (j : Fin J) (country a : Usize), Represents r b → country.val = j.val → a.val < opened r →
    pooled r country a ⦃ p => p = b.pools j (b.holdings.wrapper (Acct.of a)) ⦄
  cash_spec : ∀ r b (a : Usize), Represents r b → a.val < opened r →
    cash r a ⦃ c => c.val = b.holdings.cash (Acct.of a) ⦄
  slots_spec : ∀ r b (a : Usize), Represents r b → a.val < opened r →
    slots r a ⦃ s => s.val = (b.holdings.lots (Acct.of a)).length ⦄
  /-- The shares in a slot: none once its block is all gone, or past the last
  slot. -/
  shares_spec : ∀ r b (a slot : Usize), Represents r b → a.val < opened r →
    shares r a slot ⦃ s => s.val = ((b.holdings.lots (Acct.of a)).getD slot.val none).elim 0 Block.shares ⦄
  ownerShares_spec : ∀ r b (a slot person : Usize), Represents r b → a.val < opened r →
    ownerShares r a slot person
      ⦃ s => s.val = ((b.holdings.lots (Acct.of a)).getD slot.val none).elim 0 (·.owners.weightOf person.val) ⦄
  entry_spec : ∀ r b (j : Fin J) (country person : Usize) (k : RustKey), Represents r b → country.val = j.val →
    entry r country person k ⦃ e => e.1.val = sharesIn ((b.records j person.val).get (key k)) ∧
      e.2.val = basisIn ((b.records j person.val).get (key k)) ⦄

end Merrillfront
