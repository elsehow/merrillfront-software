module

public import Merrillfront.Core.Books.Spec
public import Aeneas

/-!
# What the proofs about the Rust books share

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
account; the weights of the people an account names add up to no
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
`wrapper` and owned as `ownership` says. Nothing else changes. -/
def «open» (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (wrapper : Wrapper)
    (ownership : Ownership Person) (empty : b.holdings.lots account = []) :
    Books Jurisdiction Person Account Security Wrapper where
  holdings := { b.holdings with wrapper := Function.update b.holdings.wrapper account wrapper,
                                ownership := Function.update b.holdings.ownership account ownership }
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

end Merrillfront
