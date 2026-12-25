module

public import Merrillfront.Core.Books.Proof.Trades

/-!
# Rounded cash in a broker basket

Both views use whole cents. The marks view executes sales and acquisitions.
The limits view credits the same sale proceeds and debits purchase limits and
fees. A successful sequence of translated book calls gives an accepted history
from the represented opening under the primitive bounds. The cash proof then
says that the cash the books hold is what each view's reported totals leave.
The broker adapter's rounding, choice of calls and construction of the totals
require separate evidence.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.BrokerCash

/-- Book operations used by both cash views. A fee larger than the sale is
a separate withdrawal. The limits view uses deposits and withdrawals. -/
inductive Posting (J A S : Type) where
  | deposit (account : A) (amount : ℕ)
  | withdraw (account : A) (amount : ℕ)
  | acquire (account : A) (security : S) (date : Date) (shares paid : ℕ) (cost : J → ℕ)
  | sell (account : A) (slot shares proceeds : ℕ)

namespace Posting

variable {J P A S W : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S] [Fintype A]

def operation (posting : Posting J A S) : Books.Op J A S :=
  match posting with
  | .deposit account amount => .deposit account amount
  | .withdraw account amount => .withdraw account amount
  | .acquire account security date shares paid cost => .acquire account security date shares paid cost
  | .sell account slot shares proceeds => .sell account slot shares proceeds

def cashChange (account : A) (posting : Posting J A S) : ℤ :=
  match posting with
  | .deposit target amount => if account = target then amount else 0
  | .withdraw target amount => if account = target then -(amount : ℤ) else 0
  | .acquire target _ _ _ paid _ => if account = target then -(paid : ℤ) else 0
  | .sell target _ _ proceeds => if account = target then proceeds else 0

omit [DecidableEq P] [DecidableEq S] [Fintype A] in
private theorem debit_cash (before after : Holdings P A S W) (account target : A) (amount : ℕ)
    (accepted : before.withdraw target amount = some after) :
    (after.cash account : ℤ) =
      (before.cash account : ℤ) + if account = target then -(amount : ℤ) else 0 := by
  obtain ⟨enough, rfl⟩ := before.withdraw_accepted after target amount accepted
  by_cases same : account = target
  · subst account
    simp only [Function.update_self, ↓reduceIte]
    omega
  · simp [same]

private theorem cash_step (before after : Books J P A S W) (account : A)
    (posting : Posting J A S) (changes : J → P → Change)
    (accepted : before.step posting.operation = some (after, changes)) :
    (after.holdings.cash account : ℤ) =
      (before.holdings.cash account : ℤ) + posting.cashChange account := by
  cases posting with
  | deposit target amount =>
    simp only [operation, Books.step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, _⟩ := accepted
    by_cases same : account = target <;> simp [same, Books.deposit, Holdings.deposit, cashChange]
  | withdraw target amount =>
    simp only [operation, Books.step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨result, withdrew, rfl, _⟩ := accepted
    obtain ⟨withdrew, _, _⟩ := before.withdraw_accepted result target amount withdrew
    exact debit_cash before.holdings result.holdings account target amount withdrew
  | acquire target security date shares paid cost =>
    simp only [operation, Books.step, Option.map_eq_some_iff, Prod.mk.injEq, Books.acquire] at accepted
    obtain ⟨result, bought, rfl, _⟩ := accepted
    split at bought
    · split at bought
      · cases bought
      · rename_i holdings acquired
        simp only [Option.some.injEq] at bought
        subst bought
        obtain ⟨_, funded, drew, rfl⟩ :=
          before.holdings.acquire_accepted holdings target security date shares paid acquired
        exact debit_cash before.holdings funded account target paid drew
    · cases bought
  | sell target slot shares proceeds =>
    simp only [operation, Books.step, Books.sell] at accepted
    split at accepted
    · cases accepted
    · rename_i holdings sharesSold sold
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, _⟩ := accepted
      obtain ⟨withoutShares, took, rfl⟩ :=
        before.holdings.sell_accepted holdings target slot shares proceeds sharesSold sold
      obtain ⟨_, _, _, _, _, rfl⟩ :=
        before.holdings.takeOut_accepted withoutShares target slot shares sharesSold took
      by_cases same : account = target <;> simp [same, Holdings.deposit, cashChange]

/-- Sales, purchases and fees affect the account in their posting, even when
both cash views are represented in the same execution. -/
theorem cash_after (before after : Books J P A S W) (account : A) (history : List (Posting J A S))
    (accepted : before.run (history.map operation) = some after) :
    (after.holdings.cash account : ℤ) =
      (before.holdings.cash account : ℤ) + (history.map (cashChange account)).sum := by
  induction history generalizing before with
  | nil =>
    simp only [List.map_nil, Books.run, Option.some.injEq] at accepted
    subst accepted
    simp
  | cons first later ih =>
    simp only [List.map_cons, Books.run, Option.bind_eq_some_iff, Prod.exists] at accepted
    obtain ⟨next, posted, stepped, ran⟩ := accepted
    have firstCash := cash_step before next account first posted stepped
    have laterCash := ih next ran
    simp only [List.map_cons, List.sum_cons]
    omega

end Posting

/-- The arguments to the shared Rust books after the broker has prepared
whole share units and cents. An acquisition also carries the interpretation
of the native date and cost vector. -/
inductive BookCall (J : ℕ) where
  | deposit (account : Usize) (amount : U64)
  | withdraw (account : Usize) (amount : U64)
  | acquire (account security : Usize) (day shares paid : U64) (costs : alloc.vec.Vec U64)
      (date : Date) (basis : Fin J → ℕ)
  | sell (account slot : Usize) (shares proceeds : U64)

namespace BookCall

variable {J : ℕ} {W : Type}

def posting : BookCall J → Posting (Fin J) Acct ℕ
  | .deposit a amount => .deposit (Acct.of a) amount.val
  | .withdraw a amount => .withdraw (Acct.of a) amount.val
  | .acquire a security _ shares paid _ date basis =>
    .acquire (Acct.of a) security.val date shares.val paid.val basis
  | .sell a slot shares proceeds => .sell (Acct.of a) slot.val shares.val proceeds.val

/-- Only the bounds and input meanings from the primitive contracts.
For example, withdrawing beyond the balance is a modeled refusal, so
sufficient cash is deliberately absent from the preconditions. -/
def WithinBounds (b : RustSpecBooks J W) (opened : ℕ) : BookCall J → Prop
  | .deposit a amount => a.val < opened ∧ b.holdings.cash (Acct.of a) + amount.val ≤ U64.max
  | .withdraw a _ => a.val < opened
  | .acquire a security day shares _ costs date basis =>
    a.val < opened ∧ (b.holdings.lots (Acct.of a)).length < Usize.max ∧
    day.val = date.days ∧ costs.val.map (·.val) = List.ofFn basis ∧
    ∀ j member, (b.records j member).Room
      (b.keyOf (Acct.of a) (b.holdings.lots (Acct.of a)).length security.val j) shares.val (basis j)
  | .sell a _ _ proceeds => a.val < opened ∧ b.holdings.cash (Acct.of a) + proceeds.val ≤ U64.max

/-- Compose the translated Rust calls, stopping at a primitive's refusal.
Only the resulting book is read here. The broker's use of the sale report
for tax is a separate adapter. -/
def execute (r : books.Books) : BookCall J → Result (Option books.Books)
  | .deposit a amount => do
    let out ← books.Books.deposit r a amount
    .ok (some out)
  | .withdraw a amount => do
    let (ok, out) ← books.Books.withdraw r a amount
    .ok (if ok then some out else none)
  | .acquire a security day shares paid costs _ _ => do
    let (ok, out) ← books.Books.acquire r a security day shares paid costs
    .ok (if ok then some out else none)
  | .sell a slot shares proceeds => do
    let (sale, out) ← books.Books.sell r a slot shares proceeds
    .ok (sale.map fun _ => out)

/-- A success represents the abstract closing book; a refusal occurs on
both sides. Neither the specification gain records nor the cash measure
are replaced by values provided by the caller. -/
def Agrees (opened : ℕ)
    (modeled : Option (RustSpecBooks J W)) (actual : Option books.Books) : Prop :=
  match modeled, actual with
  | none, none => True
  | some b, some r => r.accounts.length = opened ∧ RustBooks.Represents J r b
  | _, _ => False

theorem execute_spec (call : BookCall J) (r : books.Books) (b : RustSpecBooks J W)
    (represented : RustBooks.Represents J r b)
    (bounded : call.WithinBounds b r.accounts.length) :
    call.execute r ⦃ actual => Agrees r.accounts.length ((b.step call.posting.operation).map (·.1)) actual ⦄ := by
  cases call <;> simp only [execute]
  case deposit a amount =>
    obtain ⟨opened, room⟩ := bounded
    step with RustBooks.deposit_spec represented a opened amount room as ⟨out, accounts, rep⟩
    exact ⟨accounts, rep⟩
  case withdraw a amount =>
    step with RustBooks.withdraw_spec represented a bounded amount as ⟨ok, out, accounts, result⟩
    cases drew : b.withdraw (Acct.of a) amount.val with
    | none =>
      simp only [drew, InPlace] at result
      simp [posting, Posting.operation, Books.step, drew, result.1, Agrees]
    | some after =>
      simp only [drew, InPlace] at result
      simp [posting, Posting.operation, Books.step, drew, result.1, Agrees, accounts, result.2]
  case acquire a security day shares paid costs date basis =>
    obtain ⟨opened, slots, date_eq, basis_eq, room⟩ := bounded
    step with RustBooks.acquire_spec represented a opened security date day shares paid
      costs basis slots date_eq basis_eq room as ⟨ok, out, accounts, result⟩
    cases acquired : b.acquire (Acct.of a) security.val date shares.val paid.val basis with
    | none =>
      simp only [acquired, InPlace] at result
      simp [posting, Posting.operation, Books.step, acquired, result.1, Agrees]
    | some after =>
      simp only [acquired, InPlace] at result
      simp [posting, Posting.operation, Books.step, acquired, result.1, Agrees, accounts, result.2]
  case sell a slot shares proceeds =>
    obtain ⟨opened, room⟩ := bounded
    step with RustBooks.sell_spec represented a slot opened shares proceeds room as ⟨report, out, accounts, result⟩
    cases sold : b.sell (Acct.of a) slot.val shares.val proceeds.val with
    | none =>
      simp only [sold, InPlaceReporting] at result
      simp [posting, Posting.operation, Books.step, sold, result.1, Agrees]
    | some after =>
      obtain ⟨next, changes⟩ := after
      simp only [sold, InPlaceReporting] at result
      obtain ⟨⟨sale, reported, _⟩, rep⟩ := result
      simp [posting, Posting.operation, Books.step, sold, reported, Agrees, accounts, rep]

/-- The sequence can interleave the marks and limits books, since each
translated call takes the account index carried by the posting. -/
def executeAll (r : books.Books) : List (BookCall J) → Result (Option books.Books)
  | [] => .ok (some r)
  | first :: rest => do
    let result ← first.execute r
    match result with
    | none => .ok none
    | some next => executeAll next rest

/-- Check the bounds at each prefix that could succeed. This does not
assume that any prefix succeeds or that the basket is executable. -/
def PrefixBounds (opened : ℕ) (b : RustSpecBooks J W) : List (BookCall J) → Prop
  | [] => True
  | first :: rest =>
    first.WithinBounds b opened ∧
      ∀ next changes, b.step first.posting.operation = some (next, changes) →
        PrefixBounds opened next rest

private theorem executeAll_spec (r : books.Books) (b : RustSpecBooks J W) (calls : List (BookCall J))
    (represented : RustBooks.Represents J r b)
    (bounded : PrefixBounds r.accounts.length b calls) :
    executeAll r calls ⦃ actual =>
      Agrees r.accounts.length (b.run (calls.map (Posting.operation ∘ posting))) actual ⦄ := by
  induction calls generalizing r b with
  | nil => simp [executeAll, Books.run, Agrees, represented]
  | cons first rest ih =>
    obtain ⟨firstBounded, restBounded⟩ := bounded
    simp only [executeAll, List.map_cons, Function.comp_apply, Books.run]
    apply WP.spec_bind (execute_spec first r b represented firstBounded)
    intro result reflects
    cases stepped : b.step first.posting.operation with
    | none =>
      cases result with
      | none => simp [Agrees]
      | some wrong => simp [stepped, Agrees] at reflects
    | some stepResult =>
      obtain ⟨next, changes⟩ := stepResult
      cases result with
      | none => simp [stepped, Agrees] at reflects
      | some nativeNext =>
        have ⟨accounts, rep⟩ : nativeNext.accounts.length = r.accounts.length ∧
            RustBooks.Represents J nativeNext next := by simpa [stepped, Agrees] using reflects
        have restFits : PrefixBounds nativeNext.accounts.length next rest := by
          rw [accounts]
          exact restBounded next changes stepped
        apply WP.spec_mono (ih nativeNext next rep restFits)
        intro final finalAgrees
        cases later : next.run (rest.map (Posting.operation ∘ posting)) with
        | none => simpa [stepped, later, Agrees, accounts] using finalAgrees
        | some after =>
          cases final with
          | none => simp [later, Agrees] at finalAgrees
          | some nativeAfter => simpa [stepped, later, Agrees, accounts] using finalAgrees

/-- A successful sequence of translated Rust operations supplies the
accepted history and the representation of the closing book. -/
theorem history_of_success (r closing : books.Books) (b : RustSpecBooks J W) (calls : List (BookCall J))
    (represented : RustBooks.Represents J r b) (bounded : PrefixBounds r.accounts.length b calls)
    (success : executeAll r calls = .ok (some closing)) :
    ∃ next, b.run (calls.map (Posting.operation ∘ posting)) = some next ∧
      RustBooks.Represents J closing next ∧ closing.accounts.length = r.accounts.length := by
  have agrees := executeAll_spec r b calls represented bounded
  rw [success, WP.spec_ok] at agrees
  cases ran : b.run (calls.map (Posting.operation ∘ posting)) with
  | none => simp [ran, Agrees] at agrees
  | some next =>
    have ⟨accounts, rep⟩ : closing.accounts.length = r.accounts.length ∧
        RustBooks.Represents J closing next := by simpa [ran, Agrees] using agrees
    exact ⟨next, rfl, rep, accounts⟩

end BookCall

/-- One of the plan's two views of the cash: its account in the books, and the
rounded totals reported beside it, at the marks or at the purchase limits. -/
structure CashView where
  account : Usize
  opening : U64
  proceeds : U64
  purchases : U64
  commissions : U64
  spread : U64

namespace CashView

def Matches {J : ℕ} {W : Type} (view : CashView) (b : RustSpecBooks J W)
    (history : List (Posting (Fin J) Acct ℕ)) : Prop :=
  view.opening.val = b.holdings.cash (Acct.of view.account) ∧
    (history.map (Posting.cashChange (Acct.of view.account))).sum =
      (view.proceeds.val : ℤ) - view.purchases.val - view.commissions.val - view.spread.val

/-- The cash read from the books is what the reported totals leave. -/
def AddsUp (view : CashView) (r : books.Books) : Prop :=
  books.Books.cash r view.account ⦃ closing => view.opening.val + view.proceeds.val =
    view.purchases.val + view.commissions.val + view.spread.val + closing.val ⦄

/-- After a successful sequence of translated Rust operations, the cash read
from the books adds up in any view that matches the calls. -/
theorem adds_up {J : ℕ} {W : Type} (view : CashView)
    (r closing : books.Books) (opening : RustSpecBooks J W) (calls : List (BookCall J))
    (represented : RustBooks.Represents J r opening)
    (bounded : BookCall.PrefixBounds r.accounts.length opening calls)
    (success : BookCall.executeAll r calls = .ok (some closing))
    (opened : view.account.val < r.accounts.length)
    (matching : view.Matches opening (calls.map BookCall.posting)) : view.AddsUp closing := by
  obtain ⟨after, ran, rep, accounts⟩ :=
    BookCall.history_of_success r closing opening calls represented bounded success
  have cash := Posting.cash_after opening after (Acct.of view.account) (calls.map BookCall.posting)
    (by simpa only [List.map_map] using ran)
  obtain ⟨first, total⟩ := matching
  unfold AddsUp
  step with RustBooks.cash_spec rep view.account (by rw [accounts]; exact opened) as ⟨closing, closes⟩
  omega

end CashView

end Merrillfront.BrokerCash
