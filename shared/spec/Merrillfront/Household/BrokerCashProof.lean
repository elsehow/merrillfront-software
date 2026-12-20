module

public import Merrillfront.Core.Books.Proof.Trades

/-!
# Rounded cash in a broker basket

Both views use whole cents. The marks view executes sales and acquisitions.
The limits view credits the same sale proceeds and debits purchase limits and
fees. A successful sequence of translated book calls gives an accepted history
from the represented opening under the primitive bounds. The cash proof then
relates both reported views to that history. The broker adapter's rounding,
choice of calls and construction of the totals require separate evidence.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.BrokerCash

/-- The production check sums the rounded amounts in a wide integer. -/
theorem reconciles_spec (opening proceeds purchases commissions spread closing : U64) :
    books.broker_cash.reconciles opening proceeds purchases commissions spread closing ⦃ ok =>
      ok = true ↔ opening.val + proceeds.val =
        purchases.val + commissions.val + spread.val + closing.val ⦄ := by
  unfold books.broker_cash.reconciles
  step with UScalar.cast_inBounds_spec .U128 opening (by scalar_tac) as ⟨opened, opened_eq⟩
  step with UScalar.cast_inBounds_spec .U128 proceeds (by scalar_tac) as ⟨sold, sold_eq⟩
  have availableFits : opened.val + sold.val ≤ U128.max := by scalar_tac
  step with U128.add_spec availableFits as ⟨available, available_eq⟩
  step with UScalar.cast_inBounds_spec .U128 purchases (by scalar_tac) as ⟨bought, bought_eq⟩
  step with UScalar.cast_inBounds_spec .U128 commissions (by scalar_tac) as ⟨fees, fees_eq⟩
  have spentFits : bought.val + fees.val ≤ U128.max := by scalar_tac
  step with U128.add_spec spentFits as ⟨spent, spent_eq⟩
  step with UScalar.cast_inBounds_spec .U128 spread (by scalar_tac) as ⟨spreadFee, spread_eq⟩
  have spreadFits : spent.val + spreadFee.val ≤ U128.max := by scalar_tac
  step with U128.add_spec spreadFits as ⟨withSpread, withSpread_eq⟩
  step with UScalar.cast_inBounds_spec .U128 closing (by scalar_tac) as ⟨remaining, remaining_eq⟩
  have accountedFits : withSpread.val + remaining.val ≤ U128.max := by scalar_tac
  step with U128.add_spec accountedFits as ⟨accounted, accounted_eq⟩
  have equivalent : available = accounted ↔ available.val = accounted.val :=
    ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩
  simp only [decide_eq_true_eq, equivalent, available_eq, opened_eq, sold_eq, accounted_eq,
    withSpread_eq, spent_eq, bought_eq, fees_eq, spread_eq, remaining_eq]

/-- A basket must leave the requested cash intact, up to what was available
before trading. A cent balance meets a fractional floor exactly when it
meets that floor rounded up. The adapter supplies the two ceilings. -/
theorem keeps_reserve_spec (opening requested closing : U64) :
    books.broker_cash.keeps_reserve opening requested closing ⦃ ok =>
      ok = true ↔ min opening.val requested.val ≤ closing.val ⦄ := by
  unfold books.broker_cash.keeps_reserve
  split <;> simp [min_le_iff, ge_iff_le, UScalar.le_equiv] at * <;> omega

/-- After reconciliation, passing the reserve check is equivalent to being
able to pay every rounded debit and still hold the protected cash. Opening
cash posted to the book may differ from the ceiling of the original quote. -/
theorem funded_iff (opening proceeds purchases commissions spread closing
    openingCeiling requestedCeiling : U64)
    (balanced : books.broker_cash.reconciles opening proceeds purchases commissions spread closing =
      .ok true) :
    books.broker_cash.keeps_reserve openingCeiling requestedCeiling closing ⦃ ok =>
      ok = true ↔ purchases.val + commissions.val + spread.val +
        min openingCeiling.val requestedCeiling.val ≤ opening.val + proceeds.val ⦄ := by
  have check := reconciles_spec opening proceeds purchases commissions spread closing
  rw [balanced] at check
  simp at check
  rw [check, Nat.add_le_add_iff_left]
  exact keeps_reserve_spec openingCeiling requestedCeiling closing

/-- Book operations used by both cash views. A fee larger than the sale is
a separate withdrawal. The limits view uses deposits and withdrawals. -/
inductive Posting (J A S : Type) where
  | deposit (account : A) (amount : ℕ)
  | withdraw (account : A) (amount : ℕ)
  | acquire (account : A) (security : S) (date : Date) (shares paid : ℕ) (cost : J → ℕ)
  | sell (account : A) (slot shares proceeds : ℕ)

namespace Posting

variable {J P A S W : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S] [Fintype A]

def operation (posting : Posting J A S) : Books.Op J P A S :=
  match posting with
  | .deposit account amount => .deposit account amount
  | .withdraw account amount => .withdraw account amount
  | .acquire account security date shares paid cost => .acquire account security date shares paid cost
  | .sell account slot shares proceeds => .sell account slot shares proceeds fun _ => proceeds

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

variable [DecidableEq J]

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
    simp only [operation, Books.step, Books.acquire] at accepted
    split at accepted
    · split at accepted
      · cases accepted
      · rename_i holdings acquired
        simp only [Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, _⟩ := accepted
        obtain ⟨_, funded, drew, rfl⟩ :=
          before.holdings.acquire_accepted holdings target security date shares paid acquired
        exact debit_cash before.holdings funded account target paid drew
    · cases accepted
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
    (changes : J → P → Change)
    (accepted : before.run (history.map operation) = some (after, changes)) :
    (after.holdings.cash account : ℤ) =
      (before.holdings.cash account : ℤ) + (history.map (cashChange account)).sum := by
  induction history generalizing before changes with
  | nil =>
    simp only [List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, _⟩ := accepted
    simp
  | cons first later ih =>
    simp only [List.map_cons, Books.run, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨next, posted, stepped, result, remaining, ran, rfl, rfl⟩ := accepted
    have firstCash := cash_step before next account first posted stepped
    have laterCash := ih next remaining ran
    simp only [List.map_cons, List.sum_cons]
    omega

/-- When the rounded totals describe the postings, the translated checker
accepts precisely the cash left by that book execution. -/
theorem reconciles_history (before after : Books J P A S W) (account : A)
    (history : List (Posting J A S)) (changes : J → P → Change)
    (opening proceeds purchases commissions spread closing : U64)
    (accepted : before.run (history.map operation) = some (after, changes))
    (opened : opening.val = before.holdings.cash account)
    (postings : (history.map (cashChange account)).sum =
      (proceeds.val : ℤ) - purchases.val - commissions.val - spread.val) :
    books.broker_cash.reconciles opening proceeds purchases commissions spread closing ⦃ ok =>
      ok = true ↔ closing.val = after.holdings.cash account ⦄ := by
  apply WP.spec_mono (reconciles_spec opening proceeds purchases commissions spread closing)
  intro ok correct
  have actually := cash_after before after account history changes accepted
  rw [correct]
  omega

end Posting

/-- The native cash read and the native checker agree on the represented
closing book. The rounded totals must describe the accepted history. -/
theorem read_and_reconcile {J : ℕ} {W : Type} (before after : RustSpecBooks J W)
    (r : books.Books) (a : Usize) (history : List (Posting (Fin J) Acct ℕ))
    (changes : Fin J → ℕ → Change) (opening proceeds purchases commissions spread : U64)
    (represented : RustBooks.Represents J r after) (validAccount : a.val < r.accounts.length)
    (accepted : before.run (history.map Posting.operation) = some (after, changes))
    (opened : opening.val = before.holdings.cash (Acct.of a))
    (postings : (history.map (Posting.cashChange (Acct.of a))).sum =
      (proceeds.val : ℤ) - purchases.val - commissions.val - spread.val) :
    (do
      let closing ← books.Books.cash r a
      books.broker_cash.reconciles opening proceeds purchases commissions spread closing)
      ⦃ ok => ok = true ⦄ := by
  step with RustBooks.cash_spec represented a validAccount as ⟨closing, closes⟩
  apply WP.spec_mono
    (Posting.reconciles_history before after (Acct.of a) history changes
      opening proceeds purchases commissions spread closing accepted opened postings)
  intro ok correct
  exact correct.mpr closes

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
    (modeled : Option (RustSpecBooks J W × (Fin J → ℕ → Change))) (actual : Option books.Books) : Prop :=
  match modeled, actual with
  | none, none => True
  | some (b, _), some r => r.accounts.length = opened ∧ RustBooks.Represents J r b
  | _, _ => False

theorem execute_spec (call : BookCall J) (r : books.Books) (b : RustSpecBooks J W)
    (represented : RustBooks.Represents J r b)
    (bounded : call.WithinBounds b r.accounts.length) :
    call.execute r ⦃ actual => Agrees r.accounts.length (b.step call.posting.operation) actual ⦄ := by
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
      simp only [acquired, Option.map_none, InPlace] at result
      simp [posting, Posting.operation, Books.step, acquired, result.1, Agrees]
    | some after =>
      simp only [acquired, Option.map_some, InPlace] at result
      simp [posting, Posting.operation, Books.step, acquired, result.1, Agrees, accounts, result.2]
  case sell a slot shares proceeds =>
    obtain ⟨opened, room⟩ := bounded
    step with RustBooks.sell_spec represented a slot opened shares proceeds room as ⟨report, out, accounts, result⟩
    cases sold : b.sell (Acct.of a) slot.val shares.val proceeds.val fun _ => proceeds.val with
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
        | some tail =>
          obtain ⟨after, laterChanges⟩ := tail
          cases final with
          | none => simp [later, Agrees] at finalAgrees
          | some nativeAfter => simpa [stepped, later, Agrees, accounts] using finalAgrees

/-- A successful sequence of translated Rust operations supplies the
accepted history and the representation of the closing book. -/
theorem history_of_success (r closing : books.Books) (b : RustSpecBooks J W) (calls : List (BookCall J))
    (represented : RustBooks.Represents J r b) (bounded : PrefixBounds r.accounts.length b calls)
    (success : executeAll r calls = .ok (some closing)) :
    ∃ next changes, b.run (calls.map (Posting.operation ∘ posting)) = some (next, changes) ∧
      RustBooks.Represents J closing next ∧ closing.accounts.length = r.accounts.length := by
  have agrees := executeAll_spec r b calls represented bounded
  rw [success, WP.spec_ok] at agrees
  cases ran : b.run (calls.map (Posting.operation ∘ posting)) with
  | none => simp [ran, Agrees] at agrees
  | some result =>
    obtain ⟨next, changes⟩ := result
    have ⟨accounts, rep⟩ : closing.accounts.length = r.accounts.length ∧
        RustBooks.Represents J closing next := by simpa [ran, Agrees] using agrees
    exact ⟨next, changes, rfl, rep, accounts⟩

/-- Within the bounds, a refused native call prevents acceptance of the
whole modeled history. -/
theorem history_of_refusal (r : books.Books) (b : RustSpecBooks J W) (calls : List (BookCall J))
    (represented : RustBooks.Represents J r b) (bounded : PrefixBounds r.accounts.length b calls)
    (refused : executeAll r calls = .ok none) :
    b.run (calls.map (Posting.operation ∘ posting)) = none := by
  have agrees := executeAll_spec r b calls represented bounded
  rw [refused, WP.spec_ok] at agrees
  cases ran : b.run (calls.map (Posting.operation ∘ posting)) with
  | none => rfl
  | some result =>
    obtain ⟨next, changes⟩ := result
    simp [ran, Agrees] at agrees

end BookCall

/-- The rounded cash totals sent to the same verifier check at marks and
at purchase limits. Each view reads its own account in the closing book. -/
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

def check (view : CashView) (r : books.Books) : Result Bool := do
  let closing ← books.Books.cash r view.account
  books.broker_cash.reconciles view.opening view.proceeds view.purchases view.commissions view.spread closing

/-- In both views the exact-cent checker agrees with the cash read from
the same successful sequence of translated Rust operations. The proof
derives the abstract history before applying the cash checker theorems. -/
theorem both_checks_after_success {J : ℕ} {W : Type} (marks limits : CashView)
    (r closing : books.Books) (opening : RustSpecBooks J W) (calls : List (BookCall J))
    (represented : RustBooks.Represents J r opening)
    (bounded : BookCall.PrefixBounds r.accounts.length opening calls)
    (success : BookCall.executeAll r calls = .ok (some closing))
    (marksOpen : marks.account.val < r.accounts.length)
    (limitsOpen : limits.account.val < r.accounts.length)
    (marksMatch : marks.Matches opening (calls.map BookCall.posting))
    (limitsMatch : limits.Matches opening (calls.map BookCall.posting)) :
    (do
      let atMarks ← marks.check closing
      let atLimits ← limits.check closing
      .ok (atMarks, atLimits)) ⦃ ok => ok = (true, true) ⦄ := by
  obtain ⟨after, changes, ran, rep, accounts⟩ :=
    BookCall.history_of_success r closing opening calls represented bounded success
  have accepted : opening.run ((calls.map BookCall.posting).map Posting.operation) =
      some (after, changes) := by simpa only [List.map_map] using ran
  have checkView (view : CashView) (opened : view.account.val < r.accounts.length)
      (matching : view.Matches opening (calls.map BookCall.posting)) :
      view.check closing ⦃ ok => ok = true ⦄ :=
    read_and_reconcile opening after closing view.account (calls.map BookCall.posting) changes
      view.opening view.proceeds view.purchases view.commissions view.spread rep
      (by rw [accounts]; exact opened) accepted matching.1 matching.2
  step with checkView marks marksOpen marksMatch as ⟨atMarks, marksOk⟩
  step with checkView limits limitsOpen limitsMatch as ⟨atLimits, limitsOk⟩
  simp [marksOk, limitsOk]

end CashView

end Merrillfront.BrokerCash
