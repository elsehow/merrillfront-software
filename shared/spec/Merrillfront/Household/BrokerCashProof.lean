module

public import Merrillfront.Core.Books.Proof.Accounts
public import Merrillfront.Household.BrokerCash

/-!
# Rounded cash in a broker basket

Both views use whole cents. The marks view executes sales and acquisitions.
The limits view credits the same sale proceeds and debits purchase limits and
fees. The proof starts with the rounded inputs and an accepted book history.
Prices, fee estimates, settlement, tax funding and optimizer constraints require
separate evidence.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.BrokerCash

/-- The production check sums the rounded amounts in a wide integer. -/
theorem reconciles_spec (opening proceeds purchases commissions spread closing : U64) :
    broker_cash.reconciles opening proceeds purchases commissions spread closing ⦃ ok =>
      ok = true ↔ opening.val + proceeds.val =
        purchases.val + commissions.val + spread.val + closing.val ⦄ := by
  unfold broker_cash.reconciles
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
    broker_cash.reconciles opening proceeds purchases commissions spread closing ⦃ ok =>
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
      broker_cash.reconciles opening proceeds purchases commissions spread closing)
      ⦃ ok => ok = true ⦄ := by
  step with RustBooks.cash_spec represented a validAccount as ⟨closing, closes⟩
  apply WP.spec_mono
    (Posting.reconciles_history before after (Acct.of a) history changes
      opening proceeds purchases commissions spread closing accepted opened postings)
  intro ok correct
  exact correct.mpr closes

end Merrillfront.BrokerCash
