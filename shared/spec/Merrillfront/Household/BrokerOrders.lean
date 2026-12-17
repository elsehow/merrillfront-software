module

public import Merrillfront.Household.BrokerCashProof

/-!
# From rounded broker orders to the two cash accounts

A sale credits both accounts with the same net proceeds. When the commission
exceeds the sale, the verifier collects the excess after the last sale.
A purchase debits the mark account through acquisition and the limit account
through withdrawal. Both include the commission and pay the same spread.

The theorem below uses individual amounts, in cents. The caller must connect
the actual rounded rows, totals and sequence of calls to these definitions.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.BrokerCash

structure Sale where
  slot : ℕ
  shares : ℕ
  gross : ℕ
  commission : ℕ

/-- Mark and limit are whole-order amounts before commission. -/
structure Purchase (J : ℕ) where
  security : ℕ
  date : Date
  shares : ℕ
  marked : ℕ
  limit : ℕ
  commission : ℕ
  basis : Fin J → ℕ

structure Basket (J : ℕ) where
  sales : List Sale
  purchases : List (Purchase J)
  spread : ℕ

namespace Basket

variable {J : ℕ} {W : Type}

def credits (marks limits : Acct) (s : Sale) : List (Posting (Fin J) Acct ℕ) :=
  let net := s.gross - s.commission
  [.sell marks s.slot s.shares net, .deposit limits net]

def debits (marks limits : Acct) (p : Purchase J) : List (Posting (Fin J) Acct ℕ) :=
  [.acquire marks p.security p.date p.shares (p.marked + p.commission) p.basis,
   .withdraw limits (p.limit + p.commission)]

def postings (basket : Basket J) (marks limits : Acct) : List (Posting (Fin J) Acct ℕ) :=
  let deferred := (basket.sales.map fun s => s.commission - s.gross).sum
  basket.sales.flatMap (credits marks limits) ++
    [.withdraw marks deferred, .withdraw limits deferred] ++
    basket.purchases.flatMap (debits marks limits) ++
    [.withdraw marks basket.spread, .withdraw limits basket.spread]

/-- Each execution view reports the gross figures, with fees shown separately. -/
def Reports (basket : Basket J) (view : CashView) (price : Purchase J → ℕ)
    (opening : RustSpecBooks J W) : Prop :=
  view.opening.val = opening.holdings.cash (Acct.of view.account) ∧
  view.proceeds.val = (basket.sales.map Sale.gross).sum ∧
  view.purchases.val = (basket.purchases.map price).sum ∧
  view.commissions.val = (basket.sales.map Sale.commission).sum +
    (basket.purchases.map Purchase.commission).sum ∧
  view.spread.val = basket.spread

private theorem sum_rows {α : Type} (rows : List α) (f : α → List ℤ) :
    (rows.flatMap f).sum = (rows.map fun row => (f row).sum).sum := by
  induction rows <;> simp_all

private theorem sum_neg_rows {α : Type} (rows : List α) (f : α → ℤ) :
    (rows.map fun row => -f row).sum = -(rows.map f).sum := by
  induction rows with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sales_net (rows : List Sale) :
    ((rows.map fun s => (s.gross - s.commission : ℕ)).sum : ℤ) -
      (rows.map fun s => s.commission - s.gross).sum =
      ((rows.map Sale.gross).sum : ℤ) - (rows.map Sale.commission).sum := by
  induction rows with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    omega

private theorem matches_view (basket : Basket J) (marks limits view : CashView)
    (price : Purchase J → ℕ) (opening : RustSpecBooks J W)
    (different : Acct.of marks.account ≠ Acct.of limits.account)
    (side : (view = marks ∧ price = Purchase.marked) ∨ (view = limits ∧ price = Purchase.limit))
    (report : basket.Reports view price opening) :
    view.Matches opening (basket.postings (Acct.of marks.account) (Acct.of limits.account)) := by
  obtain ⟨opened, gross, bought, fees, spread⟩ := report
  refine ⟨opened, ?_⟩
  have sales := sales_net basket.sales
  simp [Function.comp_def] at sales
  rcases side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [postings, credits, debits, Posting.cashChange, different, Ne.symm different,
      List.map_flatMap, sum_rows, List.sum_map_add, sum_neg_rows, Function.comp_def,
      gross, bought, fees, spread] <;>
    omega

/-- For an itemized basket, both Rust checks accept after successful execution.
The proof derives the cash effect of each account from the order rows. -/
theorem both_checks (basket : Basket J) (marks limits : CashView)
    (r closing : books.Books) (opening : RustSpecBooks J W) (calls : List (BookCall J))
    (represented : RustBooks.Represents J r opening)
    (bounded : BookCall.PrefixBounds r.accounts.length opening calls)
    (success : BookCall.executeAll r calls = .ok (some closing))
    (marksOpen : marks.account.val < r.accounts.length)
    (limitsOpen : limits.account.val < r.accounts.length)
    (different : Acct.of marks.account ≠ Acct.of limits.account)
    (posted : calls.map BookCall.posting =
      basket.postings (Acct.of marks.account) (Acct.of limits.account))
    (atMarks : basket.Reports marks Purchase.marked opening)
    (atLimits : basket.Reports limits Purchase.limit opening) :
    (do
      let m ← marks.check closing
      let l ← limits.check closing
      .ok (m, l)) ⦃ ok => ok = (true, true) ⦄ := by
  apply CashView.both_checks_after_success marks limits r closing opening calls
    represented bounded success marksOpen limitsOpen
  · rw [posted]
    exact basket.matches_view marks limits marks Purchase.marked opening different
      (.inl ⟨rfl, rfl⟩) atMarks
  · rw [posted]
    exact basket.matches_view marks limits limits Purchase.limit opening different
      (.inr ⟨rfl, rfl⟩) atLimits

end Basket

end Merrillfront.BrokerCash
