module

public import Merrillfront.Simulator.Ledger.TieSpec
public import Merrillfront.Simulator.Ledger.TieDraw

/-!
# The specification's payment when the accounts must fund it

When the month's income does not cover the tax and the spending, the specification pays what the
income covers from the account it was paid into and the rest from the accounts in the funding order.
This file shows what that does to each account's cash, as the same greedy draw as the ledger's, and
that paying several dues one after another is paying their sum.
-/

@[expose] public section

namespace Merrillfront.Household

open Merrillfront Merrillfront.Simulator.Ledger

variable {Jurisdiction Person Account Security Wrapper Status Item Carry : Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]

/-- **Funding from accounts listed once is the greedy draw on their cash.** -/
theorem run_fund_cash (b : Books Jurisdiction Person Account Security Wrapper) (accounts : List Account)
    (once : accounts.Nodup) (due : ℕ) :
    ∃ after, b.run (b.fund accounts due).1 = some (after, 0) ∧
      after.holdings.cash = (greedyCash b.holdings.cash accounts due).1 ∧
      (b.fund accounts due).2 = (greedyCash b.holdings.cash accounts due).2 := by
  induction accounts generalizing b due with
  | nil => exact ⟨b, rfl, rfl, rfl⟩
  | cons first rest ih =>
    obtain ⟨first_once, rest_once⟩ := List.nodup_cons.mp once
    by_cases nothing : min due (b.holdings.cash first) = 0
    · obtain ⟨after, ran, cash, unpaid⟩ := ih b rest_once due
      have fund_eq : b.fund (first :: rest) due = b.fund rest due := by simp [Books.fund, nothing]
      have greedy_eq : greedyCash b.holdings.cash (first :: rest) due = greedyCash b.holdings.cash rest due := by
        simp [greedyCash, nothing]
      exact ⟨after, by rw [fund_eq]; exact ran, by rw [greedy_eq]; exact cash,
        by rw [fund_eq, greedy_eq]; exact unpaid⟩
    · set paid := min due (b.holdings.cash first) with paid_def
      have enough : paid ≤ b.holdings.cash first := min_le_right _ _
      obtain ⟨drawn, withdrawn⟩ := Option.isSome_iff_exists.mp ((b.withdraw_isSome first paid).mpr enough)
      have shape : drawn.holdings =
          { b.holdings with cash := Function.update b.holdings.cash first (b.holdings.cash first - paid) } := by
        unfold Books.withdraw at withdrawn
        split at withdrawn
        · cases withdrawn
        · rename_i h' drawn'
          cases withdrawn
          obtain ⟨-, rfl⟩ := Holdings.withdraw_accepted _ _ _ _ drawn'
          exact rfl
      have drawn_other : ∀ other, other ≠ first → drawn.holdings.cash other = b.holdings.cash other := by
        intro other ne
        simp [shape, Function.update_of_ne ne]
      have same : b.fund rest (due - paid) = drawn.fund rest (due - paid) :=
        Books.fund_congr b drawn rest _ fun other found =>
          (drawn_other other fun eq => first_once (eq ▸ found)).symm
      obtain ⟨after, ran, cash, unpaid⟩ := ih drawn rest_once (due - paid)
      have fund_eq : b.fund (first :: rest) due = (.withdraw first paid :: (drawn.fund rest (due - paid)).1,
          (drawn.fund rest (due - paid)).2) := by
        simp only [Books.fund, ← paid_def, nothing, ite_false, same]
      have dcash : drawn.holdings.cash = Function.update b.holdings.cash first (b.holdings.cash first - paid) := by
        rw [shape]
      have greedy_eq : greedyCash b.holdings.cash (first :: rest) due =
          greedyCash (Function.update b.holdings.cash first (b.holdings.cash first - paid)) rest (due - paid) := rfl
      refine ⟨after, ?_, ?_, ?_⟩
      · rw [fund_eq]
        simp [Books.run, Books.step, withdrawn, ran, Change.zero_add']
      · rw [greedy_eq, ← dcash]; exact cash
      · rw [fund_eq, greedy_eq, ← dcash]; exact unpaid

/-- What spending `n` does to the cash: the account `X` gives what it holds above `fl`, or `n`, whichever
is less, then the accounts in `ord` are drawn in turn for the rest. Gives the cash after and what is left
unpaid. -/
def spendCash {α : Type} [DecidableEq α] (X : α) (fl : ℕ) (ord : List α) (c : α → ℕ) (n : ℕ) :
    (α → ℕ) × ℕ :=
  greedyCash (Function.update c X (c X - min n (c X - fl))) ord (n - min n (c X - fl))

/-- **Two spendings in a row are one spending of their sum**: the cash is the same and what is left
unpaid adds up. -/
theorem spendCash_seq {α : Type} [DecidableEq α] (X : α) (fl : ℕ) (ord : List α) (once : ord.Nodup)
    (c : α → ℕ) (a b : ℕ) :
    (spendCash X fl ord (spendCash X fl ord c a).1 b).1 = (spendCash X fl ord c (a + b)).1 ∧
    (spendCash X fl ord c a).2 + (spendCash X fl ord (spendCash X fl ord c a).1 b).2 =
      (spendCash X fl ord c (a + b)).2 := by
  by_cases hle : a ≤ c X - fl
  · have e1 : min a (c X - fl) = a := Nat.min_eq_left hle
    have h1 : spendCash X fl ord c a = (Function.update c X (c X - a), 0) := by
      simp only [spendCash, e1, Nat.sub_self, greedyCash_zero]
    rw [h1]
    have e2 : min (a + b) (c X - fl) = a + min b (c X - a - fl) := by omega
    have e3 : (Function.update c X (c X - a)) X = c X - a := by simp
    simp only [spendCash, e3, e2]
    have e4 : Function.update (Function.update c X (c X - a)) X (c X - a - min b (c X - a - fl)) =
        Function.update c X (c X - (a + min b (c X - a - fl))) := by
      funext j
      by_cases hj : j = X
      · subst hj; simp only [Function.update_self]; omega
      · simp [Function.update_of_ne hj]
    rw [e4]
    have e5 : b - min b (c X - a - fl) = a + b - (a + min b (c X - a - fl)) := by omega
    rw [e5]
    simp
  · have hlt : c X - fl < a := by omega
    have e1 : min a (c X - fl) = c X - fl := Nat.min_eq_right hlt.le
    set c' := Function.update c X (c X - (c X - fl)) with hc'
    have h1 : spendCash X fl ord c a = greedyCash c' ord (a - (c X - fl)) := by
      simp only [spendCash, e1, hc']
    have hX : (greedyCash c' ord (a - (c X - fl))).1 X - fl = 0 := by
      have := greedyCash_le ord c' (a - (c X - fl)) X
      have h2 : c' X = c X - (c X - fl) := by simp [hc']
      omega
    rw [h1]
    have e2 : spendCash X fl ord (greedyCash c' ord (a - (c X - fl))).1 b =
        greedyCash (greedyCash c' ord (a - (c X - fl))).1 ord b := by
      simp only [spendCash, hX, Nat.min_zero, Nat.sub_zero]
      rw [Function.update_eq_self_iff.mpr (by omega)]
    have e3 : spendCash X fl ord c (a + b) = greedyCash c' ord (a - (c X - fl) + b) := by
      have : min (a + b) (c X - fl) = c X - fl := by omega
      simp only [spendCash, this, hc']
      congr 1; omega
    rw [e2, e3]
    exact greedyCash_seq ord once c' _ b

variable [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account]

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- **Spending, when only `X` holds anything above its floor, is `spendCash`.** -/
theorem spendFrom_greedy (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (order : FundingOrder Account) (floor : Account → ℕ) (sources : List Account) (once : sources.Nodup)
    (X : Account) (hXo : X ∈ order.accounts) (hXs : X ∈ sources)
    (zero : ∀ j, j ≠ X → h.books.holdings.cash j - floor j = 0) (due : ℕ) :
    let s := h.spendFrom order floor sources due
    s.1.books.holdings.cash = (spendCash X (floor X) order.accounts h.books.holdings.cash due).1 ∧
      s.2.2 = (spendCash X (floor X) order.accounts h.books.holdings.cash due).2 := by
  intro s
  have mem : X ∈ sources.filter fun account => decide (account ∈ order.accounts) := by simp [hXs, hXo]
  have hdraw := fundAbove_single h.books floor X _ mem (once.filter _) (fun j hj ne => zero j ne) due
  set e := min due (h.books.holdings.cash X - floor X) with he
  have hle : e ≤ h.books.holdings.cash X := le_trans (min_le_right _ _) (Nat.sub_le _ _)
  have hcash : ∃ b' : Books Jurisdiction Person Account Security Wrapper,
      (h.books.run (if e = 0 then [] else [.withdraw X e])) = some (b', 0) ∧
      b'.holdings.cash = Function.update h.books.holdings.cash X (h.books.holdings.cash X - e) := by
    by_cases none : e = 0
    · refine ⟨h.books, by simp [none, Books.run], ?_⟩
      simp [none]
    · obtain ⟨after, ran, kept⟩ := run_withdraw_cash h.books X e hle
      exact ⟨after, by simp only [none, ↓reduceIte]; exact ran, kept⟩
  obtain ⟨b', ran', cash'⟩ := hcash
  obtain ⟨after, ran, cash2, unpaid2⟩ := run_fund_cash b' order.accounts order.once (due - e)
  have b'eq : ((h.books.run (if e = 0 then [] else [.withdraw X e])).map (·.1)).getD h.books = b' := by
    simp [ran']
  simp only [s, Household.spendFrom, Household.spend, Books.fundBy, hdraw, b'eq, ran, Option.map_some,
    Option.getD_some]
  rw [cash'] at unpaid2 cash2
  refine ⟨?_, ?_⟩
  · rw [cash2]; rfl
  · rw [unpaid2]; rfl

theorem spendCash_le {α : Type} [DecidableEq α] (X : α) (fl : ℕ) (ord : List α) (c : α → ℕ) (n : ℕ) (j : α) :
    (spendCash X fl ord c n).1 j ≤ c j := by
  refine (greedyCash_le ord _ _ j).trans ?_
  by_cases hj : j = X
  · subst hj; simp
  · simp [Function.update_of_ne hj]

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- **Paying the dues one after another is paying their sum.** When no due is a refund and only `X` holds
anything above its floor, the cash after paying the dues is the spending of their total, and what is left
unpaid adds up to what is left unpaid of the total. -/
theorem payTaxesFrom_greedy (order : FundingOrder Account) (quote : Date → Security → ℕ)
    (floor : Account → ℕ) (sources : List Account) (once : sources.Nodup)
    (X : Account) (hXo : X ∈ order.accounts) (hXs : X ∈ sources) :
    ∀ (dues : List (TaxDue Jurisdiction)) (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry),
      (∀ d ∈ dues, 0 ≤ d.amount) → (∀ j, j ≠ X → h.books.holdings.cash j - floor j = 0) →
      let paid := h.payTaxesFrom order quote floor sources dues
      paid.1.books.holdings.cash =
          (spendCash X (floor X) order.accounts h.books.holdings.cash (dues.map (·.amount.toNat)).sum).1 ∧
        (paid.2.2.2.map (·.spent.unpaid)).sum =
          (spendCash X (floor X) order.accounts h.books.holdings.cash (dues.map (·.amount.toNat)).sum).2
  | [], h, _, _ => by
    simp [Household.payTaxesFrom, spendCash, greedyCash_zero]
  | d :: rest, h, nonneg, zero => by
    have dnn := nonneg d List.mem_cons_self
    have hneg : (-d.amount).toNat = 0 := by omega
    obtain ⟨cash, unpaid⟩ := spendFrom_greedy h order floor sources once X hXo hXs zero d.amount.toNat
    have dep : ((h.spendFrom order floor sources d.amount.toNat).1.depositIn order (-d.amount).toNat).1.books.holdings.cash =
        (h.spendFrom order floor sources d.amount.toNat).1.books.holdings.cash := by
      rw [hneg]; exact depositIn_zero_cash _ order
    obtain ⟨cash₂, unpaid₂⟩ := payTaxesFrom_greedy order quote floor sources once X hXo hXs rest
      ((h.spendFrom order floor sources d.amount.toNat).1.depositIn order (-d.amount).toNat).1
      (fun e mem => nonneg e (List.mem_cons_of_mem _ mem))
      (fun j ne => by
        rw [dep, cash]
        have := spendCash_le X (floor X) order.accounts h.books.holdings.cash d.amount.toNat j
        have := zero j ne
        omega)
    obtain ⟨sq1, sq2⟩ := spendCash_seq X (floor X) order.accounts order.once h.books.holdings.cash d.amount.toNat
      (rest.map (·.amount.toNat)).sum
    simp only [List.map_cons, List.sum_cons]
    refine ⟨?_, ?_⟩
    · simp only [Household.payTaxesFrom]
      rw [cash₂, dep, cash, sq1]
    · simp only [Household.payTaxesFrom, List.map_cons, List.sum_cons]
      rw [unpaid₂, dep, cash, unpaid, ← sq2]

end Merrillfront.Household
