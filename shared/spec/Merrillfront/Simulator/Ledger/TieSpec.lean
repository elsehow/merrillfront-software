module

public import Merrillfront.Simulator.Ledger.Corr

/-!
# The specification's payment when the income covers it

When the income deposited in the taxable account covers the tax and the spending, the specification
pays all of it out of that income: nothing is drawn from the order, and the taxable account's cash
falls by what was paid.
-/

@[expose] public section

namespace Merrillfront.Household

open Merrillfront

variable {Jurisdiction Person Account Security Wrapper Status Item Carry : Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]

omit [DecidableEq Jurisdiction] in
theorem fundAbove_zero_excess (b : Books Jurisdiction Person Account Security Wrapper) (floor : Account → ℕ)
    (xs : List Account) (due : ℕ) (zero : ∀ j ∈ xs, b.holdings.cash j - floor j = 0) :
    b.fundAbove floor xs due = ([], due) := by
  induction xs generalizing due with
  | nil => rfl
  | cons a rest ih =>
    simp [Books.fundAbove, zero a List.mem_cons_self, ih _ (fun j hj => zero j (List.mem_cons_of_mem _ hj))]

omit [DecidableEq Jurisdiction] in
/-- Funding from above a floor, when only account `X` holds anything above its floor, draws from
`X` alone, what it holds above its floor or what is due, whichever is less. -/
theorem fundAbove_single (b : Books Jurisdiction Person Account Security Wrapper) (floor : Account → ℕ)
    (X : Account) (xs : List Account) (hX : X ∈ xs) (once : xs.Nodup)
    (zero : ∀ j ∈ xs, j ≠ X → b.holdings.cash j - floor j = 0) (due : ℕ) :
    b.fundAbove floor xs due =
      (if min due (b.holdings.cash X - floor X) = 0 then [] else [.withdraw X (min due (b.holdings.cash X - floor X))],
        due - min due (b.holdings.cash X - floor X)) := by
  induction xs generalizing due with
  | nil => simp at hX
  | cons a rest ih =>
    obtain ⟨a_out, rest_once⟩ := List.nodup_cons.mp once
    by_cases is : a = X
    · subst is
      have rest_zero : ∀ j ∈ rest, b.holdings.cash j - floor j = 0 := fun j hj =>
        zero j (List.mem_cons_of_mem _ hj) (fun e => a_out (e ▸ hj))
      simp [Books.fundAbove, fundAbove_zero_excess b floor rest _ rest_zero]
    · have a_zero := zero a List.mem_cons_self is
      have in_rest : X ∈ rest := by simpa [Ne.symm is] using hX
      have := ih in_rest rest_once (fun j hj ne => zero j (List.mem_cons_of_mem _ hj) ne) due
      simp only [Books.fundAbove, a_zero, Nat.min_zero, Nat.sub_zero, ite_true]
      exact this

/-- A withdrawal the account can meet leaves every other account's cash and takes the amount from its
own. -/
theorem run_withdraw_cash (b : Books Jurisdiction Person Account Security Wrapper) (X : Account) (p : ℕ)
    (hp : p ≤ b.holdings.cash X) :
    ∃ after, b.run [.withdraw X p] = some (after, 0) ∧
      after.holdings.cash = Function.update b.holdings.cash X (b.holdings.cash X - p) := by
  obtain ⟨drawn, hd⟩ := Option.isSome_iff_exists.mp ((b.withdraw_isSome X p).mpr hp)
  have shape := (Books.withdraw_accepted b drawn X p hd).1
  simp only [Holdings.withdraw, hp, ↓reduceIte, Option.some.injEq] at shape
  exact ⟨drawn, by simp [Books.run, Books.step, hd, Change.zero_add'], by rw [← shape]⟩

variable [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account]

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- **Spending the income covers leaves only the taxable account's cash changed.** When only `X` holds
anything above the floor, and it holds `due` or more, spending `due` withdraws it all from `X`'s
income and leaves nothing unpaid. -/
theorem spendFrom_covered (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (order : FundingOrder Account) (floor : Account → ℕ) (sources : List Account) (once : sources.Nodup)
    (X : Account) (hXo : X ∈ order.accounts) (hXs : X ∈ sources)
    (zero : ∀ j, j ≠ X → h.books.holdings.cash j - floor j = 0) (due : ℕ)
    (covers : due ≤ h.books.holdings.cash X - floor X) :
    let s := h.spendFrom order floor sources due
    s.2.2 = 0 ∧ s.1.books.holdings.cash = Function.update h.books.holdings.cash X (h.books.holdings.cash X - due) := by
  intro s
  have mem : X ∈ sources.filter fun account => decide (account ∈ order.accounts) := by simp [hXs, hXo]
  have hdraw := fundAbove_single h.books floor X _ mem (once.filter _) (fun j hj ne => zero j ne) due
  have hmin : min due (h.books.holdings.cash X - floor X) = due := Nat.min_eq_left covers
  have spend0 : ∀ g : Household Jurisdiction Person Account Security Wrapper Status Item Carry,
      g.spend order 0 .ordered = (g, [], 0) := fun g => by
    simp [Household.spend, Books.fundBy, Books.fund_zero, Books.run]
  by_cases none : due = 0
  · subst none
    simp [s, Household.spendFrom, hdraw, Books.run, spend0]
  · obtain ⟨after, ran, kept⟩ := run_withdraw_cash h.books X due (by omega)
    simp only [s, Household.spendFrom, hdraw, hmin, none, ↓reduceIte, ran, Option.map_some, Option.getD_some, Nat.sub_self,
      spend0]
    exact ⟨trivial, kept⟩

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- A deposit of nothing changes no cash. -/
theorem depositIn_zero_cash (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (order : FundingOrder Account) : (h.depositIn order 0).1.books.holdings.cash = h.books.holdings.cash := by
  cases first : order.accounts.head? with
  | none => simp [Household.depositIn, first, Books.run]
  | some other =>
    simp [Household.depositIn, first, Books.run, Books.step, Books.deposit, Holdings.deposit]

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- **Paying taxes the income covers leaves only the taxable account's cash changed**, by what was
paid, and leaves nothing unpaid, when no due is a refund. -/
theorem payTaxesFrom_covered (order : FundingOrder Account) (quote : Date → Security → ℕ)
    (floor : Account → ℕ) (sources : List Account) (once : sources.Nodup)
    (X : Account) (hXo : X ∈ order.accounts) (hXs : X ∈ sources) :
    ∀ (dues : List (TaxDue Jurisdiction)) (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry),
      (∀ d ∈ dues, 0 ≤ d.amount) → (∀ j, j ≠ X → h.books.holdings.cash j - floor j = 0) →
      (dues.map (·.amount.toNat)).sum ≤ h.books.holdings.cash X - floor X →
      let paid := h.payTaxesFrom order quote floor sources dues
      paid.1.books.holdings.cash = Function.update h.books.holdings.cash X
          (h.books.holdings.cash X - (dues.map (·.amount.toNat)).sum) ∧
        ∀ p ∈ paid.2.2.2, p.spent.unpaid = 0
  | [], h, _, _, _ => ⟨by simp [Household.payTaxesFrom], fun p mem => by simp [Household.payTaxesFrom] at mem⟩
  | d :: rest, h, nonneg, zero, covers => by
    have dnn := nonneg d List.mem_cons_self
    have hneg : (-d.amount).toNat = 0 := by omega
    simp only [List.map_cons, List.sum_cons] at covers ⊢
    obtain ⟨unpaid, cash⟩ := spendFrom_covered h order floor sources once X hXo hXs zero d.amount.toNat (by omega)
    have dep : ((h.spendFrom order floor sources d.amount.toNat).1.depositIn order (-d.amount).toNat).1.books.holdings.cash =
        (h.spendFrom order floor sources d.amount.toNat).1.books.holdings.cash := by
      rw [hneg]; exact depositIn_zero_cash _ order
    obtain ⟨cash₂, unpaid₂⟩ := payTaxesFrom_covered order quote floor sources once X hXo hXs rest
      ((h.spendFrom order floor sources d.amount.toNat).1.depositIn order (-d.amount).toNat).1
      (fun e mem => nonneg e (List.mem_cons_of_mem _ mem))
      (fun j ne => by rw [dep, cash, Function.update_of_ne ne]; exact zero j ne)
      (by rw [dep, cash]; simp; omega)
    refine ⟨?_, fun p mem => ?_⟩
    · simp only [Household.payTaxesFrom]
      rw [cash₂, dep, cash]
      funext j
      by_cases e : j = X
      · subst e; simp; omega
      · simp [Function.update_of_ne e]
    · simp only [Household.payTaxesFrom, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact unpaid
      · exact unpaid₂ p mem

end Merrillfront.Household
