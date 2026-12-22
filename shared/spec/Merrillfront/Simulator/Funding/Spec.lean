module

public import Merrillfront.Core.Books.Spec

/-!
# Funding

Paying a household need out of its accounts: spending, a tax bill, a premium.
A funding order lists the accounts that may pay for the need, in the order
they pay. An account it does not list is reserved: it is never drawn on for
this need. Which accounts it lists, and in what order, is decided outside the
spec, as a receipt's basis is. The spec is given the list.

`fund` pays from the listed accounts in turn, each giving all its cash or what
is still due, whichever is less. It gives the withdrawals, which are a history
the books run, and what is left unpaid.

What is proved, for every set of books, every funding order and every amount
due:

1. **A reserved account is never touched.** It keeps its cash, and no share
   and no record moves.
2. **No account gives more than it holds.** The books accept every
   withdrawal, and refuse one larger than the account's cash.
3. **What is due is paid or reported.** What is paid and what is left unpaid
   add up to what was due, and what is paid leaves the household's cash.
4. **It is paid in full whenever it can be.** What is left unpaid is what was
   due less what the listed accounts hold, and nothing if they hold enough.
5. **Accounts pay in order.** If an account was drawn on, every account before
   it is left with no cash.
6. **A need the accounts cannot pay is spent less.** Funding is never refused.
   The household consumes what was paid: its cash falls by what was due less
   what is left unpaid, and what is left unpaid is never more than what was
   due. So a shortfall is neither an error nor lost. What the household does
   about it next is not stated.

The fourth gives the others their meaning. A funding that never paid anything
would touch no account and report everything as unpaid.

Funding draws cash. Raising cash by selling a lot is a sale, made first, for
proceeds the spec is told.
-/

@[expose] public section

namespace Merrillfront

/-- A funding order: the accounts that may pay for a need, in the order they
pay. Each is listed once, so each is drawn on once. An account not listed is
reserved. -/
structure FundingOrder (Account : Type) where
  accounts : List Account
  once : accounts.Nodup

/-- The order of one account alone. -/
def FundingOrder.only {Account : Type} (account : Account) : FundingOrder Account :=
  ⟨[account], List.nodup_singleton account⟩

/-- `order` without the accounts `skipped` says, the rest in their order. -/
def FundingOrder.skip {Account : Type} (order : FundingOrder Account) (skipped : Account → Bool) :
    FundingOrder Account :=
  ⟨order.accounts.filter (!skipped ·), order.once.filter _⟩

/-- **A skipped account is not listed**, and every other account listed is. -/
theorem FundingOrder.mem_skip {Account : Type} (order : FundingOrder Account) (skipped : Account → Bool)
    (account : Account) : account ∈ (order.skip skipped).accounts ↔ account ∈ order.accounts ∧ skipped account = false := by
  simp [skip]

namespace Books

variable {Jurisdiction Person Account Security Wrapper : Type} [DecidableEq Person] [DecidableEq Account]
  [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]

/-- Pay `due` from `accounts` in turn: each gives all its cash or what is still
due, whichever is less. Gives the withdrawals, in order, and what is left
unpaid. An account that gives nothing has no withdrawal. -/
def fund (b : Books Jurisdiction Person Account Security Wrapper) :
    List Account → ℕ → List (Op Jurisdiction Person Account Security) × ℕ
  | [], due => ([], due)
  | account :: rest, due =>
    let paid := min due (b.holdings.cash account)
    let later := b.fund rest (due - paid)
    (if paid = 0 then later.1 else .withdraw account paid :: later.1, later.2)

/-! ## What is paid -/

omit [DecidableEq Jurisdiction] in
/-- **What is due is paid or reported.** What the withdrawals pay and what is
left unpaid add up to what was due. -/
theorem fund_paid (b : Books Jurisdiction Person Account Security Wrapper) (accounts : List Account) (due : ℕ) :
    ((b.fund accounts due).1.map Op.withdrawn).sum + (b.fund accounts due).2 = due := by
  induction accounts generalizing due with
  | nil => simp [fund]
  | cons first rest ih =>
    have later := ih (due - min due (b.holdings.cash first))
    have := min_le_left due (b.holdings.cash first)
    by_cases nothing : min due (b.holdings.cash first) = 0
    · rw [nothing, Nat.sub_zero] at later
      simpa [fund, nothing] using later
    · simp only [fund, nothing, ite_false, List.map_cons, Op.withdrawn, List.sum_cons]
      omega

omit [DecidableEq Jurisdiction] in
/-- **It is paid in full whenever it can be.** What is left unpaid is what was
due less what the listed accounts hold: nothing, if they hold enough. -/
theorem fund_unpaid (b : Books Jurisdiction Person Account Security Wrapper) (accounts : List Account) (due : ℕ) :
    (b.fund accounts due).2 = due - (accounts.map b.holdings.cash).sum := by
  induction accounts generalizing due with
  | nil => simp [fund]
  | cons first rest ih =>
    simp only [fund, ih, List.map_cons, List.sum_cons]
    omega

omit [DecidableEq Jurisdiction] in
/-- Funding reads only the cash of the accounts it is given. -/
theorem fund_congr (b b' : Books Jurisdiction Person Account Security Wrapper) (accounts : List Account) (due : ℕ)
    (same : ∀ account ∈ accounts, b.holdings.cash account = b'.holdings.cash account) :
    b.fund accounts due = b'.fund accounts due := by
  induction accounts generalizing due with
  | nil => rfl
  | cons first rest ih =>
    have later := fun due => ih due fun other found => same other (List.mem_cons_of_mem _ found)
    simp only [fund, same first List.mem_cons_self, later]

omit [DecidableEq Jurisdiction] in
/-- A funding's operations are withdrawals. -/
theorem fund_withdraws (b : Books Jurisdiction Person Account Security Wrapper) (accounts : List Account) (due : ℕ) :
    ∀ op ∈ (b.fund accounts due).1, ∃ account amount, op = .withdraw account amount := by
  induction accounts generalizing due with
  | nil => simp [fund]
  | cons first rest ih =>
    intro op mem
    simp only [fund] at mem
    split at mem
    · exact ih _ op mem
    · rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨_, _, rfl⟩
      · exact ih _ op later

omit [DecidableEq Jurisdiction] in
/-- Nothing due, nothing drawn. -/
theorem fund_zero (b : Books Jurisdiction Person Account Security Wrapper) (accounts : List Account) :
    b.fund accounts 0 = ([], 0) := by
  induction accounts with
  | nil => rfl
  | cons first rest ih => simp [fund, ih]

/-! ## Running the withdrawals -/

/-- What running a funding's withdrawals does, when each account is listed
once: the books accept them and report nothing, no share and no record
moves, an account not listed keeps its cash, the household's cash falls by
what they pay, and an account is drawn on only once every account before it
is empty. -/
theorem run_fund (b : Books Jurisdiction Person Account Security Wrapper) (accounts : List Account)
    (once : accounts.Nodup) (due : ℕ) :
    ∃ after, b.run (b.fund accounts due).1 = some (after, 0) ∧ after.holdings.lots = b.holdings.lots ∧
      after.records = b.records ∧ (∀ account ∉ accounts, after.holdings.cash account = b.holdings.cash account) ∧
      after.holdings.totalCash + ((b.fund accounts due).1.map Op.withdrawn).sum = b.holdings.totalCash ∧
      ∀ earlier account later, accounts = earlier ++ account :: later →
        after.holdings.cash account < b.holdings.cash account → ∀ other ∈ earlier, after.holdings.cash other = 0 := by
  induction accounts generalizing b due with
  | nil =>
    refine ⟨b, rfl, rfl, rfl, fun _ _ => rfl, by simp [fund], ?_⟩
    intro earlier account later split
    exact absurd split.symm (by simp)
  | cons first rest ih =>
    obtain ⟨first_once, rest_once⟩ := List.nodup_cons.mp once
    by_cases nothing : min due (b.holdings.cash first) = 0
    · -- The first account gives nothing, so the rest pay all of it.
      obtain ⟨after, ran, lots, records, kept, total, ordered⟩ := ih b rest_once due
      have fund_eq : b.fund (first :: rest) due = b.fund rest due := by simp [fund, nothing]
      refine ⟨after, by rw [fund_eq]; exact ran, lots, records, ?_, by rw [fund_eq]; exact total, ?_⟩
      · intro account outside
        exact kept account (fun found => outside (by simp [found]))
      · intro earlier account later split drawn other before
        cases earlier with
        | nil => simp at before
        | cons head earlier =>
          simp only [List.cons_append, List.cons.injEq] at split
          obtain ⟨is_first, rest_split⟩ := split
          rcases List.mem_cons.mp before with is_head | before
          · rw [is_head, ← is_first, kept first first_once]
            rcases Nat.min_eq_zero_iff.mp nothing with none_due | empty
            · -- Nothing was due, so nothing was drawn on.
              subst none_due
              rw [fund_zero] at ran
              simp only [run, Option.some.injEq, Prod.mk.injEq] at ran
              obtain ⟨rfl, -⟩ := ran
              omega
            · exact empty
          · exact ordered earlier account later rest_split drawn other before
    · -- The first account gives something: withdraw it, then the rest pay what is left.
      set paid := min due (b.holdings.cash first) with paid_def
      have enough : paid ≤ b.holdings.cash first := min_le_right _ _
      obtain ⟨drawn, withdrawn⟩ := Option.isSome_iff_exists.mp ((b.withdraw_isSome first paid).mpr enough)
      have shape : drawn.holdings =
          { b.holdings with cash := Function.update b.holdings.cash first (b.holdings.cash first - paid) } ∧
          drawn.records = b.records := by
        unfold withdraw at withdrawn
        split at withdrawn
        · cases withdrawn
        · rename_i h' drawn'
          cases withdrawn
          obtain ⟨-, rfl⟩ := Holdings.withdraw_accepted _ _ _ _ drawn'
          exact ⟨rfl, rfl⟩
      have drawn_other : ∀ other, other ≠ first → drawn.holdings.cash other = b.holdings.cash other := by
        intro other ne
        simp [shape.1, Function.update_of_ne ne]
      have same : b.fund rest (due - paid) = drawn.fund rest (due - paid) :=
        fund_congr b drawn rest _ fun other found =>
          (drawn_other other fun eq => first_once (eq ▸ found)).symm
      obtain ⟨after, ran, lots, records, kept, total, ordered⟩ := ih drawn rest_once (due - paid)
      have later_kept : after.holdings.cash first = b.holdings.cash first - paid := by
        rw [kept first first_once]
        simp [shape.1]
      have drawn_total := Holdings.totalCash_withdraw b.holdings drawn.holdings first paid (by
        rw [shape.1]; simp [Holdings.withdraw, enough])
      have fund_eq : b.fund (first :: rest) due = (.withdraw first paid :: (drawn.fund rest (due - paid)).1,
          (drawn.fund rest (due - paid)).2) := by
        simp only [fund, ← paid_def, nothing, ite_false, same]
      refine ⟨after, ?_, by rw [lots, shape.1], by rw [records, shape.2], ?_, ?_, ?_⟩
      · rw [fund_eq]
        simp [run, step, withdrawn, ran, Change.zero_add']
      · intro account outside
        have ne : account ≠ first := fun eq => outside (by simp [eq])
        rw [kept account (fun found => outside (by simp [found])), drawn_other account ne]
      · rw [fund_eq]
        simp only [List.map_cons, Op.withdrawn, List.sum_cons]
        omega
      · intro earlier account later split drawn_from other before
        cases earlier with
        | nil => simp at before
        | cons head earlier =>
          simp only [List.cons_append, List.cons.injEq] at split
          obtain ⟨is_first, rest_split⟩ := split
          have in_rest : account ∈ rest := by simp [rest_split]
          have ne : account ≠ first := fun eq => first_once (eq ▸ in_rest)
          rw [← drawn_other account ne] at drawn_from
          rcases List.mem_cons.mp before with is_head | before
          · rw [is_head, ← is_first, later_kept]
            by_cases short : b.holdings.cash first ≤ due
            · omega
            · -- The first account could pay it all, so nothing is left for the
              -- rest, and no later account is drawn on.
              have all_due : due - paid = 0 := by omega
              rw [all_due, fund_zero] at ran
              simp only [run, Option.some.injEq, Prod.mk.injEq] at ran
              obtain ⟨rfl, -⟩ := ran
              omega
          · exact ordered earlier account later rest_split drawn_from other before

/-- **A reserved account is never touched.** Funding moves no share and no
record, and an account the order does not list keeps its cash. -/
theorem fund_reserved (b after : Books Jurisdiction Person Account Security Wrapper) (order : FundingOrder Account)
    (due : ℕ) (changes : Jurisdiction → Person → Change)
    (ran : b.run (b.fund order.accounts due).1 = some (after, changes)) :
    after.holdings.lots = b.holdings.lots ∧ after.records = b.records ∧
      ∀ account ∉ order.accounts, after.holdings.cash account = b.holdings.cash account := by
  obtain ⟨result, ran', lots, records, kept, -⟩ := run_fund b order.accounts order.once due
  rw [ran'] at ran
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ran)
  exact ⟨lots, records, kept⟩

/-- **No account gives more than it holds.** The books accept every withdrawal
a funding makes, and refuse one larger than the account's cash
(`withdraw_isSome`). Each account is listed once, so each is drawn on once,
against the cash it held. -/
theorem fund_accepted (b : Books Jurisdiction Person Account Security Wrapper) (order : FundingOrder Account)
    (due : ℕ) : (b.run (b.fund order.accounts due).1).isSome := by
  obtain ⟨after, ran, -⟩ := run_fund b order.accounts order.once due
  simp [ran]

/-- **Accounts pay in order.** If an account was drawn on, every account
before it in the order is left with no cash. -/
theorem fund_in_order (b after : Books Jurisdiction Person Account Security Wrapper) (order : FundingOrder Account)
    (due : ℕ) (changes : Jurisdiction → Person → Change)
    (ran : b.run (b.fund order.accounts due).1 = some (after, changes))
    (earlier later : List Account) (account : Account) (split : order.accounts = earlier ++ account :: later)
    (drawn : after.holdings.cash account < b.holdings.cash account) :
    ∀ other ∈ earlier, after.holdings.cash other = 0 := by
  obtain ⟨result, ran', -, -, -, -, ordered⟩ := run_fund b order.accounts order.once due
  rw [ran'] at ran
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ran)
  exact ordered earlier account later split drawn

/-- **A need the accounts cannot pay is spent less.** Funding is never refused,
whatever is due. The household consumes what was paid: its cash falls by what
was due less what is left unpaid. What is left unpaid is reported, and is never
more than what was due. -/
theorem fund_consumed (b : Books Jurisdiction Person Account Security Wrapper) (order : FundingOrder Account)
    (due : ℕ) :
    ∃ after, b.run (b.fund order.accounts due).1 = some (after, 0) ∧
      after.holdings.totalCash + due = b.holdings.totalCash + (b.fund order.accounts due).2 ∧
      (b.fund order.accounts due).2 ≤ due := by
  obtain ⟨after, ran, -, -, -, total, -⟩ := run_fund b order.accounts order.once due
  have := fund_paid b order.accounts due
  exact ⟨after, ran, by omega, by omega⟩

/-! ## Paying first from what came in -/

/-- Pay `due` from the cash `accounts` hold above `floor`, in turn: each gives all it holds above its
floor or what is still due, whichever is less (nothing if it holds no more than its floor). Gives the
withdrawals, in order, and what is left unpaid. With the floor each account's cash before the month's
income was deposited, this is the income paying first. -/
def fundAbove (b : Books Jurisdiction Person Account Security Wrapper) (floor : Account → ℕ) :
    List Account → ℕ → List (Op Jurisdiction Person Account Security) × ℕ
  | [], due => ([], due)
  | account :: rest, due =>
    let paid := min due (b.holdings.cash account - floor account)
    let later := b.fundAbove floor rest (due - paid)
    (if paid = 0 then later.1 else .withdraw account paid :: later.1, later.2)

omit [DecidableEq Jurisdiction] in
/-- Funding from the cash above a floor reads only the cash of the accounts it is given. -/
theorem fundAbove_congr (b b' : Books Jurisdiction Person Account Security Wrapper) (floor : Account → ℕ)
    (accounts : List Account) (due : ℕ)
    (same : ∀ account ∈ accounts, b.holdings.cash account = b'.holdings.cash account) :
    b.fundAbove floor accounts due = b'.fundAbove floor accounts due := by
  induction accounts generalizing due with
  | nil => rfl
  | cons first rest ih =>
    have later := fun due => ih due fun other found => same other (List.mem_cons_of_mem _ found)
    simp only [fundAbove, same first List.mem_cons_self, later]

omit [DecidableEq Jurisdiction] in
/-- With no account listed nothing is drawn. -/
theorem fundAbove_nil (b : Books Jurisdiction Person Account Security Wrapper) (floor : Account → ℕ) (due : ℕ) :
    b.fundAbove floor [] due = ([], due) := rfl

omit [DecidableEq Jurisdiction] in
/-- A funding from above a floor draws withdrawals. -/
theorem fundAbove_withdraws (b : Books Jurisdiction Person Account Security Wrapper) (floor : Account → ℕ)
    (accounts : List Account) (due : ℕ) :
    ∀ op ∈ (b.fundAbove floor accounts due).1, ∃ account amount, op = .withdraw account amount := by
  induction accounts generalizing due with
  | nil => simp [fundAbove]
  | cons first rest ih =>
    intro op mem
    simp only [fundAbove] at mem
    split at mem
    · exact ih _ op mem
    · rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨_, _, rfl⟩
      · exact ih _ op later

omit [DecidableEq Jurisdiction] in
/-- What is paid and what is left unpaid add up to what was due. -/
theorem fundAbove_paid (b : Books Jurisdiction Person Account Security Wrapper) (floor : Account → ℕ)
    (accounts : List Account) (due : ℕ) :
    ((b.fundAbove floor accounts due).1.map Op.withdrawn).sum + (b.fundAbove floor accounts due).2 = due := by
  induction accounts generalizing due with
  | nil => simp [fundAbove]
  | cons first rest ih =>
    have later := ih (due - min due (b.holdings.cash first - floor first))
    have := min_le_left due (b.holdings.cash first - floor first)
    by_cases nothing : min due (b.holdings.cash first - floor first) = 0
    · rw [nothing, Nat.sub_zero] at later
      simpa [fundAbove, nothing] using later
    · simp only [fundAbove, nothing, ite_false, List.map_cons, Op.withdrawn, List.sum_cons]
      omega

/-- What running the withdrawals of a funding from above a floor does, when each account is listed
once: the books accept them and report nothing, no share and no record moves, an account not listed
keeps its cash, and the household's cash falls by what they pay. -/
theorem run_fundAbove (b : Books Jurisdiction Person Account Security Wrapper) (floor : Account → ℕ)
    (accounts : List Account) (once : accounts.Nodup) (due : ℕ) :
    ∃ after, b.run (b.fundAbove floor accounts due).1 = some (after, 0) ∧ after.holdings.lots = b.holdings.lots ∧
      after.records = b.records ∧ (∀ account ∉ accounts, after.holdings.cash account = b.holdings.cash account) ∧
      after.holdings.totalCash + ((b.fundAbove floor accounts due).1.map Op.withdrawn).sum = b.holdings.totalCash := by
  induction accounts generalizing b due with
  | nil => exact ⟨b, rfl, rfl, rfl, fun _ _ => rfl, by simp [fundAbove]⟩
  | cons first rest ih =>
    obtain ⟨first_once, rest_once⟩ := List.nodup_cons.mp once
    by_cases nothing : min due (b.holdings.cash first - floor first) = 0
    · obtain ⟨after, ran, lots, records, kept, total⟩ := ih b rest_once due
      have fund_eq : b.fundAbove floor (first :: rest) due = b.fundAbove floor rest due := by
        simp [fundAbove, nothing]
      refine ⟨after, by rw [fund_eq]; exact ran, lots, records, ?_, by rw [fund_eq]; exact total⟩
      intro account outside
      exact kept account (fun found => outside (by simp [found]))
    · set paid := min due (b.holdings.cash first - floor first) with paid_def
      have enough : paid ≤ b.holdings.cash first := le_trans (min_le_right _ _) (Nat.sub_le _ _)
      obtain ⟨drawn, withdrawn⟩ := Option.isSome_iff_exists.mp ((b.withdraw_isSome first paid).mpr enough)
      have shape : drawn.holdings =
          { b.holdings with cash := Function.update b.holdings.cash first (b.holdings.cash first - paid) } ∧
          drawn.records = b.records := by
        unfold withdraw at withdrawn
        split at withdrawn
        · cases withdrawn
        · rename_i h' drawn'
          cases withdrawn
          obtain ⟨-, rfl⟩ := Holdings.withdraw_accepted _ _ _ _ drawn'
          exact ⟨rfl, rfl⟩
      have drawn_other : ∀ other, other ≠ first → drawn.holdings.cash other = b.holdings.cash other := by
        intro other ne
        simp [shape.1, Function.update_of_ne ne]
      have same : b.fundAbove floor rest (due - paid) = drawn.fundAbove floor rest (due - paid) :=
        fundAbove_congr b drawn floor rest _ fun other found =>
          (drawn_other other fun eq => first_once (eq ▸ found)).symm
      obtain ⟨after, ran, lots, records, kept, total⟩ := ih drawn rest_once (due - paid)
      have drawn_total := Holdings.totalCash_withdraw b.holdings drawn.holdings first paid (by
        rw [shape.1]; simp [Holdings.withdraw, enough])
      have fund_eq : b.fundAbove floor (first :: rest) due = (.withdraw first paid :: (drawn.fundAbove floor rest (due - paid)).1,
          (drawn.fundAbove floor rest (due - paid)).2) := by
        simp only [fundAbove, ← paid_def, nothing, ite_false, same]
      refine ⟨after, ?_, by rw [lots, shape.1], by rw [records, shape.2], ?_, ?_⟩
      · rw [fund_eq]
        simp [run, step, withdrawn, ran, Change.zero_add']
      · intro account outside
        have ne : account ≠ first := fun eq => outside (by simp [eq])
        rw [kept account (fun found => outside (by simp [found])), drawn_other account ne]
      · rw [fund_eq]
        simp only [List.map_cons, Op.withdrawn, List.sum_cons]
        omega

end Books
end Merrillfront
