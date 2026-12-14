module

public import Mathlib.Data.List.MinMax
public import Merrillfront.Simulator.Funding.Spec

/-!
# Proportional cash funding

Pay up to the listed cash. Round each share of that payment down to a cent,
then fund the remaining cents with the largest opening balance first. The
last listed account wins a tie. If that account exhausts its cash, the other
accounts fund the rest in their listed order.

The Rust runner uses this rule for dated cash and for covered whole-cent
USD requests. The latter are gross requests. Income can still reduce the
amount that crosses the accounts.
-/

@[expose] public section

namespace Merrillfront

/-- How to draw cash for spending from the listed accounts. -/
inductive FundingMethod where
  | ordered
  | proportional
deriving DecidableEq, Repr

namespace FundingOrder

variable {Account : Type} [DecidableEq Account]

/-- Move the last account with the largest opening balance to the front,
keeping the other accounts in order. -/
def largestFirst (order : FundingOrder Account) (balance : Account → ℕ) : List Account :=
  match order.accounts.reverse.argmax balance with
  | none => order.accounts
  | some largest => largest :: order.accounts.erase largest

theorem largestFirst_perm (order : FundingOrder Account) (balance : Account → ℕ) :
    order.accounts.Perm (order.largestFirst balance) := by
  unfold largestFirst
  split
  · exact .refl _
  · rename_i found
    exact List.perm_cons_erase (List.mem_reverse.mp (List.argmax_mem found))

theorem largestFirst_maximal (order : FundingOrder Account) (balance : Account → ℕ) {first : Account}
    {rest : List Account} (selected : order.largestFirst balance = first :: rest) (a : Account)
    (listed : a ∈ order.accounts) : balance a ≤ balance first := by
  unfold largestFirst at selected
  split at selected
  · rename_i missing
    have empty : order.accounts = [] := by simpa using List.argmax_eq_none.mp missing
    simp [empty] at listed
  · rename_i largest found
    obtain ⟨rfl, _⟩ := List.cons.inj selected
    exact List.le_of_mem_argmax (List.mem_reverse.mpr listed) found

end FundingOrder

namespace Books

variable {Jurisdiction Person Account Security Wrapper : Type} [DecidableEq Person] [DecidableEq Account]
  [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]

/-- A fixed cash debit for each listed account with a positive amount. -/
def fixedWithdrawals (amount : Account → ℕ) (accounts : List Account) :
    List (Op Jurisdiction Person Account Security) :=
  (accounts.filter fun account => amount account != 0).map fun account => .withdraw account (amount account)

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem fixedWithdrawals_paid (amount : Account → ℕ) (accounts : List Account) :
    ((fixedWithdrawals (Jurisdiction := Jurisdiction) (Person := Person) (Security := Security)
      amount accounts).map Op.withdrawn).sum = (accounts.map amount).sum := by
  induction accounts with
  | nil => rfl
  | cons account rest ih =>
    by_cases zero : amount account = 0
    · simpa [fixedWithdrawals, zero] using ih
    · have kept : (amount account != 0) = true := by simp [zero]
      simpa only [fixedWithdrawals, List.filter_cons, kept, ite_true, List.map_cons, Op.withdrawn, List.sum_cons]
        using congrArg (amount account + ·) ih

private theorem run_fixedWithdrawals (b : Books Jurisdiction Person Account Security Wrapper)
    (accounts : List Account) (once : accounts.Nodup) (amount : Account → ℕ)
    (fits : ∀ a ∈ accounts, amount a ≤ b.holdings.cash a) :
    ∃ after, b.run (fixedWithdrawals amount accounts) = some (after, 0) ∧
      after.holdings.lots = b.holdings.lots ∧ after.records = b.records ∧
      after.holdings.totalCash + (accounts.map amount).sum = b.holdings.totalCash ∧
      ∀ a, after.holdings.cash a = b.holdings.cash a - if a ∈ accounts then amount a else 0 := by
  induction accounts generalizing b with
  | nil => exact ⟨b, rfl, rfl, rfl, by simp, by simp⟩
  | cons first rest ih =>
    obtain ⟨absent, distinct⟩ := List.nodup_cons.mp once
    have fitsRest : ∀ a ∈ rest, amount a ≤ b.holdings.cash a := fun a mem =>
      fits a (List.mem_cons_of_mem _ mem)
    by_cases zero : amount first = 0
    · obtain ⟨after, ran, lots, records, conserved, debit⟩ := ih b distinct fitsRest
      refine ⟨after, by simpa [fixedWithdrawals, zero] using ran, lots, records, by simpa [zero] using conserved, ?_⟩
      intro a
      rw [debit a]
      by_cases same : a = first
      · subst a; simp [zero]
      · simp [same]
    · obtain ⟨mid, ranFirst⟩ := Option.isSome_iff_exists.mp <|
        (b.withdraw_isSome first (amount first)).2 (fits first List.mem_cons_self)
      obtain ⟨held, _, recordsFirst⟩ := withdraw_accepted b mid first _ ranFirst
      have lotsFirst := Holdings.lots_withdraw _ _ _ _ held
      have cashFirst := Holdings.totalCash_withdraw _ _ _ _ held
      obtain ⟨_, shape⟩ := Holdings.withdraw_accepted _ _ _ _ held
      have cashAt (a : Account) (other : a ≠ first) : mid.holdings.cash a = b.holdings.cash a := by
        rw [shape]
        exact Function.update_of_ne other _ _
      obtain ⟨after, ranRest, lots, records, conserved, debit⟩ := ih mid distinct fun a mem => by
        rw [cashAt a (fun same => absent (same ▸ mem))]
        exact fitsRest a mem
      have kept : (amount first != 0) = true := by simp [zero]
      refine ⟨after, ?_, lots.trans lotsFirst, records.trans recordsFirst, ?_, ?_⟩
      · simp only [fixedWithdrawals, List.filter_cons, kept, ite_true, List.map_cons, run, step, ranFirst,
          Option.map_some, Option.bind_some, Change.zero_add']
        change (mid.run (fixedWithdrawals amount rest)).map _ = _
        rw [ranRest]
        rfl
      · simp only [List.map_cons, List.sum_cons]
        omega
      · intro a
        rw [debit a]
        by_cases same : a = first
        · subst a
          simp [absent, shape]
        · simp [same, cashAt a same]

private theorem sum_floors_mul_le (paid total : ℕ) (balances : List ℕ) :
    (balances.map fun balance => paid * balance / total).sum * total ≤ paid * balances.sum := by
  induction balances with
  | nil => simp
  | cons balance rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih

omit [DecidableEq Account] [Fintype Account] in
private theorem sum_floor_and_cash (amount balance remaining : Account → ℕ) (accounts : List Account)
    (fits : ∀ a ∈ accounts, amount a ≤ balance a)
    (debit : ∀ a ∈ accounts, remaining a = balance a - amount a) :
    (accounts.map remaining).sum + (accounts.map amount).sum = (accounts.map balance).sum := by
  induction accounts with
  | nil => rfl
  | cons first rest ih =>
    have later := ih (fun a mem => fits a (List.mem_cons_of_mem _ mem))
      (fun a mem => debit a (List.mem_cons_of_mem _ mem))
    have firstFits := fits first List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, debit first List.mem_cons_self]
    omega

/-- Issue the floored proportional debits, then use ordered funding for
the residual cents. Return the complete withdrawal history and unpaid need. -/
def fundProportional (b : Books Jurisdiction Person Account Security Wrapper) (order : FundingOrder Account)
    (due : ℕ) : Option (List (Op Jurisdiction Person Account Security) × ℕ) :=
  let total := (order.accounts.map b.holdings.cash).sum
  let paid := min due total
  let amount := fun a => paid * b.holdings.cash a / total
  let first := fixedWithdrawals amount order.accounts
  (b.run first).map fun (mid, _) =>
    let residual := paid - (order.accounts.map amount).sum
    let later := mid.fund (order.largestFirst b.holdings.cash) residual
    (first ++ later.1, due - paid + later.2)

/-- Every proportional debit runs on the books. The listed accounts pay as
much of the need as their cash allows, including every residual cent of
that payment. The cash debit equals the amount paid. -/
theorem run_fundProportional (b : Books Jurisdiction Person Account Security Wrapper) (order : FundingOrder Account)
    (due : ℕ) :
    ∃ ops after, b.fundProportional order due = some (ops, due - (order.accounts.map b.holdings.cash).sum) ∧
      b.run ops = some (after, 0) ∧ after.holdings.lots = b.holdings.lots ∧ after.records = b.records ∧
      (∀ a ∉ order.accounts, after.holdings.cash a = b.holdings.cash a) ∧
      (ops.map Op.withdrawn).sum = min due (order.accounts.map b.holdings.cash).sum ∧
      after.holdings.totalCash + (ops.map Op.withdrawn).sum = b.holdings.totalCash := by
  let cash := b.holdings.cash
  let total := (order.accounts.map cash).sum
  let paid := min due total
  let amount := fun a => paid * cash a / total
  let first : List (Op Jurisdiction Person Account Security) := fixedWithdrawals amount order.accounts
  let residual := paid - (order.accounts.map amount).sum
  let priority := order.largestFirst cash
  have paid_le : paid ≤ total := min_le_right _ _
  have fits (a : Account) (_ : a ∈ order.accounts) : amount a ≤ cash a := by
    by_cases positive : 0 < total
    · exact (Nat.div_le_div_right (Nat.mul_le_mul_right (cash a) paid_le)).trans_eq (Nat.mul_div_cancel_left _ positive)
    · have zero : total = 0 := by omega
      simp [amount, zero]
  have floor_le : (order.accounts.map amount).sum ≤ paid := by
    by_cases positive : 0 < total
    · apply Nat.le_of_mul_le_mul_right _ positive
      simpa [amount, total, List.map_map, Function.comp_def] using
        sum_floors_mul_le paid total (order.accounts.map cash)
    · have zero : total = 0 := by omega
      simp [amount, zero]
  obtain ⟨mid, firstRan, firstLots, firstRecords, firstCash, debited⟩ :=
    run_fixedWithdrawals b order.accounts order.once amount fits
  change b.run first = some (mid, 0) at firstRan
  have afterTotal : (priority.map mid.holdings.cash).sum + (order.accounts.map amount).sum = total := by
    rw [← ((order.largestFirst_perm cash).map mid.holdings.cash).sum_eq]
    apply sum_floor_and_cash amount cash mid.holdings.cash order.accounts fits
    intro a listed
    simp [debited a, listed, cash]
  have noResidualUnpaid : (mid.fund priority residual).2 = 0 := by
    rw [fund_unpaid]
    dsimp only [residual]
    omega
  let later := (mid.fund priority residual).1
  obtain ⟨after, laterRan, lots, records, reserved, laterCash, _⟩ :=
    run_fund mid priority ((order.largestFirst_perm cash).nodup_iff.mp order.once) residual
  have laterPaid := fund_paid mid priority residual
  rw [noResidualUnpaid, Nat.add_zero] at laterPaid
  have sumPaid : ((first ++ later).map Op.withdrawn).sum = paid := by
    rw [List.map_append, List.sum_append, fixedWithdrawals_paid, laterPaid]
    dsimp only [residual]
    omega
  refine ⟨first ++ later, after, ?_, ?_, lots.trans firstLots, records.trans firstRecords, ?_, sumPaid, ?_⟩
  · have unpaid : due - paid = due - total := by
      dsimp only [paid]
      omega
    change (b.run first).map _ = _
    rw [firstRan]
    change some (first ++ later, due - paid + (mid.fund priority residual).2) = _
    rw [noResidualUnpaid, Nat.add_zero, unpaid]
  · change mid.run later = some (after, 0) at laterRan
    simp only [run_append, firstRan, Option.bind_some, laterRan, Option.map_some, Change.zero_add']
  · intro a apart
    rw [reserved a (fun mem => apart ((order.largestFirst_perm cash).mem_iff.mpr mem)), debited a]
    simp [apart]
  · rw [sumPaid]
    change after.holdings.totalCash + (later.map Op.withdrawn).sum = mid.holdings.totalCash at laterCash
    change (later.map Op.withdrawn).sum = residual at laterPaid
    dsimp only [residual] at laterPaid
    omega

/-- The order matters in either policy. In the proportional policy it
breaks ties for the residual cents. The failure branch is unreachable
by `run_fundProportional`. -/
def fundBy (b : Books Jurisdiction Person Account Security Wrapper) (method : FundingMethod)
    (order : FundingOrder Account) (due : ℕ) : List (Op Jurisdiction Person Account Security) × ℕ :=
  match method with
  | .ordered => b.fund order.accounts due
  | .proportional => (b.fundProportional order due).getD ([], due)

/-- Both policies execute only withdrawals, pay the same total, and leave
unlisted balances alone. -/
theorem run_fundBy (b : Books Jurisdiction Person Account Security Wrapper) (method : FundingMethod)
    (order : FundingOrder Account) (due : ℕ) :
    let draw := b.fundBy method order due
    ∃ after, b.run draw.1 = some (after, 0) ∧
      (∀ a ∉ order.accounts, after.holdings.cash a = b.holdings.cash a) ∧
      (∀ op ∈ draw.1, ∃ a amount, op = .withdraw a amount) ∧
      (draw.1.map Op.withdrawn).sum + draw.2 = due := by
  cases method with
  | ordered =>
    obtain ⟨after, ran, _, _, kept, _⟩ := b.run_fund order.accounts order.once due
    exact ⟨after, ran, kept, b.fund_withdraws _ _, b.fund_paid _ _⟩
  | proportional =>
    obtain ⟨ops, after, chosen, ran, _, _, kept, paid, _⟩ := b.run_fundProportional order due
    simp only [fundBy, chosen, Option.getD_some]
    refine ⟨after, ran, kept, ?_, by omega⟩
    unfold fundProportional at chosen
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at chosen
    obtain ⟨mid, _, _, rfl, _⟩ := chosen
    intro op mem
    rcases List.mem_append.mp mem with fixed | residual
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp fixed
      exact ⟨a, _, rfl⟩
    · exact mid.fund_withdraws _ _ op residual

end Books

namespace FundingProportionalExamples

/-- Three eligible accounts each hold two cents. Account 3 is reserved. -/
def books : Books Unit Unit (Fin 4) Unit Unit :=
  .opening (fun _ => ()) (fun _ => .inCommon (.sole ())) (fun a => if a.val = 3 then 100 else 2) (fun _ _ => false)

def order : FundingOrder (Fin 4) := ⟨[0, 1, 2], by decide⟩

/-- With four cents due, each account gives one cent and the last of the
tied accounts gives the one-cent residual. With five cents due, that account
has room for one of the two residual cents, so the first account gives the
other. -/
def balancesAfter (due : ℕ) : Option (List ℕ × ℕ) :=
  (books.fundProportional order due).bind fun (ops, unpaid) =>
    (books.run ops).map fun (after, _) =>
      ((List.finRange 4).map after.holdings.cash, unpaid)

example : balancesAfter 4 = some ([1, 1, 0, 100], 0) := by decide
example : balancesAfter 5 = some ([0, 1, 0, 100], 0) := by decide
example : balancesAfter 7 = some ([0, 0, 0, 100], 1) := by decide
example : balancesAfter 0 = some ([2, 2, 2, 100], 0) := by decide

end FundingProportionalExamples

end Merrillfront
