module

public import Merrillfront.Simulator.Funding.Spec
public import Merrillfront.Simulator.Register.Spec

/-!
# Selling shares to fund a need

The caller supplies priced lot slices in the order they may be sold on the
funding day. The books make only the sales needed to reach the cash target,
or all the supplied sales if that is insufficient. Every attempted sale
must come from an eligible funding account. Its proceeds go into that
account and its gains and losses enter the dated register through `make`.
`fund` then pays the need from the resulting cash.

Production chooses and prices lot slices before booking each withdrawal
(`plan_account_withdrawal_using`, `proved::Chooser`). This specification
takes those choices as inputs. It uses the dated sale path to book the loss
for matching when settlement next runs.
-/

@[expose] public section

namespace Merrillfront

/-- A priced portion of a single lot available for sale. -/
structure FundingSale (Account : Type) where
  account : Account
  slot : ℕ
  shares : ℕ
  proceeds : ℕ

namespace Books

variable {Jurisdiction Person Account Security Wrapper Status : Type} {Rates : Jurisdiction → Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]

/-- Cash eligible to pay a need. -/
def fundingCash (b : Books Jurisdiction Person Account Security Wrapper) (order : FundingOrder Account) : ℕ :=
  (order.accounts.map b.holdings.cash).sum

/-- Make the supplied sales in order while eligible cash is insufficient.
A reserved account or a refused attempted sale refuses this operation. -/
def raiseCash (order : FundingOrder Account) (due : ℕ) (date : Date)
    (law : Laws Jurisdiction Person Wrapper Status Rates date.taxYear) :
    List (FundingSale Account) → Books Jurisdiction Person Account Security Wrapper →
      Register Jurisdiction Person Account Security Wrapper →
      Option (Books Jurisdiction Person Account Security Wrapper × Register Jurisdiction Person Account Security Wrapper ×
        List (Op Jurisdiction Person Account Security))
  | [], b, r => some (b, r, [])
  | sale :: rest, b, r =>
    if due ≤ b.fundingCash order then some (b, r, [])
    else if sale.account ∈ order.accounts then
      (b.make r law date (.sell sale.account sale.slot sale.shares sale.proceeds (fun _ => sale.proceeds))).bind fun (mid, r', sold) =>
        (raiseCash order due date law rest mid r').map fun (after, r'', more) => (after, r'', sold ++ more)
    else none

omit [DecidableEq Jurisdiction] in
private theorem fundingCash_update (b : Books Jurisdiction Person Account Security Wrapper)
    (order : FundingOrder Account) (account : Account) (listed : account ∈ order.accounts) (amount : ℕ) :
    (order.accounts.map (Function.update b.holdings.cash account (b.holdings.cash account + amount))).sum =
      b.fundingCash order + amount := by
  let rest := order.accounts.erase account
  have perm : order.accounts.Perm (account :: rest) := List.perm_cons_erase listed
  have absent : account ∉ rest := order.once.not_mem_erase
  have same :
      rest.map (Function.update b.holdings.cash account (b.holdings.cash account + amount)) =
        rest.map b.holdings.cash := by
    apply List.map_congr_left
    intro a mem
    have different : a ≠ account := by
      intro eq
      exact absent (eq ▸ mem)
    exact Function.update_of_ne different _ _
  rw [fundingCash, (perm.map _).sum_eq, (perm.map b.holdings.cash).sum_eq]
  simp only [List.map_cons, Function.update_self, same, List.sum_cons]
  omega

omit [DecidableEq Jurisdiction] in
private theorem makeSale_cash (b after : Books Jurisdiction Person Account Security Wrapper)
    (r next : Register Jurisdiction Person Account Security Wrapper) (date : Date)
    (law : Laws Jurisdiction Person Wrapper Status Rates date.taxYear) (sale : FundingSale Account)
    (ops : List (Op Jurisdiction Person Account Security))
    (made : b.make r law date (.sell sale.account sale.slot sale.shares sale.proceeds (fun _ => sale.proceeds)) = some (after, next, ops)) :
    after.holdings.cash = Function.update b.holdings.cash sale.account (b.holdings.cash sale.account + sale.proceeds) ∧
      after.holdings.totalCash = b.holdings.totalCash + sale.proceeds ∧
      ops = [.sell sale.account sale.slot sale.shares sale.proceeds (fun _ => sale.proceeds)] := by
  simp only [make, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at made
  obtain ⟨_, _, _, _, sold, rfl, rfl, rfl⟩ := made
  unfold sell at sold
  split at sold
  · cases sold
  · rename_i h taken accepted
    simp only [Option.some.injEq, Prod.mk.injEq] at sold
    obtain ⟨rfl, rfl⟩ := sold
    have total := Holdings.totalCash_sell _ _ _ _ _ _ _ accepted
    obtain ⟨_, took, rfl⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ accepted
    obtain ⟨_, _, _, _, _, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
    exact ⟨rfl, total, rfl⟩

/-- The accepted sales are a prefix of the supplied list. Their proceeds
increase both eligible and total cash. If the need is still underfunded,
all the supplied sales ran. The register records exactly what they realized. -/
theorem raiseCash_spec (order : FundingOrder Account) (due : ℕ) (date : Date)
    (law : Laws Jurisdiction Person Wrapper Status Rates date.taxYear)
    (sales : List (FundingSale Account)) (b after : Books Jurisdiction Person Account Security Wrapper)
    (r next : Register Jurisdiction Person Account Security Wrapper) (ops : List (Op Jurisdiction Person Account Security))
    (sold : raiseCash order due date law sales b r = some (after, next, ops)) :
    Recorded b after r next ops ∧
      ∃ used : List (FundingSale Account), used <+: sales ∧
        ops = used.map (fun sale => .sell sale.account sale.slot sale.shares sale.proceeds (fun _ => sale.proceeds)) ∧
        after.fundingCash order = b.fundingCash order + (used.map (·.proceeds)).sum ∧
        after.holdings.totalCash = b.holdings.totalCash + (used.map (·.proceeds)).sum ∧
        (∀ account ∉ order.accounts, after.holdings.cash account = b.holdings.cash account) ∧
        (due ≤ after.fundingCash order ∨ used = sales) := by
  induction sales generalizing b r ops with
  | nil =>
    simp only [raiseCash, Option.some.injEq, Prod.mk.injEq] at sold
    obtain ⟨rfl, rfl, rfl⟩ := sold
    exact ⟨Recorded.of_run r rfl (fun _ _ => rfl), [], by simp, rfl, by simp, by simp, fun _ _ => rfl, Or.inr rfl⟩
  | cons sale rest ih =>
    simp only [raiseCash] at sold
    split at sold
    · rename_i covered
      simp only [Option.some.injEq, Prod.mk.injEq] at sold
      obtain ⟨rfl, rfl, rfl⟩ := sold
      exact ⟨Recorded.of_run r rfl (fun _ _ => rfl), [], by simp, rfl, by simp, by simp, fun _ _ => rfl, Or.inl covered⟩
    · split at sold
      · rename_i listed
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at sold
        obtain ⟨mid, r', soldOps, made, _, _, more, raised, rfl, rfl, rfl⟩ := sold
        obtain ⟨recorded, used, firstSales, moreOps, eligible, total, outside, covered⟩ := ih mid r' more raised
        obtain ⟨cash, firstTotal, firstOps⟩ := makeSale_cash b mid r r' date law sale soldOps made
        have firstEligible : mid.fundingCash order = b.fundingCash order + sale.proceeds := by
          simpa only [fundingCash, cash] using fundingCash_update b order sale.account listed sale.proceeds
        refine ⟨(make_recorded b mid r r' law date _ soldOps made).trans recorded, sale :: used,
          (List.prefix_cons_inj sale).2 firstSales, by simp [firstOps, moreOps], ?_, ?_, ?_, ?_⟩
        · rw [eligible, firstEligible, List.map_cons, List.sum_cons, Nat.add_assoc]
        · rw [total, firstTotal, List.map_cons, List.sum_cons, Nat.add_assoc]
        · intro account reserved
          have different : account ≠ sale.account := fun eq => reserved (eq ▸ listed)
          rw [outside account reserved, cash, Function.update_of_ne different]
        · exact covered.imp_right (congrArg (sale :: ·))
      · cases sold

/-- Raise cash on the funding day and pay from the resulting balances.
Returns the combined history, the sale register and what remains unpaid. -/
def fundWithSales (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper) (order : FundingOrder Account)
    (due : ℕ) (date : Date) (law : Laws Jurisdiction Person Wrapper Status Rates date.taxYear)
    (sales : List (FundingSale Account)) :
    Option (Books Jurisdiction Person Account Security Wrapper × Register Jurisdiction Person Account Security Wrapper ×
      List (Op Jurisdiction Person Account Security) × ℕ) :=
  (raiseCash order due date law sales b r).bind fun (mid, next, sold) =>
    let paid := mid.fund order.accounts due
    (mid.run paid.1).map fun (after, _) => (after, next, sold ++ paid.1, paid.2)

/-- Funding never rejects a sale history that successfully raised cash,
including one whose proceeds fell short. -/
theorem fundWithSales_isSome (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper) (order : FundingOrder Account)
    (due : ℕ) (date : Date) (law : Laws Jurisdiction Person Wrapper Status Rates date.taxYear)
    (sales : List (FundingSale Account)) :
    (b.fundWithSales r order due date law sales).isSome =
      (raiseCash order due date law sales b r).isSome := by
  unfold fundWithSales
  cases raised : raiseCash order due date law sales b r with
  | none => rfl
  | some result =>
    obtain ⟨mid, _, _⟩ := result
    simpa only [Option.bind_some, Option.isSome_map, Option.isSome_some] using fund_accepted mid order due

/-- The need is paid as far as the opening eligible cash and offered sales
allow. Every sale's proceeds enter cash once and every payment leaves cash
once. The combined history preserves the dated realization record and
leaves reserved cash alone. -/
theorem fundWithSales_spec (b after : Books Jurisdiction Person Account Security Wrapper)
    (r next : Register Jurisdiction Person Account Security Wrapper) (order : FundingOrder Account)
    (due : ℕ) (date : Date) (law : Laws Jurisdiction Person Wrapper Status Rates date.taxYear)
    (sales : List (FundingSale Account)) (ops : List (Op Jurisdiction Person Account Security)) (unpaid : ℕ)
    (funded : b.fundWithSales r order due date law sales = some (after, next, ops, unpaid)) :
    Recorded b after r next ops ∧
      unpaid = due - (b.fundingCash order + (sales.map (·.proceeds)).sum) ∧
      (∀ a ∉ order.accounts, after.holdings.cash a = b.holdings.cash a) ∧
      (ops.map Op.withdrawn).sum + unpaid = due ∧
      ∃ used : List (FundingSale Account), used <+: sales ∧
        after.holdings.totalCash + (ops.map Op.withdrawn).sum =
          b.holdings.totalCash + (used.map (·.proceeds)).sum := by
  simp only [fundWithSales, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at funded
  obtain ⟨mid, r', soldOps, raised, _, changes, paid, rfl, rfl, rfl, rfl⟩ := funded
  obtain ⟨recorded, used, firstSales, soldShape, eligible, raisedCash, outside, covered⟩ :=
    raiseCash_spec order due date law sales b mid r r' soldOps raised
  obtain ⟨paidBooks, ran, _, _, reserved, cashPaid, _⟩ := run_fund mid order.accounts order.once due
  rw [ran, Option.some.injEq, Prod.mk.injEq] at paid
  obtain ⟨rfl, rfl⟩ := paid
  have soldWithdrawn : (soldOps.map Op.withdrawn).sum = 0 := by
    simp [soldShape, List.map_map, Function.comp_def, Op.withdrawn]
  have combined : ((soldOps ++ (mid.fund order.accounts due).1).map Op.withdrawn).sum =
      ((mid.fund order.accounts due).1.map Op.withdrawn).sum := by
    simp [soldWithdrawn]
  have shortfall := fund_unpaid mid order.accounts due
  change (mid.fund order.accounts due).2 = due - mid.fundingCash order at shortfall
  refine ⟨recorded.trans (Recorded.of_run r' ran fun _ _ => rfl), ?_, ?_, ?_, used, firstSales, ?_⟩
  · rw [shortfall, eligible]
    rcases covered with enough | rfl
    · rw [eligible] at enough
      obtain ⟨tail, rfl⟩ := firstSales
      simp only [List.map_append, List.sum_append]
      omega
    · rfl
  · exact fun a unlisted => (reserved a unlisted).trans (outside a unlisted)
  · rw [combined]; exact fund_paid mid order.accounts due
  · rw [combined, cashPaid, raisedCash]

end Books
end Merrillfront
