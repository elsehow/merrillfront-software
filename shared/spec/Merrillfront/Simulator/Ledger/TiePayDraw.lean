module

public import Merrillfront.Simulator.Ledger.Corr
public import Merrillfront.Simulator.Ledger.TieLedgerDraw
public import Merrillfront.Simulator.Ledger.TieBridge

/-!
# The payment phase against the specification: the accounts fund it

When the month's income does not cover the tax and the spending, the specification pays what the income
covers from the account it was paid into and draws the rest from the accounts in the funding order. The
ledger's payment does the same in one step: it draws what the income does not cover from the accounts in
the order given. Here the two are tied: each account's cash after, what is paid of the spending, what is
left unpaid of the tax (carried as what the household owes and as the ledger's bill and overdue), and
what the spending leaves unpaid.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Household

open Merrillfront Merrillfront.Simulator.Ledger

variable {Jurisdiction Person Account Security Wrapper Status Item Carry : Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]
  [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account]

omit [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account] in
/-- **Paying the tax and then the spending, out of an income paid into `X`, when the income does not
cover them**: each account's cash after is the greedy draw, over the order, of what the income leaves
unpaid, from what the accounts held before the income; what is left unpaid of the tax and of the
spending add up to what the draw leaves unpaid. -/
theorem pay_funded (order : FundingOrder Account) (quote : Date → Security → ℕ)
    (sources : List Account) (once : sources.Nodup) (X : Account) (hXo : X ∈ order.accounts)
    (hXs : X ∈ sources)
    (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (c0 : Account → ℕ) (In : ℕ)
    (hrec : ∀ j, h.books.holdings.cash j = c0 j + if j = X then In else 0)
    (dues : List (TaxDue Jurisdiction)) (nonneg : ∀ d ∈ dues, 0 ≤ d.amount) (S : ℕ)
    (hshort : In ≤ (dues.map (·.amount.toNat)).sum + S) :
    let first := h.payTaxesFrom order quote c0 sources dues
    let spent := first.1.spendFrom order c0 sources S
    (∀ a, spent.1.books.holdings.cash a =
        (greedyCash c0 order.accounts ((dues.map (·.amount.toNat)).sum + S - In)).1 a) ∧
      (first.2.2.2.map (·.spent.unpaid)).sum = ((dues.map (·.amount.toNat)).sum - In) - (order.accounts.map c0).sum ∧
      spent.2.2 + (first.2.2.2.map (·.spent.unpaid)).sum =
        ((dues.map (·.amount.toNat)).sum + S - In) - (order.accounts.map c0).sum := by
  intro first spent
  have hc1 : h.books.holdings.cash = Function.update c0 X (c0 X + In) := by
    funext j
    rw [hrec j]
    by_cases hj : j = X
    · subst hj; simp
    · rw [Function.update_of_ne hj, ite_eq_right hj, Nat.add_zero]
  have zero : ∀ j, j ≠ X → h.books.holdings.cash j - c0 j = 0 := fun j ne => by
    rw [hrec j]; simp [ne]
  have hX0 : h.books.holdings.cash X - c0 X = In := by rw [hrec X]; simp
  obtain ⟨cash₁, unpaid₁⟩ := payTaxesFrom_greedy order quote c0 sources once X hXo hXs dues h nonneg zero
  have zero₂ : ∀ j, j ≠ X → first.1.books.holdings.cash j - c0 j = 0 := fun j ne => by
    rw [cash₁]
    have := spendCash_le X (c0 X) order.accounts h.books.holdings.cash
      (dues.map (·.amount.toNat)).sum j
    have := zero j ne
    omega
  obtain ⟨cash₂, unpaid₂⟩ := spendFrom_greedy first.1 order c0 sources once X hXo hXs zero₂ S
  obtain ⟨sq1, sq2⟩ := spendCash_seq X (c0 X) order.accounts order.once h.books.holdings.cash
    (dues.map (·.amount.toNat)).sum S
  rw [← cash₁] at sq1
  have hc1' : spendCash X (c0 X) order.accounts h.books.holdings.cash
      ((dues.map (·.amount.toNat)).sum + S) = greedyCash c0 order.accounts
        ((dues.map (·.amount.toNat)).sum + S - In) := by
    rw [hc1]; exact (spendCash_income X order.accounts order.once c0 In _).1 hshort
  refine ⟨fun a => ?_, ?_, ?_⟩
  · show spent.1.books.holdings.cash a = _
    rw [cash₂, sq1, hc1']
  · rw [unpaid₁, hc1]
    exact (spendCash_income X order.accounts order.once c0 In _).2
  · have e1 : (spendCash X (c0 X) order.accounts h.books.holdings.cash (dues.map (·.amount.toNat)).sum).2 =
        ((dues.map (·.amount.toNat)).sum - In) - (order.accounts.map c0).sum := by
      rw [hc1]; exact (spendCash_income X order.accounts order.once c0 In _).2
    have e2 : (spendCash X (c0 X) order.accounts h.books.holdings.cash
        ((dues.map (·.amount.toNat)).sum + S)).2 =
        ((dues.map (·.amount.toNat)).sum + S - In) - (order.accounts.map c0).sum := by
      rw [hc1]; exact (spendCash_income X order.accounts order.once c0 In _).2
    show spent.2.2 + _ = _
    rw [unpaid₂, unpaid₁, cash₁]
    omega

end Merrillfront.Household

namespace Merrillfront.Simulator.Ledger.TiePayDraw

/-- The figures of a payment the accounts fund: what the ledger draws and what the specification does
not pay agree. -/
theorem funded_arith (A T In E F cv m1 m' ut us : ℕ) (income : ℤ) (hIn : (In : ℤ) = income)
    (hshort : income < T + (E + F : ℕ)) (hcv : cv = (A + income - T).toNat)
    (hm1 : m1 = (T + (min (E + F) cv : ℕ) - income).toNat) (hm' : m' = T + (E + F) - In)
    (hut : ut = (T - In) - A) (hus : us + ut = (T + (E + F) - In) - A) :
    (m1 ≠ m' → A ≤ m1 ∧ A ≤ m') ∧ m1 - A = ut ∧ min (E + F) cv + us = E + F ∧ min (m1 - A) T = ut := by
  refine ⟨fun hne => ?_, ?_, ?_, ?_⟩ <;> omega

theorem lin3 (a b c d e f : ℕ) (h1 : a + b + c = d) (h2 : c = 0) (h3 : d + e = f) : a + b + e = f := by omega

theorem sum_range_cash (A : List books.postings.Account) :
    ((List.range A.length).map (cashAt A)).sum = (A.map fun x => x.cash.val).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < A.length := by simpa using h1
    simp [cashAt, List.getElem?_eq_getElem hi]

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.TieLedger Merrillfront.Simulator.Ledger.Tie

theorem owed_sum {J : Type} (next : Date) :
    ∀ l : List (TaxPaid J), (((l.filterMap (TaxPaid.left next)).map (·.amount)).sum : ℤ) =
      (((l.map (·.spent.unpaid)).sum : ℕ) : ℤ)
  | [] => by simp
  | p :: rest => by
    have := owed_sum next rest
    by_cases h0 : p.spent.unpaid = 0
    · simp [TaxPaid.left, h0, this]
    · simp [TaxPaid.left, h0, this]

theorem payNeed_eq (A : ℕ) (income settlement : ℤ) (asked : Array U64 3#usize) :
    TieLedger.payNeed A income settlement asked =
      (settlement + ((min (asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val)
        (cashV A income settlement) : ℕ) : ℤ) - income).toNat := by
  obtain ⟨-, -, -, a4, -, -⟩ := paid_properties (cashV A income settlement)
    asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val
  unfold TieLedger.payNeed NeedOf PaidOf
  rw [a4]

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
  {N : ℕ}

/-- **The payment phase, when the accounts must fund it, tied to the specification.** From a ledger
whose cash stands for the household `h` (`CashCorr`), whose dues are `dues`, and receipts that deposit
exactly the ledger's income in the taxable account `X`, where the income does not cover the dues and
the spending asked, the ledger's payment returns and does what the specification does: the household
that receives the pays pays each of `dues` and then spends `E + F`, each from the income first and then
from the accounts in the funding order (`payTaxesFrom`, `spendFrom`). Each account's cash after is the
same on both sides; the spending the ledger pays and the spending the specification leaves unpaid add up
to what was asked; what the specification leaves unpaid of the tax is carried as what the household owes
and, on the ledger's side, as the bill and the overdue; and the ledger's unfunded figure is that unpaid
tax less what was already overdue. -/
theorem pay_slice_funded {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop}
    (hc : LotsContract I U LInv) (X : Fin N) (sleeve : Fin 2 → Sec)
    (cash : books.ledger.Cash) (who : books.ledger.Who)
    (annual : books.ledger.Annual) (lots : L) (hI : LInv lots) (taxable month : Usize)
    (income : I64) (asked : Array U64 3#usize) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool) (withhold : U64) (quote : Array U64 2#usize) (level : U64)
    (people : alloc.vec.Vec (Option Usize)) (fee_rate : U64)
    (htax : taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length)
    (hpre : cash.accounts.val.length ≤ pretax.val.length)
    (hpe : ∀ b, b < cash.accounts.val.length → pretax.val[b]! = true →
      b < people.val.length)
    (hq : ∀ (b : ℕ) (q : Usize), people.val[b]! = some q → q.val < 2)
    (hav : ∀ W : Array U64 2#usize, (∀ s < 2, W.val[s]!.val = lotsWorth (U lots s) (quoteAt quote s)) →
      ∃ avail, spendableV cash.accounts.val taxable.val W quote pretax.val withhold.val = some avail)
    (hnp : ∀ b, b < cash.accounts.val.length → pretax.val[b]! = false)
    (hnone : ∀ j, j < cash.accounts.val.length → ∀ s, s < 2 →
      heldAt U taxable.val cash.accounts.val lots j s = 0)
    (hperm : (order.val.map (·.val)).Perm (List.range cash.accounts.val.length))
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J))
    (corr : CashCorr X sleeve cash h dues) (nonneg : ∀ d ∈ dues, 0 ≤ d.amount)
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (specOrder : FundingOrder (Fin N)) (priced : Date → Sec → ℕ) (E F : ℕ) (next : Date)
    (hXo : X ∈ specOrder.accounts)
    (hasked : asked.val[0]!.val = E ∧ asked.val[1]!.val = F ∧ asked.val[2]!.val = 0)
    (hlink : specOrder.accounts.map Fin.val = order.val.map (·.val))
    (hsrc : X ∈ Household.sourcesOf (h.receive pays payouts).2.1)
    (hI0 : 0 ≤ income.val)
    (hrec : ∀ j, (h.receive pays payouts).1.books.holdings.cash j =
      h.books.holdings.cash j + if j = X then income.val.toNat else 0)
    (hshort : income.val < cash.bill.val + ((E + F : ℕ) : ℤ)) :
    let inc := (h.receive pays payouts).1
    let sources := Household.sourcesOf (h.receive pays payouts).2.1
    let first := inc.payTaxesFrom specOrder priced h.books.holdings.cash sources dues
    let spent := first.1.spendFrom specOrder h.books.holdings.cash sources (E + F)
    books.ledger.pay I cash who annual lots taxable month income asked order pretax withhold quote
      level people fee_rate ⦃ p =>
      ∃ pay, p.1 = .Ok pay ∧ LInv p.2.2.2.2 ∧ (∀ s, s < 2 → U p.2.2.2.2 s = U lots s) ∧
        pay.fee.val = 0 ∧ pay.extra.val = 0 ∧
        pay.essential.val + pay.flexible.val + spent.2.2 = E + F ∧
        pay.unfunded.val = (first.2.2.2.map (·.spent.unpaid)).sum -
          olderV cash.bill.val cash.overdue.val (first.2.2.2.map (·.spent.unpaid)).sum ∧
        CashCorr X sleeve p.2.1
          { spent.1 with owed := first.2.2.2.filterMap (TaxPaid.left next) }
          (first.2.2.2.filterMap (TaxPaid.left next)) ⦄ := by
  intro inc sources first spent
  obtain ⟨hE0, hF0, hX0⟩ := hasked
  have hsum' : (dues.map fun x => ((x.amount.toNat : ℕ) : ℤ)).sum = (dues.map (·.amount)).sum := by
    clear * - nonneg
    induction dues with
    | nil => simp
    | cons d rest ih =>
      have := nonneg d List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]
      rw [ih (fun e mem => nonneg e (List.mem_cons_of_mem _ mem))]
      omega
  have hsum : (((dues.map (·.amount.toNat)).sum : ℕ) : ℤ) = (dues.map (·.amount)).sum := by
    push_cast; simpa [List.map_map, Function.comp_def] using hsum'
  set T := (dues.map (·.amount.toNat)).sum with hT
  have hbill : cash.bill.val = (T : ℤ) := by rw [corr.bill, ← hsum]
  have hshortL : income.val < cash.bill.val +
      ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ) := by
    rw [hE0, hF0, hX0]; simpa using hshort
  apply WP.spec_mono (ledger_pay_draw I U hc cash who annual lots hI taxable month income asked order
    pretax withhold quote level people fee_rate htax hord hpre hpe hq hav hnp hnone hperm hshortL)
  rintro p ⟨pay, hp1, hLI, hlu, hfee, hess, hflex, hext, hlen, hunits, hcash, hunf, hbill', hov⟩
  have once := Household.sourcesOf_nodup (Jurisdiction := J) (Person := P) (Account := Fin N)
    (Security := Sec) (h.receive pays payouts).2.1
  have hIn : (income.val.toNat : ℤ) = income.val := by omega
  obtain ⟨pfcash, pfut, pfus⟩ := Household.pay_funded specOrder priced sources once X hXo hsrc inc
    h.books.holdings.cash income.val.toNat hrec dues nonneg (E + F) (by omega)
  set A := (cash.accounts.val.map fun x => x.cash.val).sum with hA
  set c' := cashAt cash.accounts.val with hc'
  have hc0 : ∀ a : Fin N, h.books.holdings.cash a = c' a.val := fun a => corr.cash a
  have hlenN : cash.accounts.val.length = N := corr.accounts
  have hrangesum : ((List.range cash.accounts.val.length).map c').sum = A := sum_range_cash _
  have hsumA : (specOrder.accounts.map h.books.holdings.cash).sum = A := by
    have : specOrder.accounts.map h.books.holdings.cash = (specOrder.accounts.map Fin.val).map c' := by
      simp [List.map_map, Function.comp_def, hc0]
    rw [this, hlink, ← hrangesum]
    exact (hperm.map c').sum_eq
  rw [hsumA] at pfut pfus
  have hnodup : (order.val.map (·.val)).Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hmemN : ∀ j, j < cash.accounts.val.length → j ∈ order.val.map (·.val) := fun j hj =>
    hperm.mem_iff.mpr (List.mem_range.mpr hj)
  set m1 := TieLedger.payNeed A income.val cash.bill.val asked with hm1
  set m' := T + (E + F) - income.val.toNat with hm'
  have hm1e : m1 = (cash.bill.val + ((min (E + F) (cashV A income.val cash.bill.val) : ℕ) : ℤ) -
      income.val).toNat := by
    rw [hm1, payNeed_eq, hE0, hF0, hX0]; simp
  have hcv : cashV A income.val cash.bill.val = (A + income.val - cash.bill.val).toNat := rfl
  obtain ⟨p1, p2, p3, p4, -, -⟩ := paid_properties (cashV A income.val cash.bill.val)
    asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val
  have hext0 : pay.extra.val = 0 := by
    have : (PaidOf A income.val cash.bill.val asked).2.2 ≤ asked.val[2]!.val := p3
    omega
  have hsumP : pay.essential.val + pay.flexible.val + pay.extra.val =
      min (E + F) (cashV A income.val cash.bill.val) := by
    have : (PaidOf A income.val cash.bill.val asked).1 + (PaidOf A income.val cash.bill.val asked).2.1 +
        (PaidOf A income.val cash.bill.val asked).2.2 =
        min (asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val) (cashV A income.val cash.bill.val) := p4
    rw [hE0, hF0, hX0] at this
    omega
  have hordsum : ((order.val.map (·.val)).map c').sum = A := by
    rw [(hperm.map c').sum_eq, hrangesum]
  have hunp : (greedyCash c' (order.val.map (·.val)) m1).2 = m1 - A := by
    rw [greedyCash_unpaid _ hnodup, hordsum]
  have hbill1 := hbill
  have hm1' := hm1e
  rw [hbill1] at hm1' hcv
  rw [hcv] at hm1'
  push_cast at hm1'
  have hIn : (income.val.toNat : ℤ) = income.val := by omega
  have pfut' : (first.2.2.2.map (·.spent.unpaid)).sum = (T - income.val.toNat) - A := pfut
  have pfus' : spent.2.2 + (first.2.2.2.map (·.spent.unpaid)).sum = (T + (E + F) - income.val.toNat) - A := pfus
  have hm1'' : m1 = (T + ((min (E + F) (cashV A income.val (T : ℤ)) : ℕ) : ℤ) - income.val).toNat := by
    rw [hm1e, hbill]
  obtain ⟨hkey, hUt, hP, hB⟩ := funded_arith A T income.val.toNat E F _ m1 m' _ _ income.val hIn
    (by rw [← hbill]; exact hshort) hcv hm1'' hm' pfut' pfus'
  have hcmp : ∀ j, j < cash.accounts.val.length →
      (greedyCash c' (order.val.map (·.val)) m').1 j = (greedyCash c' (order.val.map (·.val)) m1).1 j := by
    intro j hj
    by_cases he : m1 = m'
    · rw [he]
    · obtain ⟨k1, k2⟩ := hkey he
      rw [greedyCash_emptied _ hnodup c' m' (by rw [hordsum]; exact k2) j (hmemN j hj),
        greedyCash_emptied _ hnodup c' m1 (by rw [hordsum]; exact k1) j (hmemN j hj)]
  have hB' : unpaidV cash.bill.val (greedyCash c' (order.val.map (·.val)) m1).2 =
      (first.2.2.2.map (·.spent.unpaid)).sum := by
    rw [hunp, hbill]; simpa [unpaidV] using hB
  have call : Household.CashOnly h spent.1 :=
    ((Household.receive_cashOnly h pays payouts).trans
      (Household.payTaxesFrom_cashOnly specOrder priced h.books.holdings.cash sources once dues inc)).trans
      (Household.spendFrom_cashOnly first.1 specOrder h.books.holdings.cash sources once (E + F) .ordered)
  have hlotsEq : spent.1.books.holdings.lots = h.books.holdings.lots := by rw [call.1]; rfl
  refine ⟨pay, hp1, hLI, hlu, hfee, hext0, ?_, ?_, ?_⟩
  · rw [hbill] at hsumP
    exact lin3 _ _ _ _ _ _ hsumP hext0 hP
  · rw [hunf, hunp, hUt]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen]; exact corr.accounts
    · intro a
      show spent.1.books.holdings.cash a = cashOf p.2.1.accounts.val a.val
      have hj : a.val < cash.accounts.val.length := by rw [hlenN]; exact a.isLt
      rw [pfcash a]
      have := (greedyCash_map Fin.val Fin.val_injective specOrder.accounts h.books.holdings.cash c' (fun a => (hc0 a).symm) m').1 a
      rw [← this, hlink, hcmp a.val hj, ← hcash a.val hj]
      rfl
    · intro a ne k
      have hj : a.val < cash.accounts.val.length := by rw [hlenN]; exact a.isLt
      show ledgerUnits p.2.1 a.val k.val = blockShares spent.1 a (sleeve k)
      have : ledgerUnits p.2.1 a.val k.val = ledgerUnits cash a.val k.val :=
        hunits a.val hj k.val k.isLt
      rw [this, corr.units a ne k]
      simp only [blockShares, hlotsEq]
    · show (p.2.1.bill.val : ℤ) = ((first.2.2.2.filterMap (TaxPaid.left next)).map (·.amount)).sum
      rw [owed_sum next first.2.2.2, hbill', hB']
    · show (p.2.1.overdue.val : ℤ) = ((first.2.2.2.filterMap (TaxPaid.left next)).map (·.amount)).sum
      rw [owed_sum next first.2.2.2, hov, hB']
    · exact List.prefix_refl _
