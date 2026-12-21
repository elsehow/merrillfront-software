module

public import Merrillfront.Simulator.Ledger.PayCash
public import Merrillfront.Simulator.Ledger.TiePayOne

/-!
# The payment from cash against the specification

The specification pays each tax due and then the spending, each from the month's income first and
then from the accounts in the funding order (`Household.payTaxesFrom`, `Household.spendFrom`); it
spends only cash and its funding order holds no plan. The ledger's payment from cash
(`ledger.pay_cash`) does the same in one step: it banks what the income leaves in the taxable
account, or draws what it does not cover, greedily, from the accounts in the order that are not
pretax. Here the two are tied, whether or not the income covers the payment, on any accounts: units
and pretax accounts may be present, since neither side touches them.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TiePayCash

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.PayCash Merrillfront.Simulator.Ledger.TiePayOne
  Merrillfront.Simulator.Ledger.TiePayDraw Merrillfront.Simulator.Ledger.Tie

/-- An account's cash fits a `u64`. -/
theorem cashAt_le (A : List books.postings.Account) (j : ℕ) : cashAt A j ≤ top := by
  unfold cashAt
  cases A[j]? with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    rw [top_eq]
    scalar_tac

/-- A flow the accounts must fund, or that leaves nothing over, is the greedy draw. -/
theorem flowV_of_nonneg (c : ℕ → ℕ) (t : ℕ) (ord : List ℕ) (nd : ℤ) (h : 0 ≤ nd) :
    flowV c t ord nd = greedyCash c ord nd.toNat := by
  unfold flowV
  split
  · rename_i hle
    have h0 : nd = 0 := by omega
    subst h0
    simp [greedyCash_zero]
  · rfl

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
  {N : ℕ}

/-- **The payment from cash tied to the specification, whether or not the month's income covers
it.** From a ledger whose cash stands for the household `h` (`CashCorr`), whose dues are `dues`, and
receipts that deposit exactly the ledger's income in the taxable account `X`, the ledger's payment
from cash returns and does what the specification does: the household that receives the pays pays
each of `dues` and then spends `E + F`, each from the income first and then from the accounts in
the funding order (`payTaxesFrom`, `spendFrom`). The specification's funding order is the ledger's
order with its pretax accounts left out (`hlink`).

* Nothing extra is paid; what the ledger pays of the essentials and of the flexible spending is what
  the specification's `step` reports paid of each: of all that was paid, `E + F` less what the
  spending leaves unpaid, the essentials first.
* The ledger's unfunded figure is the tax the specification leaves unpaid, less what was already
  overdue.
* The ledger's cash after stands for the household after, which owes what the specification carries
  (each payment left unpaid, due again on `next`): each account's cash is the same on both sides,
  each account's units are untouched, the bill and what is overdue are what is owed.
* The open tax month is `month`.

What can be spent from the accounts that pay must fit a `u64` (`hin`), and when the income covers
the bill and what is asked, so must the taxable account's cash with what is left over (`hfit`). -/
theorem pay_cash_slice (X : Fin N) (sleeve : Fin 2 → Sec)
    (cash : books.ledger.Cash) (who : books.ledger.Who) (taxable month : Usize)
    (income : I64) (asked : Array U64 3#usize) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool)
    (htax : taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length)
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J))
    (corr : CashCorr X sleeve cash h dues) (nonneg : ∀ d ∈ dues, 0 ≤ d.amount)
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (specOrder : FundingOrder (Fin N)) (priced : Date → Sec → ℕ) (E F : ℕ) (next : Date)
    (hX : taxable.val = X.val) (hXo : X ∈ specOrder.accounts)
    (hasked : asked.val[0]!.val = E ∧ asked.val[1]!.val = F ∧ asked.val[2]!.val = 0)
    (hlink : specOrder.accounts.map Fin.val = payOrder order.val pretax.val)
    (hsrc : X ∈ Household.sourcesOf (h.receive pays payouts).2.1)
    (hI0 : 0 ≤ income.val)
    (hrec : ∀ j, (h.receive pays payouts).1.books.holdings.cash j =
      h.books.holdings.cash j + if j = X then income.val.toNat else 0)
    (hin : cashIn cash.accounts.val order.val pretax.val ≤ top)
    (hfit : cash.bill.val + ((E + F : ℕ) : ℤ) ≤ income.val →
      (cashAt cash.accounts.val taxable.val : ℤ) + income.val - cash.bill.val - ((E + F : ℕ) : ℤ) ≤ top) :
    let inc := (h.receive pays payouts).1
    let sources := Household.sourcesOf (h.receive pays payouts).2.1
    let first := inc.payTaxesFrom specOrder priced h.books.holdings.cash sources dues
    let spent := first.1.spendFrom specOrder h.books.holdings.cash sources (E + F)
    books.ledger.pay_cash cash who taxable month income asked order pretax ⦃ p =>
      ∃ s, p.1 = .Ok s ∧ s.extra.val = 0 ∧
        s.essential.val = min E (E + F - spent.2.2) ∧
        s.flexible.val = E + F - spent.2.2 - min E (E + F - spent.2.2) ∧
        s.unfunded.val = (first.2.2.2.map (·.spent.unpaid)).sum -
          olderV cash.bill.val cash.overdue.val (first.2.2.2.map (·.spent.unpaid)).sum ∧
        CashCorr X sleeve p.2.1
          { spent.1 with owed := first.2.2.2.filterMap (TaxPaid.left next) }
          (first.2.2.2.filterMap (TaxPaid.left next)) ∧
        p.2.2 = { who with tax_month := month } ⦄ := by
  intro inc sources first spent
  obtain ⟨hE0, hF0, hX0⟩ := hasked
  -- the dues, the accounts and the order on both sides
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
  have once := Household.sourcesOf_nodup (Jurisdiction := J) (Person := P) (Account := Fin N)
    (Security := Sec) (h.receive pays payouts).2.1
  set c' := cashAt cash.accounts.val with hc'
  have hc0 : ∀ a : Fin N, h.books.holdings.cash a = c' a.val := fun a => corr.cash a
  set ord := payOrder order.val pretax.val with hord'
  set A := cashIn cash.accounts.val order.val pretax.val with hA
  have hsumA : (specOrder.accounts.map h.books.holdings.cash).sum = A := by
    have : specOrder.accounts.map h.books.holdings.cash = (specOrder.accounts.map Fin.val).map c' := by
      simp [List.map_map, Function.comp_def, hc0]
    rw [this, hlink]
    rfl
  have hnodup : ord.Nodup := by
    rw [← hlink]; exact List.Nodup.map Fin.val_injective specOrder.once
  have call : Household.CashOnly h spent.1 :=
    ((Household.receive_cashOnly h pays payouts).trans
      (Household.payTaxesFrom_cashOnly specOrder priced h.books.holdings.cash sources once dues inc)).trans
      (Household.spendFrom_cashOnly first.1 specOrder h.books.holdings.cash sources once (E + F) .ordered)
  have hlotsEq : spent.1.books.holdings.lots = h.books.holdings.lots := by rw [call.1]; rfl
  -- the ledger's figures
  obtain ⟨a1, -, a3, a4, a5, -⟩ := paid_properties (cashV A income.val cash.bill.val)
    asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val
  have hcv : cashV A income.val cash.bill.val = (A + income.val - cash.bill.val).toNat := rfl
  set cv := cashV A income.val cash.bill.val with hcvdef
  have hPsum : (PaidOf A income.val cash.bill.val asked).1 + (PaidOf A income.val cash.bill.val asked).2.1 +
      (PaidOf A income.val cash.bill.val asked).2.2 = min (E + F) cv := by
    have : (PaidOf A income.val cash.bill.val asked).1 + (PaidOf A income.val cash.bill.val asked).2.1 +
        (PaidOf A income.val cash.bill.val asked).2.2 =
        min (asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val) cv := a4
    rw [hE0, hF0, hX0, Nat.add_zero] at this
    exact this
  set nd := NeedOf (PaidOf A income.val cash.bill.val asked) income.val cash.bill.val with hnd
  have hndv : nd = cash.bill.val + ((min (E + F) cv : ℕ) : ℤ) - income.val := by
    rw [hnd]; simp only [NeedOf]; rw [hPsum]
  set Fl := flowV c' taxable.val ord nd with hFl
  -- the two sides agree, whether or not the income covers the payment
  have key : FlowFits c' taxable.val nd ∧ Fl.2 = (first.2.2.2.map (·.spent.unpaid)).sum ∧ Fl.2 ≤ T ∧
      min (E + F) cv + spent.2.2 = E + F ∧
      ∀ a : Fin N, spent.1.books.holdings.cash a = Fl.1 a.val := by
    by_cases hcover : cash.bill.val + ((E + F : ℕ) : ℤ) ≤ income.val
    · have zero : ∀ j, j ≠ X → inc.books.holdings.cash j - h.books.holdings.cash j = 0 := fun j ne => by
        rw [hrec j]; simp [ne]
      have hincX : inc.books.holdings.cash X = h.books.holdings.cash X + income.val.toNat := by
        rw [hrec X]; simp
      have covers₁ : T ≤ inc.books.holdings.cash X - h.books.holdings.cash X := by
        rw [hincX]; omega
      obtain ⟨cash₁, unpaid₁⟩ := Household.payTaxesFrom_covered specOrder priced h.books.holdings.cash
        sources once X hXo hsrc dues inc nonneg zero covers₁
      have zero₂ : ∀ j, j ≠ X → first.1.books.holdings.cash j - h.books.holdings.cash j = 0 := fun j ne => by
        rw [cash₁, Function.update_of_ne ne]; exact zero j ne
      have covers₂ : E + F ≤ first.1.books.holdings.cash X - h.books.holdings.cash X := by
        rw [cash₁, Function.update_self, hincX]; omega
      obtain ⟨unpaid₂, cash₂⟩ := Household.spendFrom_covered first.1 specOrder h.books.holdings.cash sources
        once X hXo hsrc zero₂ (E + F) covers₂
      have u2 : spent.2.2 = 0 := unpaid₂
      have hsc : spent.1.books.holdings.cash =
          Function.update first.1.books.holdings.cash X (first.1.books.holdings.cash X - (E + F)) := cash₂
      have hcvE : E + F ≤ cv := by rw [hcv]; omega
      have hmin : min (E + F) cv = E + F := Nat.min_eq_left hcvE
      have hndE : nd = cash.bill.val + ((E + F : ℕ) : ℤ) - income.val := by rw [hndv, hmin]
      have hnd0 : nd ≤ 0 := by omega
      have hF : Fl = (Function.update c' taxable.val (c' taxable.val + (-nd).toNat), 0) := by
        rw [hFl]; simp [flowV, hnd0]
      have hspec0 : (first.2.2.2.map (·.spent.unpaid)).sum = 0 := unpaid_none _ unpaid₁
      have hfit' := hfit hcover
      refine ⟨fun _ => ?_, by rw [hF, hspec0], by rw [hF]; omega, by rw [hmin, u2, Nat.add_zero], fun a => ?_⟩
      · omega
      · rw [hsc, cash₁, hF]
        by_cases ea : a = X
        · rw [ea]
          simp only [Function.update_self, hincX]
          rw [hX, Function.update_self, hc0 X]
          omega
        · have ne : a.val ≠ taxable.val := fun e => ea (Fin.ext (by omega))
          simp only [Function.update_of_ne ea, Function.update_of_ne ne]
          rw [hrec a]
          simp only [ea, ↓reduceIte, Nat.add_zero]
          exact hc0 a
    · have hshort : income.val < cash.bill.val + ((E + F : ℕ) : ℤ) := by omega
      have hIn : (income.val.toNat : ℤ) = income.val := by omega
      obtain ⟨pfcash, pfut, pfus⟩ := Household.pay_funded specOrder priced sources once X hXo hsrc inc
        h.books.holdings.cash income.val.toNat hrec dues nonneg (E + F) (by omega)
      rw [hsumA] at pfut pfus
      have hnd0 : 0 ≤ nd := by rw [hndv, hcv]; omega
      have hFg : Fl = greedyCash c' ord nd.toNat := by rw [hFl]; exact flowV_of_nonneg _ _ _ _ hnd0
      set m1 := nd.toNat with hm1
      set m' := T + (E + F) - income.val.toNat with hm'
      have pfut' : (first.2.2.2.map (·.spent.unpaid)).sum = (T - income.val.toNat) - A := pfut
      have pfus' : spent.2.2 + (first.2.2.2.map (·.spent.unpaid)).sum =
          (T + (E + F) - income.val.toNat) - A := pfus
      have hm1'' : m1 = (T + ((min (E + F) cv : ℕ) : ℤ) - income.val).toNat := by
        rw [hm1, hndv, hbill]
      have hcvT : cv = (A + income.val - T).toNat := by rw [hcv, hbill]
      obtain ⟨hkey, hUt, hP, hB⟩ := funded_arith A T income.val.toNat E F cv m1 m' _ _ income.val hIn
        (by rw [← hbill]; exact hshort) hcvT hm1'' hm' pfut' pfus'
      have hordsum : (ord.map c').sum = A := rfl
      have hunp : (greedyCash c' ord m1).2 = m1 - A := by
        rw [greedyCash_unpaid _ hnodup, hordsum]
      have hcmp : ∀ j, (greedyCash c' ord m').1 j = (greedyCash c' ord m1).1 j := by
        intro j
        by_cases he : m1 = m'
        · rw [he]
        · obtain ⟨k1, k2⟩ := hkey he
          by_cases hj : j ∈ ord
          · rw [greedyCash_emptied _ hnodup c' m' (by rw [hordsum]; exact k2) j hj,
              greedyCash_emptied _ hnodup c' m1 (by rw [hordsum]; exact k1) j hj]
          · rw [greedyCash_apart _ _ _ _ hj, greedyCash_apart _ _ _ _ hj]
      refine ⟨fun h0 => ?_, ?_, ?_, ?_, fun a => ?_⟩
      · have : nd = 0 := by omega
        rw [this]
        have := cashAt_le cash.accounts.val taxable.val
        simp only [neg_zero, Int.toNat_zero, Nat.add_zero]
        exact this
      · rw [hFg, hunp, hUt, pfut']
      · rw [hFg, hunp, hUt]; omega
      · exact hP
      · rw [pfcash a, hFg]
        have := (greedyCash_map Fin.val Fin.val_injective specOrder.accounts h.books.holdings.cash c'
          (fun a => (hc0 a).symm) m').1 a
        rw [← this, hlink, hcmp a.val]
  -- the ledger's payment, read through
  apply WP.spec_mono (pay_cash_spec cash who taxable month income asked order pretax htax hord)
  rintro p ⟨hl, hu, -, hok⟩
  obtain ⟨hwho, -, hf⟩ := hok hin
  obtain ⟨hfits, hF2, hFT, hPS, hcashS⟩ := key
  obtain ⟨⟨s, hs, he, hfl, hx, hunf⟩, hcash, hbill', hov⟩ := hf hfits
  replace he : s.essential.val = (PaidOf A income.val cash.bill.val asked).1 := he
  replace hfl : s.flexible.val = (PaidOf A income.val cash.bill.val asked).2.1 := hfl
  replace hx : s.extra.val = (PaidOf A income.val cash.bill.val asked).2.2 := hx
  replace hunf : s.unfunded.val = Fl.2 - olderV cash.bill.val cash.overdue.val Fl.2 := hunf
  replace hcash : cashAt p.2.1.accounts.val = Fl.1 := hcash
  replace hbill' : p.2.1.bill.val = ((unpaidV cash.bill.val Fl.2 : ℕ) : ℤ) := hbill'
  replace hov : p.2.1.overdue.val = unpaidV cash.bill.val Fl.2 := hov
  have hext0 : s.extra.val = 0 := by
    have : (PaidOf A income.val cash.bill.val asked).2.2 ≤ asked.val[2]!.val := a3
    omega
  have hEF : s.essential.val + s.flexible.val = min (E + F) cv := by
    rw [he, hfl]; omega
  have hw : s.essential.val ≤ E := by
    rw [he, ← hE0]; exact a1
  have ho : s.flexible.val ≠ 0 → s.essential.val = E := by
    rw [he, hfl, ← hE0]; exact a5
  obtain ⟨m1, m2⟩ := essentials_first E s.essential.val s.flexible.val hw ho
  have hpaid : E + F - spent.2.2 = s.essential.val + s.flexible.val := by omega
  have hU : unpaidV cash.bill.val Fl.2 = (first.2.2.2.map (·.spent.unpaid)).sum := by
    rw [← hF2]; simp only [unpaidV]; omega
  refine ⟨s, hs, hext0, by rw [hpaid, m1], by rw [hpaid, m2], by rw [hunf, hF2], ?_, hwho⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl]; exact corr.accounts
  · intro a
    show spent.1.books.holdings.cash a = cashOf p.2.1.accounts.val a.val
    rw [hcashS a, ← hcash]
    rfl
  · intro a ne k
    show ledgerUnits p.2.1 a.val k.val = blockShares spent.1 a (sleeve k)
    have : ledgerUnits p.2.1 a.val k.val = ledgerUnits cash a.val k.val := hu a.val k.val
    rw [this, corr.units a ne k]
    simp only [blockShares, hlotsEq]
  · show (p.2.1.bill.val : ℤ) = ((first.2.2.2.filterMap (TaxPaid.left next)).map (·.amount)).sum
    rw [owed_sum next first.2.2.2, hbill', hU]
  · show (p.2.1.overdue.val : ℤ) = ((first.2.2.2.filterMap (TaxPaid.left next)).map (·.amount)).sum
    rw [owed_sum next first.2.2.2, hov, hU]
  · exact List.prefix_refl _

/-- Two lists that name the same accounts, filtered by flags that agree on them, still name the
same accounts. -/
theorem filter_listed (skip : Fin N → Bool) (pretax : List Bool) :
    ∀ (l : List (Fin N)) (o : List Usize), l.map Fin.val = o.map (·.val) →
      (∀ j ∈ l, skip j = pretax[j.val]!) →
      (l.filter (fun j => !skip j)).map Fin.val = (o.filter (fun a => !pretax[a.val]!)).map (·.val)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | j :: l, x :: o, h, hs => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hj, hl⟩ := h
    have ih := filter_listed skip pretax l o hl (fun k hk => hs k (List.mem_cons_of_mem _ hk))
    have hsj : skip j = pretax[x.val]! := by rw [hs j List.mem_cons_self, hj]
    rw [List.filter_cons, List.filter_cons, hsj]
    by_cases hp : pretax[x.val]! = true
    · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [Bool.not_eq_true] at hp
      simp only [hp, Bool.not_false, ↓reduceIte, List.map_cons]
      rw [ih, hj]

omit [DecidableEq J] in
/-- **The specification pays from the ledger's order without its pretax accounts** (`hlink` of
`pay_cash_slice`), when the action's funding order is the ledger's order of payment (`listed`), as the
shell builds it, and the household's plans among its accounts are the ledger's pretax accounts
(`plans_pretax`): the step skips the plans (`Household.funding`), `pay_cash` the pretax accounts. -/
theorem payOrder_of_funding {Status Item Carry : Type} (h : Household J P (Fin N) Sec W Status Item Carry)
    (plans : Plans J W) (funding : FundingOrder (Fin N)) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool) (listed : funding.accounts.map Fin.val = order.val.map (·.val))
    (plans_pretax : ∀ j ∈ funding.accounts, h.isPlan plans j = pretax.val[j.val]!) :
    (h.funding plans funding).accounts.map Fin.val = payOrder order.val pretax.val :=
  filter_listed (h.isPlan plans) pretax.val funding.accounts order.val listed plans_pretax

end Merrillfront.Simulator.Ledger.TiePayCash
