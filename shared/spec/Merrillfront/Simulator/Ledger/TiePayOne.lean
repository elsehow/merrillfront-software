module

public import Merrillfront.Simulator.Ledger.TiePay
public import Merrillfront.Simulator.Ledger.TiePayDraw

/-!
# The payment phase against the specification: one statement

`TiePay.pay_slice_covered` (the month's income covers the tax and the spending) and
`TiePayDraw.pay_slice_funded` (the accounts fund what the income does not, cash only) split the payment
phase on whether the income covers it. `pay_slice` is their union, with one conclusion.

## The split of what was paid

The specification takes the month's spending as one amount: `step` spends
`h.plan.essentials month + a.flexible` in one `spendFrom`, and what comes back is one number, what is
left unpaid. It cannot tell an essential cent from a flexible one while it pays. It tells them apart only
in what it reports, essentials first: of what was paid, `E + F - unpaid`, the essentials are paid
`min E (E + F - unpaid)` and the flexible spending the rest (`step`'s `Reported.essentials` and
`Reported.flexible`, `step_paid`). The ledger pays in the same order (`paidV`: essentials, then flexible,
then extra), so its two figures are the specification's two reported figures, and `pay_slice` says so.

## The year's income figures

The payment leaves the year's income figures (the withholding, the leave, the benefits) as they were
when it draws on no pretax account (`ledger_pay_annual`): it only adds to them what a pretax withdrawal
pays and withholds.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TiePayOne

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.TieLedger Merrillfront.Simulator.Ledger.Tie
  Merrillfront.Simulator.Ledger.Figures

/-- **Essentials first.** When the essentials paid are within what was due of them, and anything
flexible is paid only once every essential is, the essentials paid are the first `E` of all that was
paid, and the flexible spending paid is the rest. -/
theorem essentials_first (E ess flex : ℕ) (within : ess ≤ E) (order : flex ≠ 0 → ess = E) :
    min E (ess + flex) = ess ∧ ess + flex - min E (ess + flex) = flex := by
  by_cases none : flex = 0
  · subst none
    omega
  · have := order none
    omega

/-- Payments that leave nothing unpaid leave nothing owed. -/
theorem left_none {J : Type} (next : Date) (l : List (TaxPaid J)) (paid : ∀ q ∈ l, q.spent.unpaid = 0) :
    l.filterMap (TaxPaid.left next) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro q mem
  simp [TaxPaid.left, paid q mem]

/-- Payments that leave nothing unpaid leave, together, nothing unpaid. -/
theorem unpaid_none {J : Type} (l : List (TaxPaid J)) (paid : ∀ q ∈ l, q.spent.unpaid = 0) :
    (l.map (·.spent.unpaid)).sum = 0 := by
  refine List.sum_eq_zero fun x mem => ?_
  obtain ⟨q, found, rfl⟩ := List.mem_map.mp mem
  exact paid q found

/-- The loop over a draw's taken rows leaves the year's figures as they were where no account is
pretax. -/
theorem cfLoop_figures (level : ℕ) (pretax : List Bool) (people : List (Option Usize)) :
    ∀ (rows : List (Array U64 2#usize)) (a : ℕ) (s : CfS),
      (∀ i, i < rows.length → pretax[a + i]! = false) →
      (cfLoop level pretax people a rows s).ben = s.ben ∧ (cfLoop level pretax people a rows s).w = s.w := by
  intro rows
  induction rows with
  | nil => intro a s _; exact ⟨rfl, rfl⟩
  | cons r rest ih =>
    intro a s h
    have h0 : pretax[a]! = false := by simpa using h 0 (by simp)
    simp only [cfLoop, h0, Bool.false_eq_true, and_false, ↓reduceIte]
    exact ih (a + 1) _ (fun i hi => by
      have := h (i + 1) (by simpa using hi)
      rwa [show a + (i + 1) = a + 1 + i by omega] at this)

/-- **The payment leaves the year's income figures as they were**, when it draws on no pretax account:
either the income covers the bill and what is asked, so nothing is drawn, or no account is pretax. This
holds of every return of the payment, a refusal included. -/
theorem ledger_pay_annual {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop}
    (hc : LotsContract I U LInv) (cash : books.ledger.Cash) (who : books.ledger.Who)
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
    (hnp : income.val < cash.bill.val +
        ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ) →
      ∀ b, b < cash.accounts.val.length → pretax.val[b]! = false) :
    books.ledger.pay I cash who annual lots taxable month income asked order pretax withhold quote
      level people fee_rate ⦃ p =>
      p.2.2.2.1.withheld.val = annual.withheld.val ∧ rowsOf p.2.2.2.1.leave = rowsOf annual.leave ∧
        rowsOf p.2.2.2.1.benefits = rowsOf annual.benefits ⦄ := by
  apply WP.spec_mono (ledger_pay_spec I U hc cash who annual lots hI taxable month income asked order
    pretax withhold quote level people fee_rate htax hord hpre hpe hq)
  rintro p ⟨W, hW, hnone, hsome⟩
  cases hsp : spendableV cash.accounts.val taxable.val W quote pretax.val withhold.val with
  | none =>
    obtain ⟨-, -, -, hann, -⟩ := hnone hsp
    rw [hann]
    exact ⟨rfl, rfl, rfl⟩
  | some avail =>
    obtain ⟨nd, r1, cash1, who1, annual1, lots1, hnd, hceq, hwho, hann, hlots, herr, hok⟩ := hsome avail hsp
    rw [hann]
    have hlb : I128.min < nd.val := by rw [hnd]; exact needOf_gt _ _ _
    have hcs := cashflow_spec I U hc { cash with bill := 0#i64 } who annual lots hI taxable month
      nd order pretax withhold quote level people fee_rate hlb (fun _ _ => htax) hord hpre hpe hq
    rw [hceq] at hcs
    replace hcs := (WP.spec_ok _).mp hcs
    obtain ⟨-, -, hsurp, hpos⟩ := hcs
    by_cases h0 : nd.val ≤ 0
    · obtain ⟨hs1, hs2⟩ := hsurp h0
      by_cases ht : (top : ℤ) < -nd.val
      · obtain ⟨-, -, e, -⟩ := hs1 ht
        have e' : annual1 = annual := e
        rw [e']
        exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨x, -, hr1, hr2⟩ := hs2 (by omega)
        by_cases hx : (top : ℤ) < x.cash.val + -nd.val
        · obtain ⟨-, -, e, -⟩ := hr1 hx
          have e' : annual1 = annual := e
          rw [e']
          exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨-, -, -, -, e, -⟩ := hr2 (by omega)
          have e' : annual1 = annual := e
          rw [e']
          exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨hp1, hp2⟩ := hpos (by omega)
      by_cases ht : (top : ℤ) < nd.val
      · obtain ⟨-, -, e, -⟩ := hp1 ht
        have e' : annual1 = annual := e
        rw [e']
        exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨n, r, v, lots2, hn, hdraw, hlots2, herrr, hokr⟩ := hp2 (by omega)
        cases r with
        | Err f =>
          obtain ⟨-, -, e⟩ := herrr f rfl
          have e' : annual1 = annual := e
          rw [e']
          exact ⟨rfl, rfl, rfl⟩
        | Ok d =>
          obtain ⟨⟨hleave, hben, hw⟩, -, -⟩ := hokr d rfl
          have hds := draw_spec I U hc cash.accounts taxable lots hI order pretax withhold quote n
            (quoteAt quote) (fun s hs => rfl) hord
          rw [hdraw] at hds
          replace hds := (WP.spec_ok _).mp hds
          obtain ⟨m1, r', -, -, -, -, hcorr⟩ := hds
          obtain ⟨y, -, -, -, htk⟩ := hcorr.1 d rfl
          obtain ⟨a1, a2, a3, -, -, -⟩ := paid_properties (cashV avail income.val cash.bill.val)
            asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val
          have hshort : income.val < cash.bill.val +
              ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ) := by
            have hpos' : 0 < nd.val := by omega
            rw [hnd] at hpos'
            simp only [NeedOf, PaidOf] at hpos'
            push_cast at hpos' ⊢
            omega
          have hfig := cfLoop_figures level.val pretax.val people.val d.taken.val 0
            ⟨rowsOf annual.benefits, annual.withheld.val, [], true⟩ (fun i hi => by
              rw [Nat.zero_add]; exact hnp hshort i (by have := htk.1; omega))
          refine ⟨?_, hleave, ?_⟩
          · rw [hw]; exact hfig.2
          · rw [hben]; exact hfig.1

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
  {N : ℕ}

/-- **The payment phase tied to the specification, whether or not the month's income covers it.** From a
ledger whose cash stands for the household `h` (`CashCorr`), whose dues are `dues`, and receipts that
deposit exactly the ledger's income in the taxable account `X`, the ledger's payment returns and does what
the specification does: the household that receives the pays pays each of `dues` and then spends `E + F`,
each from the income first and then from the accounts in the funding order (`payTaxesFrom`, `spendFrom`).

* The real lots keep their invariant and their units; no fee is charged and nothing extra is paid.
* What the ledger pays of the essentials and of the flexible spending is what the specification's `step`
  reports paid of each: of all that was paid, `E + F` less what the spending leaves unpaid, the essentials
  first.
* The ledger's unfunded figure is the tax the specification leaves unpaid, less what was already overdue.
* The ledger's cash after stands for the household after, which owes what the specification carries (each
  payment left unpaid, due again on `next`): each account's cash is the same on both sides, the bill and
  what is overdue are what is owed.
* The year's income figures are as they were.

When the income covers the bill and what is asked, the taxable account's cash with the income must fit
(`hfit`). When it does not, the accounts hold only cash: no account is pretax (`hnp`), none holds anything
to sell (`hnone`), and the order of payment lists every account once (`hperm`), as the specification's
does (`hlink`). -/
theorem pay_slice {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop}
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
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J))
    (corr : CashCorr X sleeve cash h dues) (nonneg : ∀ d ∈ dues, 0 ≤ d.amount)
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (specOrder : FundingOrder (Fin N)) (priced : Date → Sec → ℕ) (E F : ℕ) (next : Date)
    (hX : taxable.val = X.val) (hXo : X ∈ specOrder.accounts)
    (hasked : asked.val[0]!.val = E ∧ asked.val[1]!.val = F ∧ asked.val[2]!.val = 0)
    (hsrc : X ∈ Household.sourcesOf (h.receive pays payouts).2.1)
    (hI0 : 0 ≤ income.val)
    (hrec : ∀ j, (h.receive pays payouts).1.books.holdings.cash j =
      h.books.holdings.cash j + if j = X then income.val.toNat else 0)
    (hfit : cash.bill.val + ((E + F : ℕ) : ℤ) ≤ income.val →
      (cashAt cash.accounts.val taxable.val : ℤ) + income.val - cash.bill.val ≤ top)
    (hnp : income.val < cash.bill.val + ((E + F : ℕ) : ℤ) →
      ∀ b, b < cash.accounts.val.length → pretax.val[b]! = false)
    (hnone : income.val < cash.bill.val + ((E + F : ℕ) : ℤ) →
      ∀ j, j < cash.accounts.val.length → ∀ s, s < 2 →
        heldAt U taxable.val cash.accounts.val lots j s = 0)
    (hperm : income.val < cash.bill.val + ((E + F : ℕ) : ℤ) →
      (order.val.map (·.val)).Perm (List.range cash.accounts.val.length))
    (hlink : income.val < cash.bill.val + ((E + F : ℕ) : ℤ) →
      specOrder.accounts.map Fin.val = order.val.map (·.val)) :
    let inc := (h.receive pays payouts).1
    let sources := Household.sourcesOf (h.receive pays payouts).2.1
    let first := inc.payTaxesFrom specOrder priced h.books.holdings.cash sources dues
    let spent := first.1.spendFrom specOrder h.books.holdings.cash sources (E + F)
    books.ledger.pay I cash who annual lots taxable month income asked order pretax withhold quote
      level people fee_rate ⦃ p =>
      ∃ pay, p.1 = .Ok pay ∧ LInv p.2.2.2.2 ∧ (∀ s, s < 2 → U p.2.2.2.2 s = U lots s) ∧
        pay.fee.val = 0 ∧ pay.extra.val = 0 ∧
        pay.essential.val = min E (E + F - spent.2.2) ∧
        pay.flexible.val = E + F - spent.2.2 - min E (E + F - spent.2.2) ∧
        pay.unfunded.val = (first.2.2.2.map (·.spent.unpaid)).sum -
          olderV cash.bill.val cash.overdue.val (first.2.2.2.map (·.spent.unpaid)).sum ∧
        CashCorr X sleeve p.2.1
          { spent.1 with owed := first.2.2.2.filterMap (TaxPaid.left next) }
          (first.2.2.2.filterMap (TaxPaid.left next)) ∧
        p.2.2.2.1.withheld.val = annual.withheld.val ∧ rowsOf p.2.2.2.1.leave = rowsOf annual.leave ∧
        rowsOf p.2.2.2.1.benefits = rowsOf annual.benefits ⦄ := by
  intro inc sources first spent
  obtain ⟨hE0, hF0, hX0⟩ := hasked
  have hsumA : ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ) = ((E + F : ℕ) : ℤ) := by
    rw [hE0, hF0, hX0]; simp
  have hannual := ledger_pay_annual I U hc cash who annual lots hI taxable month income asked order pretax
    withhold quote level people fee_rate htax hord hpre hpe hq (by rw [hsumA]; exact hnp)
  by_cases hcover : cash.bill.val + ((E + F : ℕ) : ℤ) ≤ income.val
  · have hsl := TiePay.pay_slice_covered I U hc X sleeve cash who annual lots hI taxable month income asked order
      pretax withhold quote level people fee_rate htax hord hpre hpe hq hav (hfit hcover) h dues corr nonneg
      pays payouts specOrder priced E F hX hXo ⟨hE0, hF0, hX0⟩ hsrc hrec hcover
    have hld := ledger_pay_surplus I U hc cash who annual lots hI taxable month income asked order pretax
      withhold quote level people fee_rate htax hord hpre hpe hq hav (by rw [hsumA]; exact hcover) (hfit hcover)
    apply WP.spec_mono (WP.spec_and (WP.spec_and hsl hld) hannual)
    rintro p ⟨⟨⟨pay, hp1, hlots, hE, hF, hX1, hunf, hs0, hall, hcorr⟩, ⟨pay', hp1', -, -, -, -, hfee, -⟩⟩, hann⟩
    have hpp : pay' = pay := by
      rw [hp1] at hp1'
      injection hp1' with e
      exact e.symm
    subst hpp
    have hs0' : spent.2.2 = 0 := hs0
    have hall' : ∀ q ∈ first.2.2.2, q.spent.unpaid = 0 := hall
    refine ⟨pay', hp1, by rw [hlots]; exact hI, fun s _ => by rw [hlots], hfee, hX1, ?_, ?_, ?_, ?_, hann⟩
    · rw [hE, hs0']; omega
    · rw [hF, hs0']; omega
    · rw [hunf, unpaid_none _ hall']; simp
    · rw [left_none next _ hall']
      exact hcorr
  · have hshort : income.val < cash.bill.val + ((E + F : ℕ) : ℤ) := by omega
    have hsl := TiePayDraw.pay_slice_funded I U hc X sleeve cash who annual lots hI taxable month income asked
      order pretax withhold quote level people fee_rate htax hord hpre hpe hq hav (hnp hshort) (hnone hshort)
      (hperm hshort) h dues corr nonneg pays payouts specOrder priced E F next hXo ⟨hE0, hF0, hX0⟩
      (hlink hshort) hsrc hI0 hrec hshort
    have hld := ledger_pay_draw I U hc cash who annual lots hI taxable month income asked order pretax
      withhold quote level people fee_rate htax hord hpre hpe hq hav (hnp hshort) (hnone hshort)
      (hperm hshort) (by rw [hsumA]; exact hshort)
    apply WP.spec_mono (WP.spec_and (WP.spec_and hsl hld) hannual)
    rintro p ⟨⟨⟨pay, hp1, hLI, hlu, hfee, hext0, hsum, hunf, hcorr⟩, ⟨pay', hp1', -, -, -, hess, hflex, -⟩⟩, hann⟩
    have hpp : pay' = pay := by
      rw [hp1] at hp1'
      injection hp1' with e
      exact e.symm
    subst hpp
    obtain ⟨p1, -, -, -, p5, -⟩ := paid_properties
      (cashV (cash.accounts.val.map fun x => x.cash.val).sum income.val cash.bill.val)
      asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val
    have hw : pay'.essential.val ≤ E := by
      rw [hess, ← hE0]; exact p1
    have ho : pay'.flexible.val ≠ 0 → pay'.essential.val = E := by
      rw [hess, hflex, ← hE0]; exact p5
    obtain ⟨m1, m2⟩ := essentials_first E pay'.essential.val pay'.flexible.val hw ho
    have hsum' : pay'.essential.val + pay'.flexible.val + spent.2.2 = E + F := hsum
    have hpaid : E + F - spent.2.2 = pay'.essential.val + pay'.flexible.val := by omega
    refine ⟨pay', hp1, hLI, hlu, hfee, hext0, ?_, ?_, hunf, hcorr, hann⟩
    · rw [hpaid, m1]
    · rw [hpaid, m2]

end Merrillfront.Simulator.Ledger.TiePayOne
