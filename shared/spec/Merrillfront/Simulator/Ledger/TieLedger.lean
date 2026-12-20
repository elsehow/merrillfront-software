module

public import Merrillfront.Simulator.Ledger.Corr
public import Merrillfront.Simulator.Ledger.PayPosts

/-!
# The ledger's payment when the income covers it

When the month's income covers the bill and everything asked, the ledger's payment draws from no
account and banks what is left in the taxable account. This is what `ledger_pay_laws` clause (d) says
of the amounts and the cash; here it is also shown that the payment returns, and that nothing else
of any account changes: not the other accounts, not the units.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieLedger

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger

/-- **A payment the income covers returns, pays everything asked, and banks the rest.** The
accounts are as they were but for the taxable account's cash, which gains the income less the bill
and what was paid; the lots, the units and the other accounts stay; the bill and what is overdue are
cleared. The hypotheses besides the call's own: the accounts can be added up (`hav`, in range), the
income covers the bill and what is asked (`hsur`), and the taxable account's cash with the income
fits (`hfit`). -/
theorem ledger_pay_surplus {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop}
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
    (hav : ∀ W : Array U64 2#usize, (∀ s < 2, W.val[s]!.val = lotsWorth (U lots s) (quoteAt quote s)) →
      ∃ avail, spendableV cash.accounts.val taxable.val W quote pretax.val withhold.val = some avail)
    (hsur : cash.bill.val + ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ) ≤ income.val)
    (hfit : (cashAt cash.accounts.val taxable.val : ℤ) + income.val - cash.bill.val ≤ top) :
    books.ledger.pay I cash who annual lots taxable month income asked order pretax withhold quote
      level people fee_rate ⦃ p =>
      ∃ pay, p.1 = .Ok pay ∧ pay.essential.val = asked.val[0]!.val ∧ pay.flexible.val = asked.val[1]!.val ∧
        pay.extra.val = asked.val[2]!.val ∧ pay.unfunded.val = 0 ∧ pay.fee.val = 0 ∧ p.2.2.2.2 = lots ∧
        p.2.1.bill.val = 0 ∧ p.2.1.overdue.val = 0 ∧
        p.2.1.accounts.val.length = cash.accounts.val.length ∧
        (∀ j, j ≠ taxable.val → p.2.1.accounts.val[j]? = cash.accounts.val[j]?) ∧
        ∃ x y, cash.accounts.val[taxable.val]? = some x ∧ p.2.1.accounts.val[taxable.val]? = some y ∧
          y.units = x.units ∧
          (y.cash.val : ℤ) = x.cash.val + (income.val - cash.bill.val -
            ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ)) ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ledger_pay_spec I U hc cash who annual lots hI taxable month income asked order pretax withhold quote
      level people fee_rate htax hord hpre hpe hq)
    (ledger_pay_laws I U hc cash who annual lots hI taxable month income asked order pretax withhold quote
      level people fee_rate htax hord hpre hpe hq))
  rintro p ⟨⟨W, hW, hnone, hsome⟩, hlaws⟩
  obtain ⟨avail, hsp⟩ := hav W hW
  obtain ⟨nd, r1, cash1, who1, annual1, lots1, hnd, hceq, hwho, hann, hlots, herr, hok⟩ := hsome avail hsp
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := paid_properties (cashV avail income.val cash.bill.val)
    asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val
  have hcv : cashV avail income.val cash.bill.val = (avail + income.val - cash.bill.val).toNat := rfl
  have hP : (PaidOf avail income.val cash.bill.val asked).1 + (PaidOf avail income.val cash.bill.val asked).2.1 +
      (PaidOf avail income.val cash.bill.val asked).2.2 =
      asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val := by
    simp only [PaidOf]; omega
  have hndv : nd.val = cash.bill.val + ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ) -
      income.val := by
    rw [hnd]; simp only [NeedOf]; rw [hP]
  have hlb : I128.min < nd.val := by rw [hnd]; exact needOf_gt _ _ _
  have hcs := cashflow_spec I U hc { cash with bill := 0#i64 } who annual lots hI taxable month
    nd order pretax withhold quote level people fee_rate hlb (fun _ _ => htax) hord hpre hpe hq
  rw [hceq] at hcs
  replace hcs := (WP.spec_ok _).mp hcs
  obtain ⟨-, -, hsurp, -⟩ := hcs
  have hnd0 : nd.val ≤ 0 := by omega
  have h1 := income.hmax
  have h2 := cash.bill.hmin
  have hnt : -nd.val ≤ (top : ℤ) := by
    have : (top : ℤ) = 2 ^ 64 - 1 := by simp [top]
    omega
  obtain ⟨hs1, hs2⟩ := hsurp hnd0
  obtain ⟨x, hx1, hr1, hr2⟩ := hs2 hnt
  have hxc : (cashAt cash.accounts.val taxable.val : ℤ) = x.cash.val := by simp [cashAt, hx1]
  have hfit' : (x.cash.val : ℤ) + -nd.val ≤ top := by omega
  obtain ⟨⟨t, ht, hu0, hw0, hf0⟩, ⟨hlen, ⟨y, hy, hyx, hyc⟩, hoth⟩, hbill0, hov0, hann0, hlots0⟩ := hr2 hfit'
  cases ht
  have hunp : unpaidV cash.bill.val 0 = 0 := by simp [unpaidV]
  have hrange : InRange (cash1.bill.val + unpaidV cash.bill.val t.unfunded.val) := by
    rw [hbill0, hu0, hunp]
    show InRange (0 + 0)
    simp [InRange, lo, hi]
  obtain ⟨⟨pay, hp1, he, hf, hx', hu, hwi, hfe⟩, hacc, hbill, hover⟩ := (hok t rfl).1 hrange
  obtain ⟨avail', u, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ := hlaws pay hp1
  obtain ⟨hE, hF, hX, hu', hw', hfe', hunf, -, -, hlotsEq, hb', ho'⟩ := hd hsur
  have hlen' : cash1.accounts.val.length = cash.accounts.val.length := hlen
  refine ⟨pay, hp1, hE, hF, hX, hunf, hfe', hlotsEq, hb', ho', ?_, ?_, ?_⟩
  · rw [hacc]; exact hlen'
  · intro j hj
    rw [hacc]; exact hoth j hj
  · refine ⟨x, y, hx1, ?_, congrArg (·.units) hyx, ?_⟩
    · rw [hacc]; exact hy
    · rw [hyc, hndv]; push_cast; ring

end Merrillfront.Simulator.Ledger.TieLedger
