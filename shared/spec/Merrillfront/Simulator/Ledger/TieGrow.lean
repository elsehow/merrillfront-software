module

public import Merrillfront.Simulator.Ledger.TieIncome
public import Merrillfront.Simulator.Step.Passenger

/-!
# The month's growth against the specification

After the payment the ledger grows the month (`ledger.grow`): each account is paid its interest and the
payouts of its two sleeves, the bill is indexed, and the taxable account's receipts are added, deflated
and divided between the owners, to the year's payout tallies. The specification is told what was paid:
after the spending, `step` receives the rest of the month's pays and payouts (`receive`), each a deposit
in its account and a record.

`grow_slice` ties the two at the level of what the month is told was paid. Its two input hypotheses say
that the specification's receipt deposits in each account what the ledger computed for it (`hgrow`), and
that what the ledger adds to each owner's tallies is what the readings make of the receipt's records
(`htally`). How the ledger computes a payout (the paying quote, the worth of the units) against how the
specification does (`earnings`: the worth of the shares at the amount paid a share, divided among the
holders), and the ledger's division between the owners by weights against the specification's division
among each account's holders, are not tied here.

## The bill's indexing

The ledger indexes by the month's inflation the part of the bill that is not overdue. After a payment
there is no such part: what the payment leaves of the bill is exactly what it carries as overdue
(`CashCorr` with the dues the household owes). So the indexing leaves the bill (`index_overdue`), as the
specification carries what is unpaid at its amount.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieGrow

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.Figures
  Merrillfront.Simulator.Ledger.TieIncome

theorem partV_zero_units (r : ℕ) : partV 0 r = some 0 := by
  unfold partV
  rw [Nat.zero_mul, ratioV_ne (by unfold rate; omega)]
  simp [nearest]

/-- **A bill that is all overdue is left by the month's indexing.** -/
theorem index_overdue {bill : ℤ} {overdue inflation : ℕ} {x : ℤ} (all : bill = overdue)
    (h : indexV bill overdue inflation = some x) : x = bill := by
  subst all
  have part : partV (((overdue : ℤ) - overdue).natAbs) inflation = some 0 := by
    rw [sub_self, Int.natAbs_zero]
    exact partV_zero_units inflation
  unfold indexV at h
  rw [part] at h
  simp at h
  unfold narrowV at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- **What a month's growth adds to the owners' payout tallies.** The taxable account's receipts `got`
are deflated (the payouts at the level after the month, the interest at the level before) and each is
divided between the two owners by its weights; `add i k` is what owner `i`'s tally `k` grows by: the
stock's share for the dividends, the bond's and the cash's shares for the interest. -/
def TallyAdds (got : books.postings.Got) (weights : books.year.Weights) (after before : U64)
    (add : Fin 2 → Fin 2 → ℕ) : Prop :=
  ∃ ws0 ws1 wb0 wb1 wc0 wc1 : U64, weights.stock.val = [ws0, ws1] ∧ weights.bond.val = [wb0, wb1] ∧
    weights.cash.val = [wc0, wc1] ∧
  ∃ V V1 V2 s0 s1 b0 b1 c0 c1,
    Year.deflateFine got.stock.val after.val = some V ∧
    Year.deflateFine got.bond.val after.val = some V1 ∧
    Year.deflateFine got.interest.val before.val = some V2 ∧
    Year.Divides V ws0.val ws1.val s0 s1 ∧ Year.Divides V1 wb0.val wb1.val b0 b1 ∧
    Year.Divides V2 wc0.val wc1.val c0 c1 ∧
    add 0 0 = s0 ∧ add 0 1 = b0 + c0 ∧ add 1 0 = s1 ∧ add 1 1 = b1 + c1

/-- A tally that went through added, to each owner's two tallies, the month's. -/
theorem tally_adds {payouts out : Array (Array U64 2#usize) 2#usize} {got : books.postings.Got}
    {weights : books.year.Weights} {after before : U64}
    (h : TallyOk payouts got weights after before out) :
    ∃ add, TallyAdds got weights after before add ∧
      ∀ i k : Fin 2, figureAt out i.val k.val = figureAt payouts i.val k.val + add i k := by
  obtain ⟨d0, i0, d1, i1, hin, ws0, ws1, wb0, wb1, wc0, wc1, hws, hwb, hwc, V, V1, V2, s0, s1, b0, b1, c0, c1,
    D0, I0, D1, I1, hV, hV1, hV2, hs, hb, hcd, ⟨hD0, F0, hF0, hI0⟩, ⟨hD1, F1, hF1, hI1⟩, hout⟩ := h
  have rin : rowsOf payouts = [[d0, i0], [d1, i1]] := hin
  have rout : rowsOf out = [[D0, I0], [D1, I1]] := hout
  have eD0 := (Figures.sumV_some hD0).2
  have eF0 := (Figures.sumV_some hF0).2
  have eI0 := (Figures.sumV_some hI0).2
  have eD1 := (Figures.sumV_some hD1).2
  have eF1 := (Figures.sumV_some hF1).2
  have eI1 := (Figures.sumV_some hI1).2
  refine ⟨fun i k => if i = 0 then (if k = 0 then s0 else b0 + c0) else (if k = 0 then s1 else b1 + c1),
    ⟨ws0, ws1, wb0, wb1, wc0, wc1, hws, hwb, hwc, V, V1, V2, s0, s1, b0, b1, c0, c1, hV, hV1, hV2, hs, hb, hcd,
      by simp, by simp, by simp, by simp⟩, fun i k => ?_⟩
  rcases fin2 i with rfl | rfl <;> rcases fin2 k with rfl | rfl <;> simp [figureAt, rin, rout] <;> omega

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
  {N : ℕ}

/-- **The household after the rest of the month's receipts**: `g` after `receive`, with the records
`step` keeps of it: the payments received and what was withheld from them. -/
def afterGrowth (g : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) : Household J P (Fin N) Sec W Status Item Carry :=
  { (g.receive pays payouts).1 with
    paid := g.paid ++ (g.receive pays payouts).2.2.1
    withheld := g.withheld ++ (g.receive pays payouts).2.2.2 }

/-- **The month's growth tied to the specification's receipt of the rest of the month's pays and
payouts**, at the level of what the month is told was paid. The ledger's cash stands for the household
`g`, which owes exactly its dues (`corr`: the state a payment leaves), and its payout tallies for `g`'s
records of the year (`tal`). The specification is told the pays and payouts of the rest of the month;
they correspond to what the ledger computes: the receipt deposits in each account the ledger's receipts
of it, its interest and the payouts of its two sleeves (`hgrow`), and what the ledger adds to each
owner's tallies is what the readings make of the receipt's records (`htally`). Then the growth returns,
and:

* what is overdue and the tallies of gains, sale rows and carried losses are as they were, and a refusal
  is `Range`;
* when it goes through, the bill is as it was (it is all overdue, so nothing of it is indexed), the
  ledger's cash after stands for the household after, still owing its dues, and the payout tallies after
  are the tallies of the household after. -/
theorem grow_slice (X : Fin N) (held : Fin N → Fin 2 → Sec) (cash : books.ledger.Cash)
    (tallies : books.ledger.Tallies) (taxable : Usize) (units quote : Array U64 2#usize)
    (rates : books.postings.Rates) (weights : books.year.Weights) (before after : U64)
    (g : Household J P (Fin N) Sec W Status Item Carry)
    (corr : CashCorr X held cash g g.owed)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (tal : PayoutCorr person year R tallies g)
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (hX : taxable.val = X.val)
    (hgrow : ∀ (j : Fin N) (r : ℕ × ℕ × ℕ),
      receiptAt cash.accounts.val taxable.val units rates quote j.val = some r →
      (g.receive pays payouts).1.books.holdings.cash j = g.books.holdings.cash j + total r)
    (htally : ∀ (got : books.postings.Got) (add : Fin 2 → Fin 2 → ℕ),
      receiptAt cash.accounts.val taxable.val units rates quote taxable.val =
        some (got.interest.val, got.stock.val, got.bond.val) →
      TallyAdds got weights after before add →
      ∀ i k : Fin 2, add i k = receivedFigure (R.payout k) year (person i) (g.receive pays payouts).2.2.1) :
    books.ledger.grow cash tallies taxable units quote rates weights before after ⦃ p =>
      p.2.1.overdue = cash.overdue ∧ p.2.2.gains = tallies.gains ∧ p.2.2.rows = tallies.rows ∧
        p.2.2.banks = tallies.banks ∧ (∀ f, p.1 = .Err f → f = .Range) ∧
        (p.1 = .Ok () →
          p.2.1.bill.val = cash.bill.val ∧
          CashCorr X held p.2.1 (afterGrowth g pays payouts) g.owed ∧
          PayoutCorr person year R p.2.2 (afterGrowth g pays payouts)) ⦄ := by
  have same : cash.bill.val = (cash.overdue.val : ℤ) := by rw [corr.bill, corr.overdue]
  have fits : (cash.bill.val - cash.overdue.val).natAbs * rates.inflation.val ≤ U128.max := by
    rw [same, sub_self]
    simp
  apply WP.spec_mono (ledger_grow_spec (N := N) cash tallies taxable units quote rates weights before after
    fits)
  intro p post
  obtain ⟨hov, hgains, hrows, hbanks, hOk, hErr⟩ := post
  refine ⟨hov, hgains, hrows, hbanks, fun f hf => (hErr f hf).1, fun ok => ?_⟩
  obtain ⟨⟨hdone, -, -⟩, hlen, hunits, hindex, got, hgot, -, htal⟩ := hOk ok
  have hbill : p.2.1.bill.val = cash.bill.val := index_overdue same hindex
  have taxIn : taxable.val < cash.accounts.val.length := by
    rw [corr.accounts, hX]
    exact X.isLt
  refine ⟨hbill, ⟨by rw [hlen]; exact corr.accounts, fun a => ?_, fun a ne k => ?_, ?_, ?_,
    List.prefix_refl _⟩, ⟨fun i k => ?_⟩⟩
  · obtain ⟨acct, r, hL, hr, hc⟩ := hdone a.val (by rw [corr.accounts]; exact a.isLt)
    show (g.receive pays payouts).1.books.holdings.cash a = cashOf p.2.1.accounts.val a.val
    rw [hgrow a r hr, hc, corr.cash a]
    simp [cashOf, hL]
  · obtain ⟨x, y, hx, hy, hxy⟩ := hunits a.val (by rw [corr.accounts]; exact a.isLt)
    have lots : (afterGrowth g pays payouts).books.holdings.lots = g.books.holdings.lots :=
      congrArg (fun b => b.holdings.lots) (Household.receive_cashOnly g pays payouts).1
    have before := corr.units a ne k
    unfold blockShares at before ⊢
    rw [lots, ← before]
    simp [ledgerUnits, hx, hy, hxy]
  · rw [hbill]
    exact corr.bill
  · show (p.2.1.overdue.val : ℤ) = _
    rw [hov]
    exact corr.overdue
  · obtain ⟨add, hadd, hfig⟩ := tally_adds htal
    rw [hfig i k, tal.payouts i k, htally got add (hgot taxIn) hadd i k]
    exact (receivedFigure_append _ _ _ _ _).symm

/-- **The growth leaves the pay and income figures standing for the household**, when the rest of the
month's receipts are no pay, leave or benefit and nothing is withheld from them: the growth does not
touch the figures, and the receipts read nothing in them. -/
theorem figures_kept (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (pay : books.ledger.Pay) (annual : books.ledger.Annual)
    (g : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) (fig : FigureCorr person year R pay annual g)
    (qp : ∀ i k : Fin 2, paidFigure (R.pay k) year (person i) (g.receive pays payouts).2.2.1 = 0)
    (ql : ∀ i k : Fin 2, paidFigure (R.leave k) year (person i) (g.receive pays payouts).2.2.1 = 0)
    (qb : ∀ (i : Fin 2) (k : Fin 4),
      paidFigure (R.benefit k) year (person i) (g.receive pays payouts).2.2.1 = 0)
    (qw : withheldFigure R.withheld year (g.receive pays payouts).2.2.2 = 0) :
    FigureCorr person year R pay annual (afterGrowth g pays payouts) := by
  refine ⟨fun i k => ?_, fun i k => ?_, fun i k => ?_, ?_⟩
  · rw [fig.pay i k]
    show _ = paidFigure _ _ _ (g.paid ++ _)
    rw [paidFigure_append, qp i k]
    rfl
  · rw [fig.leave i k]
    show _ = paidFigure _ _ _ (g.paid ++ _)
    rw [paidFigure_append, ql i k]
    rfl
  · rw [fig.benefits i k]
    show _ = paidFigure _ _ _ (g.paid ++ _) + drawnFigure _ _ _ (g.paid ++ _)
    rw [paidFigure_append, qb i k, drawnFigure_append, drawnFigure_receive]
    rfl
  · rw [fig.withheld]
    show _ = withheldFigure _ _ (g.withheld ++ _)
    rw [withheldFigure_append, qw]
    rfl

/-- **The payment leaves the payout tallies standing for the household**, when the month's receipts up to
the spending read nothing in them: the two records and the payment do not touch the tallies, and of the
records `step` keeps of that part of the month only the receipts could add to them. -/
theorem payout_kept (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (tallies : books.ledger.Tallies) (h : Household J P (Fin N) Sec W Status Item Carry)
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (specOrder : FundingOrder (Fin N)) (priced : Date → Sec → ℕ) (dues : List (TaxDue J)) (E F : ℕ)
    (next day : Date) (gift : ℕ) (tal : PayoutCorr person year R tallies h)
    (quiet : ∀ i k : Fin 2,
      receivedFigure (R.payout k) year (person i) (h.receive pays payouts).2.2.1 = 0) :
    PayoutCorr person year R tallies (afterPayment h pays payouts specOrder priced dues E F next day gift) := by
  refine ⟨fun i k => ?_⟩
  have fold := month_received (R.payout k) year (person i) (h.receive pays payouts).1
    (h.receive pays payouts).2.2.1 specOrder priced h.books.holdings.cash
    (Household.sourcesOf (h.receive pays payouts).2.1) dues (priced day) day E gift
    (((h.receive pays payouts).1.payTaxesFrom specOrder priced h.books.holdings.cash
      (Household.sourcesOf (h.receive pays payouts).2.1) dues).1.spendFrom specOrder h.books.holdings.cash
      (Household.sourcesOf (h.receive pays payouts).2.1) (E + F)).2.1 h.paid
  rw [quiet i k, Nat.add_zero] at fold
  rw [tal.payouts i k]
  exact fold.symm

end Merrillfront.Simulator.Ledger.TieGrow
