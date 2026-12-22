module

public import Merrillfront.Simulator.Ledger.TiePayCash
public import Merrillfront.Simulator.Tax.Wages

/-!
# The month's pay and income with the payment, against the specification

The ledger takes a month's pay and income in three steps. `record_pay` adds each owner's gross pay to
the year's pay totals and `record_income` adds what was withheld, the leave pay and the benefits to the
year's figures; neither moves cash. Then the payment from cash (`pay_cash`) is handed the income as one
amount, banks it in the taxable account and pays the bill and the spending from it. The specification does it in one place:
`receive` deposits each pay, less what is withheld from it, in its account, and `step` keeps a record of
each payment and of each amount withheld; the tax and the spending are then paid from that income first
(`payTaxesFrom`, `spendFrom`).

Here are the parts of the tie: what the two records add to the year's figures (`record_pay_adds`,
`record_income_adds`), what the specification's records of a month add (`month_figure`,
`month_received`), and the household after the receipt, the first tax payment and the spending
(`afterPayment`). `TieState.income_phases` puts them together with the payment from cash
(`TiePayCash.pay_cash_slice`): from a ledger whose cash and whose figures stand for the household
(`CashCorr`, `FigureCorr`) and from inputs that correspond, the three steps return, and the cash and the
figures after stand for the household after, with the month's records kept as `step` keeps them.

## The inputs that correspond

* Cash: the receipts deposit exactly the ledger's income in the taxable account (`hrec`, `hsrc`, as in
  the payment's own tie). `receive_into` gives both from the pays themselves: each is paid into the
  taxable account and defers nothing, and the ledger's income is what they pay less what is withheld.
* Figures: what the ledger is told of each owner's month (`OwnerIn`) and of the withholding is what the
  readings make of the month's pays.

## What the readings hide

The ledger's figures are in real cents, the pay in two currencies converted into each other at the
month's rate; the specification's records are one amount each, in the household's cash. A reading
(`Readings`) says what a record comes to in each figure. The tie is to the fold of that reading and
decides nothing about the reading itself. With the reading that takes a wage at its amount, the fold is
the specification's own `wages` (`paidFigure_wage`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieIncome

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Tie
  Merrillfront.Simulator.Ledger.Figures

/-! ## 1. The ledger's two records, when they go through -/

theorem addPay_fits {t0 t1 usd cad fx a b : ℕ} (ha : partV cad fx = some a) (hb : convertV usd fx = some b)
    (h0 : t0 + (usd + a) ≤ top) (h1 : t1 + (cad + b) ≤ top) :
    Year.addPay t0 t1 usd cad fx = (true, [t0 + (usd + a), t1 + (cad + b)]) := by
  have fa : usd + a ≤ top := by omega
  have fb : cad + b ≤ top := by omega
  have s0 : sumV usd a = some (usd + a) := by simp [sumV, fa]
  have s1 : sumV cad b = some (cad + b) := by simp [sumV, fb]
  have s2 : sumV t0 (usd + a) = some (t0 + (usd + a)) := by simp [sumV, h0]
  have s3 : sumV t1 (cad + b) = some (t1 + (cad + b)) := by simp [sumV, h1]
  simp only [Year.addPay, ha, hb, s0, s1, s2, s3]

theorem list4 {α : Type} (l : List α) (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  all_goals first
    | exact ⟨_, _, _, _, rfl⟩
    | (exfalso; simp only [List.length_cons, List.length_nil] at h; omega)

theorem fin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

theorem fin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

/-- **A month's pay recorded.** When each owner's pay converts and the year's totals with it fit, the
record goes through, and each owner's total in each currency grows by the month's: the US total by the
US pay and the Canadian pay in US cents, the Canadian total by the Canadian pay and the US pay in
Canadian cents. `add i k` names what owner `i`'s total in currency `k` grows by. -/
theorem record_pay_adds (pay : books.ledger.Pay) (u0 c0 u1 c1 fx : U64) (add : Fin 2 → Fin 2 → ℕ)
    (us0 : ∃ a, partV c0.val fx.val = some a ∧ u0.val + a = add 0 0)
    (ca0 : ∃ b, convertV u0.val fx.val = some b ∧ c0.val + b = add 0 1)
    (us1 : ∃ a, partV c1.val fx.val = some a ∧ u1.val + a = add 1 0)
    (ca1 : ∃ b, convertV u1.val fx.val = some b ∧ c1.val + b = add 1 1)
    (fits : ∀ i k : Fin 2, figureAt pay.total i.val k.val + add i k ≤ top) :
    books.ledger.record_pay pay
        (Array.make 2#usize [Array.make 2#usize [u0, c0], Array.make 2#usize [u1, c1]]) fx ⦃ p =>
      p.1 = .Ok () ∧
        ∀ i k : Fin 2, figureAt p.2.total i.val k.val = figureAt pay.total i.val k.val + add i k ⦄ := by
  obtain ⟨r0, r1, hp⟩ : ∃ r0 r1, pay.total.val = [r0, r1] := List.length_eq_two.mp (by simp)
  obtain ⟨t00, t01, h0⟩ := Year.row2 r0
  obtain ⟨t10, t11, h1⟩ := Year.row2 r1
  have rows : rowsOf pay.total = [[t00.val, t01.val], [t10.val, t11.val]] := by simp [rowsOf, hp, h0, h1]
  obtain ⟨a0, ha0, e00⟩ := us0
  obtain ⟨b0, hb0, e01⟩ := ca0
  obtain ⟨a1, ha1, e10⟩ := us1
  obtain ⟨b1, hb1, e11⟩ := ca1
  have f00 := fits 0 0
  have f01 := fits 0 1
  have f10 := fits 1 0
  have f11 := fits 1 1
  simp [figureAt, rows] at f00 f01 f10 f11
  have run : payRun t00.val t01.val t10.val t11.val u0.val c0.val u1.val c1.val fx.val =
      (true, [[t00.val + (u0.val + a0), t01.val + (c0.val + b0)],
        [t10.val + (u1.val + a1), t11.val + (c1.val + b1)]]) := by
    have p00 : t00.val + (u0.val + a0) ≤ top := by omega
    have p01 : t01.val + (c0.val + b0) ≤ top := by omega
    have p10 : t10.val + (u1.val + a1) ≤ top := by omega
    have p11 : t11.val + (c1.val + b1) ≤ top := by omega
    simp [payRun, addPay_fits ha0 hb0 p00 p01, addPay_fits ha1 hb1 p10 p11]
  apply WP.spec_mono (record_pay_spec pay _ fx r0 r1 t00 t01 t10 t11 hp h0 h1
    (Array.make 2#usize [u0, c0]) (Array.make 2#usize [u1, c1]) u0 c0 u1 c1 (by simp) (by simp) (by simp))
  rintro ⟨r, pay'⟩ ⟨hdone, hrows⟩
  simp only [run] at hdone hrows
  refine ⟨by simpa [Year.Done] using hdone, fun i k => ?_⟩
  rcases fin2 i with rfl | rfl <;> rcases fin2 k with rfl | rfl <;>
    simp [figureAt, rows, hrows] <;> omega

theorem factsRun_first {w00 w01 w10 w11 l00 l01 l10 l11 b00 b01 b02 b03 b10 b11 b12 b13 uu uc cu cc pe tc
    cp op ss gv fx us ca p t cpp opp : ℕ}
    (hu : Year.credit uu uc fx = some us) (hc : Year.credit cu cc fx = some ca)
    (hp : partV pe fx = some p) (ht : partV tc fx = some t)
    (hcp : partV cp fx = some cpp) (hop : partV op fx = some opp)
    (fu : w00 + us ≤ top) (fc : w01 + ca ≤ top) (fs : us + ca ≤ top)
    (f1 : l00 + p ≤ top) (f2 : l01 + t ≤ top) (f3 : b00 + cpp ≤ top)
    (f4 : b01 + opp ≤ top) (f5 : b02 + ss ≤ top) (f6 : b03 + gv ≤ top) :
    factsRun ⟨[[w00, w01], [w10, w11]], [[l00, l01], [l10, l11]],
        [[b00, b01, b02, b03], [b10, b11, b12, b13]]⟩ 0#usize uu uc cu cc pe tc cp op ss gv fx =
      (true, ⟨[[w00 + us, w01 + ca], [w10, w11]], [[l00 + p, l01 + t], [l10, l11]],
        [[b00 + cpp, b01 + opp, b02 + ss, b03 + gv], [b10, b11, b12, b13]]⟩) := by
  simp [factsRun, post, sumV, hu, hc, hp, ht, hcp, hop, fu, fc, fs, f1, f2, f3, f4, f5, f6]

theorem factsRun_second {w00 w01 w10 w11 l00 l01 l10 l11 b00 b01 b02 b03 b10 b11 b12 b13 uu uc cu cc pe tc
    cp op ss gv fx us ca p t cpp opp : ℕ}
    (hu : Year.credit uu uc fx = some us) (hc : Year.credit cu cc fx = some ca)
    (hp : partV pe fx = some p) (ht : partV tc fx = some t)
    (hcp : partV cp fx = some cpp) (hop : partV op fx = some opp)
    (fu : w10 + us ≤ top) (fc : w11 + ca ≤ top) (fs : us + ca ≤ top)
    (f1 : l10 + p ≤ top) (f2 : l11 + t ≤ top) (f3 : b10 + cpp ≤ top)
    (f4 : b11 + opp ≤ top) (f5 : b12 + ss ≤ top) (f6 : b13 + gv ≤ top) :
    factsRun ⟨[[w00, w01], [w10, w11]], [[l00, l01], [l10, l11]],
        [[b00, b01, b02, b03], [b10, b11, b12, b13]]⟩ 1#usize uu uc cu cc pe tc cp op ss gv fx =
      (true, ⟨[[w00, w01], [w10 + us, w11 + ca]], [[l00, l01], [l10 + p, l11 + t]],
        [[b00, b01, b02, b03], [b10 + cpp, b11 + opp, b12 + ss, b13 + gv]]⟩) := by
  simp [factsRun, post, sumV, hu, hc, hp, ht, hcp, hop, fu, fc, fs, f1, f2, f3, f4, f5, f6]

/-- **A month's income facts recorded.** When each owner's amounts convert and the year's figures with
them fit, the record goes through: it returns each owner's credit (the withholding toward the US and
toward Canada, each in US cents, added up), each owner's withholding toward each country grows by the
month's, and each owner's leave and benefit figures grow by the month's. `wt i k`, `leave i k` and
`ben i k` name what owner `i`'s figure `k` grows by. -/
theorem record_income_adds (annual : books.ledger.Annual) (f0 f1 : books.ledger.Facts) (fx : U64)
    (wt : Fin 2 → Fin 2 → ℕ) (leave : Fin 2 → Fin 2 → ℕ) (ben : Fin 2 → Fin 4 → ℕ)
    (hw00 : Year.credit (wv f0 0 0) (wv f0 0 1) fx.val = some (wt 0 0))
    (hw01 : Year.credit (wv f0 1 0) (wv f0 1 1) fx.val = some (wt 0 1))
    (hw10 : Year.credit (wv f1 0 0) (wv f1 0 1) fx.val = some (wt 1 0))
    (hw11 : Year.credit (wv f1 1 0) (wv f1 1 1) fx.val = some (wt 1 1))
    (pe0 : partV f0.parental_ei_cad.val fx.val = some (leave 0 0))
    (tc0 : partV f0.top_up_cad.val fx.val = some (leave 0 1))
    (cp0 : partV f0.cpp_cad.val fx.val = some (ben 0 0))
    (oa0 : partV f0.oas_cad.val fx.val = some (ben 0 1))
    (ss0 : f0.social_security_usd.val = ben 0 2) (gv0 : f0.governmental_usd.val = ben 0 3)
    (pe1 : partV f1.parental_ei_cad.val fx.val = some (leave 1 0))
    (tc1 : partV f1.top_up_cad.val fx.val = some (leave 1 1))
    (cp1 : partV f1.cpp_cad.val fx.val = some (ben 1 0))
    (oa1 : partV f1.oas_cad.val fx.val = some (ben 1 1))
    (ss1 : f1.social_security_usd.val = ben 1 2) (gv1 : f1.governmental_usd.val = ben 1 3)
    (fitw : ∀ i k : Fin 2, figureAt annual.withheld i.val k.val + wt i k ≤ top)
    (fitc : ∀ i : Fin 2, wt i 0 + wt i 1 ≤ top)
    (fitl : ∀ i k : Fin 2, figureAt annual.leave i.val k.val + leave i k ≤ top)
    (fitb : ∀ (i : Fin 2) (k : Fin 4), figureAt annual.benefits i.val k.val + ben i k ≤ top) :
    books.ledger.record_income annual (Array.make 2#usize [f0, f1]) fx ⦃ p =>
      (∃ c : Array U64 2#usize, p.1 = .Ok c ∧
          c.val.map (·.val) = [wt 0 0 + wt 0 1, wt 1 0 + wt 1 1]) ∧
        (∀ i k : Fin 2, figureAt p.2.withheld i.val k.val = figureAt annual.withheld i.val k.val + wt i k) ∧
        (∀ i k : Fin 2, figureAt p.2.leave i.val k.val = figureAt annual.leave i.val k.val + leave i k) ∧
        (∀ (i : Fin 2) (k : Fin 4),
          figureAt p.2.benefits i.val k.val = figureAt annual.benefits i.val k.val + ben i k) ⦄ := by
  obtain ⟨z0, z1, hz⟩ : ∃ z0 z1, annual.withheld.val = [z0, z1] := List.length_eq_two.mp (by simp)
  obtain ⟨w00, w01, hz0⟩ := Year.row2 z0
  obtain ⟨w10, w11, hz1⟩ := Year.row2 z1
  obtain ⟨x0, x1, hl⟩ : ∃ x0 x1, annual.leave.val = [x0, x1] := List.length_eq_two.mp (by simp)
  obtain ⟨l00, l01, hx0⟩ := Year.row2 x0
  obtain ⟨l10, l11, hx1⟩ := Year.row2 x1
  obtain ⟨y0, y1, hb⟩ : ∃ y0 y1, annual.benefits.val = [y0, y1] := List.length_eq_two.mp (by simp)
  obtain ⟨b00, b01, b02, b03, hy0⟩ := list4 y0.val (by simp)
  obtain ⟨b10, b11, b12, b13, hy1⟩ := list4 y1.val (by simp)
  have wrows : rowsOf annual.withheld = [[w00.val, w01.val], [w10.val, w11.val]] := by
    simp [rowsOf, hz, hz0, hz1]
  have lrows : rowsOf annual.leave = [[l00.val, l01.val], [l10.val, l11.val]] := by
    simp [rowsOf, hl, hx0, hx1]
  have brows : rowsOf annual.benefits =
      [[b00.val, b01.val, b02.val, b03.val], [b10.val, b11.val, b12.val, b13.val]] := by
    simp [rowsOf, hb, hy0, hy1]
  have W00 := fitw 0 0
  have W01 := fitw 0 1
  have W10 := fitw 1 0
  have W11 := fitw 1 1
  have C0 := fitc 0
  have C1 := fitc 1
  have L00 := fitl 0 0
  have L01 := fitl 0 1
  have L10 := fitl 1 0
  have L11 := fitl 1 1
  have B00 := fitb 0 0
  have B01 := fitb 0 1
  have B02 := fitb 0 2
  have B03 := fitb 0 3
  have B10 := fitb 1 0
  have B11 := fitb 1 1
  have B12 := fitb 1 2
  have B13 := fitb 1 3
  simp [figureAt, wrows] at W00 W01 W10 W11
  simp [figureAt, lrows] at L00 L01 L10 L11
  simp [figureAt, brows] at B00 B01 B02 B03 B10 B11 B12 B13
  have r0 : runFacts ⟨[[w00.val, w01.val], [w10.val, w11.val]], [[l00.val, l01.val], [l10.val, l11.val]],
        [[b00.val, b01.val, b02.val, b03.val], [b10.val, b11.val, b12.val, b13.val]]⟩ 0#usize f0 fx =
      (true, ⟨[[w00.val + wt 0 0, w01.val + wt 0 1], [w10.val, w11.val]],
        [[l00.val + leave 0 0, l01.val + leave 0 1], [l10.val, l11.val]],
        [[b00.val + ben 0 0, b01.val + ben 0 1, b02.val + f0.social_security_usd.val,
          b03.val + f0.governmental_usd.val], [b10.val, b11.val, b12.val, b13.val]]⟩) :=
    factsRun_first hw00 hw01 pe0 tc0 cp0 oa0 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have r1 : runFacts ⟨[[w00.val + wt 0 0, w01.val + wt 0 1], [w10.val, w11.val]],
        [[l00.val + leave 0 0, l01.val + leave 0 1], [l10.val, l11.val]],
        [[b00.val + ben 0 0, b01.val + ben 0 1, b02.val + f0.social_security_usd.val,
          b03.val + f0.governmental_usd.val], [b10.val, b11.val, b12.val, b13.val]]⟩ 1#usize f1 fx =
      (true, ⟨[[w00.val + wt 0 0, w01.val + wt 0 1], [w10.val + wt 1 0, w11.val + wt 1 1]],
        [[l00.val + leave 0 0, l01.val + leave 0 1], [l10.val + leave 1 0, l11.val + leave 1 1]],
        [[b00.val + ben 0 0, b01.val + ben 0 1, b02.val + f0.social_security_usd.val,
          b03.val + f0.governmental_usd.val],
          [b10.val + ben 1 0, b11.val + ben 1 1, b12.val + f1.social_security_usd.val,
            b13.val + f1.governmental_usd.val]]⟩) :=
    factsRun_second hw10 hw11 pe1 tc1 cp1 oa1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have run : incomeRun ⟨rowsOf annual.withheld, rowsOf annual.leave, rowsOf annual.benefits⟩ f0 f1 fx =
      (true, ⟨[[w00.val + wt 0 0, w01.val + wt 0 1], [w10.val + wt 1 0, w11.val + wt 1 1]],
        [[l00.val + leave 0 0, l01.val + leave 0 1], [l10.val + leave 1 0, l11.val + leave 1 1]],
        [[b00.val + ben 0 0, b01.val + ben 0 1, b02.val + f0.social_security_usd.val,
          b03.val + f0.governmental_usd.val],
          [b10.val + ben 1 0, b11.val + ben 1 1, b12.val + f1.social_security_usd.val,
            b13.val + f1.governmental_usd.val]]⟩) := by
    rw [wrows, lrows, brows]
    simp only [incomeRun, r0, r1, ite_true]
  have cr0 : creditF f0 fx = some (wt 0 0 + wt 0 1) := by
    simp [creditF, creditOf, hw00, hw01, sumV, C0]
  have cr1 : creditF f1 fx = some (wt 1 0 + wt 1 1) := by
    simp [creditF, creditOf, hw10, hw11, sumV, C1]
  apply WP.spec_mono (record_income_spec annual _ f0 f1 (by simp) fx)
  rintro ⟨r, annual'⟩ ⟨hcred, hw, hlv, hbn⟩
  simp only [run, ite_true] at hcred hw hlv hbn
  obtain ⟨c, hc, hcv⟩ := hcred
  refine ⟨⟨c, hc, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := Year.row2 c
    rw [hab, cr0, cr1] at hcv
    rw [hab]
    simpa using hcv
  · intro i k
    rcases fin2 i with rfl | rfl <;> rcases fin2 k with rfl | rfl <;>
      simp [figureAt, wrows, hw]
  · intro i k
    rcases fin2 i with rfl | rfl <;> rcases fin2 k with rfl | rfl <;>
      simp [figureAt, lrows, hlv]
  · intro i k
    rcases fin2 i with rfl | rfl <;> rcases fin4 k with rfl | rfl | rfl | rfl <;>
      simp [figureAt, brows, hbn] <;> omega

/-! ## 2. The specification's records of the month -/

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
  {N : ℕ}

theorem paidFigure_append {A : Type} (read : Payment P A Item → ℕ) (year : TaxYear) (person : P)
    (a b : List (Payment P A Item)) :
    paidFigure read year person (a ++ b) = paidFigure read year person a + paidFigure read year person b := by
  simp [paidFigure]

omit [DecidableEq J] in
theorem withheldFigure_append (read : Withheld J P → ℕ) (year : TaxYear) (person : P)
    (a b : List (Withheld J P)) :
    withheldFigure read year person (a ++ b) =
      withheldFigure read year person a + withheldFigure read year person b := by
  simp [withheldFigure]

/-- Payments that are not income add nothing to a year's figure. -/
theorem paidFigure_none {A : Type} (read : Payment P A Item → ℕ) (year : TaxYear) (person : P)
    (l : List (Payment P A Item)) (none : ∀ x ∈ l, isIncome x = false) :
    paidFigure read year person l = 0 := by
  unfold paidFigure
  rw [List.filter_eq_nil_iff.mpr fun x mem => by simp [none x mem]]
  rfl

theorem receivedFigure_append {A : Type} (read : Payment P A Item → ℕ) (year : TaxYear) (person : P)
    (a b : List (Payment P A Item)) :
    receivedFigure read year person (a ++ b) =
      receivedFigure read year person a + receivedFigure read year person b := by
  simp [receivedFigure]

/-- Payments that are not receipts add nothing to a year's figure of receipts. -/
theorem receivedFigure_none {A : Type} (read : Payment P A Item → ℕ) (year : TaxYear) (person : P)
    (l : List (Payment P A Item)) (none : ∀ x ∈ l, isReceipt x = false) :
    receivedFigure read year person l = 0 := by
  unfold receivedFigure
  rw [List.filter_eq_nil_iff.mpr fun x mem => by simp [none x mem]]
  rfl

omit [DecidableEq P] in
/-- What is not a receipt from outside is not income. -/
theorem not_income {A : Type} {x : Payment P A Item} (not : isReceipt x = false) : isIncome x = false := by
  unfold isReceipt at not
  unfold isIncome
  cases flow : x.flow <;> simp_all

/-- **With the reading that takes a wage at its amount, the year's figure is the specification's
`wages`.** -/
theorem paidFigure_wage {A : Type} (year : TaxYear) (person : P) (paid : List (Payment P A Law.Item)) :
    paidFigure Payment.wage year person paid = wages year person paid := by
  unfold paidFigure wages Law.Returns.paidTo
  induction paid with
  | nil => rfl
  | cons x rest ih =>
    have zero : isIncome x = false → Payment.wage x = 0 := by
      intro not
      unfold isIncome at not
      unfold Payment.wage
      cases flow : x.flow <;> simp_all
    by_cases c : x.person = person ∧ x.date.taxYear = year
    · simp only [List.filter_cons]
      cases i : isIncome x <;> simp_all
    · have out : decide (x.person = person ∧ x.date.taxYear = year) = false := by simpa using c
      simp only [List.filter_cons, out, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih

omit [DecidableEq J] in
/-- What a withdrawal pays its account's owners is not a receipt from outside. -/
theorem drawn_not_receipt (h : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ) (date : Date)
    (ops : List (Books.Op J P (Fin N) Sec)) : ∀ x ∈ h.drawn price date ops, isReceipt x = false := by
  intro x mem
  obtain ⟨op, -, mem⟩ := List.mem_flatMap.mp mem
  cases op <;> first
    | (obtain ⟨owner, -, rfl⟩ := List.mem_map.mp mem; rfl)
    | (simp at mem)

/-- The records of a tax payment are of withdrawals: none is a receipt from outside. -/
theorem payTaxesFrom_not_receipt (order : FundingOrder (Fin N)) (quote : Date → Sec → ℕ)
    (floor : Fin N → ℕ) (sources : List (Fin N)) :
    ∀ (dues : List (TaxDue J)) (h : Household J P (Fin N) Sec W Status Item Carry),
      ∀ x ∈ (h.payTaxesFrom order quote floor sources dues).2.2.1, isReceipt x = false
  | [], h => by simp [Household.payTaxesFrom]
  | d :: rest, h => by
    intro x mem
    simp only [Household.payTaxesFrom] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact drawn_not_receipt _ _ _ _ x mem
    · exact payTaxesFrom_not_receipt order quote floor sources rest _ x mem

omit [DecidableEq J] in
theorem giftFrom_not_receipt (h : Household J P (Fin N) Sec W Status Item Carry) (date : Date)
    (account : Fin N) (amount : ℕ) : ∀ x ∈ h.giftFrom date account amount, isReceipt x = false := by
  intro x mem
  unfold Household.giftFrom at mem
  split at mem
  · simp at mem
  · obtain ⟨owner, -, rfl⟩ := List.mem_map.mp mem
    rfl

omit [DecidableEq J] in
/-- The records of a gift are not receipts from outside. -/
theorem cashGifts_not_receipt (h : Household J P (Fin N) Sec W Status Item Carry) (date : Date) :
    ∀ (ops : List (Books.Op J P (Fin N) Sec)) (essentials requested : ℕ),
      ∀ x ∈ h.cashGifts date essentials requested ops, isReceipt x = false := by
  intro ops
  induction ops with
  | nil => intro _ _ x mem; simp [Household.cashGifts] at mem
  | cons op rest ih =>
    intro essentials requested x mem
    cases op <;> simp only [Household.cashGifts] at mem <;> first
      | exact ih _ _ x mem
      | (rcases List.mem_append.mp mem with mem | mem
         · exact giftFrom_not_receipt h date _ _ x mem
         · exact ih _ _ x mem)

omit [DecidableEq J] in
/-- What a security pays on the shares held is earned, not income from outside. -/
theorem earnings_not_income (h : Household J P (Fin N) Sec W Status Item Carry) (x : Payout Sec Item) :
    ∀ y ∈ h.earnings x, isIncome y = false := by
  intro y mem
  simp only [Household.earnings, List.mem_flatMap, List.mem_map] at mem
  obtain ⟨account, -, ⟨holder, cents⟩, -, rfl⟩ := mem
  rfl

/-- Of what `receive` records, the income is the pays. -/
theorem paidFigure_receive (read : Payment P (Fin N) Item → ℕ) (year : TaxYear) (person : P)
    (h : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) :
    paidFigure read year person (h.receive pays payouts).2.2.1 =
      paidFigure read year person (pays.map Pay.payment) := by
  show paidFigure read year person (pays.map Pay.payment ++ payouts.flatMap h.earnings) = _
  rw [paidFigure_append, paidFigure_none read year person (payouts.flatMap h.earnings) fun y mem => by
    obtain ⟨x, -, mem⟩ := List.mem_flatMap.mp mem
    exact earnings_not_income h x y mem]
  rfl

/-- **The month's records up to the spending, as a year's figure.** Of what `step` records of the
receipt, the first tax payment, the spending and the gift, only the pays are income: the figure of the
records with them is the figure before and the figure of the month's pays. -/
theorem month_figure (read : Payment P (Fin N) Item → ℕ) (year : TaxYear) (person : P)
    (h g : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) (order : FundingOrder (Fin N)) (quote : Date → Sec → ℕ)
    (floor : Fin N → ℕ) (sources : List (Fin N)) (dues : List (TaxDue J)) (price : Sec → ℕ) (day : Date)
    (essentials gift : ℕ) (ops : List (Books.Op J P (Fin N) Sec)) (before : List (Payment P (Fin N) Item)) :
    paidFigure read year person
        (before ++ ((h.receive pays payouts).2.2.1 ++ (g.payTaxesFrom order quote floor sources dues).2.2.1 ++
          (g.payTaxesFrom order quote floor sources dues).1.drawn price day ops ++
          (g.payTaxesFrom order quote floor sources dues).1.cashGifts day essentials gift ops)) =
      paidFigure read year person before + paidFigure read year person (pays.map Pay.payment) := by
  simp only [paidFigure_append, paidFigure_receive]
  rw [paidFigure_none read year person _ fun x mem =>
      not_income (payTaxesFrom_not_receipt order quote floor sources dues g x mem),
    paidFigure_none read year person _ fun x mem => not_income (drawn_not_receipt _ price day ops x mem),
    paidFigure_none read year person _ fun x mem =>
      not_income (cashGifts_not_receipt _ day ops essentials gift x mem)]
  rfl

/-- **The month's records up to the spending, as a year's figure of receipts.** Of what `step` records
of the receipt, the first tax payment, the spending and the gift, only what was received is a receipt. -/
theorem month_received (read : Payment P (Fin N) Item → ℕ) (year : TaxYear) (person : P)
    (g : Household J P (Fin N) Sec W Status Item Carry) (received : List (Payment P (Fin N) Item))
    (order : FundingOrder (Fin N)) (quote : Date → Sec → ℕ)
    (floor : Fin N → ℕ) (sources : List (Fin N)) (dues : List (TaxDue J)) (price : Sec → ℕ) (day : Date)
    (essentials gift : ℕ) (ops : List (Books.Op J P (Fin N) Sec)) (before : List (Payment P (Fin N) Item)) :
    receivedFigure read year person
        (before ++ (received ++ (g.payTaxesFrom order quote floor sources dues).2.2.1 ++
          (g.payTaxesFrom order quote floor sources dues).1.drawn price day ops ++
          (g.payTaxesFrom order quote floor sources dues).1.cashGifts day essentials gift ops)) =
      receivedFigure read year person before + receivedFigure read year person received := by
  simp only [receivedFigure_append]
  rw [receivedFigure_none read year person _ (payTaxesFrom_not_receipt order quote floor sources dues g),
    receivedFigure_none read year person _ (drawn_not_receipt _ price day ops),
    receivedFigure_none read year person _ (cashGifts_not_receipt _ day ops essentials gift)]
  rfl

/-! ## 3. The withdrawals the month's records hold -/

theorem drawnFigure_append {A : Type} (read : Payment P A Item → ℕ) (year : TaxYear) (person : P)
    (a b : List (Payment P A Item)) :
    drawnFigure read year person (a ++ b) = drawnFigure read year person a + drawnFigure read year person b := by
  simp [drawnFigure]

/-- Payments that are no withdrawal, or that `read` reads as nothing, add nothing to a year's figure of
withdrawals. -/
theorem drawnFigure_none {A : Type} (read : Payment P A Item → ℕ) (year : TaxYear) (person : P)
    (l : List (Payment P A Item)) (none : ∀ x ∈ l, isDrawn x = true → read x = 0) :
    drawnFigure read year person l = 0 := by
  unfold drawnFigure
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨x, hx, e⟩ := List.mem_map.mp hv
  obtain ⟨hl, keep⟩ := List.mem_filter.mp hx
  simp only [Bool.and_eq_true] at keep
  rw [← e]
  exact none x hl keep.2

omit [DecidableEq P] in
/-- What is a receipt from outside is no withdrawal. -/
theorem receipt_not_drawn {A : Type} {x : Payment P A Item} (r : isReceipt x = true) : isDrawn x = false := by
  unfold isReceipt at r
  unfold isDrawn
  cases flow : x.flow <;> simp_all

omit [DecidableEq J] in
/-- What a security pays on the shares held is no withdrawal. -/
theorem earnings_not_drawn (h : Household J P (Fin N) Sec W Status Item Carry) (x : Payout Sec Item) :
    ∀ y ∈ h.earnings x, isDrawn y = false := by
  intro y mem
  simp only [Household.earnings, List.mem_flatMap, List.mem_map] at mem
  obtain ⟨account, -, ⟨holder, cents⟩, -, rfl⟩ := mem
  rfl

omit [DecidableEq J] [DecidableEq P] in
/-- A pay is no withdrawal. -/
theorem pay_not_drawn (x : Pay J P (Fin N) Item) : isDrawn x.payment = false := rfl

/-- Of what `receive` records, none is a withdrawal. -/
theorem drawnFigure_receive (read : Payment P (Fin N) Item → ℕ) (year : TaxYear) (person : P)
    (h : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) :
    drawnFigure read year person (h.receive pays payouts).2.2.1 = 0 := by
  show drawnFigure read year person (pays.map Pay.payment ++ payouts.flatMap h.earnings) = 0
  refine drawnFigure_none read year person _ fun x mem d => ?_
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp mem
    simp [pay_not_drawn] at d
  · obtain ⟨y, -, mem⟩ := List.mem_flatMap.mp mem
    simp [earnings_not_drawn h y x mem] at d

/-- Withdrawals all from the accounts that `S` holds of. -/
def DrawsFrom (S : Fin N → Prop) (ops : List (Books.Op J P (Fin N) Sec)) : Prop :=
  ∀ a amount, Books.Op.withdraw a amount ∈ ops → S a

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
theorem DrawsFrom.append {S : Fin N → Prop} {a b : List (Books.Op J P (Fin N) Sec)} (ha : DrawsFrom S a)
    (hb : DrawsFrom S b) : DrawsFrom S (a ++ b) := fun x m mem => by
  rcases List.mem_append.mp mem with mem | mem
  · exact ha x m mem
  · exact hb x m mem

omit [DecidableEq J] in
theorem fund_from (b : Books J P (Fin N) Sec W) :
    ∀ (accounts : List (Fin N)) (due : ℕ), DrawsFrom (· ∈ accounts) (b.fund accounts due).1
  | [], _ => by simp [DrawsFrom, Books.fund]
  | first :: rest, due => by
    intro a m mem
    simp only [Books.fund] at mem
    split at mem
    · exact List.mem_cons_of_mem _ (fund_from b rest _ a m mem)
    · rcases List.mem_cons.mp mem with e | mem
      · cases e; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (fund_from b rest _ a m mem)

omit [DecidableEq J] in
theorem fundAbove_from (b : Books J P (Fin N) Sec W) (floor : Fin N → ℕ) :
    ∀ (accounts : List (Fin N)) (due : ℕ), DrawsFrom (· ∈ accounts) (b.fundAbove floor accounts due).1
  | [], _ => by simp [DrawsFrom, Books.fundAbove]
  | first :: rest, due => by
    intro a m mem
    simp only [Books.fundAbove] at mem
    split at mem
    · exact List.mem_cons_of_mem _ (fundAbove_from b floor rest _ a m mem)
    · rcases List.mem_cons.mp mem with e | mem
      · cases e; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (fundAbove_from b floor rest _ a m mem)

theorem fundBy_from (b : Books J P (Fin N) Sec W) (method : FundingMethod) (order : FundingOrder (Fin N))
    (due : ℕ) : DrawsFrom (· ∈ order.accounts) (b.fundBy method order due).1 := by
  cases method with
  | ordered => exact fund_from b order.accounts due
  | proportional =>
    intro a m mem
    simp only [Books.fundBy] at mem
    cases hp : b.fundProportional order due with
    | none => simp [hp] at mem
    | some r =>
      rw [hp] at mem
      simp only [Option.getD_some] at mem
      unfold Books.fundProportional at hp
      cases hr : b.run (Books.fixedWithdrawals (fun a => min due (order.accounts.map b.holdings.cash).sum *
          b.holdings.cash a / (order.accounts.map b.holdings.cash).sum) order.accounts) with
      | none => simp [hr] at hp
      | some mid =>
        simp only [hr, Option.map_some, Option.some.injEq] at hp
        subst hp
        rcases List.mem_append.mp mem with mem | mem
        · simp only [Books.fixedWithdrawals, List.mem_map, List.mem_filter] at mem
          obtain ⟨x, ⟨hx, -⟩, e⟩ := mem
          cases e
          exact hx
        · exact (FundingOrder.largestFirst_perm order b.holdings.cash).mem_iff.mpr
            (fund_from mid.1 _ _ a m mem)

theorem spend_from (h : Household J P (Fin N) Sec W Status Item Carry) (order : FundingOrder (Fin N))
    (due : ℕ) (method : FundingMethod) : DrawsFrom (· ∈ order.accounts) (h.spend order due method).2.1 :=
  fundBy_from h.books method order due

theorem spendFrom_from (h : Household J P (Fin N) Sec W Status Item Carry) (order : FundingOrder (Fin N))
    (floor : Fin N → ℕ) (sources : List (Fin N)) (due : ℕ) (method : FundingMethod) :
    DrawsFrom (· ∈ order.accounts) (h.spendFrom order floor sources due method).2.1 := by
  refine DrawsFrom.append (fun a m mem => ?_) (spend_from _ order _ method)
  have := fundAbove_from h.books floor _ due a m mem
  exact (List.mem_filter.mp this).2 |> of_decide_eq_true

omit [DecidableEq J] in
/-- What a history's withdrawals pay is paid from the accounts they draw on. -/
theorem drawn_from (h : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ) (date : Date)
    {S : Fin N → Prop} (ops : List (Books.Op J P (Fin N) Sec)) (from_ : DrawsFrom S ops) :
    ∀ x ∈ h.drawn price date ops, S x.account := by
  intro x mem
  obtain ⟨op, opm, mem⟩ := List.mem_flatMap.mp mem
  cases op with
  | withdraw account amount =>
    obtain ⟨owner, -, rfl⟩ := List.mem_map.mp mem
    exact from_ account amount opm
  | _ => simp at mem

/-- What a tax payment records is paid from the funding order's accounts. -/
theorem payTaxesFrom_from (order : FundingOrder (Fin N)) (quote : Date → Sec → ℕ)
    (floor : Fin N → ℕ) (sources : List (Fin N)) :
    ∀ (dues : List (TaxDue J)) (h : Household J P (Fin N) Sec W Status Item Carry),
      ∀ x ∈ (h.payTaxesFrom order quote floor sources dues).2.2.1, x.account ∈ order.accounts
  | [], h => by simp [Household.payTaxesFrom]
  | d :: rest, h => by
    intro x mem
    simp only [Household.payTaxesFrom] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact drawn_from h _ _ _ (spendFrom_from h order floor sources _ .ordered) x mem
    · exact payTaxesFrom_from order quote floor sources rest _ x mem

omit [DecidableEq J] in
theorem giftFrom_not_drawn (h : Household J P (Fin N) Sec W Status Item Carry) (date : Date)
    (account : Fin N) (amount : ℕ) : ∀ x ∈ h.giftFrom date account amount, isDrawn x = false := by
  intro x mem
  unfold Household.giftFrom at mem
  split at mem
  · simp at mem
  · obtain ⟨owner, -, rfl⟩ := List.mem_map.mp mem
    rfl

omit [DecidableEq J] in
theorem cashGifts_not_drawn (h : Household J P (Fin N) Sec W Status Item Carry) (date : Date) :
    ∀ (ops : List (Books.Op J P (Fin N) Sec)) (essentials requested : ℕ),
      ∀ x ∈ h.cashGifts date essentials requested ops, isDrawn x = false := by
  intro ops
  induction ops with
  | nil => intro _ _ x mem; simp [Household.cashGifts] at mem
  | cons op rest ih =>
    intro essentials requested x mem
    cases op <;> simp only [Household.cashGifts] at mem <;> first
      | exact ih _ _ x mem
      | (rcases List.mem_append.mp mem with mem | mem
         · exact giftFrom_not_drawn h date _ _ x mem
         · exact ih _ _ x mem)

/-- **The month's records up to the spending, as a year's figure of withdrawals.** What `step` records
of the receipt is no withdrawal, and its tax payment and spending draw on the funding order's accounts:
a reading of nothing of a withdrawal from those accounts reads nothing of the month's records. -/
theorem month_drawn (read : Payment P (Fin N) Item → ℕ) (year : TaxYear) (person : P)
    (h g : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) (order : FundingOrder (Fin N)) (quote : Date → Sec → ℕ)
    (floor : Fin N → ℕ) (sources : List (Fin N)) (dues : List (TaxDue J)) (price : Sec → ℕ) (day : Date)
    (essentials gift due : ℕ) (method : FundingMethod) (before : List (Payment P (Fin N) Item))
    (zero : ∀ x : Payment P (Fin N) Item, x.account ∈ order.accounts → isDrawn x = true → read x = 0) :
    let ops := ((g.payTaxesFrom order quote floor sources dues).1.spendFrom order floor sources due method).2.1
    drawnFigure read year person
        (before ++ ((h.receive pays payouts).2.2.1 ++ (g.payTaxesFrom order quote floor sources dues).2.2.1 ++
          (g.payTaxesFrom order quote floor sources dues).1.drawn price day ops ++
          (g.payTaxesFrom order quote floor sources dues).1.cashGifts day essentials gift ops)) =
      drawnFigure read year person before := by
  intro ops
  have t := drawnFigure_none read year person (g.payTaxesFrom order quote floor sources dues).2.2.1
    fun x mem => zero x (payTaxesFrom_from order quote floor sources dues g x mem)
  have d := drawnFigure_none read year person ((g.payTaxesFrom order quote floor sources dues).1.drawn price day ops)
    fun x mem => zero x (drawn_from _ price day ops (spendFrom_from _ order floor sources due method) x mem)
  have c := drawnFigure_none read year person
    ((g.payTaxesFrom order quote floor sources dues).1.cashGifts day essentials gift ops)
    fun (x : Payment P (Fin N) Item) mem d => by
      simp [cashGifts_not_drawn _ day ops essentials gift x mem] at d
  simp only [drawnFigure_append, drawnFigure_receive]
  omega

omit [DecidableEq J] in
/-- The cash correspondence reads only the books and what is owed: a household with the same books and
the same owed corresponds as well, whatever its records. -/
theorem cashCorr_records {X : Fin N} {held : Fin N → Fin 2 → Sec} {c : books.ledger.Cash}
    {h h' : Household J P (Fin N) Sec W Status Item Carry} {dues : List (TaxDue J)}
    (corr : CashCorr X held c h dues) (books : h'.books = h.books) (owed : h'.owed = h.owed) :
    CashCorr X held c h' dues := by
  refine ⟨corr.accounts, fun a => ?_, fun a ne k => ?_, corr.bill, ?_, ?_⟩
  · rw [books]; exact corr.cash a
  · have := corr.units a ne k
    unfold blockShares at this ⊢
    rw [books]; exact this
  · rw [owed]; exact corr.overdue
  · rw [owed]; exact corr.carried_first

/-! ## 3. The receipt, from the pays themselves -/

/-- Deposits into one account are never refused; they add their total to its cash and leave every other
account's. -/
theorem run_deposits_into (X : Fin N) : ∀ (amounts : List ℕ) (b : Books J P (Fin N) Sec W),
    ∃ after, b.run (amounts.map (Books.Op.deposit X)) = some (after, 0) ∧
      ∀ j, after.holdings.cash j = b.holdings.cash j + if j = X then amounts.sum else 0
  | [], b => ⟨b, rfl, fun j => by simp⟩
  | n :: rest, b => by
    obtain ⟨after, ran, cash⟩ := run_deposits_into X rest (b.deposit X n)
    refine ⟨after, by simp [Books.run, Books.step, ran, Change.zero_add'], fun j => ?_⟩
    rw [cash j]
    by_cases e : j = X
    · subst e
      have here : (b.deposit j n).holdings.cash j = b.holdings.cash j + n := by
        simp [Books.deposit, Holdings.deposit]
      rw [here]
      simp only [↓reduceIte, List.sum_cons]
      omega
    · have there : (b.deposit X n).holdings.cash j = b.holdings.cash j := by
        simp [Books.deposit, Holdings.deposit, e]
      rw [there]
      simp [e]

/-- **The receipt of pays paid into the taxable account.** When every pay of the month is paid into the
account `X` and defers nothing, and no security pays out, receiving them deposits in `X` what they pay
less what is withheld from them and changes no other account's cash; and `X` is an account the income
was deposited into. These are the two facts the payment's tie asks of the receipt (`hrec`, `hsrc`), with
the ledger's income the total deposited. -/
theorem receive_into (h : Household J P (Fin N) Sec W Status Item Carry) (X : Fin N)
    (pays : List (Pay J P (Fin N) Item)) (paid : pays ≠ [])
    (into : ∀ p ∈ pays, p.account = X ∧ p.deferral = none) :
    X ∈ Household.sourcesOf (h.receive pays []).2.1 ∧
      ∀ j, (h.receive pays []).1.books.holdings.cash j = h.books.holdings.cash j +
        if j = X then (pays.map fun p => p.amount - (p.withheld.map (·.2)).sum).sum else 0 := by
  have shape : ∀ ps : List (Pay J P (Fin N) Item), (∀ p ∈ ps, p.account = X ∧ p.deferral = none) →
      ps.flatMap (Pay.deposits (Security := Sec)) =
        (ps.map fun p => p.amount - (p.withheld.map (·.2)).sum).map (Books.Op.deposit X) := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro each
      obtain ⟨account, deferral⟩ := each p List.mem_cons_self
      rw [List.flatMap_cons, ih fun q mem => each q (List.mem_cons_of_mem _ mem)]
      simp [Pay.deposits, account, deferral]
  have ops : (h.receive pays []).2.1 =
      (pays.map fun p => p.amount - (p.withheld.map (·.2)).sum).map (Books.Op.deposit X) := by
    rw [← shape pays into]
    simp [Household.receive]
  obtain ⟨after, ran, cash⟩ := run_deposits_into (J := J) (P := P) (Sec := Sec) (W := W) X
    (pays.map fun p => p.amount - (p.withheld.map (·.2)).sum) h.books
  have received : (h.receive pays []).1.books = after := by
    show ((h.books.run (h.receive pays []).2.1).map (·.1)).getD h.books = after
    rw [ops, ran]
    rfl
  refine ⟨?_, fun j => by rw [received]; exact cash j⟩
  rw [ops]
  obtain ⟨p, rest, rfl⟩ := List.exists_cons_of_ne_nil paid
  simp [Household.sourcesOf]

/-! ## 4. The inputs that correspond -/

/-- **One owner's month of pay and income, as the ledger is told it, is what the readings make of the
month's payments.** The ledger is told the owner's gross pay in US and in Canadian cents (`usd`, `cad`),
the income facts `f` and the month's rate `fx`; `paid` are the specification's payments of the month.

* `us`, `canadian`: what the pay adds to the owner's US total (the US pay and the Canadian pay in US
  cents) and to the Canadian total (the Canadian pay and the US pay in Canadian cents) is what the pay
  readings make of the month's payments to the owner.
* `parental`, `top_up`: the parental insurance and the top-up, in US cents, are the leave readings.
* `cpp`, `oas`, `social_security`, `governmental`: the benefits, in US cents, are the benefit readings. -/
structure OwnerIn (R : Readings J P (Fin N) Item) (year : TaxYear) (who : P) (usd cad : U64)
    (f : books.ledger.Facts) (fx : U64) (paid : List (Payment P (Fin N) Item)) : Prop where
  us : ∃ a, partV cad.val fx.val = some a ∧ usd.val + a = paidFigure (R.pay 0) year who paid
  canadian : ∃ b, convertV usd.val fx.val = some b ∧ cad.val + b = paidFigure (R.pay 1) year who paid
  parental : partV f.parental_ei_cad.val fx.val = some (paidFigure (R.leave 0) year who paid)
  top_up : partV f.top_up_cad.val fx.val = some (paidFigure (R.leave 1) year who paid)
  cpp : partV f.cpp_cad.val fx.val = some (paidFigure (R.benefit 0) year who paid)
  oas : partV f.oas_cad.val fx.val = some (paidFigure (R.benefit 1) year who paid)
  social_security : f.social_security_usd.val = paidFigure (R.benefit 2) year who paid
  governmental : f.governmental_usd.val = paidFigure (R.benefit 3) year who paid

/-- **The year's figures fit the ledger's 64 bits**: each figure of the payments `paid` and of the
amounts withheld `withheld`, as the readings read them, is within the range; for what was withheld,
each owner's withholding toward the two countries added up is, and so is the two owners' withholding
toward each country. -/
structure FiguresFit (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (paid : List (Payment P (Fin N) Item)) (withheld : List (Withheld J P)) : Prop where
  pay : ∀ i k : Fin 2, paidFigure (R.pay k) year (person i) paid ≤ top
  leave : ∀ i k : Fin 2, paidFigure (R.leave k) year (person i) paid ≤ top
  benefits : ∀ (i : Fin 2) (k : Fin 4),
    paidFigure (R.benefit k) year (person i) paid + drawnFigure (R.drawn k) year (person i) paid ≤ top
  credit : ∀ i : Fin 2, withheldFigure (R.withheld 0) year (person i) withheld +
    withheldFigure (R.withheld 1) year (person i) withheld ≤ top
  toward : ∀ k : Fin 2, withheldFigure (R.withheld k) year (person 0) withheld +
    withheldFigure (R.withheld k) year (person 1) withheld ≤ top

/-! ## 5. The three steps as one unit -/

/-- **The household after the month's receipt, first tax payment and spending**: `h` after `receive`,
`payTaxesFrom` and `spendFrom`, owing what the tax payments left unpaid (each due again on `next`), with
the records `step` keeps of this part of the month: the payments received, those of the tax payments and
of the spending drawn from the accounts, the gift's records (`gift` asked, on `day`); what the pays
withheld; and the tax payments. -/
def afterPayment (h : Household J P (Fin N) Sec W Status Item Carry) (pays : List (Pay J P (Fin N) Item))
    (payouts : List (Payout Sec Item)) (specOrder : FundingOrder (Fin N)) (priced : Date → Sec → ℕ)
    (dues : List (TaxDue J)) (E F : ℕ) (next day : Date) (gift : ℕ) :
    Household J P (Fin N) Sec W Status Item Carry :=
  let inc := (h.receive pays payouts).1
  let sources := Household.sourcesOf (h.receive pays payouts).2.1
  let first := inc.payTaxesFrom specOrder priced h.books.holdings.cash sources dues
  let spent := first.1.spendFrom specOrder h.books.holdings.cash sources (E + F)
  { spent.1 with
    owed := first.2.2.2.filterMap (TaxPaid.left next)
    paid := h.paid ++ ((h.receive pays payouts).2.2.1 ++ first.2.2.1 ++
      first.1.drawn (priced day) day spent.2.1 ++ first.1.cashGifts day E gift spent.2.1)
    withheld := h.withheld ++ (h.receive pays payouts).2.2.2
    taxPaid := h.taxPaid ++ first.2.2.2 }

end Merrillfront.Simulator.Ledger.TieIncome
