module

public import Merrillfront.Simulator.Ledger.TiePayOne
public import Merrillfront.Simulator.Tax.Wages

/-!
# The month's pay and income with the payment, against the specification

The ledger takes a month's pay and income in three steps. `record_pay` adds each owner's gross pay to
the year's pay totals and `record_income` adds what was withheld, the leave pay and the benefits to the
year's figures; neither moves cash. Then `pay` is handed the income as one amount, banks it in the
taxable account and pays the bill and the spending from it. The specification does it in one place:
`receive` deposits each pay, less what is withheld from it, in its account, and `step` keeps a record of
each payment and of each amount withheld; the tax and the spending are then paid from that income first
(`payTaxesFrom`, `spendFrom`).

`income_slice` ties the three steps, as one unit (`recordThenPay`), to `receive` followed by the first
tax payment and the spending: from a ledger whose cash and whose figures stand for the household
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

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.TieLedger Merrillfront.Simulator.Ledger.Tie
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

theorem factsRun_first {w l00 l01 l10 l11 b00 b01 b02 b03 b10 b11 b12 b13 wu wc pe tc cp op ss gv fx c p t
    cpp opp : ℕ}
    (hc : Year.credit wu wc fx = some c) (hp : partV pe fx = some p) (ht : partV tc fx = some t)
    (hcp : partV cp fx = some cpp) (hop : partV op fx = some opp)
    (fw : w + c ≤ top) (f1 : l00 + p ≤ top) (f2 : l01 + t ≤ top) (f3 : b00 + cpp ≤ top)
    (f4 : b01 + opp ≤ top) (f5 : b02 + ss ≤ top) (f6 : b03 + gv ≤ top) :
    factsRun ⟨w, [[l00, l01], [l10, l11]], [[b00, b01, b02, b03], [b10, b11, b12, b13]]⟩ 0#usize
        wu wc pe tc cp op ss gv fx =
      (true, ⟨w + c, [[l00 + p, l01 + t], [l10, l11]],
        [[b00 + cpp, b01 + opp, b02 + ss, b03 + gv], [b10, b11, b12, b13]]⟩) := by
  simp [factsRun, post, sumV, hc, hp, ht, hcp, hop, fw, f1, f2, f3, f4, f5, f6]

theorem factsRun_second {w l00 l01 l10 l11 b00 b01 b02 b03 b10 b11 b12 b13 wu wc pe tc cp op ss gv fx c p t
    cpp opp : ℕ}
    (hc : Year.credit wu wc fx = some c) (hp : partV pe fx = some p) (ht : partV tc fx = some t)
    (hcp : partV cp fx = some cpp) (hop : partV op fx = some opp)
    (fw : w + c ≤ top) (f1 : l10 + p ≤ top) (f2 : l11 + t ≤ top) (f3 : b10 + cpp ≤ top)
    (f4 : b11 + opp ≤ top) (f5 : b12 + ss ≤ top) (f6 : b13 + gv ≤ top) :
    factsRun ⟨w, [[l00, l01], [l10, l11]], [[b00, b01, b02, b03], [b10, b11, b12, b13]]⟩ 1#usize
        wu wc pe tc cp op ss gv fx =
      (true, ⟨w + c, [[l00, l01], [l10 + p, l11 + t]],
        [[b00, b01, b02, b03], [b10 + cpp, b11 + opp, b12 + ss, b13 + gv]]⟩) := by
  simp [factsRun, post, sumV, hc, hp, ht, hcp, hop, fw, f1, f2, f3, f4, f5, f6]

/-- **A month's income facts recorded.** When each owner's amounts convert and the year's figures with
them fit, the record goes through: it returns each owner's credit (the US withholding and the Canadian
withholding in US cents), the year's withholding grows by both, and each owner's leave and benefit
figures grow by the month's. `leave i k` and `ben i k` name what owner `i`'s figure `k` grows by. -/
theorem record_income_adds (annual : books.ledger.Annual) (f0 f1 : books.ledger.Facts) (fx : U64)
    (leave : Fin 2 → Fin 2 → ℕ) (ben : Fin 2 → Fin 4 → ℕ) (w0 w1 : ℕ)
    (hw0 : Year.credit f0.withheld_usd.val f0.withheld_cad.val fx.val = some w0)
    (hw1 : Year.credit f1.withheld_usd.val f1.withheld_cad.val fx.val = some w1)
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
    (fitw : annual.withheld.val + (w0 + w1) ≤ top)
    (fitl : ∀ i k : Fin 2, figureAt annual.leave i.val k.val + leave i k ≤ top)
    (fitb : ∀ (i : Fin 2) (k : Fin 4), figureAt annual.benefits i.val k.val + ben i k ≤ top) :
    books.ledger.record_income annual (Array.make 2#usize [f0, f1]) fx ⦃ p =>
      (∃ c : Array U64 2#usize, p.1 = .Ok c ∧ c.val.map (·.val) = [w0, w1]) ∧
        p.2.withheld.val = annual.withheld.val + (w0 + w1) ∧
        (∀ i k : Fin 2, figureAt p.2.leave i.val k.val = figureAt annual.leave i.val k.val + leave i k) ∧
        (∀ (i : Fin 2) (k : Fin 4),
          figureAt p.2.benefits i.val k.val = figureAt annual.benefits i.val k.val + ben i k) ⦄ := by
  obtain ⟨x0, x1, hl⟩ : ∃ x0 x1, annual.leave.val = [x0, x1] := List.length_eq_two.mp (by simp)
  obtain ⟨l00, l01, hx0⟩ := Year.row2 x0
  obtain ⟨l10, l11, hx1⟩ := Year.row2 x1
  obtain ⟨y0, y1, hb⟩ : ∃ y0 y1, annual.benefits.val = [y0, y1] := List.length_eq_two.mp (by simp)
  obtain ⟨b00, b01, b02, b03, hy0⟩ := list4 y0.val (by simp)
  obtain ⟨b10, b11, b12, b13, hy1⟩ := list4 y1.val (by simp)
  have lrows : rowsOf annual.leave = [[l00.val, l01.val], [l10.val, l11.val]] := by
    simp [rowsOf, hl, hx0, hx1]
  have brows : rowsOf annual.benefits =
      [[b00.val, b01.val, b02.val, b03.val], [b10.val, b11.val, b12.val, b13.val]] := by
    simp [rowsOf, hb, hy0, hy1]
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
  simp [figureAt, lrows] at L00 L01 L10 L11
  simp [figureAt, brows] at B00 B01 B02 B03 B10 B11 B12 B13
  have r0 : factsRun ⟨annual.withheld.val, [[l00.val, l01.val], [l10.val, l11.val]],
        [[b00.val, b01.val, b02.val, b03.val], [b10.val, b11.val, b12.val, b13.val]]⟩ 0#usize
        f0.withheld_usd.val f0.withheld_cad.val f0.parental_ei_cad.val f0.top_up_cad.val f0.cpp_cad.val
        f0.oas_cad.val f0.social_security_usd.val f0.governmental_usd.val fx.val =
      (true, ⟨annual.withheld.val + w0, [[l00.val + leave 0 0, l01.val + leave 0 1], [l10.val, l11.val]],
        [[b00.val + ben 0 0, b01.val + ben 0 1, b02.val + f0.social_security_usd.val,
          b03.val + f0.governmental_usd.val], [b10.val, b11.val, b12.val, b13.val]]⟩) :=
    factsRun_first hw0 pe0 tc0 cp0 oa0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have r1 : factsRun ⟨annual.withheld.val + w0,
        [[l00.val + leave 0 0, l01.val + leave 0 1], [l10.val, l11.val]],
        [[b00.val + ben 0 0, b01.val + ben 0 1, b02.val + f0.social_security_usd.val,
          b03.val + f0.governmental_usd.val], [b10.val, b11.val, b12.val, b13.val]]⟩ 1#usize
        f1.withheld_usd.val f1.withheld_cad.val f1.parental_ei_cad.val f1.top_up_cad.val f1.cpp_cad.val
        f1.oas_cad.val f1.social_security_usd.val f1.governmental_usd.val fx.val =
      (true, ⟨annual.withheld.val + w0 + w1,
        [[l00.val + leave 0 0, l01.val + leave 0 1], [l10.val + leave 1 0, l11.val + leave 1 1]],
        [[b00.val + ben 0 0, b01.val + ben 0 1, b02.val + f0.social_security_usd.val,
          b03.val + f0.governmental_usd.val],
          [b10.val + ben 1 0, b11.val + ben 1 1, b12.val + f1.social_security_usd.val,
            b13.val + f1.governmental_usd.val]]⟩) :=
    factsRun_second hw1 pe1 tc1 cp1 oa1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have run : incomeRun ⟨annual.withheld.val, rowsOf annual.leave, rowsOf annual.benefits⟩ f0 f1 fx =
      (true, ⟨annual.withheld.val + w0 + w1,
        [[l00.val + leave 0 0, l01.val + leave 0 1], [l10.val + leave 1 0, l11.val + leave 1 1]],
        [[b00.val + ben 0 0, b01.val + ben 0 1, b02.val + f0.social_security_usd.val,
          b03.val + f0.governmental_usd.val],
          [b10.val + ben 1 0, b11.val + ben 1 1, b12.val + f1.social_security_usd.val,
            b13.val + f1.governmental_usd.val]]⟩) := by
    rw [lrows, brows]
    simp only [incomeRun, runFacts, r0, r1, ite_true]
  apply WP.spec_mono (record_income_spec annual _ f0 f1 (by simp) fx)
  rintro ⟨r, annual'⟩ ⟨hcred, hw, hlv, hbn⟩
  simp only [run, ite_true] at hcred hw hlv hbn
  obtain ⟨c, hc, hcv⟩ := hcred
  refine ⟨⟨c, hc, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := Year.row2 c
    rw [hab, hw0, hw1] at hcv
    rw [hab]
    simpa using hcv
  · rw [hw]; omega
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

omit [DecidableEq J] [DecidableEq P] in
theorem withheldFigure_append (read : Withheld J P → ℕ) (year : TaxYear) (a b : List (Withheld J P)) :
    withheldFigure read year (a ++ b) = withheldFigure read year a + withheldFigure read year b := by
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

omit [DecidableEq J] in
/-- The cash correspondence reads only the books and what is owed: a household with the same books and
the same owed corresponds as well, whatever its records. -/
theorem cashCorr_records {X : Fin N} {sleeve : Fin 2 → Sec} {c : books.ledger.Cash}
    {h h' : Household J P (Fin N) Sec W Status Item Carry} {dues : List (TaxDue J)}
    (corr : CashCorr X sleeve c h dues) (books : h'.books = h.books) (owed : h'.owed = h.owed) :
    CashCorr X sleeve c h' dues := by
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
amounts withheld `withheld`, as the readings read them, is within the range. -/
structure FiguresFit (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (paid : List (Payment P (Fin N) Item)) (withheld : List (Withheld J P)) : Prop where
  pay : ∀ i k : Fin 2, paidFigure (R.pay k) year (person i) paid ≤ top
  leave : ∀ i k : Fin 2, paidFigure (R.leave k) year (person i) paid ≤ top
  benefits : ∀ (i : Fin 2) (k : Fin 4), paidFigure (R.benefit k) year (person i) paid ≤ top
  withheld : withheldFigure R.withheld year withheld ≤ top

/-! ## 5. The three steps as one unit -/

/-- **The month's pay and income recorded, then the payment**, in the month's order. The two records
move no cash and the payment is handed the income; a record that is refused stops the month, as in the
model book. Gives the pay totals, the credits the income record returns, and what the payment
returns. -/
def recordThenPay {L : Type} (I : books.postings.Lots L) (cash : books.ledger.Cash) (who : books.ledger.Who)
    (pay : books.ledger.Pay) (annual : books.ledger.Annual) (lots : L) (taxable month : Usize)
    (income : I64) (asked : Array U64 3#usize) (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool)
    (withhold : U64) (quote : Array U64 2#usize) (level : U64) (people : alloc.vec.Vec (Option Usize))
    (fee_rate : U64) (cents : Array (Array U64 2#usize) 2#usize) (facts : Array books.ledger.Facts 2#usize)
    (fx : U64) :
    Result (books.ledger.Pay × Array U64 2#usize ×
      (core.result.Result books.ledger.Payment books.ledger.Failure × books.ledger.Cash × books.ledger.Who ×
        books.ledger.Annual × L)) := do
  let (r, pay') ← books.ledger.record_pay pay cents fx
  match r with
  | core.result.Result.Err _ => Result.fail Error.panic
  | core.result.Result.Ok _ =>
    let (c, annual') ← books.ledger.record_income annual facts fx
    match c with
    | core.result.Result.Err _ => Result.fail Error.panic
    | core.result.Result.Ok credits =>
      let p ← books.ledger.pay I cash who annual' lots taxable month income asked order pretax withhold quote
        level people fee_rate
      Result.ok (pay', credits, p)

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

/-- **The month's income recorded and the payment made, tied to the specification's receipt, first tax
payment and spending.** The ledger's cash stands for the household `h` with the dues `dues` (`CashCorr`)
and its pay and income figures for `h`'s records of the year (`FigureCorr`). The ledger is told each
owner's pay (`u0`, `c0`; `u1`, `c1`), the income facts (`f0`, `f1`), the rate `fx` and the income to
bank, and the specification the pays `pays`; they correspond: the receipt deposits the ledger's income in
the taxable account (`hrec`), and each owner's amounts are what the readings make of the pays (`in0`,
`in1`, `inw`). Then the two records and the payment return, and:

* everything `TiePayOne.pay_slice` says of the payment holds: the lots, no fee, what was paid of the
  essentials and of the flexible spending, what is unfunded;
* the ledger's cash after stands for the household after;
* the ledger's figures after are the figures of the household after: the month's pays are in each
  owner's totals and the month's withholding in the year's;
* the credits the income record returns are each owner's withholding in US cents.

The household after is `afterPayment`: `h` after `receive`, `payTaxesFrom` and `spendFrom`, owing what
the tax payments left unpaid, with the records `step` keeps of this part of the month. -/
theorem income_slice {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop}
    (hc : LotsContract I U LInv) (X : Fin N) (sleeve : Fin 2 → Sec)
    (cash : books.ledger.Cash) (who : books.ledger.Who) (pay : books.ledger.Pay)
    (annual : books.ledger.Annual) (lots : L) (hI : LInv lots) (taxable month : Usize)
    (income : I64) (asked : Array U64 3#usize) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool) (withhold : U64) (quote : Array U64 2#usize) (level : U64)
    (people : alloc.vec.Vec (Option Usize)) (fee_rate : U64)
    (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64)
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
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item)
    (fig : FigureCorr person year R pay annual h)
    (pays : List (Pay J P (Fin N) Item)) (payouts : List (Payout Sec Item))
    (specOrder : FundingOrder (Fin N)) (priced : Date → Sec → ℕ) (E F : ℕ) (next day : Date) (gift : ℕ)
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
      specOrder.accounts.map Fin.val = order.val.map (·.val))
    (in0 : OwnerIn R year (person 0) u0 c0 f0 fx (pays.map Pay.payment))
    (in1 : OwnerIn R year (person 1) u1 c1 f1 fx (pays.map Pay.payment))
    (inw : ∃ w0 w1, Year.credit f0.withheld_usd.val f0.withheld_cad.val fx.val = some w0 ∧
      Year.credit f1.withheld_usd.val f1.withheld_cad.val fx.val = some w1 ∧
      w0 + w1 = withheldFigure R.withheld year (pays.flatMap Pay.withholdings))
    (fits : FiguresFit person year R (h.paid ++ pays.map Pay.payment)
      (h.withheld ++ pays.flatMap Pay.withholdings)) :
    let inc := (h.receive pays payouts).1
    let sources := Household.sourcesOf (h.receive pays payouts).2.1
    let first := inc.payTaxesFrom specOrder priced h.books.holdings.cash sources dues
    let spent := first.1.spendFrom specOrder h.books.holdings.cash sources (E + F)
    let after := afterPayment h pays payouts specOrder priced dues E F next day gift
    recordThenPay I cash who pay annual lots taxable month income asked order pretax withhold quote
        level people fee_rate
        (Array.make 2#usize [Array.make 2#usize [u0, c0], Array.make 2#usize [u1, c1]])
        (Array.make 2#usize [f0, f1]) fx ⦃ q =>
      ∃ paid, q.2.2.1 = .Ok paid ∧ LInv q.2.2.2.2.2.2 ∧ (∀ s, s < 2 → U q.2.2.2.2.2.2 s = U lots s) ∧
        paid.fee.val = 0 ∧ paid.extra.val = 0 ∧
        paid.essential.val = min E (E + F - spent.2.2) ∧
        paid.flexible.val = E + F - spent.2.2 - min E (E + F - spent.2.2) ∧
        paid.unfunded.val = (first.2.2.2.map (·.spent.unpaid)).sum -
          olderV cash.bill.val cash.overdue.val (first.2.2.2.map (·.spent.unpaid)).sum ∧
        CashCorr X sleeve q.2.2.2.1 after (first.2.2.2.filterMap (TaxPaid.left next)) ∧
        FigureCorr person year R q.1 q.2.2.2.2.2.1 after ∧
        ∃ w0 w1 : U64, q.2.1.val = [w0, w1] ∧
          Year.credit f0.withheld_usd.val f0.withheld_cad.val fx.val = some w0.val ∧
          Year.credit f1.withheld_usd.val f1.withheld_cad.val fx.val = some w1.val ⦄ := by
  intro inc sources first spent after
  obtain ⟨w0, w1, hw0, hw1, hw⟩ := inw
  have fitPay : ∀ i k : Fin 2, figureAt pay.total i.val k.val +
      paidFigure (R.pay k) year (person i) (pays.map Pay.payment) ≤ top := fun i k => by
    rw [fig.pay i k, ← paidFigure_append]
    exact fits.pay i k
  have fitLeave : ∀ i k : Fin 2, figureAt annual.leave i.val k.val +
      paidFigure (R.leave k) year (person i) (pays.map Pay.payment) ≤ top := fun i k => by
    rw [fig.leave i k, ← paidFigure_append]
    exact fits.leave i k
  have fitBen : ∀ (i : Fin 2) (k : Fin 4), figureAt annual.benefits i.val k.val +
      paidFigure (R.benefit k) year (person i) (pays.map Pay.payment) ≤ top := fun i k => by
    rw [fig.benefits i k, ← paidFigure_append]
    exact fits.benefits i k
  have fitW : annual.withheld.val + (w0 + w1) ≤ top := by
    rw [fig.withheld, hw, ← withheldFigure_append]
    exact fits.withheld
  unfold recordThenPay
  apply WP.spec_bind (record_pay_adds pay u0 c0 u1 c1 fx
    (fun i k => paidFigure (R.pay k) year (person i) (pays.map Pay.payment))
    in0.us in0.canadian in1.us in1.canadian fitPay)
  rintro ⟨r, pay'⟩ ⟨hr, hpay⟩
  simp only at hr hpay
  subst hr
  apply WP.spec_bind (record_income_adds annual f0 f1 fx
    (fun i k => paidFigure (R.leave k) year (person i) (pays.map Pay.payment))
    (fun i k => paidFigure (R.benefit k) year (person i) (pays.map Pay.payment)) w0 w1 hw0 hw1
    in0.parental in0.top_up in0.cpp in0.oas in0.social_security in0.governmental
    in1.parental in1.top_up in1.cpp in1.oas in1.social_security in1.governmental fitW fitLeave fitBen)
  rintro ⟨c, annual'⟩ ⟨⟨credits, hcr, hcv⟩, hwa, hla, hba⟩
  simp only at hcr hwa hla hba
  subst hcr
  apply WP.spec_bind (TiePayOne.pay_slice I U hc X sleeve cash who annual' lots hI taxable month income asked
    order pretax withhold quote level people fee_rate htax hord hpre hpe hq hav h dues corr nonneg pays
    payouts specOrder priced E F next hX hXo hasked hsrc hI0 hrec hfit hnp hnone hperm hlink)
  rintro p ⟨paid, hp1, hLI, hlu, hfee, hext, hess, hflex, hunf, hcorr, hwp, hlp, hbp⟩
  apply (WP.spec_ok _).mpr
  refine ⟨paid, hp1, hLI, hlu, hfee, hext, hess, hflex, hunf, cashCorr_records hcorr rfl rfl, ?_, ?_⟩
  · refine ⟨fun i k => ?_, fun i k => ?_, fun i k => ?_, ?_⟩
    · rw [hpay i k, fig.pay i k]
      exact (month_figure (R.pay k) year (person i) h inc pays payouts specOrder priced
        h.books.holdings.cash sources dues (priced day) day E gift spent.2.1 h.paid).symm
    · have same : figureAt p.2.2.2.1.leave i.val k.val = figureAt annual'.leave i.val k.val := by
        unfold figureAt; rw [hlp]
      rw [same, hla i k, fig.leave i k]
      exact (month_figure (R.leave k) year (person i) h inc pays payouts specOrder priced
        h.books.holdings.cash sources dues (priced day) day E gift spent.2.1 h.paid).symm
    · have same : figureAt p.2.2.2.1.benefits i.val k.val = figureAt annual'.benefits i.val k.val := by
        unfold figureAt; rw [hbp]
      rw [same, hba i k, fig.benefits i k]
      exact (month_figure (R.benefit k) year (person i) h inc pays payouts specOrder priced
        h.books.holdings.cash sources dues (priced day) day E gift spent.2.1 h.paid).symm
    · show p.2.2.2.1.withheld.val = withheldFigure R.withheld year (h.withheld ++ pays.flatMap Pay.withholdings)
      rw [hwp, hwa, fig.withheld, hw, withheldFigure_append]
  · obtain ⟨a, b, hab⟩ := Year.row2 credits
    rw [hab] at hcv
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hcv
    exact ⟨a, b, hab, by rw [hcv.1]; exact hw0, by rw [hcv.2]; exact hw1⟩

end Merrillfront.Simulator.Ledger.TieIncome
