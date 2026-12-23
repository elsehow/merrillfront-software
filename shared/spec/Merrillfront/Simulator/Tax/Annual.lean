module

public import Merrillfront.Simulator.Tax.Wages
public import Merrillfront.Law.Engine.Proof

/-!
# From monthly reports to the annual balance

A payment is recorded gross. The ledger receives the net deposit. Withholding
is an advance on the annual bill, even if the return implies a refund.
The tax attributable to sales is useful for comparisons but is already in
the return. All amounts here are signed or unsigned cents in a common unit.
-/

@[expose] public section

namespace Merrillfront.Annual

open Law

variable {J P A : Type}

/-- All payments to this person in this year, including those reported
before the projection began. Keep the date, plan and tax character intact. -/
theorem payments [DecidableEq P] (year : TaxYear) (person : P) (opening : List (Payment P A Item))
    (months : List (Reported J P A Item)) :
    Returns.paidTo year (opening ++ months.flatMap (·.paid)) person =
      Returns.paidTo year opening person ++
        months.flatMap (fun m => Returns.paidTo year m.paid person) := by
  induction months generalizing opening with
  | nil => simp
  | cons m ms ih =>
    rw [List.flatMap_cons, ← List.append_assoc, ih]
    simp [Returns.paidTo]

/-- A new gross payment enters its recipient's return once, independently
of how much the payer withholds. -/
theorem report [DecidableEq P] (year : TaxYear) (person : P) (paid : List (Payment P A Item))
    (pay : Pay J P A Item) :
    Returns.paidTo year (paid ++ [pay.payment]) person =
      Returns.paidTo year paid person ++
        if pay.person = person ∧ pay.date.taxYear = year then [pay.payment] else [] := by
  by_cases h : pay.person = person ∧ pay.date.taxYear = year <;>
    simp [Returns.paidTo, Pay.payment, h]

/-- Reports at a branch share their past. Earlier prepayments are credited
exactly once, including when a projection ends before December. -/
theorem advances [DecidableEq J] (j : J) (year : TaxYear) (opening : List (Withheld J P))
    (months : List (Reported J P A Item)) :
    Withheld.toward (opening ++ months.flatMap (·.withheld)) j year =
      Withheld.toward opening j year +
        (months.map fun m => Withheld.toward m.withheld j year).sum := by
  induction months generalizing opening with
  | nil => simp
  | cons m ms ih =>
    rw [List.flatMap_cons, ← List.append_assoc, ih]
    simp [Withheld.toward, Nat.add_assoc]

/-- US and Canadian returns already include the tax on sales. -/
def liability (r : Returns P A) : ℤ :=
  (r.due : ℤ) - r.refund

/-- The month's closing entry. A negative balance is a receivable. -/
def balance (r : Returns P A) (prepaid : ℕ) : ℤ :=
  liability r - prepaid

/-- Reporting the effect of sales separately cannot change the payment due.
This also covers a loss that reduces the rest of the year's tax. -/
theorem with_sales (actual withoutSales : Returns P A) (prepaid : ℕ) :
    balance withoutSales prepaid + (liability actual - liability withoutSales) =
      balance actual prepaid := by
  unfold balance
  omega

/-- A single signed settlement removes the effect of withholding on the
year's total cost. When assets run out, keep the shortfall as debt. -/
theorem settle (r : Returns P A) (prepaid available : ℕ) :
    let due := (balance r prepaid).toNat
    let paid := min due available
    let debt := due - paid
    let refund := (-balance r prepaid).toNat
    (prepaid : ℤ) + paid + debt - refund = liability r := by
  unfold balance
  dsimp
  omega

/-- The extra shortfall at the horizon equals the unpaid part of the
new bill after older debts take priority. Neither a refund nor existing
arrears create a new missed payment. -/
theorem terminal_shortfall (arrears assets : ℕ) (bill : ℤ) :
    ((arrears : ℤ) + bill - max arrears assets).toNat =
      bill.toNat - (assets - arrears) := by
  omega

/-- After withdrawals and receipts, deposits less the balance equal the
reported gross draws, income and payouts less tax. This is the change in
spendable cash, including deferrals deposited to plans. Other prepayments
are accounted for outside these two steps. -/
theorem after_tax {S C : Type} [DecidableEq J] [DecidableEq P]
    [DecidableEq A] [DecidableEq S] [FinEnum A]
    (h : Household J P A S Wrapper Status Item C)
    (price : S → ℕ) (day : Date) (draws : List (Withdrawal J A))
    (pays : List (Pay J P A Item)) (payouts : List (Payout S Item))
    (r : Returns P A) (earlier : ℕ) :
    let w := h.withdraw price day draws
    let x := w.1.receive pays payouts
    let deposits := ((w.2.1 ++ x.2.1).map Books.Op.deposited).sum
    let held := ((w.2.2.2.1 ++ x.2.2.2).map (·.amount)).sum
    let gross := (w.2.2.1.map (·.amount)).sum + (x.2.2.1.map Payment.paidIn).sum
    (deposits : ℤ) - balance r (earlier + held) - earlier = (gross : ℤ) - liability r := by
  have drawn := Household.withdraw_moved price day draws h
  have received := Household.receive_moved (h.withdraw price day draws).1 pays payouts
  simp only [List.map_append, List.sum_append, balance]
  have hw := drawn.2.1
  have hg := drawn.2.2.1
  have hi := received.2.1
  omega

section Engine

open Aeneas Aeneas.Std

variable [DecidableEq J] (usJ caJ : J) (e : Engine.Input)
    (months : List (Reported J (Fin e.people) ℕ Item))

/-- The opening includes any year-to-date income, sales and Canadian
withholding. Both countries read the same payments and their own gains.
Canadian instalment calculations use only that person's withholding. -/
def close : Engine.Input :=
  let gains := fun j p => months.flatMap fun m => m.realized j p
  { e with
    paid := (e.paid ++ months.flatMap (·.paid)).filter (·.date.taxYear = e.year)
    usGains := fun p => (e.usGains p ++ gains usJ p).filter (·.date.taxYear = e.year)
    canadaGains := fun p => (e.canadaGains p ++ gains caJ p).filter (·.date.taxYear = e.year)
    withheld := fun p => e.withheld p +
      Household.withheldToward caJ e.year (months.flatMap (·.withheld)) p }

/-- For inputs that encode the closing records within the common-unit
engine's bounds, the translated Rust returns exactly the tax on the opening
records and every monthly report. This is the ordinary assembly entry point.
The settlement lemmas above also apply to sale-adjusted returns. -/
theorem assessed (x : taxes.returns.Input)
    (encoded : Engine.taxImpl.input x = some (close usJ caJ e months))
    (small : (close usJ caJ e months).Small)
    (g : Given (Fin e.people) ℕ)
    (us : TaxTreatment e.year (Fin e.people) Wrapper Status US.Rates)
    (ca : TaxTreatment e.year (Fin e.people) Wrapper Status Canada.Rates)
    (law : (close usJ caJ e months).Describes g us ca) :
    Engine.taxImpl.run x ⦃ out =>
      ∃ result, Engine.taxImpl.output (close usJ caJ e months) out = some result ∧
        result.returns = Returns.of g us ca (e.paid ++ months.flatMap (·.paid))
          (fun p => e.usGains p ++ months.flatMap (fun m => m.realized usJ p))
          (fun p => e.canadaGains p ++ months.flatMap (fun m => m.realized caJ p))
          e.sales e.carried ∧ result.refund = result.returns.refund ∧
        result.carried = Engine.carriedOut result.returns (close usJ caJ e months).withheld ⦄ := by
  apply WP.spec_mono (Engine.taxImpl.meets x _ encoded small g us ca law)
  intro out ok
  refine ⟨_, ok, ?_, rfl, rfl⟩
  exact (Returns.returns_year g us ca _ _ _ _ _).symm

end Engine

end Merrillfront.Annual
