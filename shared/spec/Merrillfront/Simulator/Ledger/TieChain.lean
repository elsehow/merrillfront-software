module

public import Merrillfront.Simulator.Ledger.TieExamples

/-!
# A run that chains December, January and February

From the opening in December 2028 of `TieExamples` ($300 in the taxable account, an RRSP block), one
run of the ledger (`(evenRun 1#usize)`: its months counted from December, the year closing there), three
quiet months: December closes 2028, the ledger's engine finding no tax, the household's assessment of nothing
indexed (`cdec_for`, as `dec_for`); January runs from the state December left (`jan_for`); February runs
from the state January left and assesses 2028 (`cfeb_for`). What the months take of the states the months
before left is what `Inv` gives: among it, that the year before's close is the year's assessment, which
December's close gives and January keeps. The run is fed month by month to the tie, and ties from
February on (`chain_ran`).
-/

@[expose] public section


open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieExamples

open Merrillfront Merrillfront.Law Merrillfront.Cast Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.TieState
  Merrillfront.Simulator.Ledger.TieMonth Merrillfront.Simulator.Ledger.TieAny
  Merrillfront.Simulator.Ledger.Lots Merrillfront.HouseholdExamples Merrillfront.RustBooks
  Merrillfront.Simulator.Ledger.Year

/-- **January (month 1) and February (month 2) on the ledger's side**, on December's terms: a pay of $400, and
$400 of flexible spending asked. -/
abbrev evenRun (m : Usize) : Run Unit := monthOf 24347#u64 m noQuote none 400_00#i64

/-- January 2029. -/
def jan : Month := (Date.mk 2029 1 1).toMonth
/-- Ada's pay in January: $400 into the taxable account. -/
def janPay : Pay Country Person (Fin 2) Item :=
  { person := .ada, date := Date.mk 2029 1 1, account := 0, amount := 400_00, item := .wages false false }
/-- What comes from outside in January. -/
def janOut : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item :=
  { quote := fun _ _ => 0, events := [], pays := [janPay] }
/-- What the household does in January: $400 of flexible spending from the taxable account. -/
def janAction : Action Country (Fin 2) ℕ Unit :=
  { date := Date.mk 2029 1 15, flexible := 400_00, funding := ⟨[0], by simp⟩, refundTo := 0, feeFrom := 0,
    elections := () }

/-- The household after December. -/
noncomputable def h1 : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  (Merrillfront.step StepExamples.plans identical zeroAssess dec (StepExamples.law dec.taxYear)
    (StepExamples.law dec.taxYear.before) (house 300_00 0) decAction decOut).1

/-- Nothing is due in January: no year has been assessed, so the year before's last instalment is of
nothing. -/
theorem jan_dues : ((freshDues zeroAssess jan (StepExamples.law jan.taxYear) (StepExamples.law jan.taxYear.before)
    h1 janAction janOut).map (·.amount)).sum = 0 := by
  unfold h1
  decide +kernel

/-- January in the chained run, month 1. -/
def janArgs : Args Country Person ℕ Wrapper Status Rates 2 Item :=
  { month := jan, law := StepExamples.law jan.taxYear, before := StepExamples.law jan.taxYear.before, o := janOut }

/-- January is quiet on the ledger's side, at whatever state December left. -/
def janCase (I : books.postings.Lots Lots.Inheriting) (s1 : MState spec) :
    Case I reading pool (evenRun 1#usize) s1 h1 janArgs :=
  .quiet ⟨rfl, rfl⟩

/-- The taxable account's cash, as the even payment reads it. -/
theorem even_cashIn (A : List books.postings.Account) (m : Usize) :
    PayCash.cashIn A (evenRun m).terms.cash_order.val (evenRun m).terms.pretax.val = cashAt A 0 := by
  simp [PayCash.cashIn, monthOf, terms, PayCash.payOrder]

/-- **The pay and the payment in January correspond**, at the state December left. -/
theorem jan_income (s1 : MState spec)
    (len : s1.g.cash.accounts.val.length = 2) :
    IncomeIn (evenRun 1#usize) s1 person
      jan.taxYear zeroReadings h1
      (freshDues zeroAssess jan (StepExamples.law jan.taxYear) (StepExamples.law jan.taxYear.before) h1 janAction janOut)
      janOut.pays [] StepExamples.plans janAction.funding janAction.refundTo (h1.plan.essentials jan)
      janAction.flexible := by
  refine
    { taxable := rfl
      pre := ?_
      refund_into := rfl
      ordered := ?_
      asked := ?_
      source := ?_
      income_nonneg := by decide
      received := ?_
      cash_fits := ?_
      covered_fits := ?_
      listed := ?_
      plans_pretax := ?_
      no_drawn := fun _ _ _ _ => rfl
      owner0 := noOwner _ _ _
      owner1 := noOwner _ _ _
      withheld := ?_
      fits := noFits _ _ _
      quiet := fun _ _ => received_zero _ _ _ }
  · show PayCash.PayCashPre spec s1 (evenRun 1#usize).payArgs
    simp [PayCash.PayCashPre, len, monthOf, terms, Run.payArgs]
  · unfold h1; decide +kernel
  · decide
  · unfold h1; decide +kernel
  · intro j; unfold h1; fin_cases j <;> decide +kernel
  · show PayCash.cashIn s1.g.cash.accounts.val _ _ ≤ _
    rw [even_cashIn]
    exact TiePayCash.cashAt_le _ _
  · intro _
    rw [jan_dues]
    have c := TiePayCash.cashAt_le s1.g.cash.accounts.val (evenRun 1#usize).terms.taxable.val
    have es : h1.plan.essentials jan = 0 := by unfold h1; decide +kernel
    have hi : ((evenRun 1#usize).told.income.val : ℤ) = 400_00 := rfl
    have hf : janAction.flexible = 400_00 := rfl
    have ht : (evenRun 1#usize).terms.taxable.val = 0 := rfl
    simp only [es, hi, hf, ht] at c ⊢
    omega
  · decide
  · unfold h1; decide +kernel
  · intro k
    fin_cases k <;> simp [withheld_zero, wv_none, Year.credit, part_zero, sumV, top]


/-- **A quiet January, at the state December left, is told as `Case.For` asks**: the state stands for
the household after December. -/
theorem jan_for (I : books.postings.Lots Lots.Inheriting) (s1 : MState spec)
    (inv : Inv reading pool person zeroReadings identical zeroAssess zeroCarry jan s1 h1) :
    (janCase I s1).For I reading pool zeroEngine (evenRun 1#usize) person zeroReadings StepExamples.plans identical
      zeroAssess zeroCarry zeroAssess zeroCarry janAction := by
  have len : s1.g.cash.accounts.val.length = 2 := inv.1.1.1.accounts
  refine ⟨?_, fun s3 r s4 _ _ => Or.inl ⟨rfl, _, rfl, rfl, fun s5 _ => ?_⟩⟩
  · show MonthIn (evenRun 1#usize) s1
      person jan.taxYear zeroReadings StepExamples.plans zeroAssess jan (StepExamples.law jan.taxYear)
      (StepExamples.law jan.taxYear.before) h1 janAction janOut
    refine
      { no_events := rfl
        year_two := by decide
        calendar := by decide
        countries := by decide
        paying := fun k => ⟨(law_paying _ (by decide) k).1, (law_paying _ (by decide) k).1⟩
        replacing := fun k => (law_paying _ (by decide) k).2
        read_withheld := ?_
        pays_year := ?_
        payouts_year := by simp [janOut]
        dues_fit := by rw [jan_dues]; decide
        bill_fits := by rw [jan_dues]; unfold h1; decide +kernel
        on_account_fit := fun k => by unfold h1; fin_cases k <;> decide +kernel
        left_fits := fun h => absurd h (by decide)
        fits_jan := fun _ k => by unfold h1; fin_cases k <;> decide +kernel
        no_sells := rfl
        no_buys := rfl
        no_transfers := rfl
        no_fee := rfl
        no_contributions := rfl
        no_withdrawals := rfl
        ordered := rfl
        pays_early := ?_
        payouts_late := by simp [janOut]
        income := jan_income s1 len
        growth := fun _ _ _ s3 _ _ _ => grows rfl s3 _ _ }
    · intro k; unfold h1; fin_cases k <;> simp [withheld_zero] <;> decide +kernel
    · simp [janOut, janPay]; decide
    · intro p hp
      simp only [janOut, List.mem_singleton] at hp
      subst hp
      decide
  · beta_reduce
    exact ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩

/-- Ada's pay in February 2029: $400 into the taxable account. -/
def cfebPay : Pay Country Person (Fin 2) Item :=
  { person := .ada, date := Date.mk 2029 2 1, account := 0, amount := 400_00, item := .wages false false }

/-- What comes from outside in February. -/
def cfebOut : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item :=
  { quote := fun _ _ => 0, events := [], pays := [cfebPay] }

/-- What the household does in February: $400 of flexible spending from the taxable account. -/
def cfebAction : Action Country (Fin 2) ℕ Unit :=
  { date := Date.mk 2029 2 15, flexible := 400_00, funding := ⟨[0], by simp⟩, refundTo := 0, feeFrom := 0,
    elections := () }

/-- The household after January. -/
noncomputable def h2 : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  (Merrillfront.step StepExamples.plans identical zeroAssess jan (StepExamples.law jan.taxYear)
    (StepExamples.law jan.taxYear.before) h1 janAction janOut).1

/-- February in the chained run, month 2. -/
def cfebArgs : Args Country Person ℕ Wrapper Status Rates 2 Item :=
  { month := feb, law := StepExamples.law feb.taxYear, before := StepExamples.law feb.taxYear.before, o := cfebOut }

/-- February is quiet on the ledger's side, at whatever state January left. -/
def cfebCase (I : books.postings.Lots Lots.Inheriting) (s2 : MState spec) :
    Case I reading pool (evenRun 2#usize) s2 h2 cfebArgs :=
  .quiet ⟨rfl, rfl⟩

/-- Nothing falls due in February: the year before is assessed at nothing. -/
theorem cfeb_dues : ((freshDues zeroAssess feb (StepExamples.law feb.taxYear) (StepExamples.law feb.taxYear.before)
    h2 cfebAction cfebOut).map (·.amount)).sum = 0 := by
  unfold h2 h1
  decide +kernel

/-- **The pay and the payment in February correspond**, at the state January left. -/
theorem cfeb_income (s1 : MState spec)
    (len : s1.g.cash.accounts.val.length = 2) :
    IncomeIn (evenRun 2#usize) s1 person
      feb.taxYear zeroReadings h2
      (freshDues zeroAssess feb (StepExamples.law feb.taxYear) (StepExamples.law feb.taxYear.before) h2 cfebAction cfebOut)
      cfebOut.pays [] StepExamples.plans cfebAction.funding cfebAction.refundTo (h2.plan.essentials feb)
      cfebAction.flexible := by
  refine
    { taxable := rfl
      pre := ?_
      refund_into := rfl
      ordered := ?_
      asked := ?_
      source := ?_
      income_nonneg := by decide
      received := ?_
      cash_fits := ?_
      covered_fits := ?_
      listed := ?_
      plans_pretax := ?_
      no_drawn := fun _ _ _ _ => rfl
      owner0 := noOwner _ _ _
      owner1 := noOwner _ _ _
      withheld := ?_
      fits := noFits _ _ _
      quiet := fun _ _ => received_zero _ _ _ }
  · show PayCash.PayCashPre spec s1 (evenRun 2#usize).payArgs
    simp [PayCash.PayCashPre, len, monthOf, terms, Run.payArgs]
  · unfold h2 h1; decide +kernel
  · decide
  · unfold h2 h1; decide +kernel
  · intro j; unfold h2 h1; fin_cases j <;> decide +kernel
  · show PayCash.cashIn s1.g.cash.accounts.val _ _ ≤ _
    rw [even_cashIn]
    exact TiePayCash.cashAt_le _ _
  · intro _
    rw [cfeb_dues]
    have c := TiePayCash.cashAt_le s1.g.cash.accounts.val (evenRun 2#usize).terms.taxable.val
    have es : h2.plan.essentials feb = 0 := by unfold h2 h1; decide +kernel
    have hi : ((evenRun 2#usize).told.income.val : ℤ) = 400_00 := rfl
    have hf : cfebAction.flexible = 400_00 := rfl
    have ht : (evenRun 2#usize).terms.taxable.val = 0 := rfl
    simp only [es, hi, hf, ht] at c ⊢
    omega
  · decide
  · unfold h2 h1; decide +kernel
  · intro k
    fin_cases k <;> simp [withheld_zero, wv_none, Year.credit, part_zero, sumV, top]



/-- **A quiet February, at the state January left, is told as `Case.For` asks**: the state stands for
the household after January. -/
theorem cfeb_for (I : books.postings.Lots Lots.Inheriting) (s1 : MState spec)
    (inv : Inv reading pool person zeroReadings identical zeroAssess zeroCarry feb s1 h2) :
    (cfebCase I s1).For I reading pool zeroEngine (evenRun 2#usize) person zeroReadings StepExamples.plans identical
      zeroAssess zeroCarry zeroAssess zeroCarry cfebAction := by
  have len : s1.g.cash.accounts.val.length = 2 := inv.1.1.1.accounts
  refine ⟨?_, fun s3 r s4 _ _ => Or.inl ⟨rfl, _, rfl, rfl, fun s5 _ => ?_⟩⟩
  · show MonthIn (evenRun 2#usize) s1
      person feb.taxYear zeroReadings StepExamples.plans zeroAssess feb (StepExamples.law feb.taxYear)
      (StepExamples.law feb.taxYear.before) h2 cfebAction cfebOut
    refine
      { no_events := rfl
        year_two := by decide
        calendar := by decide
        countries := by decide
        paying := fun k => ⟨(law_paying _ (by decide) k).1, (law_paying _ (by decide) k).1⟩
        replacing := fun k => (law_paying _ (by decide) k).2
        read_withheld := ?_
        pays_year := ?_
        payouts_year := by simp [cfebOut]
        dues_fit := by rw [cfeb_dues]; decide
        bill_fits := by rw [cfeb_dues]; unfold h2 h1; decide +kernel
        on_account_fit := fun k => by unfold h2 h1; fin_cases k <;> decide +kernel
        left_fits := fun _ k => by unfold h2 h1; fin_cases k <;> decide +kernel
        fits_jan := fun h => absurd h (by decide)
        no_sells := rfl
        no_buys := rfl
        no_transfers := rfl
        no_fee := rfl
        no_contributions := rfl
        no_withdrawals := rfl
        ordered := rfl
        pays_early := ?_
        payouts_late := by simp [cfebOut]
        income := cfeb_income s1 len
        growth := fun _ _ _ s3 _ _ _ => grows rfl s3 _ _ }
    · intro k; unfold h2 h1; fin_cases k <;> simp [withheld_zero] <;> decide +kernel
    · simp [cfebOut, cfebPay]; decide
    · intro p hp
      simp only [cfebOut, List.mem_singleton] at hp
      subst hp
      decide
  · beta_reduce
    exact ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩


/-- The household after February. -/
noncomputable def h3 : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  (Merrillfront.step StepExamples.plans identical zeroAssess feb (StepExamples.law feb.taxYear)
    (StepExamples.law feb.taxYear.before) h2 cfebAction cfebOut).1

/-- **A run chains December, January and February from an opening**: from the opening in December
2028, December closes the year (`dec_ran`), January and February run from the states the months before left,
February assessing the year before; each month runs, and the rest of the run ties, for any number of months,
from the state February leaves. -/
theorem chain_ran (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) (n : ℕ) :
    ∃ s1 s2 s3, Ran I reading pool zeroEngine decRun mayState s1 ∧
      Ran I reading pool zeroEngine (evenRun 1#usize) s1 s2 ∧
      Ran I reading pool zeroEngine (evenRun 2#usize) s2 s3 ∧
      Tied I reading pool zeroEngine person zeroReadings StepExamples.plans identical (terms 24347#u64)
        (fun _ => zeroAssess) (fun _ => zeroCarry) n (feb + 1) s3 h3 := by
  obtain ⟨s1, ran1, inv1, H⟩ := dec_ran I hj (n + 2)
  obtain ⟨_, hS, R⟩ := H (evenRun 1#usize) rfl janArgs _ (zero_begins (by decide)) (janCase I s1) (by decide)
  obtain rfl := hS
  obtain ⟨s2, ran2, inv2, H⟩ := R janAction rfl (jan_for I s1 inv1)
  obtain ⟨_, hS, R⟩ := H (evenRun 2#usize) rfl cfebArgs _ (zero_begins (by decide)) (cfebCase I s2) (by decide)
  obtain rfl := hS
  obtain ⟨s3, ran3, rest⟩ := R cfebAction rfl (cfeb_for I s2 inv2)
  exact ⟨s1, s2, s3, ran1, ran2, ran3, rest⟩

end Merrillfront.Simulator.Ledger.TieExamples
