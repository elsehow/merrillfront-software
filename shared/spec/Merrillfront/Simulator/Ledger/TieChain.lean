module

public import Merrillfront.Simulator.Ledger.TieExamples

/-!
# A run that chains December, January and February

From the opening in December 2028 of `TieExamples` ($300 in the taxable account, an RRSP block), one
shell for the whole run (`chainConv`: its months counted from December, the year closing there), three
quiet months: December closes 2028, the assessor finding no tax, the household's assessment of nothing
indexed (`cdec_for`, as `dec_for`); January runs from the state December left (`jan_for`); February runs
from the state January left and assesses 2028 (`cfeb_for`). What the months take of the states the months
before left is what `Inv` gives: among it, that the year before's close is the year's assessment, which
December's close gives and January keeps. The run is fed month by month to `TieAny.month`, and ties from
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

/-- The payment's arguments in January and February: the pay's $400, the $400 of flexible spending
asked, the taxable account. -/
def evenPa : PayCashArgs :=
  ⟨0#usize, 0#usize, 400_00#i64, Array.make 3#usize [0#u64, 400_00#u64, 0#u64],
    alloc.vec.Vec.from [0#usize] (by simp; scalar_tac), alloc.vec.Vec.from [false] (by simp; scalar_tac)⟩

/-- **The shell of the chained run**: its months counted from December (month 0), January (1) and
February (2), the year closing in December; no order; the payment's arguments of December's pay, then
of the even pay of January and February. -/
def chainConv : Conv spec Unit Unit Unit Unit Unit Unit Unit Unit :=
  { conv none 12#u32 mayPa true 1#u64 with
    calendar := fun _ m => if m.val = 0 then 12#u32 else if m.val = 1 then 1#u32 else 2#u32
    closes := fun _ m => decide (m.val = 0)
    payArgs := fun _ m _ => if m.val = 0 then mayPa else evenPa }

/-- **The growth of nothing corresponds** in the chained run. -/
theorem chain_grows (s : MState spec Unit) (Y : TaxYear)
    (g : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit) :
    GrowIn chainConv s () () person Y zeroReadings g [] [] where
  taxable := rfl
  goes p h := grow_goes _ _ p h
  receipts j r h := by
    rw [receipt_zero _ _ _ h]
    simp [Household.receive, Journal.total, Books.run]
  tallies got add h hadd i k := by
    have z := receipt_zero _ _ _ h
    simp only [Prod.mk.injEq] at z
    obtain ⟨zi, zs, zb⟩ := z
    obtain ⟨_, _, _, _, _, _, -, -, -, V, V1, V2, s0, s1, b0, b1, c0, c1, hV, hV1, hV2, d0, d1, d2,
      a00, a01, a10, a11⟩ := hadd
    rw [zs] at hV; rw [zb] at hV1; rw [zi] at hV2
    simp [fineOf, mulP, top] at hV hV1 hV2
    subst hV hV1 hV2
    have e0 := d0.1; have e1 := d1.1; have e2 := d2.1
    simp only [zeroReadings, received_zero]
    fin_cases i <;> fin_cases k <;> simp <;> omega
  no_pay _ _ := paid_zero _ _ _
  no_leave _ _ := paid_zero _ _ _
  no_benefit _ _ := paid_zero _ _ _
  no_withheld _ _ := withheld_zero _ _ _ _

/-- December in the chained run: as `decArgs`, month 0. -/
def cDecArgs : Args Country Person ℕ Wrapper Status Rates 2 Item Unit Unit Unit := decArgs

/-- December is quiet on the ledger's side. -/
def cDecCase (I : books.postings.Lots Lots.Inheriting) :
    Case I reading pool zeroAssessor chainConv mayState (house 300_00 0) cDecArgs :=
  .quiet 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx mayPa rfl

/-- **The pay and the payment in December correspond.** -/
theorem cdec_income (I : books.postings.Lots Lots.Inheriting) :
    IncomeIn I Lots.inheritingBI zeroAssessor chainConv { mayState with shell := () } 0#usize () () person
      dec.taxYear zeroReadings (house 300_00 0)
      (freshDues zeroAssess dec (StepExamples.law dec.taxYear) (StepExamples.law dec.taxYear.before)
        (house 300_00 0) decAction decOut)
      decOut.pays [] StepExamples.plans decAction.funding decAction.refundTo ((house 300_00 0).plan.essentials dec)
      decAction.flexible 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx mayPa := by
  refine
    { wages := rfl
      income := fun _ _ => rfl
      args := fun _ _ _ _ => rfl
      taxable := rfl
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
  · simp [PayCash.PayCashPre, mayState, state, ghost, mayPa]
  · decide
  · decide
  · decide
  · intro j; fin_cases j <;> decide
  · simp [PayCash.cashIn, PayCash.payOrder, mayState, state, ghost, mayPa, cashAt, account, top]
  · intro _
    rw [dec_dues_sum]
    simp [cashAt, mayState, state, ghost, mayPa, account, house, decAction, top]
  · decide
  · decide
  · intro k
    fin_cases k <;> simp [withheld_zero, Year.credit, Figures.wv, noFacts, Figures.rowsOf, part_zero, sumV, top]

/-- **A quiet December that closes the year is told as `Case.For` asks.** -/
theorem cdec_for (I : books.postings.Lots Lots.Inheriting) :
    (cDecCase I).For I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans identical
      zeroAssess zeroCarry zeroAssess zeroCarry decAction := by
  refine ⟨?_, fun _ _ _ _ _ _ _ _ => ⟨⟨(), fx, fun _ he => (Option.some.inj he).symm⟩, trivial⟩, fun s3 r s4 _ _ => Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
  · show MonthIn I Lots.inheritingBI zeroAssessor chainConv { mayState with shell := () } 0#usize () () ()
      person dec.taxYear zeroReadings StepExamples.plans zeroAssess dec (StepExamples.law dec.taxYear)
      (StepExamples.law dec.taxYear.before) (house 300_00 0) decAction decOut 0#u64 0#u64 0#u64 0#u64 noFacts
      noFacts fx mayPa
    refine
      { no_events := rfl
        year_two := by decide
        calendar := fun _ _ _ _ => rfl
        countries := by decide
        paying := fun k => ⟨(law_paying _ (by decide) k).1, (law_paying _ (by decide) k).1⟩
        replacing := fun k => (law_paying _ (by decide) k).2
        read_withheld := ?_
        pays_year := ?_
        payouts_year := by simp [decOut]
        dues_fit := by rw [dec_dues_sum]; decide
        bill_fits := by rw [dec_dues_sum]; decide
        on_account_fit := fun k => by fin_cases k <;> decide +kernel
        left_fits := fun h => absurd h (by decide)
        fits_jan := fun h => absurd h (by decide)
        no_sells := rfl
        no_buys := rfl
        no_transfers := rfl
        no_fee := rfl
        no_contributions := rfl
        no_withdrawals := rfl
        ordered := rfl
        pays_early := ?_
        payouts_late := by simp [decOut]
        income := cdec_income I
        growth := fun _ _ _ s3 _ _ _ => chain_grows s3 _ _ }
    · intro k; simp [withheld_zero, house, decOut, decPay, Pay.withholdings, Withheld.toward]
    · simp [decOut, decPay]; decide
    · intro p hp
      simp only [decOut, List.mem_singleton] at hp
      subst hp
      decide
  · beta_reduce
    refine ⟨by simp only [chainConv]; decide, fun _ => zero_assesses _ _ _, fun _ k => ?_, fun _ => ?_,
      fun _ => rfl, fun _ _ he => (nomatch he), fun _ => trivial⟩
    · show Withheld.toward ([] ++ _) _ _ ≤ top
      simp [decAction, Household.withdraw, Household.receive, Withheld.toward]
      fin_cases k <;> decide +kernel
    · show (0#usize).val < Usize.max
      scalar_tac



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
def janArgs : Args Country Person ℕ Wrapper Status Rates 2 Item Unit Unit Unit :=
  { m := 1#usize, lv := (), target := (), closing := (), sp := (), market := (), month := jan,
    law := StepExamples.law jan.taxYear, before := StepExamples.law jan.taxYear.before, o := janOut }

/-- January is quiet on the ledger's side, at whatever state December left. -/
def janCase (I : books.postings.Lots Lots.Inheriting) (s1 : MState spec Unit) :
    Case I reading pool zeroAssessor chainConv s1 h1 janArgs :=
  .quiet 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx evenPa rfl

/-- The taxable account's cash, as the even payment reads it. -/
theorem even_cashIn (A : List books.postings.Account) :
    PayCash.cashIn A evenPa.order.val evenPa.pretax.val = cashAt A 0 := by
  simp [PayCash.cashIn, evenPa, PayCash.payOrder]

/-- **The pay and the payment in January correspond**, at the state December left. -/
theorem jan_income (I : books.postings.Lots Lots.Inheriting) (s1 : MState spec Unit)
    (len : s1.g.cash.accounts.val.length = 2) :
    IncomeIn I Lots.inheritingBI zeroAssessor chainConv { s1 with shell := () } 1#usize () () person
      jan.taxYear zeroReadings h1
      (freshDues zeroAssess jan (StepExamples.law jan.taxYear) (StepExamples.law jan.taxYear.before) h1 janAction janOut)
      janOut.pays [] StepExamples.plans janAction.funding janAction.refundTo (h1.plan.essentials jan)
      janAction.flexible 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx evenPa := by
  refine
    { wages := rfl
      income := fun _ _ => rfl
      args := fun _ _ _ _ => rfl
      taxable := rfl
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
  · show PayCash.PayCashPre spec s1 evenPa
    simp [PayCash.PayCashPre, len, evenPa]
  · unfold h1; decide +kernel
  · decide
  · unfold h1; decide +kernel
  · intro j; unfold h1; fin_cases j <;> decide +kernel
  · show PayCash.cashIn s1.g.cash.accounts.val _ _ ≤ _
    rw [even_cashIn]
    exact TiePayCash.cashAt_le _ _
  · intro _
    rw [jan_dues]
    have c := TiePayCash.cashAt_le s1.g.cash.accounts.val evenPa.taxable.val
    have es : h1.plan.essentials jan = 0 := by unfold h1; decide +kernel
    have hi : (evenPa.income.val : ℤ) = 400_00 := rfl
    have hf : janAction.flexible = 400_00 := rfl
    have ht : evenPa.taxable.val = 0 := rfl
    simp only [es, hi, hf, ht] at c ⊢
    omega
  · decide
  · unfold h1; decide +kernel
  · intro k
    fin_cases k <;> simp [withheld_zero, Year.credit, Figures.wv, noFacts, Figures.rowsOf, part_zero, sumV, top]


/-- **A quiet January, at the state December left, is told as `Case.For` asks**: the state stands for
the household after December. -/
theorem jan_for (I : books.postings.Lots Lots.Inheriting) (s1 : MState spec Unit)
    (inv : Inv reading pool person zeroReadings identical zeroAssess zeroCarry jan s1 h1) :
    (janCase I s1).For I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans identical
      zeroAssess zeroCarry zeroAssess zeroCarry janAction := by
  have len : s1.g.cash.accounts.val.length = 2 := inv.1.1.1.accounts
  refine ⟨?_, fun _ _ _ _ _ _ _ _ => ⟨⟨(), fx, fun _ he => (Option.some.inj he).symm⟩, trivial⟩, fun s3 r s4 _ _ => Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
  · show MonthIn I Lots.inheritingBI zeroAssessor chainConv { s1 with shell := () } 1#usize () () ()
      person jan.taxYear zeroReadings StepExamples.plans zeroAssess jan (StepExamples.law jan.taxYear)
      (StepExamples.law jan.taxYear.before) h1 janAction janOut 0#u64 0#u64 0#u64 0#u64 noFacts
      noFacts fx evenPa
    refine
      { no_events := rfl
        year_two := by decide
        calendar := fun _ _ _ _ => rfl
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
        income := jan_income I s1 len
        growth := fun _ _ _ s3 _ _ _ => chain_grows s3 _ _ }
    · intro k; unfold h1; fin_cases k <;> simp [withheld_zero] <;> decide +kernel
    · simp [janOut, janPay]; decide
    · intro p hp
      simp only [janOut, List.mem_singleton] at hp
      subst hp
      decide
  · beta_reduce
    exact ⟨by simp only [chainConv]; decide, fun h => absurd h (by decide), fun h => absurd h (by decide),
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
def cfebArgs : Args Country Person ℕ Wrapper Status Rates 2 Item Unit Unit Unit :=
  { m := 2#usize, lv := (), target := (), closing := (), sp := (), market := (), month := feb,
    law := StepExamples.law feb.taxYear, before := StepExamples.law feb.taxYear.before, o := cfebOut }

/-- February is quiet on the ledger's side, at whatever state January left. -/
def cfebCase (I : books.postings.Lots Lots.Inheriting) (s2 : MState spec Unit) :
    Case I reading pool zeroAssessor chainConv s2 h2 cfebArgs :=
  .quiet 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx evenPa rfl

/-- Nothing falls due in February: the year before is assessed at nothing. -/
theorem cfeb_dues : ((freshDues zeroAssess feb (StepExamples.law feb.taxYear) (StepExamples.law feb.taxYear.before)
    h2 cfebAction cfebOut).map (·.amount)).sum = 0 := by
  unfold h2 h1
  decide +kernel

/-- **The pay and the payment in February correspond**, at the state January left. -/
theorem cfeb_income (I : books.postings.Lots Lots.Inheriting) (s1 : MState spec Unit)
    (len : s1.g.cash.accounts.val.length = 2) :
    IncomeIn I Lots.inheritingBI zeroAssessor chainConv { s1 with shell := () } 2#usize () () person
      feb.taxYear zeroReadings h2
      (freshDues zeroAssess feb (StepExamples.law feb.taxYear) (StepExamples.law feb.taxYear.before) h2 cfebAction cfebOut)
      cfebOut.pays [] StepExamples.plans cfebAction.funding cfebAction.refundTo (h2.plan.essentials feb)
      cfebAction.flexible 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx evenPa := by
  refine
    { wages := rfl
      income := fun _ _ => rfl
      args := fun _ _ _ _ => rfl
      taxable := rfl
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
  · show PayCash.PayCashPre spec s1 evenPa
    simp [PayCash.PayCashPre, len, evenPa]
  · unfold h2 h1; decide +kernel
  · decide
  · unfold h2 h1; decide +kernel
  · intro j; unfold h2 h1; fin_cases j <;> decide +kernel
  · show PayCash.cashIn s1.g.cash.accounts.val _ _ ≤ _
    rw [even_cashIn]
    exact TiePayCash.cashAt_le _ _
  · intro _
    rw [cfeb_dues]
    have c := TiePayCash.cashAt_le s1.g.cash.accounts.val evenPa.taxable.val
    have es : h2.plan.essentials feb = 0 := by unfold h2 h1; decide +kernel
    have hi : (evenPa.income.val : ℤ) = 400_00 := rfl
    have hf : cfebAction.flexible = 400_00 := rfl
    have ht : evenPa.taxable.val = 0 := rfl
    simp only [es, hi, hf, ht] at c ⊢
    omega
  · decide
  · unfold h2 h1; decide +kernel
  · intro k
    fin_cases k <;> simp [withheld_zero, Year.credit, Figures.wv, noFacts, Figures.rowsOf, part_zero, sumV, top]



/-- **A quiet February, at the state January left, is told as `Case.For` asks**: the state stands for
the household after January. -/
theorem cfeb_for (I : books.postings.Lots Lots.Inheriting) (s1 : MState spec Unit)
    (inv : Inv reading pool person zeroReadings identical zeroAssess zeroCarry feb s1 h2) :
    (cfebCase I s1).For I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans identical
      zeroAssess zeroCarry zeroAssess zeroCarry cfebAction := by
  have len : s1.g.cash.accounts.val.length = 2 := inv.1.1.1.accounts
  refine ⟨?_, fun _ _ _ _ _ _ _ _ => ⟨⟨(), fx, fun _ he => (Option.some.inj he).symm⟩, trivial⟩, fun s3 r s4 _ _ => Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
  · show MonthIn I Lots.inheritingBI zeroAssessor chainConv { s1 with shell := () } 2#usize () () ()
      person feb.taxYear zeroReadings StepExamples.plans zeroAssess feb (StepExamples.law feb.taxYear)
      (StepExamples.law feb.taxYear.before) h2 cfebAction cfebOut 0#u64 0#u64 0#u64 0#u64 noFacts
      noFacts fx evenPa
    refine
      { no_events := rfl
        year_two := by decide
        calendar := fun _ _ _ _ => rfl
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
        income := cfeb_income I s1 len
        growth := fun _ _ _ s3 _ _ _ => chain_grows s3 _ _ }
    · intro k; unfold h2 h1; fin_cases k <;> simp [withheld_zero] <;> decide +kernel
    · simp [cfebOut, cfebPay]; decide
    · intro p hp
      simp only [cfebOut, List.mem_singleton] at hp
      subst hp
      decide
  · beta_reduce
    exact ⟨by simp only [chainConv]; decide, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩


/-- The household after February. -/
noncomputable def h3 : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  (Merrillfront.step StepExamples.plans identical zeroAssess feb (StepExamples.law feb.taxYear)
    (StepExamples.law feb.taxYear.before) h2 cfebAction cfebOut).1

/-- The months of the run follow one another. -/
theorem dec_next : dec + 1 = jan := by decide
theorem jan_next : jan + 1 = feb := by decide

/-- **A run chains December, January and February from an opening**: from the opening in December
2028, with one shell for the run, December closes the year, January and February run from the states
the months before left, February assessing the year before; each month runs, and the rest of the run
ties, for any number of months, from the state February leaves. -/
theorem chain_ran (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) (n : ℕ) :
    ∃ s1 s2 s3, Ran I reading pool zeroAssessor chainConv mayState cDecArgs s1 ∧
      Ran I reading pool zeroAssessor chainConv s1 janArgs s2 ∧
      Ran I reading pool zeroAssessor chainConv s2 cfebArgs s3 ∧
      Tied I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) n
        (feb + 1) s3 h3 := by
  have inv0 := (opening_tied I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans identical
    (fun _ => zeroAssess) (fun _ => zeroCarry) hj mayState (house 300_00 0) (lotsAt 0#u64) units [] title [rrspLot] dec (opening_cash _ _ _ _ _)
    (opening_lots _ _ _ _) zeroPos (opening_tax 300_00 0 dec (by decide) (by decide))
    (TieRows.RowsCorr.empty _ _ (fun _ => rfl) fun k t _ _ => TieRows.rowsOf_new k t)
    (TieGains.GainsCorr.empty _ _ (fun _ _ => rfl) (fun _ => rfl) (fun i j _ _ => TieGains.cell_new i j)
      fun k t _ _ => TieRows.rowsOf_new k t) (fun h => absurd h (by decide)) (fun _ _ => rfl) rfl (house_withheld _ _ _) zero_alive (fun _ => zero_local) (fun _ => zero_agrees) (fun _ => Follows.refl _ _ _) 0).1
  obtain ⟨sells, hS, H⟩ := month I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans
    identical zeroAssess zeroCarry hj zero_local zero_agrees zero_agrees mayState (house 300_00 0) cDecArgs (Follows.refl _ _ _) inv0 (cDecCase I)
  have e : sells = [] := hS
  subst e
  obtain ⟨s1, ran1, inv1⟩ := H decAction rfl (cdec_for I)
  have inv1' : Inv reading pool person zeroReadings identical zeroAssess zeroCarry jan s1 h1 := by
    rw [← dec_next]; exact inv1
  obtain ⟨sells, hS, H⟩ := month I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans
    identical zeroAssess zeroCarry hj zero_local zero_agrees zero_agrees s1 h1 janArgs (Follows.refl _ _ _) inv1' (janCase I s1)
  have e : sells = [] := hS
  subst e
  obtain ⟨s2, ran2, inv2⟩ := H janAction rfl (jan_for I s1 inv1')
  have inv2' : Inv reading pool person zeroReadings identical zeroAssess zeroCarry feb s2 h2 := by
    rw [← jan_next]; exact inv2
  obtain ⟨sells, hS, H⟩ := month I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans
    identical zeroAssess zeroCarry hj zero_local zero_agrees zero_agrees s2 h2 cfebArgs (Follows.refl _ _ _) inv2' (cfebCase I s2)
  have e : sells = [] := hS
  subst e
  obtain ⟨s3, ran3, inv3⟩ := H cfebAction rfl (cfeb_for I s2 inv2')
  exact ⟨s1, s2, s3, ran1, ran2, ran3, tied I reading pool zeroAssessor chainConv person zeroReadings
    StepExamples.plans identical hj (fun _ => zeroAssess) (fun _ => zeroCarry) (fun _ => zero_local) (fun _ => zero_agrees) (fun _ => Follows.refl _ _ _) n _ s3 _ inv3⟩

end Merrillfront.Simulator.Ledger.TieExamples
