module

public import Merrillfront.Simulator.Ledger.TieExamples

/-!
# A run that chains December, January and February

From the opening in December 2028 of `TieExamples` ($300 in the taxable account, an RRSP block), one
shell for the whole run (`chainConv`: its months counted from December, the year closing there), three
quiet months: December closes 2028, the assessor finding no tax (`cdec_for`, as `dec_for`); January
runs from the state December left, its estimate of the year just closed read off December's close
(`jan_for`); February runs from the state January left and assesses 2028 (`cfeb_for`). What the months
take of the states the months before left is what `Inv` gives and what the ledger's run shows of the
year's close: December's close was made from the assessor's tax of nothing (`cdec_closed`), and
January kept it as the year before's (`jan_keeps`), so that the year's tax read off it is the
household's assessment of nothing, indexed (`zero_indexed`). The run is fed month by month to
`TieAny.month`, and ties from February on (`chain_ran`).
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
      zeroAssess decAction := by
  refine ⟨?_, fun s3 r s4 _ _ => Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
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
        indexed := fun h => absurd h (by decide)
        left_fits := fun h => absurd h (by decide)
        estimate := fun _ _ _ _ k => by
          fin_cases k <;> simp [chainConv, conv, Household.estimate, zeroAssess, Array.repeat]
        indexed_jan := fun h => absurd h (by decide)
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
    refine ⟨by simp only [chainConv]; decide, fun _ => zero_assesses _ _, fun _ k => ?_, fun _ => ?_⟩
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

/-- Nothing was withheld toward 2028. -/
theorem h1_withheld : Withheld.toward h1.withheld Country.us 2028 = 0 ∧ Withheld.toward h1.withheld Country.canada 2028 = 0 := by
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


/-- Nothing is nothing at any level. -/
theorem nominalV_zero (level : ℕ) : Closes.nominalV 0 level = some 0 := by
  simp only [Closes.nominalV, Year.postBill, Year.inflate, Year.scaledI, Year.scaleU,
    Nat.zero_mul, Int.natAbs_zero]
  have : ratioV 0 rate = some 0 := by simp [ratioV, rate, nearest, top]
  rw [this]
  simp [Ledger.hi, clampV, Ledger.lo]

/-- **A close made from a tax of nothing, nothing withheld, reads nothing**: whatever tax it is read as
made from at whatever level, each country's assessment it gives, indexed, is nothing. -/
theorem zero_indexed (cl : books.ledger.Closing) (level0 : ℕ) (hfrom0 : IndexedLaw.ClosedFrom cl zeroTax level0)
    (hw : ∀ k : Fin 2, (cl.withheld.val[k.val]!).val = 0) (tax : books.ledger.Tax) (level : ℕ)
    (hf : IndexedLaw.ClosedFrom cl tax level) (A : Country → Assessment) (hA : ∀ j, A j = ⟨0, 0, 0⟩) :
    IndexedLaw.TodaysLawIndexed zeroReadings.country A tax level := by
  intro k
  obtain ⟨due, base, hd, hb, hl, hn⟩ := hf k
  obtain ⟨due0, base0, hd0, hb0, hl0, hn0⟩ := hfrom0 k
  have z0 : ((zeroTax.due.val[k.val]!) : I64).val = 0 := by fin_cases k <;> rfl
  have zb : (UScalar.hcast .I64 (zeroTax.base.val[k.val]!) : I64).val = 0 := by fin_cases k <;> rfl
  rw [z0, nominalV_zero] at hd0
  rw [zb, nominalV_zero] at hb0
  obtain rfl := Option.some.inj hd0
  obtain rfl := Option.some.inj hb0
  rw [hw k] at hl hl0
  rw [hl0] at hl
  simp only [Year.dueP, clampV, Ledger.lo, Ledger.hi] at hl
  have e : due = 0 := by omega
  have eb : base.toNat = 0 := by rw [← hn, hn0]; rfl
  unfold IndexedLaw.indexedAssessment
  rw [hd, hb, e]
  simp only [eb, hA]
  rfl

/-- **December's close in the chained run**: the year's close is made from the assessor's tax of
nothing. -/
theorem cdec_closed (I : books.postings.Lots Lots.Inheriting) (s4 s1 : MState spec Unit) (r r' : Unit)
    (hc : monthly.scheduled.settlement.close (modelBook I Lots.inheritingBI zeroAssessor chainConv) s4 0#usize ()
      false r = Result.ok (r', s1)) :
    ∃ cl level, s1.g.owing.this.closed = some cl ∧ IndexedLaw.ClosedFrom cl zeroTax level := by
  unfold monthly.scheduled.settlement.close at hc
  simp only [modelBook, chainConv, conv, bind_ok, Bool.false_eq_true, ↓reduceIte] at hc
  obtain ⟨⟨b2, rc⟩, hg, hc⟩ := bind_returned hc
  have hc' : (rc, b2) = (r', s1) := Result.ok_injective hc
  obtain ⟨-, rfl⟩ := Prod.mk.inj hc'
  rw [ite_eq_left_of_eq_true _ _ (by decide)] at hg
  obtain ⟨⟨r0, g'⟩, hg0, hg⟩ := bind_returned hg
  cases r0 with
  | Err e => simp at hg
  | Ok closed =>
  simp only [settleLast, bind_ok, ↓reduceIte, Bool.false_eq_true] at hg
  obtain ⟨s', hkeep, hg⟩ := bind_returned hg
  simp only [Result.ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, -⟩ := hg
  have hg := hg0
  have hs'g := (keep_spec hkeep).1
  unfold Journal.Ghost.close at hg
  obtain ⟨⟨r1, st'⟩, hcl, hh⟩ := bind_returned hg
  obtain ⟨hr1, hgg⟩ := Prod.mk.inj (Result.ok_injective hh)
  subst hr1
  obtain ⟨tax, cl, htax, hfrom, -, howing, -⟩ := IndexedLaw.close_records zeroAssessor _ _ _ _ _ _ closed st' hcl
  have e : tax = zeroTax := (Result.ok_injective htax).symm
  subst e
  refine ⟨cl, _, ?_, hfrom⟩
  rw [hs'g, ← hgg]
  simp [howing]

/-- **A quiet January, at the state December left, is told as `Case.For` asks**: the state stands for
the household after December, and the year's close there was made from the assessor's tax of nothing. -/
theorem jan_for (I : books.postings.Lots Lots.Inheriting) (s1 : MState spec Unit)
    (inv : Inv reading pool person zeroReadings identical jan s1 h1) (cl : books.ledger.Closing) (level0 : ℕ)
    (hcl : s1.g.owing.this.closed = some cl) (hfrom0 : IndexedLaw.ClosedFrom cl zeroTax level0) :
    (janCase I s1).For I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans identical
      zeroAssess janAction := by
  have len : s1.g.cash.accounts.val.length = 2 := inv.1.1.1.accounts
  have hw : ∀ k : Fin 2, (cl.withheld.val[k.val]!).val = 0 := by
    intro k
    have c1 : TieDues.calendar jan = 1 := by decide
    have ht : (TieDues.turned (TieDues.calendar jan) s1.g.owing).before.closed = some cl := by
      rw [c1]; simpa [TieDues.turned] using hcl
    rw [inv.2.1.closed_withheld k cl ht]
    obtain ⟨u, c⟩ := h1_withheld
    fin_cases k
    · exact u
    · exact c
  refine ⟨?_, fun s3 r s4 _ _ => Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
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
        indexed := fun h => absurd h (by decide)
        left_fits := fun h => absurd h (by decide)
        estimate := fun _ _ _ _ k => by
          fin_cases k <;> simp [chainConv, conv, Household.estimate, zeroAssess, Array.repeat]
        indexed_jan := fun _ c' tax level hc' hf => by
          have e : c' = cl := Option.some.inj (hc'.symm.trans hcl)
          subst e
          exact zero_indexed c' level0 hfrom0 hw tax level hf _ (fun _ => rfl)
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
      fun h => absurd h (by decide)⟩

/-- **January keeps December's close**: from the state December left, January's month leaves the year
before's close what December's close of the year was. -/
theorem jan_keeps (I : books.postings.Lots Lots.Inheriting) (s1 : MState spec Unit)
    (inv : Inv reading pool person zeroReadings identical jan s1 h1) (cl : books.ledger.Closing) (level0 : ℕ)
    (hcl : s1.g.owing.this.closed = some cl) (hfrom0 : IndexedLaw.ClosedFrom cl zeroTax level0)
    (s2 : MState spec Unit) (ran : Ran I reading pool zeroAssessor chainConv s1 janArgs s2) :
    s2.g.owing.before.closed = some cl := by
  obtain ⟨s3, s4, r, r', ht, hs, hc⟩ := ran
  have hin := (jan_for I s1 inv cl level0 hcl hfrom0).1
  obtain ⟨s2', s4', paid, ow', ht', hs', corr', -, -, -, -, -, -, -, hkept⟩ := quiet_month I Lots.inheritingBI
    zeroAssessor chainConv s1 1#usize () () () () person jan.taxYear zeroReadings StepExamples.plans identical
    zeroAssess jan (StepExamples.law jan.taxYear) (StepExamples.law jan.taxYear.before) h1 janAction janOut
    0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx evenPa inv.1.1 inv.2.1 inv.2.2.1 rfl hin
  have e3 := (Prod.mk.inj (Result.ok_injective (ht.symm.trans ht'))).2
  subst e3
  have e4 := (Prod.mk.inj (Result.ok_injective (hs.symm.trans hs'))).2
  subst e4
  unfold monthly.scheduled.settlement.close at hc
  simp only [modelBook, chainConv, conv, bind_ok, Bool.false_eq_true, ↓reduceIte] at hc
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hc
  simp only [bind_ok] at hc
  have e : (r, s4) = (r', s2) := Result.ok_injective hc
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  have c1 : TieDues.calendar jan = 1 := by decide
  rw [corr'.2.2.2, hkept, c1]
  simpa [DuesFall.prepared, DuesFall.turnedL] using hcl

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

/-- Nothing was withheld toward the year before. -/
theorem h2_withheld : Withheld.toward h2.withheld Country.us 2028 = 0 ∧
    Withheld.toward h2.withheld Country.canada 2028 = 0 := by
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
the household after January, and the year before's close was made from the assessor's tax of nothing. -/
theorem cfeb_for (I : books.postings.Lots Lots.Inheriting) (s1 : MState spec Unit)
    (inv : Inv reading pool person zeroReadings identical feb s1 h2) (cl : books.ledger.Closing) (level0 : ℕ)
    (hcl : s1.g.owing.before.closed = some cl) (hfrom0 : IndexedLaw.ClosedFrom cl zeroTax level0) :
    (cfebCase I s1).For I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans identical
      zeroAssess cfebAction := by
  have len : s1.g.cash.accounts.val.length = 2 := inv.1.1.1.accounts
  have hw : ∀ k : Fin 2, (cl.withheld.val[k.val]!).val = 0 := by
    intro k
    have c1 : TieDues.calendar feb = 2 := by decide
    have ht : (TieDues.turned (TieDues.calendar feb) s1.g.owing).before.closed = some cl := by
      rw [c1]; simpa [TieDues.turned] using hcl
    rw [inv.2.1.closed_withheld k cl ht]
    obtain ⟨u, c⟩ := h2_withheld
    fin_cases k
    · exact u
    · exact c
  refine ⟨?_, fun s3 r s4 _ _ => Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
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
        indexed := fun _ c' tax level hc' hf => by
          have e : c' = cl := Option.some.inj (hc'.symm.trans hcl)
          subst e
          exact zero_indexed c' level0 hfrom0 hw tax level hf _ (fun _ => rfl)
        left_fits := fun _ k => by unfold h2 h1; fin_cases k <;> decide +kernel
        estimate := fun _ _ _ _ k => by
          fin_cases k <;> simp [chainConv, conv, Household.estimate, zeroAssess, Array.repeat]
        indexed_jan := fun h => absurd h (by decide)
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
      Tied I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans identical zeroAssess n
        (feb + 1) s3 h3 := by
  have inv0 := (opening_tied I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans identical
    zeroAssess hj mayState (house 300_00 0) (lotsAt 0#u64) units [] title [rrspLot] dec (opening_cash _ _ _ _ _)
    (opening_lots _ _ _ _) zeroPos (opening_tax 300_00 0 dec (by decide) (by decide))
    (TieRows.RowsCorr.empty _ _ (fun _ => rfl) fun k t _ _ => TieRows.rowsOf_new k t)
    (TieGains.GainsCorr.empty _ _ (fun _ _ => rfl) (fun _ => rfl) (fun i j _ _ => TieGains.cell_new i j)
      fun k t _ _ => TieRows.rowsOf_new k t) 0).1
  obtain ⟨sells, hS, H⟩ := month I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans
    identical zeroAssess hj mayState (house 300_00 0) cDecArgs inv0 (cDecCase I)
  have e : sells = [] := hS
  subst e
  obtain ⟨s1, ran1, inv1⟩ := H decAction rfl (cdec_for I)
  have inv1' : Inv reading pool person zeroReadings identical jan s1 h1 := by
    rw [← dec_next]; exact inv1
  obtain ⟨cl, level0, hcl, hfrom0⟩ : ∃ cl level, s1.g.owing.this.closed = some cl ∧
      IndexedLaw.ClosedFrom cl zeroTax level := by
    obtain ⟨_, s4, _, _, _, _, hc⟩ := ran1
    exact cdec_closed I s4 s1 _ _ hc
  obtain ⟨sells, hS, H⟩ := month I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans
    identical zeroAssess hj s1 h1 janArgs inv1' (janCase I s1)
  have e : sells = [] := hS
  subst e
  obtain ⟨s2, ran2, inv2⟩ := H janAction rfl (jan_for I s1 inv1' cl level0 hcl hfrom0)
  have inv2' : Inv reading pool person zeroReadings identical feb s2 h2 := by
    rw [← jan_next]; exact inv2
  have hcl2 := jan_keeps I s1 inv1' cl level0 hcl hfrom0 s2 ran2
  obtain ⟨sells, hS, H⟩ := month I reading pool zeroAssessor chainConv person zeroReadings StepExamples.plans
    identical zeroAssess hj s2 h2 cfebArgs inv2' (cfebCase I s2)
  have e : sells = [] := hS
  subst e
  obtain ⟨s3, ran3, inv3⟩ := H cfebAction rfl (cfeb_for I s2 inv2' cl level0 hcl2 hfrom0)
  exact ⟨s1, s2, s3, ran1, ran2, ran3, tied I reading pool zeroAssessor chainConv person zeroReadings
    StepExamples.plans identical zeroAssess hj n _ s3 _ inv3⟩

end Merrillfront.Simulator.Ledger.TieExamples
