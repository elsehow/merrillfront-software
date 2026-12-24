module

public import Merrillfront.Simulator.Ledger.RealMonth
public import Merrillfront.Simulator.Ledger.RealWinter

/-!
# Six months tied with the simulator's engine and the forecast's

The household of `Ledger/RealWinter.lean`, invented, run by the ledger from October 2028 to March 2029 with
the simulator's tax engine (`RealEngine.engine`), against the specification's step with the forecast's
(`RealPair.assessOf`). Nothing is assumed of a month but the lots' journal (`Execute.ListedJournal`), so what
`TieAny.month`, `RealPair.real_tied` and `RealClose.real_assesses` ask can be met together:

* **the opening** in October, a year before with tax, a sale and nine pays on record: `opening_ties`, by
  `real_tied`;
* **the beginning of each month** (`begins`): in December and March the ledger's engine assesses the open year,
  and the estimate made of it fits (`begins_returns`);
* **each month** (`month_runs`), from whatever state the month before left, by `TieAny.month`;
* **December's close** (`december_closes`): the engine's taxes fit it, by `real_assesses` of the state the
  settlement leaves (`RealMonth.settled_stands`);
* **the run** (`winter_ran`): the six months one after another, the last state standing for the household of
  April, whose figures are `april`.

Left out: the exchange rate is the same in every month; the sale is before the opening, and no month trades;
no one dies, no plan pays out and no loss is realized in a month. The specification's months are under the
invented law of `StepExamples.law`; the engine's law is the forecast's.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.RealWinterExample

open Merrillfront Merrillfront.Law Merrillfront.Law.Engine Merrillfront.Law.RustTaxes Merrillfront.Cast
open Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.AccountReturn
  Merrillfront.Simulator.Ledger.HouseholdYear Merrillfront.Simulator.Ledger.RealEngine
  Merrillfront.Simulator.Ledger.ForecastTax Merrillfront.Simulator.Ledger.RealPair
  Merrillfront.Simulator.Ledger.RealClose Merrillfront.Simulator.Ledger.RealCloseExample
  Merrillfront.Simulator.Ledger.RealYearExample Merrillfront.HouseholdExamples
open Merrillfront.Monthly Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.TieState Merrillfront.Simulator.Ledger.TieMonth
  Merrillfront.Simulator.Ledger.TieAny Merrillfront.Simulator.Ledger.Lots Merrillfront.RustBooks
open Merrillfront.Simulator.Ledger.TieExamples (spec identical)

/-! ## 1. The ledger's side -/

/-- 0.73 US dollars a Canadian dollar. -/
abbrev wFx : U64 := rateU

/-- Ada's facts of a month: $150.00 withheld toward Canada. -/
def wFacts : books.ledger.Facts :=
  { TieExamples.noFacts with withheld := Array.make 2#usize [Array.repeat 2#usize 0#u64, Array.make 2#usize [150_00#u64, 0#u64]] }

/-- The run's month of `mo i`. -/
def mU : ℕ → Usize
  | 0 => 0#usize | 1 => 1#usize | 2 => 2#usize | 3 => 3#usize | 4 => 4#usize | _ => 5#usize

/-- **The run's terms**: the examples', on the run's calendar. -/
def wTerms : books.ledger.Terms := { TieExamples.terms 0#u64 with calendar := win.calendar }

/-- **The month `mo i` on the ledger's side**, with the simulator's tax tables: Ada's pay of $3,650.00, $3,500.00
of it deposited, $2,000.00 of flexible spending asked, no order, the year closing at the next year's price
level. -/
def winter (i : ℕ) : Month.Run Tables where
  terms := wTerms
  engine := ⟨us2026, ca2026⟩
  month := mU i
  quote := Lots.Held.par
  fx := wFx
  events := ⟨none, false, false⟩
  told := { (TieExamples.monthOf 0#u64 0#usize Lots.Held.par none 3_500_00#i64).told with
    closing_fx := wFx, level := 1_020_000_000_000#u64
    wages := Array.make 2#usize [Array.make 2#usize [3_650_00#u64, 0#u64], Array.make 2#usize [0#u64, 0#u64]]
    facts := Array.make 2#usize [wFacts, TieExamples.noFacts]
    asked := Array.make 3#usize [0#u64, 2_000_00#u64, 0#u64] }

/-- What the month is told, on the two sides. -/
def args (i : ℕ) : Args Country Person ℕ Wrapper Status Rates 2 Item :=
  { month := mo i, law := StepExamples.law (mo i).taxYear, before := StepExamples.law (mo i).taxYear.before, o := out i }

/-- What the forecast's engine reads of the run. -/
abbrev reads : TieMonth.Reads Tables CarryN Person House := realReads win law

/-- The invariant of the run at the start of `mo i`. -/
abbrev InvAt (i : ℕ) (s : MState spec) : Prop :=
  Inv TieExamples.reading TieExamples.pool TieExamples.person readings identical eng reads (mo i) s (H i)

/-- The growth of nothing corresponds, whatever the readings make of records. -/
theorem grows (i : ℕ) (s : MState spec) (Y : TaxYear) (g : House) :
    GrowIn (winter i) s TieExamples.person Y readings g [] [] where
  goes p h := TieExamples.grow_goes _ _ _ _ _ _ p h
  receipts j r h := by
    rw [TieExamples.receipt_zero _ _ _ _ _ _ h]
    simp [Household.receive, Journal.total, Books.run]
  tallies got add h hadd i k := by
    have z := TieExamples.receipt_zero _ _ _ _ _ _ h
    simp only [Prod.mk.injEq] at z
    obtain ⟨zi, zs, zb⟩ := z
    obtain ⟨_, _, _, _, _, _, -, -, -, V, V1, V2, s0, s1, b0, b1, c0, c1, hV, hV1, hV2, d0, d1, d2,
      a00, a01, a10, a11⟩ := hadd
    rw [zs] at hV; rw [zb] at hV1; rw [zi] at hV2
    simp [Year.fineOf, Year.mulP, top] at hV hV1 hV2
    subst hV hV1 hV2
    have e0 := d0.1; have e1 := d1.1; have e2 := d2.1
    rw [show Tie.receivedFigure (readings.payout k) Y (TieExamples.person i) (g.receive [] []).2.2.1 = 0 from rfl]
    fin_cases i <;> fin_cases k <;> simp <;> omega
  no_pay _ _ := rfl
  no_leave _ _ := rfl
  no_benefit _ _ := rfl
  no_withheld _ _ := rfl

/-- The taxable account's cash, as the ledger's accounts hold it. -/
theorem cash_at {i : ℕ} {s : MState spec} (inv : InvAt i s) :
    cashAt s.g.cash.accounts.val 0 = cash i := by
  have e := inv.1.1.1.cash 0
  exact e.symm.trans (cash_of i)

/-- **The pay and the payment of a month correspond.** -/
theorem income_in (i : Fin 6) (s : MState spec) (inv : InvAt i s) :
    IncomeIn (winter i) s TieExamples.person
      (mo i).taxYear readings (H i)
      (freshDues eng (mo i) (StepExamples.law (mo i).taxYear) (StepExamples.law (mo i).taxYear.before) (H i) (act i)
        (out i))
      (out i).pays [] StepExamples.plans (act i).funding (act i).refundTo ((H i).plan.essentials (mo i))
      (act i).flexible := by
  have len : s.g.cash.accounts.val.length = 2 := inv.1.1.1.accounts
  have hc := cash_at inv
  rw [dues_eq]
  refine
    { taxable := rfl
      pre := ?_
      refund_into := rfl
      ordered := ?_
      asked := ?_
      source := ?_
      income_nonneg := by show (0 : ℤ) ≤ (3_500_00#i64 : I64).val; decide
      received := ?_
      cash_fits := ?_
      covered_fits := fun _ => ?_
      listed := ?_
      plans_pretax := ?_
      no_drawn := fun _ _ _ _ => rfl
      owner0 := ?_
      owner1 := ?_
      withheld := ?_
      fits := ?_
      quiet := fun j k => (by decide +kernel : ∀ (i : Fin 6) (j k : Fin 2), receivedFigure (readings.payout k)
        (mo i).taxYear (TieExamples.person j) ((H i).receive (out i).pays []).2.2.1 = 0) i j k }
  · show PayCash.PayCashPre spec s (winter i).payArgs
    simp [PayCash.PayCashPre, len, winter, wTerms, TieExamples.terms, Run.payArgs]
  · clear hc len inv s; revert i; decide +kernel
  · clear hc len inv s; revert i; decide +kernel
  · clear hc len inv s; revert i; decide +kernel
  · clear hc len inv s; revert i; decide +kernel
  · show PayCash.cashIn s.g.cash.accounts.val _ _ ≤ _
    rw [show PayCash.cashIn s.g.cash.accounts.val (winter i).terms.cash_order.val (winter i).terms.pretax.val = cashAt s.g.cash.accounts.val 0 by
      simp [PayCash.cashIn, winter, wTerms, TieExamples.terms, PayCash.payOrder]]
    exact TiePayCash.cashAt_le _ _
  · show (cashAt s.g.cash.accounts.val 0 : ℤ) + _ - _ - _ ≤ _
    rw [hc]
    clear hc len inv s; revert i; decide +kernel
  · clear hc len inv s; revert i; decide +kernel
  · clear hc len inv s; revert i; decide +kernel
  · clear hc len inv s
    refine ⟨⟨0, ?_, ?_⟩, ⟨5_000_00, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert i <;>
      decide +kernel
  · clear hc len inv s
    refine ⟨⟨0, ?_, ?_⟩, ⟨0, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert i <;>
      decide +kernel
  · clear hc len inv s; revert i; decide +kernel
  · clear hc len inv s
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> revert i <;> decide +kernel

/-- **A month's settlement is told as the tie asks.** -/
theorem month_in (i : Fin 6) (s : MState spec) (inv : InvAt i s) :
    MonthIn (winter i) s TieExamples.person
      (mo i).taxYear readings StepExamples.plans eng (mo i) (StepExamples.law (mo i).taxYear)
      (StepExamples.law (mo i).taxYear.before) (H i) (act i) (out i) := by
  have paying : ∀ k : Fin 2, _ := fun k => TieExamples.law_paying (mo i).taxYear
    (by clear inv s; revert i; decide) k
  have paying' : ∀ k : Fin 2, _ := fun k => TieExamples.law_paying (mo i).taxYear.before
    (by clear paying inv s; revert i; decide) k
  refine
    { no_events := rfl
      year_two := by clear paying paying' inv s; revert i; decide
      calendar := by clear paying paying' inv s; revert i; decide
      countries := by decide
      paying := fun k => ⟨(paying k).1, (paying' k).1⟩
      replacing := fun k => (paying' k).2
      read_withheld := by clear paying paying' inv s; revert i; decide +kernel
      pays_year := by clear paying paying' inv s; revert i; decide +kernel
      payouts_year := by simp [out]
      dues_fit := by rw [dues_eq]; clear paying paying' inv s; revert i; decide +kernel
      bill_fits := by rw [dues_eq]; clear paying paying' inv s; revert i; decide +kernel
      on_account_fit := by rw [dues_eq]; clear paying paying' inv s; revert i; decide +kernel
      left_fits := fun h k => by
        rw [before_eq]; clear paying paying' inv s; revert h; revert k; revert i; decide +kernel
      fits_jan := fun h k => by
        rw [before_eq]; clear paying paying' inv s; revert h; revert k; revert i; decide +kernel
      no_sells := rfl
      no_buys := rfl
      no_transfers := rfl
      no_fee := rfl
      no_contributions := rfl
      no_withdrawals := rfl
      ordered := rfl
      pays_early := by clear paying paying' inv s; revert i; decide +kernel
      payouts_late := by simp [out]
      income := income_in i s inv
      growth := fun _ _ _ s3 _ _ _ => grows i s3 _ _ }

/-! ## 2. The months begin -/

/-- **From March on, the state a month begins with stands for the household**, for the forecast's engine. -/
theorem stands_at {i : ℕ} {s : MState spec} (inv : InvAt i s) (late : ¬ TieDues.calendar (mo i) ≤ 2)
    (fits : TieGains.YearFits TieExamples.reading (mo i).taxYear (H i).register) :
    Stands win (H i) (mo i).taxYear (CloseOk.stateOf s.g) := by
  obtain ⟨corr, -, -, -, rows, gains, -, cc, lv, -, dd⟩ := inv
  refine ⟨corr.1.2.1, corr.1.2.2.1, rows, gains.2.2 fits, ?_, lv, deaths_read win law dd⟩
  have e := cc (StepExamples.law _) ()
  unfold TieCarry.carryInto at e
  rw [ite_eq_right late] at e
  exact e.symm

/-- **The ledger begins a month in which an instalment of the open year falls**: its engine assesses the year
so far, and the estimate made of that tax fits, each country's tax, the year's withholding and what was
demanded on account of it being small (`2^50` cents). -/
theorem begins_returns {i : ℕ} {s : MState spec} (inv : InvAt i s) (rate : s.lots.fx = wFx)
    (cal : win.calendar.start.val + (mU i).val = (mo i).index)
    (falls : BeginMonth.falling ((mo i).index % 12 + 1) = true) (late : ¬ TieDues.calendar (mo i) ≤ 2)
    (fits : TieGains.YearFits TieExamples.reading (mo i).taxYear (H i).register)
    (fit : YearFit win law (H i) (mo i).taxYear)
    (within : ∃ Yh, householdYear win (H i) (mo i).taxYear = some Yh ∧ Within (figuresOf law Yh) (keptBy law Yh))
    (level : win.level (mo i).taxYear ≤ 2048 * Ledger.rate)
    (tax : ∀ k : Fin 2, ((eng (mo i).taxYear (StepExamples.law _) (H i) ()).tax (readings.country k)).due ≤ 2 ^ 50 ∧
      ((eng (mo i).taxYear (StepExamples.law _) (H i) ()).tax (readings.country k)).refund ≤ 2 ^ 50)
    (held : ∀ j k : Fin 2, Tie.withheldFigure (readings.withheld k) (mo i).taxYear (TieExamples.person j)
      (H i).withheld ≤ 2 ^ 50)
    (paid : ∀ k : Fin 2, TaxDue.onAccount (H i).demanded (readings.country k) (mo i).taxYear ≤ 2 ^ 50) :
    ∃ s0, beginPhase engine (winter i) s s.lots.fx = Result.ok s0 := by
  have sd := stands_at inv late fits
  have dated : (dayOf win.calendar (mU i)).taxYear = (mo i).taxYear := by
    show (⟨(win.calendar.start.val + (mU i).val) / 12⟩ : TaxYear) = ⟨(mo i).index / 12⟩
    rw [cal]
  have lok : LawOk win law := law_ok _ (fun _ => rfl) fun _ => rfl
  obtain ⟨_, ht, t, rfl, -⟩ := Journal.ok_of_spec
    (real_assesses win law lok (H i) (mo i).taxYear (mU i) s.g wFx none dated rfl sd fit within level
      (fun _ e => nomatch e)).1
  have ix := (real_close (Election := Unit) win law country (by decide) lok (H i) _ (mU i) _ wFx dated rfl sd fit t ht
    (StepExamples.law _) ()).1
  obtain ⟨du, dc, hd⟩ := Figures.arr2v t.due
  have nom : ∀ k : Fin 2, ∃ v, Closes.nominalV (t.due.val[k.val]!).val s.g.tallies.level.val = some v ∧
      v.natAbs ≤ 2 ^ 50 := by
    intro k
    have e := ix k
    obtain ⟨b1, b2⟩ := tax k
    unfold IndexedLaw.indexedAssessment at e
    split at e
    · rename_i v b hv hb
      rw [show (eng (mo i).taxYear (StepExamples.law _) (H i) ()).tax (readings.country k) = _ from
        (Option.some.inj e).symm] at b1 b2
      exact ⟨v, hv, by simp only at b1 b2; omega⟩
    · cases e
  obtain ⟨u, hu, bu⟩ := nom 0
  obtain ⟨c, hc, bc⟩ := nom 1
  simp only [hd] at hu hc
  have hw := inv.1.1.2.1.withheld
  have w00 := (hw 0 0).trans_le (held 0 0)
  have w10 := (hw 1 0).trans_le (held 1 0)
  have w01 := (hw 0 1).trans_le (held 0 1)
  have w11 := (hw 1 1).trans_le (held 1 1)
  have ow := inv.2.1.this.demanded
  have tr : TieDues.turned (TieDues.calendar (mo i)) s.g.owing = s.g.owing := by
    unfold TieDues.turned; rw [ite_eq_right (by omega)]
  rw [tr] at ow
  have p0 := (ow 0).trans_le (paid 0)
  have p1 := (ow 1).trans_le (paid 1)
  obtain ⟨res, hres, got⟩ := Journal.ok_of_spec (estimate_open_spec t (CloseOk.stateOf s.g) du dc hd)
  have dem : (demandedOf (CloseOk.stateOf s.g)).1 ≤ 2 ^ 50 ∧ (demandedOf (CloseOk.stateOf s.g)).2 ≤ 2 ^ 50 := by
    unfold demandedOf
    split
    · exact ⟨p0, p1⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨v, hv⟩ : ∃ v, estimateV du.val dc.val (Figures.rowsOf (CloseOk.stateOf s.g).annual.withheld)
      (demandedOf (CloseOk.stateOf s.g)) (CloseOk.stateOf s.g).tallies.level.val = some v := by
    generalize demandedOf (CloseOk.stateOf s.g) = d at dem
    have hW : Closes.withheldV (Figures.rowsOf (CloseOk.stateOf s.g).annual.withheld) =
        some (Tie.figureAt s.g.annual.withheld 0 0 + Tie.figureAt s.g.annual.withheld 1 0,
          Tie.figureAt s.g.annual.withheld 0 1 + Tie.figureAt s.g.annual.withheld 1 1) := by
      unfold Closes.withheldV
      refine ite_eq_left ?_
      change Tie.figureAt s.g.annual.withheld 0 0 + Tie.figureAt s.g.annual.withheld 1 0 ≤ top ∧
        Tie.figureAt s.g.annual.withheld 0 1 + Tie.figureAt s.g.annual.withheld 1 1 ≤ top
      simp only [Fin.val_zero, Fin.val_one] at w00 w10 w01 w11
      unfold top
      omega
    unfold estimateV
    rw [hW]
    simp only [Option.bind_some, Closes.leftV, CloseOk.stateOf]
    erw [hu, hc]
    simp only [Option.bind_some]
    rw [ite_eq_left]
    · exact ⟨_, rfl⟩
    · simp only [Fin.val_zero, Fin.val_one] at w00 w10 w01 w11
      unfold Year.dueP clampV Ledger.lo Ledger.hi
      omega
  rw [hv] at got
  obtain ⟨e, rfl, -⟩ := TieExamples.got_some got
  have hb : books.ledger.estimate_ahead engine (CloseOk.stateOf s.g) (winter i).engine (winter i).terms.calendar (mU i) s.lots.fx =
      Result.ok (.Ok (), { CloseOk.stateOf s.g with estimate := e.2 }) := by
    rw [rate, BeginMonth.begin_month_estimate, show (winter i).terms.calendar = win.calendar from rfl,
      BeginMonth.monthOf_calendar (c := win.calendar) cal, falls]
    simp only [↓reduceIte]
    erw [ht]
    simp only [bind_ok]
    rw [hres]
    simp only [bind_ok]
  unfold beginPhase Ghost.begin
  erw [hb]
  simp only [bind_ok]
  erw [accept_ok.mpr rfl]
  simp [keep]

/-- **Each month begins as the tie asks**: December and March with the estimate of the open year, the others with
nothing. -/
theorem begins (i : Fin 6) (s : MState spec) (inv : InvAt i s) (rate : s.lots.fx = wFx) :
    ∃ s0, Begins TieExamples.reading TieExamples.pool engine (winter i) readings reads s s0 (args i) (H i) := by
  have cal : win.calendar.start.val + (mU i).val = (mo i).index := by clear rate inv s; revert i; decide
  by_cases f : i = 2 ∨ i = 5
  · obtain ⟨fit, within, gfit⟩ : Fitted i (mo i).taxYear := by
      rcases f with rfl | rfl
      · exact fitted (.inl rfl)
      · exact fitted (.inr (.inr rfl))
    obtain ⟨s0, h0⟩ := begins_returns inv rate cal (by clear cal rate inv s fit within gfit; revert i; decide)
      (by clear cal rate inv s fit within gfit; revert i; decide) gfit fit within
      (by clear cal rate inv s fit within gfit; revert i; decide +kernel)
      (fun k => by rw [open_eq i f]; clear cal rate inv s fit within gfit; revert i; revert k; decide +kernel)
      (by clear cal rate inv s fit within gfit; revert i; decide +kernel)
      (by clear cal rate inv s fit within gfit; revert i; decide +kernel)
    exact ⟨s0, h0, fun _ _ => ⟨⟨rfl, by rw [rate]; rfl⟩, fit, gfit⟩⟩
  · refine ⟨s, beginPhase_idle s _ ?_, fun k hk => absurd hk ?_⟩
    · rw [show (winter i).month = mU i from rfl, show (winter i).terms.calendar = win.calendar from rfl, BeginMonth.monthOf_calendar (c := win.calendar) cal]
      clear cal rate inv s; revert i; decide
    · clear cal rate inv s; revert k; revert i; decide +kernel

/-! ## 3. The months run -/

/-- **December's close is told as the tie asks**, at a state that stands for the household it leaves. -/
theorem december_closes (s4 : MState spec) (sd : Stands win (H 3) ⟨2028⟩ (CloseOk.stateOf s4.g)) :
    CloseIn engine (winter 2) s4 (mo 2) readings eng reads (H 3) := by
  obtain ⟨fit, within, gfit⟩ : Fitted 3 ⟨2028⟩ := fitted (.inr (.inl rfl))
  have dated : (dayOf win.calendar 2#usize).taxYear = ⟨2028⟩ := by decide +kernel
  have ran := real_assesses win law (law_ok _ (fun _ => rfl) fun _ => rfl) (H 3) ⟨2028⟩ 2#usize s4.g wFx none dated
    rfl sd fit within (by decide +kernel) (fun _ e => nomatch e)
  constructor
  · rfl
  · exact fun _ => ran
  · intro _; decide +kernel
  · intro _; show (2#usize).val < Usize.max; scalar_tac
  · intro _
    rw [show (winter 2).told.level = 1_020_000_000_000#u64 from rfl, show reads.level = win.level from rfl]
    decide +kernel
  · exact fun _ => ⟨rfl, (by decide +kernel : wFx.val = win.fx (mo 2).taxYear)⟩
  · exact fun _ => ⟨fit, gfit⟩

/-- **A month of the run leaves the lots at the month's rate**, at which the next begins. -/
theorem winter_rate {I : books.postings.Lots Lots.Inheriting} {i : ℕ} {s s' : MState spec}
    (ran : Ran I TieExamples.reading TieExamples.pool engine (winter i) s s') : s'.lots.fx = wFx := by
  obtain ⟨-, -, s4, -, -, -, -, h⟩ := ran
  obtain ⟨s5, h5, h⟩ := bind_returned h
  obtain ⟨s6, h6, h5⟩ := bind_returned (show (do
    let s1 ← deathPhase Lots.inheritingBI (s4.stepped ((winter i).quiet _)) ((winter i).quiet _)
    deathsPhase Lots.inheritingBI s1 []) = Result.ok s5 from h5)
  obtain rfl := Result.ok_injective h5
  rw [TieDeathMonth.yearPhase_lots h, deathPhase_none_lots rfl h6]
  rfl

/-- **A month of the run is told as `Case.For` asks**, at the state it begins with; in December, the close's
engine returning taxes that fit is `RealClose.real_assesses` of the state the settlement leaves
(`RealMonth.settled_stands`). -/
theorem month_runs {U : Lots.Inheriting → ℕ → ℕ} (I : books.postings.Lots Lots.Inheriting)
    (hj : Execute.ListedJournal I U spec) (i : Fin 6) (s : MState spec) (inv : InvAt i s)
    (rate : s.lots.fx = wFx) :
    ∃ s', Ran I TieExamples.reading TieExamples.pool engine (winter i) s s' ∧ InvAt (i + 1) s' ∧ s'.lots.fx = wFx := by
  have lok : LawOk win law := law_ok _ (fun _ => rfl) fun _ => rfl
  have ag := real_agrees (W := Wrapper) (Status := Status) (Election := Unit) (Rates := Rates) win law country
    (by decide) lok
  have loc := real_local (W := Wrapper) (Status := Status) (Election := Unit) (Rates := Rates) win law country
  obtain ⟨s0, b⟩ := begins i s inv rate
  have inv0 : InvAt i s0 := inv.begun _ _ _ _ _ _ _ (beginPhase_keeps b.runs)
  let k : Case I TieExamples.reading TieExamples.pool (winter i) s0 (H i) (args i) :=
    .quiet ⟨rfl, rfl⟩
  have kin : k.In I TieExamples.reading TieExamples.pool (winter i) TieExamples.person readings
      StepExamples.plans identical eng (act i) := month_in i s0 inv0
  obtain ⟨sells, hS, R⟩ := month I TieExamples.reading TieExamples.pool engine (winter i) TieExamples.person readings
    StepExamples.plans identical eng reads hj loc ag ag s s0 (H i) (args i) (Follows.refl _ _ _) inv b k
  obtain rfl : sells = [] := hS
  have next : (Merrillfront.step StepExamples.plans identical eng (args i).month (args i).law (args i).before (H i)
      (act i) (args i).o).1 = H (i + 1) := step_eq i
  refine Exists.elim (R (act i) rfl ⟨kin, fun s3 r s4 ht hs => Or.inl ⟨rfl, _, rfl, rfl, fun s5 h5 => ?_⟩⟩)
    fun s' ⟨ran, inv'⟩ => ⟨s', ran, by rw [next] at inv'; exact inv', winter_rate ran⟩
  · rw [next]
    by_cases d : i = 2
    · subst d
      obtain ⟨fit, within, gfit⟩ : Fitted 3 ⟨2028⟩ := fitted (.inr (.inl rfl))
      have est := b.estimate _ _ _ _ _ _ _ _ _ ag inv
      obtain ⟨_, hS', D⟩ := RealMonth.settled_stands I win law country TieExamples.pool (winter 2) StepExamples.plans
        identical hj s0 (H 2) (args 2) rfl (by decide) est inv0 k
      obtain rfl := hS'
      have sd := (congrArg (fun h : House => Stands win h (args 2).month.taxYear (CloseOk.stateOf s4.g)) next).mp
        (D (act 2) rfl kin s3 r s4 ht hs
          ((congrArg (fun h : House => TieGains.YearFits win.Rl (args 2).month.taxYear h.register) next).mpr gfit))
      exact december_closes s5 (RealMonth.ended_stands sd rfl h5)
    · have no := (by decide : ∀ i : Fin 6, i ≠ 2 → ¬ (args i).month.index % 12 + 1 = 12) i d
      exact ⟨rfl, fun h => absurd h no, fun h => absurd h no, fun h => absurd h no, fun h => absurd h no,
        fun h => absurd h no, fun h => absurd h no⟩

/-! ## 4. The opening in October -/

/-- **2027 as the opening states it**: $5,000.00 of Canadian tax, the base of 2028's instalments, three of them
demanded. -/
def wPos : books.ledger.Position :=
  ⟨Array.make 2#usize [0#i64, 5_000_00#i64], Array.repeat 2#usize 0#u64, Array.repeat 2#usize 0#u64,
    Array.make 2#usize [0#u64, 5_000_00#u64], Array.repeat 2#usize 0#u64, Array.make 2#usize [0#u64, 3_750_00#u64]⟩

/-- The tax owing the opening makes of it. -/
def wOwing : books.ledger.Owing :=
  ⟨{ base := Array.repeat 2#usize 0#u64, demanded := Array.repeat 2#usize 0#u64,
      closed := some ⟨Array.make 2#usize [0#i64, 5_000_00#i64], Array.repeat 2#usize 0#u64,
        Array.make 2#usize [0#u64, 5_000_00#u64]⟩,
      assessed := true, settled := Array.repeat 2#usize true },
    { base := Array.make 2#usize [0#u64, 5_000_00#u64], demanded := Array.make 2#usize [0#u64, 3_750_00#u64],
      closed := none, assessed := false, settled := Array.repeat 2#usize false }⟩

theorem w_opens : books.ledger.opening_owing 10#u32 wPos = Result.ok (core.result.Result.Ok wOwing) := by
  have fits : TieDues.OpeningFits (10#u32 : U32).val wPos := by
    refine ⟨by decide, by decide, fun h => absurd h (by decide), fun k => ?_⟩
    rcases TieDues.fin2 k with rfl | rfl <;> simp [wPos, TieDues.LeftFits]
  rw [TieDues.opening_owing_eq _ wPos fits (by decide) (Array.make 2#usize [0#i64, 5_000_00#i64])
    (fun k => by rcases TieDues.fin2 k with rfl | rfl <;> simp [wPos])]
  unfold TieDues.openedBefore TieDues.openedThis wOwing
  simp [wPos]
  rfl

/-- **The ledger's figures at the opening**: $1,000.00 in the taxable account; nine pays and their
withholding, the sale's row and gains; the loss and the tax owing carried in; Canada's three instalments. -/
def wGhost : Journal.Ghost Country Person ℕ Wrapper 2 :=
  { TieExamples.ghost 1_000_00#u64 0#u64 1_000_000_000_000#u64 with
    tallies := ⟨Array.make 2#usize [Array.make 3#usize [0#i64, 30_000_00#i64, 41_095_89#i64],
        Array.repeat 3#usize 0#i64], rows, Array.repeat 2#usize (Array.repeat 2#usize 0#u64),
      Array.make 2#usize [Array.make 3#usize [2_000_00#u64, 0#u64, 0#u64], Array.repeat 3#usize 0#u64],
      Array.make 2#usize [5_000_00#u64, 0#u64], 1_000_000_000_000#u64⟩
    pay := ⟨Array.make 2#usize [Array.make 2#usize [32_850_00#u64, 45_000_00#u64], Array.repeat 2#usize 0#u64]⟩
    annual := ⟨Array.repeat 2#usize (Array.repeat 4#usize 0#u64), Array.repeat 2#usize (Array.repeat 2#usize 0#u64),
      Array.make 2#usize [Array.make 2#usize [0#u64, 1_350_00#u64], Array.repeat 2#usize 0#u64]⟩
    owing := wOwing }

/-- **The ledger's state at the opening**, at the run's rate. -/
noncomputable def wStart : MState spec :=
  let s := TieExamples.state 1_000_00#u64 0#u64 1_000_000_000_000#u64 0#u64
  { s with g := wGhost, lots := { s.lots with fx := wFx } }

/-- **The request of the opening** in October: the examples' accounts, with the figures of the year so far
and the tax position of 2027. -/
def wRequest : books.ledger.Opening :=
  { TieExamples.openingOf 1_000_00#u64 0#u64 1_000_000_000_000#u64 10#u32 with
    tallies := wGhost.tallies, pay := wGhost.pay, annual := wGhost.annual, position := wPos, fx := wFx }

/-- **The ledger opens the request** to that state. -/
theorem w_opened : TieOpen.Opened wRequest wStart :=
  TieExamples.figures_open _ _ (alloc.vec.Vec.new _) 10#u32 _ _ _ wPos wOwing w_opens wFx 0#u64 _
    (TieExamples.none_received _)

/-- **The opening of the tax** in October. -/
theorem w_tax : TieDues.OpeningIn readings.country (mo 0) (H 0) 10#u32 wPos where
  month := by decide
  assessed_before k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  base_before k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  this_unassessed k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  withheld_before k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  paid_before k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  paid_this k := by rcases TieDues.fin2 k with rfl | rfl <;> decide +kernel
  nothing_later j Y hY := by
    have : (mo 0).taxYear.year = 2028 := by decide
    have h2 : ¬ Y.year < 2028 := by omega
    have h3 : (⟨2028⟩ : TaxYear) ≠ Y := fun e => by rw [← e] at hY; exact absurd hY (by decide)
    simp [H, demanded, assessed, stated, TaxDue.onAccount, h2, h3]
  dated := by unfold TieDues.Dated; decide +kernel

/-- At one rate throughout, each month reads the run itself. -/
theorem rate_at (m : Month) : win.at (fun _ => fx) m = win := by
  unfold Run.at
  simp only [ite_self]
  rfl

/-- No record holds anything in the taxable account in a later year. -/
theorem later_none (j : Country) (p : Person) (y : ℕ) (hy : (mo 0).taxYear.year < y) :
    TieBasket.residual (H 0).register j p TieExamples.reading.taxable y = 0 := by
  have e : (mo 0).taxYear.year = 2028 := by decide
  have ne : sold.date.taxYear.year ≠ y := by show 2028 ≠ y; omega
  cases p <;> simp [TieBasket.residual, TieBasket.gainsIn, TieBasket.soldIn, H, ne, Books.Register.empty]

/-- The books open as `TieExamples.house` opens, with $1,000.00. -/
theorem books_eq : (H 0).books = (TieExamples.house (1_000_00#u64 : U64).val (0#u64 : U64).val).books := by
  show TieExamples.openBooks (cash 0) 0 = TieExamples.openBooks _ _
  rw [show cash 0 = (1_000_00#u64 : U64).val by decide +kernel]
  rfl

theorem opening_lots : TieOpen.LotsOpeningIn TieExamples.reading TieExamples.pool wRequest [] TieExamples.title
    [TieExamples.rrspLot] (H 0) := by
  have l := TieExamples.opening_lots 1_000_00#u64 0#u64 1_000_000_000_000#u64 10#u32
  constructor
  · exact l.stated
  · exact l.purchase
  · exact l.titled
  · rw [books_eq]; exact l.opened
  · rw [books_eq]; exact l.us_lot
  · rw [books_eq]; exact l.ca_pool
  · exact l.sheltered
  · rw [books_eq]; exact l.unpooled

/-- **The run at the opening is as the tie's opening asks**, of the real pair (`RealPair.real_tied`): so every run
of months from October 2028 ties, whatever its months are told. -/
theorem opening_ties {U : Lots.Inheriting → ℕ → ℕ} (I : books.postings.Lots Lots.Inheriting)
    (hj : Execute.ListedJournal I U spec) (n : ℕ) :
    Tied I TieExamples.reading TieExamples.pool engine TieExamples.person readings StepExamples.plans identical wTerms
      (fun m => assessOf (Election := Unit) (Rates := Rates) (win.at (fun _ => fx) m) (law.at (win.at (fun _ => fx) m)) country)
      (fun m => realReads (win.at (fun _ => fx) m) (law.at (win.at (fun _ => fx) m))) n (mo 0) wStart (H 0) := by
  refine real_tied I win law country (by decide) (law_ok _ (fun _ => rfl) fun _ => rfl) (fun _ => fx)
    TieExamples.pool wTerms rfl StepExamples.plans identical hj wStart (H 0) wRequest [] TieExamples.title
    [TieExamples.rrspLot] (mo 0) w_opened ?_ opening_lots w_tax ?_ ?_ (fun h => absurd h (by decide)) ?_ rfl (by decide +kernel) ?_ n
  · have c := TieExamples.opening_cash 1_000_00#u64 0#u64 1_000_000_000_000#u64 10#u32 (mo 0).taxYear
      (person := TieExamples.person) (R := readings)
    exact ⟨by rw [books_eq]; exact c.cash, fun a ne k => (c.units a ne k).trans
        (by unfold blockShares; rw [books_eq]; rfl), ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩, ⟨by decide +kernel⟩, rfl, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨by decide +kernel, fun k t hk ht => ?_⟩
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    all_goals decide +kernel
  · refine ⟨fun j p y hy => ?_, by decide +kernel, fun _ k hk => ?_⟩
    · exact later_none j p y hy
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      all_goals exact ⟨by decide +kernel, by decide +kernel⟩
  · intro L el
    unfold TieCarry.carryInto
    rw [ite_eq_right (by decide)]
    decide +kernel
  · intro k
    exact ⟨fun _ => by fin_cases k <;> rfl, fun m hm => by fin_cases k <;> cases hm⟩

/-- **October 2028 to March 2029 with the real engine.** -/
theorem winter_ran {U : Lots.Inheriting → ℕ → ℕ} (I : books.postings.Lots Lots.Inheriting)
    (hj : Execute.ListedJournal I U spec) :
    ∃ S : ℕ → MState spec, S 0 = wStart ∧
      (∀ i, i < 6 → Ran I TieExamples.reading TieExamples.pool engine (winter i) (S i) (S (i + 1))) ∧
      ∀ i ≤ 6, InvAt i (S i) := by
  have start : InvAt 0 wStart := by
    have h := (opening_ties I hj 0).1
    simp only [rate_at] at h
    exact h
  have all : ∀ n, n ≤ 6 → ∃ S : ℕ → MState spec, S 0 = wStart ∧
      (∀ i, i < n → Ran I TieExamples.reading TieExamples.pool engine (winter i) (S i) (S (i + 1))) ∧ (∀ i ≤ n, InvAt i (S i)) ∧
      (S n).lots.fx = wFx := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨fun _ => wStart, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun i h => by obtain rfl := Nat.le_zero.mp h; exact start, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨S, h0, ran, inv, rate⟩ := ih (by omega)
      obtain ⟨s', r', inv', rate'⟩ := month_runs I hj ⟨n, by omega⟩ (S n) (inv n le_rfl) rate
      refine ⟨fun m => if m ≤ n then S m else s', by simpa using h0, fun i hi => ?_, fun i hi => ?_,
        by simpa using rate'⟩
      rotate_left
      · rcases Nat.le_succ_iff.mp hi with h | rfl
        · simpa only [h, ↓reduceIte] using inv i h
        · simpa using inv'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · simpa only [show i ≤ n by omega, show i + 1 ≤ n by omega, ↓reduceIte] using ran i h
      · simpa using r'
  obtain ⟨S, h0, ran, inv, -⟩ := all 6 le_rfl
  exact ⟨S, h0, ran, inv⟩

/-- **The household of April 2029**: $8,651.74 in the taxable account, 2028 assessed at $13,169.15 US to Canada
and nothing to the US, five instalments demanded toward Canada and the US's last of nothing. -/
theorem april : (H 6).books.holdings.cash 0 = 8_651_74 ∧
    (H 6).assessed .canada ⟨2028⟩ = some ⟨13_169_15, 0, 8_201_14⟩ ∧ (H 6).assessed .us ⟨2028⟩ = some ⟨0, 0, 0⟩ ∧
    (H 6).demanded.map (·.amount) = [1_250_00, 1_250_00, 1_250_00, 1_250_00, 0, 98_26] := by decide +kernel

end Merrillfront.Simulator.Ledger.RealWinterExample
