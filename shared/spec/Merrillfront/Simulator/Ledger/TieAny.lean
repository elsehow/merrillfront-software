module

public import Merrillfront.Simulator.Ledger.TieTradeMonth
public import Merrillfront.Simulator.Ledger.TieOpen
public import Merrillfront.Simulator.Ledger.TieDues
public import Merrillfront.Simulator.Ledger.TieLast
public import Merrillfront.Simulator.Ledger.TieDied
public import Merrillfront.Simulator.Ledger.TieRows
public import Merrillfront.Simulator.Ledger.TieGains
public import Merrillfront.Simulator.Ledger.TieCarry
public import Merrillfront.Simulator.Ledger.ForecastTax

/-!
# Any month, and runs of months, of the ledger against the specification's `step`

The month's settlement is tied for each kind of order, each one theorem: an empty order
(`TieMonth.quiet_month`, with the taxable lots `TieDeathMonth.quiet_month_lots`), an order that only
withdraws (`TieTradeMonth.drawing_month`) and one that trades (`TieTradeMonth.trading_month`), all for the
real lots (`Lots.inheritingSpec`), of the month without its life events. The deaths at the month's end
are tied after any of them, in turn (`spouses`, from `TieDied.died_after`; the last death
`TieDied.died_last`): the ledger passes them in the close's death phase, the specification's `step`
before it settles, and with the register clear the two agree. The close after them is tied in any month
(`close_month`, `close_last`). Each goes from a state that stands for a household
with a clear register to a state that stands for the household `step` gives, whose register is clear.
That is the invariant of a run at the start of a month (`Inv`): the ledger's state stands for the
household, cash and taxable lots, with the dues it carries unpaid (`CorrAll`), its tax owing stands for
the household's tax as the month reads it (`TieDues.DuesCorr`), nothing in its register can replace
anything (`TieBasket.Clear`), its year's sale rows stand for the household's taxable sales of the year
(`TieRows.RowsCorr`), its gain tallies for those rows' gains and what the household's records realized
beyond its sales (`TieGains.GainsCorr`), and its carried losses and Canadian tax owing for the carry into
the open year (`TieCarry.CarryCorr`).

* Section 1: what carries from one month to the next besides the invariant: which accounts are plans
  (`step_isPlan`), read by `IncomeIn.plans_pretax` and `TieDrawMonth.DrawIn`.
* Section 2: **the month's close** after its death phase (`close_month`): before December it leaves the
  book; in December it closes the year, and the state after stands for the household at the start of
  the next year; and **the run's last close** (`close_last`, told as `LastIn` says): it closes the year so
  far and leaves in the bill what was carried and the ending's balances (`TieLast.left_over_ending`).
* Section 3: what one month is told (`Args`), what kind of order it has on the ledger's side (`Case`),
  the sales its action makes (`Case.Sells`: none unless the order trades, then the order's sheltered
  sales, named, and its taxable ones, the picks' lots as the lots' reading places them), what the
  specification's action must be told for its settlement (`Case.In`), its life events (`Passes`: deaths
  of a spouse in turn, `Spouses`; `PassesLast`: those and then the last death), and with its close
  (`Case.For`, or for the run's last `Case.ForLast` or, ending with the last death, `Case.ForLastDied`);
  the settlement of any month (`settles`), the death phase after it (`passes`, `passes_last`; its gain
  tallies `spouses_gains`, `passes_gains`), **any
  month `Case.For` allows** (`month`) and **any last month `Case.ForLast` or `Case.ForLastDied`
  allows** (`last`).
* Section 4: **runs of months**: `Tied n now s h` says that a run from the month `now` whose last month
  is `n` months later ties from `s` and `h`, for each month that `Case.For`, `Case.ForLast` or
  `Case.ForLastDied` allows (see below); `tied` proves it from the invariant by induction, and `opening_tied` from the opening, in any
  month, its tax as the opening's tax position for the year before makes it (`TieDues.OpeningIn`).

**Which months this reaches today.** Every kind of month takes, through `Case.For`, that the law assesses
the year before in February only (`replacing`: each country's period is the encoded law's, so
`TieFallDue.assessing_february`), and that the month's pays and payouts are dated in its tax year. Any
month may have fresh dues, instalments and balances, in February the assessment of the year before, and in
December the year's close (`CloseIn`: the ledger closes exactly in December, the ledger's taxes and
the year's withholding fit the close; with the run's pair agreeing, `Agrees`, the year's law is today's
indexed, `IndexedLaw.TodaysLawIndexed`, and what the year's assessment carries into the next is what the
ledger's tax carries),
or, as the run's last, the close of the year so far and the ending (`LastIn`: the ledger's taxes and the
year's withholding fit the close; with the pair agreeing, the last year's law is today's indexed,
`last_indexed`, of the household the ending assesses it on, `Household.atEnd`). That the year before's close is its
assessment, which January's instalment cap, February's assessment and a January last close read, the run
carries from December's close in `Inv` (`TieDues.Awaiting`), January keeping it (`keeps_january`, `YearLocal`); so it carries
the ledger's carry, which December's close writes and no other phase does, as the carry into the open year
(`TieCarry.CarryCorr`): the year before's assessment's carry until February assesses it, the household's
after. Its life events are none (the shell
passing no death, or calling the ledger's `pass` once with none, as the simulator's shell does: that
call changes only when the last month was closed, which nothing tied reads, `ledger_pass_spec`), or
deaths, each passed by the ledger in turn: of a spouse, whose share the other owner takes (`Passes`), and, in the
run's last month only, after those the last death (`PassesLast`), with which the ledger ends the run. A
month with a life event other than a death is not yet told, so `month`, `last` and `Tied` say nothing of
it.

**After the last death.** The last close after a last death ties the cash, the bill with the ending's
balances, the figures and the tax owing (`Tie.Corr`), and not the lots: the ledger keeps the dead
owner's lots in the other owner's place, the specification passes them to the heirs, whom the ledger does
not name, and no month follows in which the lots would be read. The Canadian gain the
last death deems realized is in the gain tallies as in the household's record (`passes_last`, from
`TieGains.died_gains`), so the year's assessment is the ledger's tax, the pair agreeing (`last_indexed`).

**The worked months** (`TieExamples`) show these hypotheses satisfied: a quiet May, a July that trades
and a December that closes the year, each from an opening (`may_ran`, `july_ran`, `dec_ran`), and a
February that assesses the year before, with a balance left to pay, from a state built to satisfy `Inv`
(`feb_ran`, through `month`); from an opening whose taxable account holds a lot, a July sells half of it
at a gain and buys in the taxable account, on the real lots (`TieGainJuly`, `g_ran`); and a run chains
December, January and February from an opening, one shell counting its months, each month from the
state the month before left (`TieChain`, `chain_ran`); a loss carried across December's close is the carry
into the open year in January and February and the household's after February's assessment, read as the
forecast's engine reads the carry (`TieCarryChain`). A first death and, months later, the last, with
the run's end in the last death's month, are worked on the specification's household and the ledger's
integer death formulas (`LastDeathExample`: a deemed gain taxed in Canada, the US basis stepped up, and
the same with both deaths in one month); no ledger month with a death is yet worked through `month` or
`last`.

**What the tie assumes of the simulator.** Each is how the specification reads the simulator's month, an
input or a reading of it, not a fact the ledger proves:
* one price level a tax year, the level at its first month: the year's amounts are deflated by it once
  and its tax indexed back by it once (`Closes.nominalV`), and the law of each year is today's law indexed
  by it (`IndexedLaw.TodaysLawIndexed`, above);
* the month is the resolution: every due the law dates in the month, whatever its day, is demanded
  before the month's spending, and the month's withholding counts toward its instalments (`step`,
  `Laws.instalments`);
* the household's estimate of each country's tax, which caps its instalments (`Household.estimates`), is
  the ledger's: in a month in which an instalment of the open year falls (`Paying.fallsIn`), the only
  month that reads it, the ledger makes it as the month begins, of the state then (`Begins`), so that, the
  pair agreeing (`Agrees`), it is the year's engine's tax on the books as the month began, less what it
  refunds and, toward Canada, what was withheld (`Begins.estimate`); in January, the estimate of the year just closed is read off
  its close, the year's tax fitting the close (`fits_jan`), `TieFallDue.estimate_before`;
* each death the month tells is on the day the run dates it (`TieMonth.Reads.died`, in `Spouses` and
  `PassesLast`), so that January's step, which adds records of the new year only and assesses nothing, keeps
  the year before (`keeps_january`), and the year's engine, which reads a year's records only (`YearLocal`,
  proved of the forecast's, `RealPair.real_local`), assesses it as before;
* the opening's tax position for the year before is the household's (`TieDues.OpeningIn`): its tax, as
  stated, is the law's of the year before, which February assesses at the stated figures (in an opening in
  January or February, `TieDues.Awaiting` of the opening, taken by `opening_tied`); the
  household filed the year before's return, so the stated US base is §6654(d)(1)(B)(ii)'s prior-year part,
  a 12-month year with a return filed; it pays Canada by the prior-year option capped by its estimate,
  never the CRA's no-calculation option, which would base March and June on the second year before; the
  opening year's figures before the opening are the household's records of those months
  (`TieOpen.OpeningIn.figures`, `payouts`), and its gains and sales to date, which no correspondence
  reads, are what the year's close assesses, the pair agreeing (`Agrees`);
* the month's tax is one net amount: its fresh dues, balances and refunds with what was carried, one
  bill, a net refund received whole in the account the action names (`Action.refundTo`), the taxable
  account here (`IncomeIn.refund_into`);
* the basket's fee is paid from the account the action names (`Action.feeFrom`), the taxable account
  here (`TieExecute.OrderIn.fee_from`), refused when its cash does not cover it, as the ledger refuses;
* every account other than the taxable one is sheltered by every country's law
  (`TieTradeMonth.GateIn.sheltered`, which a trading month takes): a household with an account that only
  one country shelters is not reached, and the simulator cannot be told one. The ledger's accounts are of
  three treatments only (taxable, a pretax plan, and an account every country shelters), it keeps no
  basis outside the taxable account, and so it records neither gains nor losses there; an account one
  country shelters and the other taxes (a TFSA or an RESP held by a US person) has gains and losses the
  ledger cannot record. Each plan a pretax account may be read as is sheltered by both encoded laws
  (`planWrapper_sheltered`). An account of the third treatment is read as a Roth IRA
  (`TieExamples.rothAccount`), on three facts about the household the ledger does not carry: the
  owner's election under Art. XVIII(7) of the treaty to defer Canadian tax on what accrues in it is in
  force; nothing is contributed to it while the owner is resident in Canada (the ledger has no
  contributions, so this is already so); and every payout from it is a qualified distribution under
  §408A(d)(2). The simulator does not model the tax and additional tax on an early distribution of
  earnings, nor the ordering of contributions before earnings. Under these facts both encoded laws
  shelter it, the step's plans pay out of it withholding nothing, and neither return reads its payout
  (`TieExamples.roth_reading`). The encoded TFSA, which the US does not shelter, is no reading of a
  ledger account. A death is told the same of the dead owner's blocks, and that each taxable one is of
  the security of one of the ledger's pools (`TieDied.DeathGain.home`): the household holds no unsheltered
  shares the ledger does not.
Two more are the shell's, outside this tie, which is of the ledger's integer month: each withdrawal from a
pretax account is withheld at its plan's highest required percent toward its plan's one country (the
ledger's `most_withheld_percent` and `withheld_toward`, proved in `Ledger/Withholding.lean`, are what the
shell calls); and the resources the household's rule reads count the tax on the year so far, a refund not
yet demanded counted only once it arrives.

**What a trading month takes of its order.** Not that the order returns: that its every part fits
(`Execute.OrderReturns`): the plan's trades go through (`trade_returns` gives it of a plan that fits),
each sleeve's listed sale is met, the taxable cash with what they pay fits and covers the fee, and the
purchases fit what is left (`Execute.BuyFits`); then the order is carried out (`Execute.execute_returns`).
For the real lots each of these is a fit of the order's own amounts (`Lots.SaleLift.real_order_returns`):
the picks rise through the sleeve's tickets, each selling some units and no more than its lot holds
(`Lots.ListedPlan`), what they are paid fits, and each purchase's cost converts and its index refuses it
not (`Lots.SaleLift.RealBuy`). Besides that, the shell takes what the order carried out and the order's
withdrawals go through (`Case.trading`). Of the basket's gate it takes what the rule's proved loss and
purchase checks (`basket::check_losses`, `basket::check_buys`) accepted, and what they were told of the
basket and the register (`TieTradeMonth.GateIn`, `GateTold`); that the basket leaves nothing to match is
proved from them (`TieTradeMonth.gate_of_checks`).

**What is still owed.**
* a month with a life event other than a death.

**What a month takes of the household's cash order.** Any month takes only that the action's funding
order is the ledger's payment order and lists the taxable account (`IncomeIn.listed`,
`IncomeIn.ordered`), so a cash order of mixed kinds (the taxable account, a plan, an account that is not a plan,
another plan) is reached in any kind of month. A trading month takes besides that the action pays the
basket's fee from the taxable account (`TieExecute.OrderIn.fee_from`), as the ledger does: the
specification refuses a fee that account's cash does not cover, the ledger an order whose taxable cash
after its sales does not cover it, and the tie of the cash makes the two one condition.

**What a month takes of its income.** The simulator's household is one whose income is paid into the
taxable account, which is therefore the account it spends from first; the month's income, even when it
is nothing, is told to the specification as a pay into that account (`IncomeIn.source`: the taxable
account is among the accounts the month's pays deposit into; a pay of nothing deposits nothing there and
still makes it one, as `TieIncome.receive_into` gives). So a ledger month with no income is tied to the
specification's month with one pay of nothing, and is reached; what is not reached is a household whose
income lands elsewhere. The worked months tell their income so (`TieExamples.mayOut`, `julyOut`: one pay
into the taxable account).

**What a trading month takes of the exchange.** The specification counts the cost of each of the
order's taxable purchases as the lots count it (`TieExecute.OrderIn.counted`). For the real lots
`counted_of_rate` gives this of an exchange at the lots' rate, one for one outside Canada and in Canada
the scale of a rate over the lots' `fx`, when each cost converts (`convertV` fits): a fit bound on the
costs. A cost too large to convert is out of range; the lots would count it as nothing in Canada.

No month moves cash between accounts (`no_transfers` of `SettleIn`, `TieTradeMonth.DrawingIn` and
`TieExecute.OrderIn`: the action's `transfers` are none). The ledger has no transfer between accounts, so
this leaves out nothing the ledger does; a withdrawal from a plan into the taxable account is one of the
action's `withdrawals` (`TieDrawMonth.drawOf`), not a transfer. What it leaves out is a basket that moves
cash between the household's own accounts, a top-up of one account from another or a direct rollover
between plans, which the ledger does not do.

**What the opening takes of the household's holdings.** `opening_tied` starts from a household that
opens with blocks in its sheltered accounts as well as lots in its taxable one (`TieOpen.LotsOpeningIn`:
the books are the opening's operations, the taxable lots' and then the sheltered blocks', `xs`): each
sheltered block is in an account other than the taxable one that no country pools, and the ledger holds
of each sheltered account, of each sleeve, as many units as its blocks of the sleeve's security hold
shares (`TieOpen.OpeningIn.units`). The sheltered blocks leave the taxable lots' reading as it was
(`TieOpen.shelter_run`).

What `month` and `last` take of the ledger once for the run: the lots keep their contract for a listed
order (`hj`, which `Lots.inheritingListedJournal` gives for the real lots).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieAny

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.TieState
  Merrillfront.Simulator.Ledger.TieMonth Merrillfront.Simulator.Ledger.TieDeathMonth
  Merrillfront.Simulator.Ledger.TieTradeMonth

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} {N : ℕ} {S Z : Type}
  {Level Spending Market Paid Receipt E A : Type}

/-! ## 1. What carries from month to month -/

/-- **The month keeps which accounts are plans**: no month changes an account's wrapper
(`step_household`), so the household's plans among its accounts are the next month's as they are this
month's. -/
theorem step_isPlan [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) :
    (Merrillfront.step plans identical assess month law before h a o).1.isPlan plans = h.isPlan plans := by
  funext j
  simp only [Household.isPlan, (step_household (plans := plans) (identical := identical) (assess := assess)
    (month := month) (law := law) (before := before) (h := h) (a := a) (o := o)).2.2.2.1]


/-! ## 2. The month's close -/

section Close

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {L : Type} {M : Spec J P Sec W N L}

omit [DecidableEq J] [DecidableEq Sec] in
/-- Of records all dated no later than the tax year `Y`, a later year has no figure. -/
theorem none_later {X : Type} (paid : List X) (date : X → Date) (who : X → P) (Y Y' : TaxYear)
    (hY : Y.year < Y'.year) (d : ∀ p ∈ paid, (date p).taxYear.year ≤ Y.year) (person : P) (f : X → Bool) :
    paid.filter (fun x => decide (who x = person ∧ (date x).taxYear = Y') && f x) = [] := by
  refine List.filter_eq_nil_iff.mpr fun x hx => ?_
  have := d x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  rintro ⟨-, e⟩ -
  rw [e] at this
  omega

theorem figureAt_zeros {n : Usize} (i k : ℕ) (hi : i < 2) (hk : k < n.val) :
    figureAt (IndexedLaw.zeros 2#usize n) i k = 0 := by
  simp only [figureAt, IndexedLaw.zeros, Figures.rowsOf]
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl <;> simp [hk]

omit [DecidableEq J] in
/-- **What the year's close leaves stands for a household whose records are of the year closed or
before**: none of its figures of the next year, nor of its payouts. -/
theorem fresh_figures (person : Fin 2 → P) (Y : TaxYear) (R : Readings J P (Fin N) Item)
    (h : Household J P (Fin N) Sec W Status Item Carry) (d : TieDues.Dated Y h) (tallies : books.ledger.Tallies)
    (hp : tallies.payouts = IndexedLaw.zeros 2#usize 2#usize) :
    FigureCorr person ⟨Y.year + 1⟩ R ⟨IndexedLaw.zeros 2#usize 2#usize⟩
      ⟨IndexedLaw.zeros 2#usize 4#usize, IndexedLaw.zeros 2#usize 2#usize, IndexedLaw.zeros 2#usize 2#usize⟩ h ∧
    PayoutCorr person ⟨Y.year + 1⟩ R tallies h := by
  have hY : Y.year < (⟨Y.year + 1⟩ : TaxYear).year := by simp
  have dp : ∀ p ∈ h.paid, p.date.taxYear.year ≤ Y.year := d.1
  have dw : ∀ w ∈ h.withheld, w.date.taxYear.year ≤ Y.year := d.2
  refine ⟨⟨fun i k => ?_, fun i k => ?_, fun i k => ?_, fun i k => ?_⟩, ⟨fun i k => ?_⟩⟩
  · rw [figureAt_zeros _ _ i.isLt k.isLt]
    unfold paidFigure
    rw [none_later h.paid (·.date) (·.person) Y _ hY dp (person i)]; rfl
  · rw [figureAt_zeros _ _ i.isLt k.isLt]
    unfold paidFigure
    rw [none_later h.paid (·.date) (·.person) Y _ hY dp (person i)]; rfl
  · rw [figureAt_zeros _ _ i.isLt k.isLt]
    unfold paidFigure drawnFigure
    rw [none_later h.paid (·.date) (·.person) Y _ hY dp (person i),
      none_later h.paid (·.date) (·.person) Y _ hY dp (person i)]; rfl
  · rw [figureAt_zeros _ _ i.isLt k.isLt]
    unfold withheldFigure
    rw [show (h.withheld.filter fun w => decide (w.person = person i ∧ w.date.taxYear = ⟨Y.year + 1⟩)) = [] from
      List.filter_eq_nil_iff.mpr fun x hx => by
        have := dw x hx
        simp only [decide_eq_true_eq, not_and]
        intro _ e
        rw [e] at this
        simp at this]
    rfl
  · rw [hp, figureAt_zeros _ _ i.isLt k.isLt]
    unfold receivedFigure
    rw [none_later h.paid (·.date) (·.person) Y _ hY dp (person i)]; rfl

/-- **Of withholdings all dated no later than the tax year `Y`, the next year has none**: none the
readings read, and none toward any country. -/
theorem withheld_later (person : Fin 2 → P) (R : Readings J P (Fin N) Item) (Y : TaxYear)
    (h : Household J P (Fin N) Sec W Status Item Carry) (d : TieDues.Dated Y h) (k : Fin 2) :
    withheldFigure (R.withheld k) ⟨Y.year + 1⟩ (person 0) h.withheld +
      withheldFigure (R.withheld k) ⟨Y.year + 1⟩ (person 1) h.withheld =
      Withheld.toward h.withheld (R.country k) ⟨Y.year + 1⟩ := by
  have none : ∀ q : P, withheldFigure (R.withheld k) ⟨Y.year + 1⟩ q h.withheld = 0 := fun q => by
    unfold withheldFigure
    rw [List.filter_eq_nil_iff.mpr fun x hx => by
      have := d.2 x hx
      simp only [decide_eq_true_eq, not_and]
      intro _ e
      rw [e] at this
      simp at this]
    rfl
  rw [none, none]
  unfold Withheld.toward
  rw [List.filter_eq_nil_iff.mpr fun x hx => by
    have := d.2 x hx
    simp only [decide_eq_true_eq, not_and]
    intro _ e
    rw [e] at this
    simp at this]
  rfl

/-- **What a close records withheld toward each country is what the household withheld toward it**, the
ledger's figures of the year standing for the household's and the readings reading its withholding. -/
theorem close_withheld (person : Fin 2 → P) (R : Readings J P (Fin N) Item) (month : Month)
    (h : Household J P (Fin N) Sec W Status Item Carry) (s4 : MState M S) (ow : books.ledger.Owing)
    (corr : Tie.Corr M person month.taxYear R s4 h [] ow)
    (rw : ∀ k : Fin 2, withheldFigure (R.withheld k) month.taxYear (person 0) h.withheld +
      withheldFigure (R.withheld k) month.taxYear (person 1) h.withheld =
      Withheld.toward h.withheld (R.country k) month.taxYear)
    (cl : books.ledger.Closing)
    (hwv : Closes.withheldV (Figures.rowsOf s4.g.annual.withheld) =
      some ((cl.withheld.val[0]!).val, (cl.withheld.val[1]!).val)) :
    ∀ k : Fin 2, (cl.withheld.val[k.val]!).val = Withheld.toward h.withheld (R.country k) month.taxYear := by
  intro k
  have fw := corr.2.1.withheld
  dsimp only [Closes.withheldV] at hwv
  split at hwv
  · have e := Option.some.inj hwv
    simp only [Prod.mk.injEq] at e
    rcases TieDues.fin2 k with rfl | rfl
    · rw [← rw 0, ← fw 0 0, ← fw 1 0]
      simp only [figureAt]
      exact e.1.symm
    · rw [← rw 1, ← fw 0 1, ← fw 1 1]
      simp only [figureAt]
      exact e.2.symm
  · cases hwv

/-- **The year's withholding fits `u64` on the ledger** when what the household withheld toward each
country in the year does, the ledger's figures standing for the household's and the readings reading
its withholding. -/
theorem withheld_isSome (person : Fin 2 → P) (R : Readings J P (Fin N) Item) (month : Month)
    (h : Household J P (Fin N) Sec W Status Item Carry) (s : MState M S) (ow : books.ledger.Owing)
    (corr : Tie.Corr M person month.taxYear R s h [] ow)
    (rw : ∀ k : Fin 2, withheldFigure (R.withheld k) month.taxYear (person 0) h.withheld +
      withheldFigure (R.withheld k) month.taxYear (person 1) h.withheld =
      Withheld.toward h.withheld (R.country k) month.taxYear)
    (fits : ∀ k : Fin 2, Withheld.toward h.withheld (R.country k) month.taxYear ≤ top) :
    (Closes.withheldV (Figures.rowsOf s.g.annual.withheld)).isSome := by
  have fw := corr.2.1.withheld
  rw [TieState.withheldV_eq _ fun k => by
    have e := fw 0 k
    have e' := fw 1 k
    simp only [Fin.val_zero, Fin.val_one] at e e'
    rw [e, e', rw k]
    exact fits k]
  rfl

/-- **The driver's close of a month, of the ledger against the specification.** From the state `s5` the
death phase leaves after the settlement's `s4` (`passes`; with no death, `s4` itself), standing for the household `h` the month's `step` gives, with its tax owing standing
for `h`'s tax at the month's end, `h`'s records dated no later than the month's tax year, what the readings
make of its withholding what it withheld toward each country, and the close told as `CloseIn` says: the
close returns, and the state after stands for `h` at the start of the next month, its tax owing for `h`'s
tax there. Before December the close leaves the book and the receipt; in December it closes the year
(`IndexedLaw.close_records`), the figures of the next year, none yet, and the year's close recorded for its
assessment in February (`TieDues.DuesAt.close`). -/
theorem close_month (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Engine A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s4 s5 : MState M S) (m : Usize) (closing : Level)
    (passes : (modelBook I BI AI C).pass_at_death s4 m closing = Result.ok s5) (r : Receipt) (person : Fin 2 → P) (R : Readings J P (Fin N) Item)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (h : Household J P (Fin N) Sec W Status Item Carry) (ow : books.ledger.Owing)
    (corr : CorrAll M person month.taxYear R s5 h [] ow)
    (d : TieDues.DuesAt R.country (TieDues.calendar month + 1) month.taxYear h ow)
    (dated : TieDues.Dated month.taxYear h)
    (rw : ∀ k : Fin 2, withheldFigure (R.withheld k) month.taxYear (person 0) h.withheld +
      withheldFigure (R.withheld k) month.taxYear (person 1) h.withheld =
      Withheld.toward h.withheld (R.country k) month.taxYear)
    (carry : TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry))
    (cal : C.dates.start.val + m.val = month.index)
    (cin : TieMonth.CloseIn AI C s5 m closing month R assess carry h)
    (ix : TieDues.calendar month = 12 → ∀ tax, books.ledger.assess_year AI (C.tables m) C.dates (CloseOk.stateOf s5.g) m false
      s5.g.tallies.gains (C.closeArgs s5 m closing false).fx = Result.ok (.Ok tax) →
      ∀ (law : Laws J P W Status Rates month.taxYear) (el : Election),
        IndexedLaw.TodaysLawIndexed R.country (assess month.taxYear law h el).tax tax s5.g.tallies.level.val ∧
          (assess month.taxYear law h el).carried = carry (tax.banks, tax.owing)) :
    ∃ s' r', monthly.scheduled.settlement.close (modelBook I BI AI C) s4 m closing false r = Result.ok (r', s') ∧
      CorrAll M person (month + 1).taxYear R s' h [] s'.g.owing ∧
      TieDues.DuesCorr R.country (month + 1) h s'.g.owing ∧ TieDues.Dated (month + 1).taxYear h ∧
      (TieDues.calendar month = 12 → (∀ i j, Year.cell s'.g.tallies.gains i j = 0) ∧
        ∀ k t, Year.rowsOf s'.g.tallies.rows k t = []) ∧
      (TieDues.calendar month ≠ 12 → s'.g.tallies = s5.g.tallies) ∧
      (TieDues.calendar month = 12 → TieDues.Awaiting R.country assess (month + 1) h s'.g.owing) ∧
      (TieDues.calendar month ≠ 12 → s'.g.owing = s5.g.owing) ∧
      (TieDues.calendar month = 12 → TieCarry.CarryCorr carry assess (month + 1) h s'.g.tallies) ∧
      (TieDues.calendar month = 12 → s'.g.tallies.level.val = carry.level (month + 1).taxYear) ∧
      s'.g.who.died = s5.g.who.died := by
  have eo : s5.g.owing = ow := corr.1.2.2.2
  by_cases c12 : TieDues.calendar month = 12
  · have closes : decide ((BeginMonth.monthOf C.dates m).val = 12) = true := by
      rw [BeginMonth.monthOf_calendar cal]; unfold TieDues.calendar at c12; simp [c12]
    obtain ⟨closed, g', hg⟩ := CloseOk.ghost_close_ok AI s5.g (C.tables m) C.dates m
      (C.closeArgs s5 m closing false).level (C.closeArgs s5 m closing false).fx
      (C.closeArgs s5 m closing false).marks (cin.assesses c12)
      (withheld_isSome person R month h s5 ow corr.1 rw (cin.withheld_fits c12)) (cin.month_fits c12)
    have hg' := hg
    unfold Journal.Ghost.close at hg'
    obtain ⟨⟨r0, st'⟩, hcl, hh⟩ := bind_returned hg'
    have e := Prod.mk.inj (Result.ok_injective hh)
    obtain ⟨hr0, hgg⟩ := e
    subst hr0
    obtain ⟨tax, cl, hAI, hfrom, hwv, howing, hbanks, hcash, hlev, hpo, hann, hpay, hgains, hrows⟩ :=
      IndexedLaw.close_records AI _ _ _ m _ _ _ closed st' hcl
    obtain ⟨s', hkeep⟩ := keep_returns s5 g' (C.afterClose s5 closed) (by rw [← hgg])
    have hs'g := (keep_spec hkeep).1
    have gc : g'.cash = st'.cash := by rw [← hgg]
    have gt : g'.tallies = st'.tallies := by rw [← hgg]
    have gp : g'.pay = st'.pay := by rw [← hgg]
    have ga : g'.annual = st'.annual := by rw [← hgg]
    have go : g'.owing = st'.owing := by rw [← hgg]
    have hs'l : s'.lots = s5.lots := by
      have hl : g'.lots = s5.g.lots := by rw [← hgg]
      unfold keep at hkeep
      simp only [hl, ↓reduceDIte] at hkeep
      rw [← Result.ok_injective hkeep]
    refine ⟨s', C.estate s5 closed r, ?_, ?_, ?_, ?_,
      fun _ => ⟨fun i j => by rw [hs'g, gt]; exact hgains i j, fun k t => by rw [hs'g, gt]; exact hrows k t⟩,
      fun n => absurd c12 n, fun _ => ?_, fun n => absurd c12 n, fun _ => ?_,
      fun _ => by rw [hs'g, gt, hlev]; exact cin.level c12,
      by rw [hs'g, ← hgg]; exact Closes.ledger_close_died _ _ _ _ _ _ _ _ _ _ hcl⟩
    · unfold monthly.scheduled.settlement.close
      rw [passes]
      simp [modelBook, BeginMonth.closes_year_eq, closes, hg, settleLast, hkeep]
    · obtain ⟨ec, ey⟩ := TieDues.december_next c12
      rw [ey]
      obtain ⟨fc, pc⟩ := fresh_figures person month.taxYear R h dated st'.tallies hpo
      refine ⟨⟨?_, ?_, ?_, rfl⟩, ?_⟩
      · rw [hs'g, gc, hcash]; exact corr.1.1
      · rw [hs'g, gp, ga, hpay, hann]; exact fc
      · rw [hs'g, gt]; exact pc
      · show M.Rep s'.lots h.books; rw [hs'l]; exact corr.2
    · obtain ⟨ec, ey⟩ := TieDues.december_next c12
      show TieDues.DuesAt R.country (TieDues.calendar (month + 1)) (month + 1).taxYear h s'.g.owing
      rw [ec, ey, hs'g, go, howing]
      have d13 : TieDues.DuesAt R.country 13 month.taxYear h s5.g.owing := by
        rw [eo, show (13 : ℕ) = TieDues.calendar month + 1 by omega]; exact d
      exact d13.close cl tax _ hfrom (close_withheld person R month h s5 ow corr.1 rw cl hwv)
    · obtain ⟨-, ey⟩ := TieDues.december_next c12
      rw [ey]
      exact ⟨fun p hp => by have := dated.1 p hp; simp; omega, fun w hw => by have := dated.2 w hw; simp; omega⟩
    · obtain ⟨ec, ey⟩ := TieDues.december_next c12
      unfold TieDues.Awaiting
      rw [ec, ey, TieDues.next_before]
      intro _ cl' hcl'
      have e : (TieDues.turned 1 s'.g.owing).before.closed = some cl := by
        rw [hs'g, go, howing]; simp [TieDues.turned]
      rw [e] at hcl'
      cases hcl'
      exact ⟨tax, _, hfrom, fun law el => (ix c12 tax hAI law el).1⟩
    · refine TieCarry.CarryCorr.close carry assess month h _ c12 tax (fun law el => (ix c12 tax hAI law el).2) ?_
      show (s'.g.tallies.banks, s'.g.tallies.canada_owing) = _
      rw [hs'g, gt]
      exact hbanks
  · have closes : decide ((BeginMonth.monthOf C.dates m).val = 12) = false := by
      rw [BeginMonth.monthOf_calendar cal]; unfold TieDues.calendar at c12; simp [c12]
    obtain ⟨-, ey⟩ := TieDues.next_month c12
    refine ⟨s5, r, ?_, ?_, ?_, ?_, fun e => absurd e c12, fun _ => rfl, fun e => absurd e c12, fun _ => rfl,
      fun e => absurd e c12, fun e => absurd e c12, rfl⟩
    · unfold monthly.scheduled.settlement.close
      rw [passes]
      simp [modelBook, BeginMonth.closes_year_eq, closes]
    · rw [ey, eo]; exact corr
    · rw [eo]; exact TieDues.DuesAt.next c12 d
    · rw [ey]; exact dated

/-- **What the driver's close of a run's last month is told**, at the state `s5` the death phase leaves,
the month `m`, the level `closing` there, of the specification's last month `month`, its law `law` and the
year before's `before`, the household `h` at its end and the ending's `price` and elections `el`:
* `assesses`, `withheld_fits`, `month_fits`: the ledger's taxes fit the close, an estate's only if the
  close is given its marks (`CloseOk.Assesses`), what the household withheld toward each country in the
  year fits `u64`, and the month is not the ledger's last, so that the year's close returns
  (`CloseOk.ghost_close_ok`);
* `told`, `year_fits`: what the engine is handed of the year, and the last year
  of the household the ending assesses it on (`Household.atEnd`) fitting the engine (`TieMonth.Reads`), so
  that the year's assessment is the ledger's tax, indexed (`TieAny.Agrees`);
* `fits`: each country's tax of the last year, less its refund and what was withheld toward it, fits
  `i64`;
* `fits_before`: likewise of the year before, if it is not yet assessed (a run that ends in January;
  that its close is the year's assessment, `TieDues.Awaiting`, the month takes of the run);
* `sum_fits`, `bill_fits`: the ending's balances, and with what was carried, fit `i64`. -/
structure LastIn [FinEnum J] [FinEnum P] {M : Spec J P Sec W N L} (AI : books.ledger.Engine A)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s5 : MState M S) (m : Usize) (closing : Level)
    (R : Readings J P (Fin N) Item) (plans : Plans J W)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (carry : TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry)) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ) (el : Election) : Prop where
  assesses : CloseOk.Assesses AI s5.g (C.tables m) C.dates m (C.closeArgs s5 m closing true).fx
      (C.closeArgs s5 m closing true).marks
  withheld_fits : ∀ k : Fin 2, Withheld.toward h.withheld (R.country k) month.taxYear ≤ top
  month_fits : m.val < Usize.max
  told : carry.told (C.tables m) (C.closeArgs s5 m closing true).fx
    month.taxYear
  year_fits : carry.fits month.taxYear (h.atEnd assess month before el)
  fits : ∀ k : Fin 2,
    -2 ^ 63 ≤ (((assess month.taxYear law (h.atEnd assess month before el) el).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear law (h.atEnd assess month before el) el).tax (R.country k)).refund -
      Withheld.toward h.withheld (R.country k) month.taxYear ∧
    (((assess month.taxYear law (h.atEnd assess month before el) el).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear law (h.atEnd assess month before el) el).tax (R.country k)).refund -
      Withheld.toward h.withheld (R.country k) month.taxYear < 2 ^ 63
  fits_before : s5.g.owing.before.assessed = false → ∀ k : Fin 2,
    -2 ^ 63 ≤ (((assess month.taxYear.before before h el).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear.before before h el).tax (R.country k)).refund -
      Withheld.toward h.withheld (R.country k) month.taxYear.before ∧
    (((assess month.taxYear.before before h el).tax (R.country k)).due : ℤ) -
      ((assess month.taxYear.before before h el).tax (R.country k)).refund -
      Withheld.toward h.withheld (R.country k) month.taxYear.before < 2 ^ 63
  sum_fits : -2 ^ 63 ≤ ((ending assess plans month law before h price el).balances.map (·.amount)).sum ∧
    ((ending assess plans month law before h price el).balances.map (·.amount)).sum < 2 ^ 63
  bill_fits : -2 ^ 63 ≤ (h.owed : ℤ) + ((ending assess plans month law before h price el).balances.map (·.amount)).sum ∧
    (h.owed : ℤ) + ((ending assess plans month law before h price el).balances.map (·.amount)).sum < 2 ^ 63

/-- **The driver's close of a run's last month, of the ledger against the specification's ending.** From
the state `s5` the death phase leaves after the settlement's `s4` (`passes`), standing for the household `h` the last month's `step` gives, its
tax owing for `h`'s tax at the month's end, what the readings make of its withholding what it withheld
toward each country, each country's paying of the year before the encoded law's, and the close told as
`LastIn` says: the close returns, and the bill it leaves is what was carried and the ending's balances
(`CashCorr` with them as the dues): everything owed at the end is owed (`TieLast.left_over_ending`); the
rest of the cash stands for `h`'s, and the lots are the death phase's. Taken besides: if the year before is
not yet assessed, its close is the year's assessment (`ib`). It reads nothing of the lots, so it holds after
a last death, whose heirs the ledger's lots do not name. -/
theorem close_last [FinEnum J] [FinEnum P] (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Engine A) (C : Conv M S Level Spending Market Paid Receipt E A) (s4 s5 : MState M S)
    (m : Usize) (closing : Level) (passes : (modelBook I BI AI C).pass_at_death s4 m closing = Result.ok s5)
    (r : Receipt) (person : Fin 2 → P) (R : Readings J P (Fin N) Item)
    (plans : Plans J W) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ) (el : Election)
    (ow : books.ledger.Owing) (corr : Tie.Corr M person month.taxYear R s5 h [] ow)
    (d : TieDues.DuesAt R.country (TieDues.calendar month + 1) month.taxYear h ow)
    (rw : ∀ k : Fin 2, withheldFigure (R.withheld k) month.taxYear (person 0) h.withheld +
      withheldFigure (R.withheld k) month.taxYear (person 1) h.withheld =
      Withheld.toward h.withheld (R.country k) month.taxYear)
    (bij : Function.Bijective R.country) (hY : 1 ≤ month.year)
    (pays : ∀ k : Fin 2, TieFallDue.PaysAs (DuesFall.payingOf k.val) (before (R.country k)).paying)
    (ib : ow.before.assessed = false → ∀ cl0, ow.before.closed = some cl0 →
      ∃ tax0 level0, IndexedLaw.ClosedFrom cl0 tax0 level0 ∧
        IndexedLaw.TodaysLawIndexed R.country (assess month.taxYear.before before h el).tax tax0 level0)
    (carry : TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry))
    (lin : LastIn AI C s5 m closing R plans assess carry month law before h price el)
    (ix : ∀ tax, books.ledger.assess_year AI (C.tables m) C.dates (CloseOk.stateOf s5.g) m false
      s5.g.tallies.gains (C.closeArgs s5 m closing true).fx = Result.ok (.Ok tax) →
      IndexedLaw.TodaysLawIndexed R.country (assess month.taxYear law (h.atEnd assess month before el) el).tax tax
        s5.g.tallies.level.val) :
    ∃ s' r', monthly.scheduled.settlement.close (modelBook I BI AI C) s4 m closing true r = Result.ok (r', s') ∧
      CashCorr M.taxable M.held s'.g.cash h (ending assess plans month law before h price el).balances ∧
      s'.lots = s5.lots := by
  have eo : s5.g.owing = ow := corr.2.2.2
  obtain ⟨closed, g', hg⟩ := CloseOk.ghost_close_ok AI s5.g (C.tables m) C.dates m
    (C.closeArgs s5 m closing true).level (C.closeArgs s5 m closing true).fx
    (C.closeArgs s5 m closing true).marks lin.assesses
    (withheld_isSome person R month h s5 ow corr rw lin.withheld_fits) lin.month_fits
  have hg' := hg
  unfold Journal.Ghost.close at hg'
  obtain ⟨⟨r0, st'⟩, hcl, hh⟩ := bind_returned hg'
  obtain ⟨hr0, hgg⟩ := Prod.mk.inj (Result.ok_injective hh)
  subst hr0
  obtain ⟨tax, cl, hAI, hfrom, hwv, howing, -, hcash, -, -, -, -⟩ :=
    IndexedLaw.close_records AI _ _ _ m _ _ _ closed st' hcl
  have go : g'.owing = st'.owing := by rw [← hgg]
  have gc : g'.cash = st'.cash := by rw [← hgg]
  have gl : g'.lots = s5.g.lots := by rw [← hgg]
  have hw := close_withheld person R month h s5 ow corr rw cl hwv
  have go' : g'.owing = { ow with this := { ow.this with closed := some cl } } := by
    rw [go, howing, eo]
  have hsum := TieLast.left_over_ending R.country bij assess plans month law before h price el hY ow d pays
    cl tax _ hfrom hw (ix tax hAI) lin.fits
    ib (by rw [← eo]; exact lin.fits_before)
  have hb : g'.cash.bill.val = h.owed := by
    rw [gc, hcash, corr.1.bill]; simp
  have sf := lin.sum_fits
  have bf := lin.bill_fits
  have hs := SettleUp.settle_up_spec g'.cash g'.owing
    (by rw [go']; simp only [lo, hi]; rw [hsum]; constructor <;> omega)
    (by rw [go', hb]; simp only [lo, hi]; rw [hsum]; constructor <;> omega)
  cases hsu : books.ledger.settle_up g'.cash g'.owing with
  | ret x =>
    rw [hsu] at hs
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := (WP.spec_ok _).mp hs
    obtain ⟨r1, cash', owing'⟩ := x
    simp only at hv1 hv2 hv3 hv4
    subst hv1
    obtain ⟨s', hkeep⟩ := keep_returns s5 { g' with cash := cash', owing := owing' } (C.afterClose s5 closed) gl
    have hs'g := (keep_spec hkeep).1
    have hs'l : s'.lots = s5.lots := by
      unfold keep at hkeep
      simp only [gl, ↓reduceDIte] at hkeep
      rw [← Result.ok_injective hkeep]
    refine ⟨s', C.terminal s' (C.estate s5 closed r), ?_, ?_, ?_⟩
    · unfold monthly.scheduled.settlement.close
      rw [passes]
      simp [modelBook, hg, settleLast, Journal.Ghost.settleUp, hsu, hkeep]
    · rw [hs'g]
      show CashCorr M.taxable M.held cash' h _
      have gc4 : g'.cash = s5.g.cash := by rw [gc, hcash]
      have c4 := corr.1
      rw [← gc4] at c4
      rw [hv3]
      refine ⟨c4.accounts, c4.cash, c4.units, ?_, c4.overdue⟩
      show cash'.bill.val = _
      rw [hv4, hv2, hb, go']
      simp only
      rw [hsum]
    · exact hs'l
  | vis e k => rw [hsu] at hs; simp [WP.spec_vis] at hs
  | div => rw [hsu] at hs; simp at hs

end Close

/-! ## 3. Any month -/

/-- **What one month is told on the two sides**: the ledger's month `m`, the levels, the spending and the
market the driver passes it; the specification's month, its laws and what comes from outside. -/
structure Args (J P Sec W Status : Type) (Rates : J → Type) (N : ℕ) (Item Level Spending Market : Type) where
  m : Usize
  lv : Level
  target : Level
  closing : Level
  sp : Spending
  market : Market
  month : Month
  law : Laws J P W Status Rates month.taxYear
  before : Laws J P W Status Rates month.taxYear.before
  o : Outside J P (Fin N) Sec W Status Rates Item

/-- **The specification counts a cost as the real lots count it** when its exchange on the day is the
lots' rate (one for one outside Canada; in Canada the scale of a rate over the lots' `fx`) and the cost
converts (`convertV` fits). A cost too large to convert the lots count as nothing in Canada; the fit
bound leaves it out of range. -/
theorem counted_of_rate [DecidableEq J] [DecidableEq P] [DecidableEq Sec] (Rl : Lots.Reading J P Sec N)
    (pool : Fin 2 → ℕ) (o : Outside J P (Fin N) Sec W Status Rates Item) (day : Date) (lots : Lots.Inheriting)
    (one : ∀ j, j ≠ Rl.canada → (o.exchange day j).num = (o.exchange day j).den)
    (ca_num : (o.exchange day Rl.canada).num = rate) (ca_den : (o.exchange day Rl.canada).den = lots.fx.val)
    (x : ℕ) (fits : (convertV x lots.fx.val).isSome) (j : J) :
    o.counted day j x = (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).counted lots x j := by
  simp only [Outside.counted, Lots.inheritingSpec]
  unfold Lots.Reading.proceeds Quote.count
  by_cases hj : j = Rl.canada
  · subst hj
    simp only [↓reduceIte, ca_num, ca_den, Fin.one_eq_zero_iff]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp fits
    rw [hv, Option.getD_some]
    unfold convertV ratioV at hv
    split_ifs at hv
    exact (Option.some.inj hv)
  · simp only [hj, ↓reduceIte]
    rw [one j hj]
    exact nearest_mul x _ (o.exchange day j).den_pos

/-- **A cost that converts, anything less does**: the rounding never gives a smaller amount less. -/
theorem convert_isSome_of_le {x y fx : ℕ} (le : y ≤ x) (fits : (convertV x fx).isSome) :
    (convertV y fx).isSome := by
  unfold convertV ratioV at fits ⊢
  split_ifs at fits with h0 h1
  · simp at fits
  · have := nearest_mono fx (Nat.pos_of_ne_zero h0) (Nat.mul_le_mul_right rate le)
    simp [h0, show nearest (y * rate) fx ≤ top by omega]
  · simp at fits

/-- **The specification counts a sale's cents as the rows record them** when its exchange on the day is
the lots' rate `fx` (one for one outside Canada; in Canada the scale of a rate over `fx`) and the cents
convert (`convertV` fits): the rows count cents too large to convert as the most a row holds, which the
fit bound leaves out of range. -/
theorem rowsEx_of_rate [DecidableEq J] [DecidableEq P] [DecidableEq Sec] (Rl : Lots.Reading J P Sec N)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (day : Date) (fx : ℕ)
    (one : ∀ j, j ≠ Rl.canada → (o.exchange day j).num = (o.exchange day j).den)
    (ca_num : (o.exchange day Rl.canada).num = rate) (ca_den : (o.exchange day Rl.canada).den = fx)
    (x : ℕ) (fits : (convertV x fx).isSome) (j : J) :
    o.counted day j x = Lots.rowsEx Rl fx j x := by
  simp only [Outside.counted, Lots.rowsEx]
  unfold Lots.Reading.proceeds Quote.count
  by_cases hj : j = Rl.canada
  · subst hj
    simp only [↓reduceIte, ca_num, ca_den, Fin.one_eq_zero_iff]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp fits
    rw [hv, Option.getD_some]
    unfold convertV ratioV at hv
    split_ifs at hv
    exact (Option.some.inj hv)
  · simp only [hj, ↓reduceIte]
    rw [one j hj]
    exact nearest_mul x _ (o.exchange day j).den_pos

section Month

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
  (I : books.postings.Lots Lots.Inheriting) (Rl : Lots.Reading J P Sec N) (pool : Fin 2 → ℕ)
  (AI : books.ledger.Engine A)
  (C : Conv (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S Level Spending Market Paid Receipt E A)
  (person : Fin 2 → P) (R : Readings J P (Fin N) Item) (plans : Plans J W)
  (identical : J → Sec → Sec → Bool) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
  (carry : TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry))

/-- **The ledger's month ran from `s` to `s'`**: the book's `trade`, the driver's settlement and its close
returned in turn, the close with its receipt. -/
def Ran (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (s' : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) : Prop :=
  ∃ (s3 s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (r r' : Receipt),
    (modelBook I Lots.inheritingBI AI C).trade s x.m x.lv x.target x.sp =
      Result.ok (core.result.Result.Ok (), s3) ∧
    monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) s3 x.m x.lv x.sp x.market =
      Result.ok (core.result.Result.Ok r, s4) ∧
    monthly.scheduled.settlement.close (modelBook I Lots.inheritingBI AI C) s4 x.m x.closing false r =
      Result.ok (r', s')

/-- **The month each owner died, as the ledger keeps it (`Who.died`), is the household's**, in the tax
year `Y`: an owner with none is a member; one with a month is no longer a member, and the run dates their
death on that month's day (`TieMonth.Reads.day`), in `Y` or before. -/
def DiedCorr (Y : TaxYear) (died : Array (Option Usize) 2#usize) (facts : P → Facts P Status) : Prop :=
  ∀ i : Fin 2, (died.val[i.val]! = none → (facts (Rl.person i)).member = true) ∧
    ∀ m, died.val[i.val]! = some m → (facts (Rl.person i)).member = false ∧
      carry.died (Rl.person i) (carry.day m) ∧ (carry.day m).year ≤ Y.year

omit [DecidableEq J] [FinEnum J] [FinEnum P] in
theorem DiedCorr.later {Y Y' : TaxYear} {died : Array (Option Usize) 2#usize} {facts : P → Facts P Status}
    (c : DiedCorr Rl carry Y died facts) (le : Y.year ≤ Y'.year) : DiedCorr Rl carry Y' died facts :=
  fun i => ⟨(c i).1, fun m hm => ⟨((c i).2 m hm).1, ((c i).2 m hm).2.1, ((c i).2 m hm).2.2.trans le⟩⟩

omit [DecidableEq J] [FinEnum J] [FinEnum P] in
/-- **A death keeps the months the owners died the household's**: the ledger writes the decedent's month,
and the event ends the membership of the same person. -/
theorem DiedCorr.death {Y : TaxYear} {died : Array (Option Usize) 2#usize} {facts : P → Facts P Status}
    (c : DiedCorr Rl carry Y died facts) {e : LifeEvent P Status} {d m : Usize} {dead : Fin 2}
    (hk : e.kind = .died) (hw : e.person = Rl.person dead) (hd : d.val = dead.val)
    (dd : carry.died e.person e.date) (day : e.date = carry.day m) (dated : e.date.taxYear = Y) :
    DiedCorr Rl carry Y (died.set d (some m)) (e.apply facts) := by
  have len : died.val.length = 2 := by simp
  have cell : ∀ i : Fin 2, (died.set d (some m)).val[i.val]! = if i = dead then some m else died.val[i.val]! := by
    intro i
    have hi : i.val < died.val.length := by rw [len]; exact i.isLt
    rw [Array.set_val_eq, getElem!_pos (died.val.set d.val (some m)) i.val (by simpa using hi),
      getElem!_pos died.val i.val hi, List.getElem_set, hd]
    by_cases e : i = dead
    · simp [e]
    · simp [e, show ¬ dead.val = i.val from fun h => e (Fin.ext h.symm)]
  have fact : ∀ i : Fin 2, (e.apply facts (Rl.person i)).member =
      if i = dead then false else (facts (Rl.person i)).member := by
    intro i
    unfold LifeEvent.apply Life.apply
    rw [hk, hw]
    by_cases e : i = dead
    · simp [e]
    · simp [e, show ¬ Rl.person i = Rl.person dead from fun h => e (Rl.person_inj h)]
  intro i
  rw [cell, fact]
  by_cases hi : i = dead
  · subst hi
    simp only [↓reduceIte, reduceCtorEq, false_implies, true_and, Option.some.injEq]
    rintro _ rfl
    rw [← day, ← hw]
    exact ⟨dd, by rw [← dated]; exact le_refl _⟩
  · simpa only [hi, ↓reduceIte] using c i

/-- **The invariant of a run, at the start of the month `now`**: the ledger's state stands for the
household, cash and taxable lots, with no fresh dues, its figures those of the month's tax year; its tax owing stands for the
household's tax (`TieDues.DuesCorr`, `R.country k` being the ledger's country `k`); the household's
register is clear; its records are dated no later than the month's tax year; the year's sale rows
stand for the household's taxable sales of the month's tax year (`TieRows.RowsCorr`); and the year's gain
tallies for those rows' gains and what the household's records realized beyond its sales in the taxable
account (`TieGains.GainsCorr`); in January and February the year before's close is the year's
assessment (`TieDues.Awaiting`); its carried losses and Canadian tax owing, read as `carry` reads
them, are the carry into the open year (`TieCarry.CarryCorr`); and its price level is the run's of the
month's tax year; and what the readings make of the two owners' withholding is what the household withheld
toward each country in the month's tax year; and the month each owner died, as the ledger keeps it, is the
household's (`DiedCorr`). -/
def Inv (now : Month) (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry) : Prop :=
  CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person now.taxYear R s h [] s.g.owing ∧
    TieDues.DuesCorr R.country now h s.g.owing ∧ TieBasket.Clear identical h.register ∧
    TieDues.Dated now.taxYear h ∧ TieRows.RowsCorr Rl now.taxYear s.g.tallies.rows h.register.sold ∧
    TieGains.GainsCorr Rl now.taxYear s.g.tallies.gains s.g.tallies.rows h.register ∧
    TieDues.Awaiting R.country assess now h s.g.owing ∧ TieCarry.CarryCorr carry assess now h s.g.tallies ∧
    s.g.tallies.level.val = carry.level now.taxYear ∧
    (∀ k : Fin 2, withheldFigure (R.withheld k) now.taxYear (person 0) h.withheld +
      withheldFigure (R.withheld k) now.taxYear (person 1) h.withheld =
      Withheld.toward h.withheld (R.country k) now.taxYear) ∧
    DiedCorr Rl carry now.taxYear s.g.who.died h.facts

/-- **What the household `h'` keeps of the tax year `Y` of `h`**: what the year's engine reads of the
year. The payments and the withholding `h'` records beyond `h`'s are dated outside `Y`; its taxable sales of
`Y` (`TieGains.yearSold`) and what each record holds in the taxable account in `Y` beyond them
(`TieBasket.residual`) are `h`'s; its carry is `h`'s; and each person is a member of both or of neither, but
one whose death the run dates after `Y` (`TieMonth.Reads.died`). -/
structure KeepsYear (Y : TaxYear) (h h' : Household J P (Fin N) Sec W Status Item Carry) : Prop where
  paid : ∃ new, h'.paid = h.paid ++ new ∧ ∀ p ∈ new, p.date.taxYear ≠ Y
  withheld : ∃ new, h'.withheld = h.withheld ++ new ∧ ∀ w ∈ new, w.date.taxYear ≠ Y
  sold : ∀ p, TieGains.yearSold Rl Y h'.register.sold p = TieGains.yearSold Rl Y h.register.sold p
  residual : ∀ j p, TieBasket.residual h'.register j p Rl.taxable Y.year =
    TieBasket.residual h.register j p Rl.taxable Y.year
  carried : h'.carried = h.carried
  member : ∀ p, (h'.facts p).member = (h.facts p).member ∨ ∃ d, carry.died p d ∧ Y.year < d.year

/-- **The year's engine reads the year's records only**: what it assesses of a year, its taxes and what it
carries out of the year, under any law of the year and any elections, is the same of two households one of
which keeps the year of the other (`KeepsYear`). A fact about the engine, taken once for the run; proved of
the forecast's (`RealPair.real_local`) and of the examples'. -/
def YearLocal : Prop :=
  ∀ (Y : TaxYear) (law : Laws J P W Status Rates Y) (h h' : Household J P (Fin N) Sec W Status Item Carry)
    (el : Election), KeepsYear Rl carry Y h h' → assess Y law h' el = assess Y law h el

omit [FinEnum J] [FinEnum P] in
/-- **A run whose deaths are stated anew ties on from where it stands.** The invariant at the start of a month
is that of a run read otherwise (`carry'`, `assess'`) when the two read the ledger's carry, the price levels
and the days of its months alike, assess the household so far alike, and date alike the deaths that have
passed: so `tied` holds from there of the months to come, whoever is stated to die in them. -/
theorem Inv.restated {now : Month} {s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S}
    {h : Household J P (Fin N) Sec W Status Item Carry}
    (inv : Inv Rl pool person R identical assess carry now s h)
    {assess' : Assess J P (Fin N) Sec W Status Item Carry Election Rates}
    {carry' : TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry)}
    (reads : carry'.carry = carry.carry) (level : carry'.level = carry.level) (day : carry'.day = carry.day)
    (same : ∀ (Y : TaxYear) (law : Laws J P W Status Rates Y) (el : Election), assess' Y law h el = assess Y law h el)
    (passed : ∀ p d, (h.facts p).member = false → carry.died p d → carry'.died p d) :
    Inv Rl pool person R identical assess' carry' now s h := by
  obtain ⟨corr, dc, clear, dated, rows, gains, aw, cc, lv, rw', dd⟩ := inv
  refine ⟨corr, dc, clear, dated, rows, gains, fun c2 cl hcl => ?_, fun law el => ?_, by rw [level]; exact lv, rw',
    fun i => ⟨(dd i).1, fun m hm => ?_⟩⟩
  · obtain ⟨tax, lvl, hf, hi⟩ := aw c2 cl hcl
    exact ⟨tax, lvl, hf, fun law el k => by rw [same]; exact hi law el k⟩
  · have e := cc law el
    unfold TieCarry.carryInto at e ⊢
    rw [reads, same]
    exact e
  · obtain ⟨gone, on, le⟩ := (dd i).2 m hm
    rw [day]
    exact ⟨gone, passed _ _ gone on, le⟩

omit [DecidableEq J] [DecidableEq Sec] [FinEnum J] [FinEnum P] in
/-- **Life events change only their own people's membership.** -/
theorem member_events (p : P) :
    ∀ (es : List (LifeEvent P Status)) (facts : P → Facts P Status),
      (es.foldl (fun facts e => e.apply facts) facts p).member = (facts p).member ∨ ∃ e ∈ es, e.person = p
  | [], _ => Or.inl rfl
  | e :: rest, facts => by
    have one : (e.apply facts p).member = (facts p).member ∨ e.person = p := by
      unfold LifeEvent.apply Life.apply
      split <;> split_ifs <;> simp_all
    rcases member_events p rest (e.apply facts) with h | ⟨e', he', hp⟩
    · rcases one with h1 | h1
      · exact Or.inl (h.trans h1)
      · exact Or.inr ⟨e, List.mem_cons_self .., h1⟩
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hp⟩

/-- **January's step keeps the year before** (`KeepsYear`): the month's pays and payouts dated in its tax
year, its sales of the taxable account fresh parts of that year (as `settles` gives them), the basket growing
the register by sales alone, the register the month settles clear, its life events dated in the year on the
days the run dates the deaths, and the law assessing the year before in February only. So, the engine
reading the year's records only (`YearLocal`), January leaves the year before's assessment as it was. -/
theorem keeps_january (h : Household J P (Fin N) Sec W Status Item Carry)
    (x : Args J P Sec W Status Rates N Item Level Spending Market) (a : Action J (Fin N) Sec Election)
    (clearR : TieBasket.Clear identical (TieDied.received plans identical assess x.month x.law x.before h a x.o).register)
    (pd : ∀ p ∈ x.o.pays, p.date.taxYear = x.month.taxYear) (pod : ∀ y ∈ x.o.payouts, y.date.taxYear = x.month.taxYear)
    (fresh : P → List (Books.Sold J (Fin N)))
    (fdated : ∀ m, ∀ y ∈ fresh m, y.date.taxYear.year = x.month.taxYear.year ∧ y.account = Rl.taxable)
    (fgrew : ∀ m, ((TieDied.received plans identical assess x.month x.law x.before h a x.o).register.sold m).filter
        (fun y => y.account = Rl.taxable) = (h.register.sold m).filter (fun y => y.account = Rl.taxable) ++ fresh m)
    (fgrewB : TieBasket.GrewBySales h.register (TieDied.received plans identical assess x.month x.law x.before h a x.o).register)
    (evs : ∀ e ∈ x.o.events, e.date.taxYear = x.month.taxYear ∧ carry.died e.person e.date)
    (bij : Function.Bijective R.country) (hY : 1 ≤ x.month.year)
    (repl : ∀ k : Fin 2, (x.before (R.country k)).replacing = TieFallDue.replacingOf k)
    (c1 : TieDues.calendar x.month = 1) :
    KeepsYear Rl carry x.month.taxYear.before h (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 := by
  have hb : x.month.taxYear.before.year + 1 = x.month.taxYear.year := by
    simp only [TaxYear.before, Month.taxYear]; omega
  have ne : x.month.taxYear ≠ x.month.taxYear.before := fun e => by rw [← e] at hb; omega
  obtain ⟨⟨np, hp, hnp⟩, nw, hw, hnw⟩ := TieDues.step_fresh plans identical assess x.month x.law x.before h a x.o pd pod
  set g := TieDied.received plans identical assess x.month x.law x.before h a x.o
  have reg : (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.register =
      (g.liveAll x.law x.o.quote x.o.counted x.o.events).1.register := by
    have s0 := TieMonth.settle_nothing (g.liveAll x.law x.o.quote x.o.counted x.o.events).1 x.law identical
      (x.month + 1).first (TieDeathMonth.clear_liveAll x.law x.o.quote x.o.counted x.o.events g clearR)
    have e2 : (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.register =
        ((g.liveAll x.law x.o.quote x.o.counted x.o.events).1.settle x.law identical (x.month + 1).first).1.register := rfl
    rw [e2, s0]
  refine ⟨⟨np, hp, fun p hm => by rw [hnp p hm]; exact ne⟩, ⟨nw, hw, fun w hm => by rw [hnw w hm]; exact ne⟩,
    fun p => ?_, fun j p => ?_, ?_, fun p => ?_⟩
  · rw [TieRows.step_sold plans identical assess x.month x.law x.before h a x.o clearR]
    exact TieGains.yearSold_other fgrew fdated (by omega) p
  · rw [reg]
    refine (((TieDeathMonth.liveAll_dated x.law x.o.quote x.o.counted x.o.events g).mono
      fun d ⟨e, he, hd⟩ => ?_).residual j p Rl.taxable).trans (fgrewB.residual j p Rl.taxable _)
    rw [hd, (evs e he).1]
    omega
  · have e := (Merrillfront.step_tax plans identical assess x.month x.law x.before h a x.o).2.2.2.2
    rw [e, TieFallDue.assessing_february R.country bij x.month x.before repl hY]
    simp [show TieDues.calendar x.month ≠ 2 by omega]
  · rw [(Merrillfront.step_household plans identical assess x.month x.law x.before h a x.o).1]
    rcases member_events p x.o.events h.facts with e | ⟨e, he, rfl⟩
    · exact Or.inl e
    · refine Or.inr ⟨e.date, (evs e he).2, ?_⟩
      have := congrArg TaxYear.year (evs e he).1
      simp only [Date.taxYear] at this
      omega

/-- **The run's engine agrees with the ledger's tax engine**, a fact about the pair, taken once for the run;
proved of the forecast's (`RealPair.real_agrees`) and of the examples'.
* `close`: whenever the engine, handed what `carry` says (`TieMonth.Reads.told`), returns a tax
  of a state that stands for a household in a year (its pay and income figures and payout tallies for the
  household's records of the year, its sale rows for the household's taxable sales of the year, its gain
  tallies for their gains, its carry, read, for the household's, its price level the run's of the year,
  and the month each owner died the household's), of a year that fits (`fits`): under any law of the year and any elections, the year's assessment
  of the household (`assess`) is that tax, indexed (`IndexedLaw.TodaysLawIndexed`), and carries out what
  that tax carries, read. -/
structure Agrees (dates : books.ledger.Calendar) : Prop where
  close : ∀ (a : A) (m : Usize) (month : Month) (st : books.ledger.State) (fx : U64)
    (h : Household J P (Fin N) Sec W Status Item Carry) (tax : books.ledger.Tax),
    dates.start.val + m.val = month.index →
    Tie.FigureCorr person month.taxYear R st.pay st.annual h → Tie.PayoutCorr person month.taxYear R st.tallies h →
    TieRows.RowsCorr Rl month.taxYear st.tallies.rows h.register.sold →
    TieGains.GainsCorr Rl month.taxYear st.tallies.gains st.tallies.rows h.register →
    carry (st.tallies.banks, st.tallies.canada_owing) = h.carried → st.tallies.level.val = carry.level month.taxYear →
    DiedCorr Rl carry month.taxYear st.who.died h.facts → carry.told a fx month.taxYear → carry.fits month.taxYear h →
    books.ledger.assess_year AI a dates st m false st.tallies.gains fx = Result.ok (.Ok tax) →
    ∀ (law : Laws J P W Status Rates month.taxYear) (el : Election),
      IndexedLaw.TodaysLawIndexed R.country (assess month.taxYear law h el).tax tax st.tallies.level.val ∧
        (assess month.taxYear law h el).carried = carry (tax.banks, tax.owing)

/-- **How the month begins**, from the state `s` before it to the state `s0` its order reads, for the
household `h` as it begins:
* `runs`: the ledger begins the month (`ledger::begin_month`), its engine, in a month in which an
  instalment of the open year falls, returning a tax the estimate can be made of;
* `told`, `fits`: in such a month under a country's law (`Paying.fallsIn`), what the engine is handed
  (`TieMonth.Reads.told`, class (b)) and the open year of `h` fitting the engine (class (a)). -/
structure Begins (s s0 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (h : Household J P (Fin N) Sec W Status Item Carry) : Prop where
  runs : beginPhase AI C s x.m = Result.ok s0
  told : ∀ k : Fin 2, (x.law (R.country k)).paying.fallsIn x.month.taxYear x.month = true →
    carry.told (C.tables x.m) (C.rate s) x.month.taxYear ∧ carry.fits x.month.taxYear h

omit [FinEnum J] [FinEnum P] in
/-- Beginning a month keeps the invariant: it changes only the estimate, of which the invariant says nothing. -/
theorem Inv.begun {now : Month} {s s0 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S}
    {h : Household J P (Fin N) Sec W Status Item Carry} (b : Begun s s0)
    (inv : Inv Rl pool person R identical assess carry now s h) :
    Inv Rl pool person R identical assess carry now s0 h := by
  obtain ⟨g0, l0, i0, r0, sh0⟩ := s0
  obtain ⟨hg, hl⟩ := b
  simp only at hg hl
  generalize g0.estimate = e at hg
  subst hg hl
  exact inv

/-- **The estimate the month's order begins with is the household's**: in a month in which an instalment of
the open year falls under its law, the only month that reads it, the state `s` keeps of each country the
household's estimate of its tax on the open year (`Household.estimate`), under any elections, the month
being the specification's on the run's calendar and each country's paying of the year the ledger's. -/
def EstimateOf (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (h : Household J P (Fin N) Sec W Status Item Carry) : Prop :=
  C.dates.start.val + x.m.val = x.month.index →
    (∀ k : Fin 2, TieFallDue.PaysAs (DuesFall.payingOf k.val) (x.law (R.country k)).paying) →
    ∀ (el : Election) (k : Fin 2), (x.law (R.country k)).paying.fallsIn x.month.taxYear x.month = true →
      (s.g.estimate.val[k.val]!).val = Household.estimate assess x.month.taxYear x.law h el (R.country k)

omit [FinEnum J] [FinEnum P] in
/-- **The month begins with the household's estimate**, from the invariant at the month's start (`Inv`), the
month begun as `Begins` says and the pair agreeing (`Agrees`): the ledger makes its estimate of the state as
the month begins, whose tax is the household's year's; an instalment falls only from March on
(`TieFallDue.falls_late`), when the ledger's carry is the household's. -/
theorem Begins.estimate {s s0 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S}
    {x : Args J P Sec W Status Rates N Item Level Spending Market}
    {h : Household J P (Fin N) Sec W Status Item Carry}
    (b : Begins Rl pool AI C R carry s s0 x h) (ag : Agrees Rl AI person R assess carry C.dates)
    (inv : Inv Rl pool person R identical assess carry x.month s h) :
    EstimateOf (S := S) Rl pool C R assess s0 x h := by
  intro cal pays el k hf
  obtain ⟨told, fits⟩ := b.told k hf
  have c3 := TieFallDue.falls_late (pays k) hf
  obtain ⟨tax, t, hAI, he⟩ : ∃ tax t, books.ledger.assess_year AI (C.tables x.m) C.dates (CloseOk.stateOf s.g) x.m false
      s.g.tallies.gains (C.rate s) = Result.ok (.Ok tax) ∧ books.ledger.estimate_open tax (CloseOk.stateOf s.g) =
      Result.ok (.Ok (t, s0.g.estimate)) := beginPhase_falling b.runs (by
    rw [BeginMonth.monthOf_calendar cal]; exact TieFallDue.falls_ledger k (pays k) hf)
  obtain ⟨corr, -, -, -, rows, gains, -, cc, lv, rw, dd⟩ := inv
  have hcar : carry (s.g.tallies.banks, s.g.tallies.canada_owing) = h.carried := by
    have e := cc x.before el
    unfold TieCarry.carryInto at e
    simp only [show ¬ TieDues.calendar x.month ≤ 2 by omega, ↓reduceIte] at e
    exact e.symm
  have TL := (ag.close _ x.m x.month (CloseOk.stateOf s.g) _ h tax cal corr.1.2.1 corr.1.2.2.1 rows gains hcar lv dd
    told fits hAI x.law el).1
  obtain ⟨du, dc, hd⟩ := Figures.arr2v tax.due
  have hs := AccountReturn.estimate_open_spec tax (CloseOk.stateOf s.g) du dc hd
  rw [he, WP.spec_ok] at hs
  have hE := Year.got_ok hs
  cases hw : Closes.withheldV (Figures.rowsOf s.g.annual.withheld) with
  | none => simp [AccountReturn.estimateV, CloseOk.stateOf, hw] at hE
  | some w =>
    obtain ⟨w0, w1⟩ := w
    obtain ⟨f0, f1⟩ := ForecastTax.estimate_footing hd TL hw hE
    have fw := corr.1.2.1.withheld
    dsimp only [Closes.withheldV] at hw
    split at hw
    · have ew := Option.some.inj hw
      simp only [Prod.mk.injEq] at ew
      have e0 : w0 = Withheld.toward h.withheld (R.country 0) x.month.taxYear := by
        rw [← rw 0, ← fw 0 0, ← fw 1 0]
        simp only [Tie.figureAt]
        exact ew.1.symm
      have e1 : w1 = Withheld.toward h.withheld (R.country 1) x.month.taxYear := by
        rw [← rw 1, ← fw 0 1, ← fw 1 1]
        simp only [Tie.figureAt]
        exact ew.2.symm
      unfold Household.estimate
      rcases TieDues.fin2 k with rfl | rfl
      · refine f0.trans ?_
        rw [show (DuesFall.payingOf 0).counts_withheld = (x.law (R.country 0)).paying.countsWithheld from (pays 0).counts, e0]
      · refine f1.trans ?_
        rw [show (DuesFall.payingOf 1).counts_withheld = (x.law (R.country 1)).paying.countsWithheld from (pays 1).counts, e1]
    · cases hw

omit [FinEnum J] [FinEnum P] in
/-- The estimate is still the household's where the settlement reads it (`TieMonth.Estimated`): the month's
order, wages and income leave it (`TieRows.trade_keeps`, `TieRows.records_estimate`). -/
theorem estimated (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (est : EstimateOf (S := S) Rl pool C R assess s x h) (el : Election)
    (s3 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (ht : tradePhase I C s x.m x.lv x.target x.sp = Result.ok (core.result.Result.Ok (), s3))
    (cal : C.dates.start.val + x.m.val = x.month.index)
    (pays : ∀ k : Fin 2, TieFallDue.PaysAs (DuesFall.payingOf k.val) (x.law (R.country k)).paying) :
    TieMonth.Estimated I Lots.inheritingBI AI C s3 x.m x.lv x.sp R assess x.month x.law h el := by
  intro s1 s2 h1 h2 k hf
  rw [TieRows.records_estimate I Lots.inheritingBI AI C h1 h2, (TieRows.trade_keeps I C s s3 x.m x.lv x.target x.sp ht).2]
  exact est cal pays el k hf

/-- **The month's outside without its life events**: what `step` settles before the month's events
(`TieDied.received`) reads only this. -/
def Args.noEvents (x : Args J P Sec W Status Rates N Item Level Spending Market) :
    Outside J P (Fin N) Sec W Status Rates Item :=
  { x.o with events := [] }

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] in
theorem Args.noEvents_eq (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (hev : x.o.events = []) : x.noEvents = x.o := by
  unfold Args.noEvents
  rw [← hev]

/-- **What kind of month it is, on the ledger's side**, at the state `s` the month starts at, for the
household `h`, with what the comparison fixes of it:
* `quiet`: the order is empty (`idle`); the shell's pay, income facts, rate and payment arguments.
* `drawing`: the order only withdraws: the order, the accounts, owners and countries of its withdrawals,
  and the state `s3` the book's `trade` returned with `Ok`.
* `trading`: the order trades and withdraws: the same, but for the book's `trade`: the order's every part
  fits (`Execute.OrderReturns`, its plan's trades, its listed sales met, its cash covering the fee and its
  purchases), and the shell takes what it carried out, its withdrawals going through to `s3`; its taxable
  index the books', and the order's day `date`, the charges `charges` and the sheltered accounts told as
  `ShelterGiven` says.
Who dies at the month's end is told with its close (`Passes`, `PassesLast`). -/
inductive Case (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry)
    (x : Args J P Sec W Status Rates N Item Level Spending Market) : Type where
  | quiet (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
      (idle : C.order s x.m x.lv x.target x.sp = none)
  | drawing (oa : OrderArgs) (planOf : DrawArgs → Fin N) (ownerOf : DrawArgs → Fin 2) (countryOf : DrawArgs → J)
      (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
      (s3 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
      (horder : C.order s x.m x.lv x.target x.sp = some oa) (ho : oa.order = none)
      (traded : tradePhase I C s x.m x.lv x.target x.sp =
        Result.ok (core.result.Result.Ok (), s3))
  | trading (oa : OrderArgs) (ord : books.ledger.Order) (planOf : DrawArgs → Fin N) (ownerOf : DrawArgs → Fin 2)
      (countryOf : DrawArgs → J) (u0 c0 u1 c1 : U64) (f0 f1 : books.ledger.Facts) (fx : U64) (pa : PayCashArgs)
      (s3 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
      (horder : C.order s x.m x.lv x.target x.sp = some oa) (ho : oa.order = some ord)
      (htax : oa.taxable.val = (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).taxable.val)
      (returns : Execute.OrderReturns I ((Lots.inheritingSpec (W := W) (Z := Z) Rl pool).lend (s.dated oa).lots s.g.tallies)
        s.g.cash.accounts oa.taxable oa.quote ord)
      (accepts : ∀ ex s1, executePhase I (s.dated oa) oa.taxable oa.month oa.quote ord = Result.ok (.Ok ex, s1) →
        ∃ sh s2, C.executed (s.dated oa) s1 ex = .Ok sh ∧
          drawAll C { s1 with shell := sh } oa.draws = Result.ok (core.result.Result.Ok (), s2) ∧
          s3 = { s2 with shell := C.afterOrder s2 })
      (date : Date) (day : date.days = oa.day.val)
      (charges : Fin N → Sec → ℕ)
      (shelters : ShelterGiven (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) oa.quote h x.o.quote date charges)

/-- **What the specification's action must be told for the month's settlement, and that the two sides
correspond**: for each kind of month, the inputs its theorem takes (`MonthIn`, `DrawingIn`, `TradeIn`) of
the month without its life events (`Args.noEvents`), and for a month that trades, that the action has the
order's charges and day, that the specification counts each taxable sale's cents as the rows record them
(`rowsEx_of_rate` gives this of an exchange at the lots' rate when the sale's cents convert), and two fit
bounds: the lots' rate is not zero, and the year's rows with a row for each of the action's sales fit a
vector. -/
def Case.In {s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S}
    {h : Household J P (Fin N) Sec W Status Item Carry}
    {x : Args J P Sec W Status Rates N Item Level Spending Market} :
    Case I Rl pool C s h x → Action J (Fin N) Sec Election → Prop
  | .quiet u0 c0 u1 c1 f0 f1 fx pa _, a =>
    MonthIn I Lots.inheritingBI AI C { s with shell := C.afterOrder s } x.m x.lv x.sp x.market person x.month.taxYear
      R plans assess x.month x.law x.before h a x.noEvents u0 c0 u1 c1 f0 f1 fx pa
  | .drawing oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 _ _ _, a =>
    DrawingIn I Lots.inheritingBI AI C s3 x.m x.lv x.sp x.market person x.month.taxYear R plans identical assess x.month
      x.law x.before h a x.noEvents oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa
  | .trading oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 _ _ _ _ _ date _ charges _, a =>
    a.charges = charges ∧ a.date = date ∧
      (∀ p ∈ a.sells.zip (h.proceeds (x.o.quote a.date) a.charges a.sells [] a.sells), p.1.account = Rl.taxable →
        ∀ j y, y ≤ p.2 → x.o.counted a.date j y = Lots.rowsEx Rl oa.fx.val j y) ∧
      oa.fx.val ≠ 0 ∧
      (∀ k t, k < 2 → t < 2 → (Year.rowsOf s.g.tallies.rows k t).length + a.sells.length ≤ Usize.max) ∧
      TradeIn I Lots.inheritingBI AI C s s3 x.m x.lv x.sp x.market person x.month.taxYear R plans identical assess x.month
        x.law x.before h a x.noEvents oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa

/-- **The sales the month's action makes, as the ledger's order says them**: none for an empty order or
one that only withdraws; for an order that trades, its sheltered sales (`TieOrder.shelterOf`), named, then
its taxable sales, bounded by the lots' `Spec.Picked` (`TieOrder.TaxableSales`). -/
def Case.Sells {s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S}
    {h : Household J P (Fin N) Sec W Status Item Carry}
    {x : Args J P Sec W Status Rates N Item Level Spending Market} :
    Case I Rl pool C s h x → List (Sell (Fin N)) → Prop
  | .quiet .., sells => sells = []
  | .drawing .., sells => sells = []
  | .trading oa ord .., sells =>
    ∃ tx, TieOrder.TaxableSales (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) I h.books
      ((Lots.inheritingSpec (W := W) (Z := Z) Rl pool).lend (s.dated oa).lots s.g.tallies) oa.quote ord tx ∧
      sells = TieOrder.shelterOf (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) h.books s.g.cash.accounts oa.quote
        ord ++ tx

/-- **What the month's close is told** (`Q`), at whatever state the book's `trade` and the driver's
settlement return in turn. -/
def Closes (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (Q : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S → Prop) : Prop :=
  ∀ s3 (r : core.result.Result Receipt E) s4,
    tradePhase I C s x.m x.lv x.target x.sp = Result.ok (core.result.Result.Ok (), s3) →
    monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) s3 x.m x.lv x.sp x.market =
      Result.ok (r, s4) → Q s4

/-- **The month's deaths of a spouse, in turn, and what follows them** (`K`), from the state `s` the
deaths before them leave, after the life events `pre`: each death `da` the shell passes is told, with the
month's next life event `e`, on the two sides as `TieDied.DeathAt` says of the household the month gives
of the events before it, of a law that deems no US sale at a death, steps nothing up in Canada and counts
a block in Canada as its owners hold it (as `TieDeathLift` takes them; `TieDeathLaw.death_law_facts`
proves them for the 2026 treatments), the two being the only countries, and the run dating the death on the
event's day (`TieMonth.Reads.died`, class (a)), the day of the ledger's month (`TieMonth.Reads.day`); `K` holds at whatever state the last of them leaves. The shell's
deaths and the events pair one for one. -/
def Spouses (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election) :
    List (LifeEvent P Status) → MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S → List DeathArgs →
      List (LifeEvent P Status) → (MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S → Prop) → Prop
  | _, s, [], [], K => K s
  | pre, s, da :: ds, e :: es, K =>
    ∃ (ev : books.ledger.Death) (dead : Fin 2),
      TieDied.DeathAt Rl pool (s.stepped da) x.law
        (Merrillfront.step plans identical assess x.month x.law x.before h a { x.o with events := pre }).1 x.o
        da ev e dead ∧
      (∀ st sp, (x.law Rl.us).atDeath st sp ≠ .deemSale) ∧
      (∀ st sp, (x.law Rl.canada).atDeath st sp ≠ .stepUp) ∧
      (∀ holding owners surv, (x.law Rl.canada).counts holding owners (Rl.person dead) surv = owners) ∧
      (∀ j, j = Rl.us ∨ j = Rl.canada) ∧ (carry.died e.person e.date ∧ e.date = carry.day da.month) ∧
      ∀ s1, deathPhase Lots.inheritingBI (s.stepped da) da = Result.ok s1 → Spouses x h a (pre ++ [e]) s1 ds es K
  | _, _, _, _, _ => False

/-- **The month's life events, at the state `s4` the settlement leaves, and what its close is told
after them** (`Q`): either the month has none, and the shell passes no death, `Q` holding at `s4`, or
calls the ledger's `pass` once with no death, as the simulator's shell does, `Q` holding at whatever state
it returns, with the shell's record of the call; or the shell passes deaths of a spouse, one for each of
the month's events in turn (`Spouses`), and `Q` holds at whatever state the last returns, with the
shell's record of the deaths. -/
def Passes (s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (Q : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S → Prop) : Prop :=
  (x.o.events = [] ∧ ((C.death s4 x.m x.closing = Result.ok [] ∧ Q s4) ∨
    ∃ none : DeathArgs, C.death s4 x.m x.closing = Result.ok [none] ∧ none.death = Option.none ∧
      ∀ s5, deathPhase Lots.inheritingBI (s4.stepped none) none = Result.ok s5 → Q { s5 with shell := C.afterDeath s4 })) ∨
  ∃ (da : DeathArgs) (ds : List DeathArgs), C.death s4 x.m x.closing = Result.ok (da :: ds) ∧
    Spouses Rl pool plans identical assess carry x h a [] s4 (da :: ds) x.o.events
      fun s5 => Q { s5 with shell := C.afterDeath s4 }

/-- **The month's life events ending with the last death**, at the state `s4` the settlement leaves, and
what its close is told after them (`Q`): the shell passes deaths of a spouse, one for each of the
month's events but the last (`Spouses`), and then the last death, told with the last event as
`TieDied.DeathGain` says of the household the month gives of the events before it, of a law that deems no US
sale at a death and counts a block in Canada as its owners hold it, the two being the only countries, the run
dating the death on the event's day (as for a spouse's, `Spouses`); `Q` holds at whatever state the last death returns, with the shell's record of the
deaths. The last death is told its gain only, not the passing and step-up a spouse's death is told
(`TieDied.DeathAt`): nothing after it reads the lots, nor who its heirs are. -/
def PassesLast (s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (Q : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S → Prop) : Prop :=
  ∃ (ds : List DeathArgs) (da : DeathArgs) (es : List (LifeEvent P Status)) (e : LifeEvent P Status),
    C.death s4 x.m x.closing = Result.ok (ds ++ [da]) ∧ x.o.events = es ++ [e] ∧
    Spouses Rl pool plans identical assess carry x h a [] s4 ds es fun s =>
      (∃ (ev : books.ledger.Death) (dead : Fin 2),
        TieDied.DeathGain Rl pool (s.stepped da) x.law
          (Merrillfront.step plans identical assess x.month x.law x.before h a { x.o with events := es }).1 x.o
          da ev e dead ∧
        (∀ st sp, (x.law Rl.us).atDeath st sp ≠ .deemSale) ∧
        (∀ holding owners surv, (x.law Rl.canada).counts holding owners (Rl.person dead) surv = owners) ∧
        (∀ j, j = Rl.us ∨ j = Rl.canada) ∧ carry.died e.person e.date ∧ e.date = carry.day da.month) ∧
      ∀ s5, deathPhase Lots.inheritingBI (s.stepped da) da = Result.ok s5 → Q { s5 with shell := C.afterDeath s4 }

/-- **The engine and readings of the month after `now` follow this month's.** The specification's `step`
is given the year's engine as the month reads it: the forecast's counts Canada's figures at the exchange rate
the month begins at, so the open year is estimated at the rate of the month, and closed at the rate the next
month begins at. Of a year closed before `now` the two engines say the same (`before`): that year is
settled at the rate it was closed at (from the year 1 on: the year 0 has no year before). They read the carry and the price levels alike. The specification's own runs
(`path`) are given one engine for every month: with a moving rate `Tied` ties `step`, month by month. -/
structure Follows (now : Month) (assess assess' : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (carry carry' : TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry)) : Prop where
  before : 1 ≤ now.year → ∀ (law : Laws J P W Status Rates now.taxYear.before) h el,
    assess' now.taxYear.before law h el = assess now.taxYear.before law h el
  level : carry'.level = carry.level
  died : carry'.died = carry.died
  day : carry'.day = carry.day
  carry : carry'.carry = carry.carry

omit [DecidableEq J] [FinEnum J] [FinEnum P] in
/-- One engine for the whole run follows itself. -/
theorem Follows.refl (now : Month) : Follows now assess assess carry carry := ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq J] [FinEnum J] [FinEnum P] in
/-- The next month reads who has died, and when, as this one. -/
theorem Follows.dead {now : Month} (fol : Follows now assess assess' carry carry') {Y : TaxYear}
    {died : Array (Option Usize) 2#usize} {facts : P → Facts P Status} (c : DiedCorr Rl carry Y died facts) :
    DiedCorr Rl carry' Y died facts := by
  unfold DiedCorr at c ⊢
  rw [fol.died, fol.day]
  exact c

/-- **What the specification's action must be told for a month that is not the run's last**: its
settlement's inputs (`Case.In`), and its life events and close told
as `Passes` and `TieMonth.CloseIn` say, the close read by the engine and readings of the next month
(`assess'`, `carry'`, `Follows`). -/
def Case.For {s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S}
    {h : Household J P (Fin N) Sec W Status Item Carry}
    {x : Args J P Sec W Status Rates N Item Level Spending Market}
    (c : Case I Rl pool C s h x) (assess' : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (carry' : TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry))
    (a : Action J (Fin N) Sec Election) : Prop :=
  c.In I Rl pool AI C person R plans identical assess a ∧
    Closes I Rl pool AI C s x fun s4 => Passes Rl pool C plans identical assess carry s4 x h a fun s5 =>
      TieMonth.CloseIn AI C s5 x.m x.closing x.month R assess' carry'
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1

/-- **What the specification's action must be told for the run's last month**, ending at the quote
`price` with the elections `el`: its settlement's inputs (`Case.In`), and its life events and close told as `Passes` and `LastIn` say, of the household `step` gives. -/
def Case.ForLast {s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S}
    {h : Household J P (Fin N) Sec W Status Item Carry}
    {x : Args J P Sec W Status Rates N Item Level Spending Market}
    (c : Case I Rl pool C s h x) (assess' : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (carry' : TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry))
    (price : Sec → ℕ) (el : Election) (a : Action J (Fin N) Sec Election) : Prop :=
  c.In I Rl pool AI C person R plans identical assess a ∧
    Closes I Rl pool AI C s x fun s4 => Passes Rl pool C plans identical assess carry s4 x h a fun s5 =>
      LastIn AI C s5 x.m x.closing R plans assess' carry' x.month x.law x.before
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 price el

/-- **What the specification's action must be told for the run's last month when it ends with the last
death**: as `Case.ForLast`, its life events told as `PassesLast` says. -/
def Case.ForLastDied {s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S}
    {h : Household J P (Fin N) Sec W Status Item Carry}
    {x : Args J P Sec W Status Rates N Item Level Spending Market}
    (c : Case I Rl pool C s h x) (assess' : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (carry' : TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry))
    (price : Sec → ℕ) (el : Election) (a : Action J (Fin N) Sec Election) : Prop :=
  c.In I Rl pool AI C person R plans identical assess a ∧
    Closes I Rl pool AI C s x fun s4 => PassesLast Rl pool C plans identical assess carry s4 x h a fun s5 =>
      LastIn AI C s5 x.m x.closing R plans assess' carry' x.month x.law x.before
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 price el

/-- **The settlement of any month, of the ledger against the specification's `step`.** From the
invariant (`Inv`), for any kind of month: there are the month's sales (`Case.Sells`) such that for
any action of them told as the kind of month asks (`Case.In`), the book's `trade` and the driver's
settlement return in turn, to a state that stands for the household `step` gives of the month without its
life events, its tax owing for the household's tax at the month's end, what the readings make of its
withholding what it withheld toward each country, its register clear and its records dated in the
month's tax year, the month's pays and payouts dated in it; the register `step` settles (`TieDied.received`) is clear; the month's countries and
paying are as `SettleIn` tells them; and the trade grows the year's sale rows, up to order, by a row of
each of some fresh parts of taxable sales in the month's tax year, which are what the register `step`
settles adds to the household's taxable sales, and the gain tallies by those rows' gains, the register
`step` settles having grown by sales alone. -/
theorem settles
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Z) Rl pool))
    (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (est : EstimateOf (S := S) Rl pool C R assess s x h)
    (inv : Inv Rl pool person R identical assess carry x.month s h) (c : Case I Rl pool C s h x) :
    ∃ sells : List (Sell (Fin N)), c.Sells I Rl pool C sells ∧
      ∀ a : Action J (Fin N) Sec Election, a.sells = sells →
      c.In I Rl pool AI C person R plans identical assess a →
      ∃ (s3 s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (r : Receipt) (ow' : books.ledger.Owing),
        tradePhase I C s x.m x.lv x.target x.sp =
          Result.ok (core.result.Result.Ok (), s3) ∧
        monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) s3 x.m x.lv x.sp x.market =
          Result.ok (core.result.Result.Ok r, s4) ∧
        CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person x.month.taxYear R s4
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1 [] ow' ∧
        TieDues.DuesAt R.country (TieDues.calendar x.month + 1) x.month.taxYear
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1 ow' ∧
        ow'.before.closed = (DuesFall.prepared s.g.owing (TieDues.calendar x.month)).before.closed ∧
        (∀ k : Fin 2,
          withheldFigure (R.withheld k) x.month.taxYear (person 0)
              (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.withheld +
            withheldFigure (R.withheld k) x.month.taxYear (person 1)
              (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.withheld =
          Withheld.toward (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.withheld
            (R.country k) x.month.taxYear) ∧
        TieBasket.Clear identical
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.register ∧
        TieDues.Dated x.month.taxYear (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1 ∧
        (∀ p ∈ x.o.pays, p.date.taxYear = x.month.taxYear) ∧ (∀ y ∈ x.o.payouts, y.date.taxYear = x.month.taxYear) ∧
        TieBasket.Clear identical (TieDied.received plans identical assess x.month x.law x.before h a x.o).register ∧
        Function.Bijective R.country ∧ 1 ≤ x.month.year ∧ C.dates.start.val + x.m.val = x.month.index ∧
        (∀ k : Fin 2, TieFallDue.PaysAs (DuesFall.payingOf k.val) (x.before (R.country k)).paying) ∧
        (∀ k : Fin 2, (x.before (R.country k)).replacing = TieFallDue.replacingOf k) ∧
        ∃ fresh : P → List (Books.Sold J (Fin N)),
          (∀ k t, k < 2 → t < 2 → (Year.rowsOf s3.g.tallies.rows k t).Perm
            (Year.rowsOf s.g.tallies.rows k t ++ Lots.soldRows Rl.us Rl.canada t (fresh (Rl.who k)))) ∧
          (∀ m, ∀ y ∈ fresh m, y.date.taxYear.year = x.month.taxYear.year ∧ y.account = Rl.taxable) ∧
          (∀ m, ((TieDied.received plans identical assess x.month x.law x.before h a x.o).register.sold m).filter
              (fun y => y.account = Rl.taxable) =
            (h.register.sold m).filter (fun y => y.account = Rl.taxable) ++ fresh m) ∧
          Lots.CellsGrow Rl s.g.tallies.gains s3.g.tallies.gains fresh ∧
          TieBasket.GrewBySales h.register
            (TieDied.received plans identical assess x.month x.law x.before h a x.o).register := by
  have est := estimated I Rl pool AI C R assess s h x est
  obtain ⟨corr, dc, clear, dated, -, -, aw, -⟩ := inv
  have none_fresh : ∀ (a : Action J (Fin N) Sec Election) (s3 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S),
      s3.g.tallies = s.g.tallies →
      (TieDied.received plans identical assess x.month x.law x.before h a x.o).register = h.register →
      ∃ fresh : P → List (Books.Sold J (Fin N)),
        (∀ k t, k < 2 → t < 2 → (Year.rowsOf s3.g.tallies.rows k t).Perm
          (Year.rowsOf s.g.tallies.rows k t ++ Lots.soldRows Rl.us Rl.canada t (fresh (Rl.who k)))) ∧
        (∀ m, ∀ y ∈ fresh m, y.date.taxYear.year = x.month.taxYear.year ∧ y.account = Rl.taxable) ∧
        (∀ m, ((TieDied.received plans identical assess x.month x.law x.before h a x.o).register.sold m).filter
            (fun y => y.account = Rl.taxable) =
          (h.register.sold m).filter (fun y => y.account = Rl.taxable) ++ fresh m) ∧
        Lots.CellsGrow Rl s.g.tallies.gains s3.g.tallies.gains fresh ∧
        TieBasket.GrewBySales h.register
          (TieDied.received plans identical assess x.month x.law x.before h a x.o).register := by
    intro a s3 e3 er
    refine ⟨fun _ => [], fun k t _ _ => ?_, fun _ _ hy => absurd hy List.not_mem_nil, fun m => by
      rw [er, List.append_nil], by rw [e3]; exact Lots.CellsGrow.refl Rl _, by
      rw [er]; exact TieBasket.GrewBySales.refl _⟩
    rw [e3, show Lots.soldRows Rl.us Rl.canada t ([] : List (Books.Sold J (Fin N))) = [] from rfl, List.append_nil]
  cases c with
  | quiet u0 c0 u1 c1 f0 f1 fx pa idle =>
    refine ⟨[], rfl, fun a _ hin => ?_⟩
    have e := est a.elections _ (trade_skipped I C s x.m x.lv x.target x.sp idle) hin.calendar
      fun k => (hin.paying k).1
    obtain ⟨_, s4, _, ow', ht, hs, corr', dc', rw', clear', -, -, -, -, bc⟩ := quiet_month I Lots.inheritingBI AI C s
      x.m x.lv x.target x.sp x.market person x.month.taxYear R plans identical assess x.month x.law x.before h a
      x.noEvents u0 c0 u1 c1 f0 f1 fx pa corr.1 dc aw clear idle hin e
    have lots := quiet_month_lots I Lots.inheritingBI AI C s x.m x.lv x.sp x.market person x.month.taxYear R
      plans identical assess x.month x.law x.before h a x.noEvents u0 c0 u1 c1 f0 f1 fx pa corr.1 dc aw corr.2
      clear hin e _ s4 hs
    have regR : (TieDied.received plans identical assess x.month x.law x.before h a x.o).register = h.register := by
      rw [TieDied.received_register plans identical assess x.month x.law x.before h a x.o hin.no_contributions,
        basket_nothing h x.law identical x.month x.o.quote x.o.permissions plans a x.o.counted hin.no_sells hin.no_buys
          hin.no_transfers hin.no_fee]
    have clearR : TieBasket.Clear identical (TieDied.received plans identical assess x.month x.law x.before h a x.o).register := by
      rw [regR]; exact clear
    exact ⟨_, s4, _, ow', ht, hs, ⟨corr', lots⟩, dc', bc, rw', clear',
      TieDues.step_dated plans identical assess x.month x.law x.before h a x.noEvents hin.pays_year hin.payouts_year dated,
      hin.pays_year, hin.payouts_year, clearR, hin.countries, by have := hin.year_two; omega, hin.calendar, fun k => (hin.paying k).2, hin.replacing,
      none_fresh a _ (TieRows.trade_rows_none I C s _ x.m x.lv x.target x.sp (Or.inl idle) ht) regR⟩
  | drawing oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 horder ho traded =>
    refine ⟨[], rfl, fun a _ hin => ?_⟩
    obtain ⟨_, s4, _, ow', hs, cA4, dc', rw', clear', -, -, -, -, bc⟩ := drawing_month I Lots.inheritingBI AI C s s3
      x.m x.lv x.target x.sp x.market person x.month.taxYear R plans identical assess x.month x.law x.before h a
      x.noEvents oa planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa corr dc aw clear horder ho traded hin
      (est a.elections s3 traded hin.calendar fun k => (hin.paying k).1)
    have regR : (TieDied.received plans identical assess x.month x.law x.before h a x.o).register = h.register := by
      rw [TieDied.received_register plans identical assess x.month x.law x.before h a x.o hin.no_contributions,
        basket_nothing h x.law identical x.month x.o.quote x.o.permissions plans a x.o.counted hin.no_sells hin.no_buys
          hin.no_transfers hin.no_fee]
    have clearR : TieBasket.Clear identical (TieDied.received plans identical assess x.month x.law x.before h a x.o).register := by
      rw [regR]; exact clear
    exact ⟨s3, s4, _, ow', traded, hs, cA4, dc', bc, rw', clear',
      TieDues.step_dated plans identical assess x.month x.law x.before h a x.noEvents hin.pays_year hin.payouts_year dated,
      hin.pays_year, hin.payouts_year, clearR, hin.countries, by have := hin.year_two; omega, hin.calendar, fun k => (hin.paying k).2, hin.replacing,
      none_fresh a _ (TieRows.trade_rows_none I C s _ x.m x.lv x.target x.sp
        (Or.inr ⟨oa, horder, ho⟩) traded) regR⟩
  | trading oa ord planOf ownerOf countryOf u0 c0 u1 c1 f0 f1 fx pa s3 horder ho htax returns accepts date day
      charges shelters =>
    have hN : s.g.cash.accounts.val.length = N := corr.1.1.accounts
    have traded := TieTradeMonth.trade_of_returns hj C s s3 x.m x.lv x.target x.sp oa ord
      horder ho htax (by rw [hN, htax]; exact Fin.isLt _) (le_of_eq hN) returns accepts
    obtain ⟨sells, hnamed, H⟩ := trading_month hj Lots.inheritingBI AI C s s3 x.m x.lv x.target x.sp x.market person
      x.month.taxYear R plans identical assess x.month x.law x.before h x.noEvents oa ord planOf ownerOf countryOf u0 c0
      u1 c1 f0 f1 fx pa corr dc aw clear horder ho htax traded date day charges shelters
    refine ⟨sells, hnamed, fun a hs hin => ?_⟩
    obtain ⟨hch, hdate, hex, hfx, hfit, hin⟩ := hin
    obtain ⟨_, s4, _, ow', hset, cA4, dc', rw', clear', -, -, -, -, bc, clearB, rowsT, grewB⟩ := H a hs hch hdate hin
      (est a.elections s3 traded hin.calendar fun k => (hin.paying k).1)
    have clearR : TieBasket.Clear identical (TieDied.received plans identical assess x.month x.law x.before h a x.o).register := by
      rw [TieDied.received_register plans identical assess x.month x.law x.before h a x.o hin.no_contributions]
      exact clearB
    obtain ⟨fresh, ⟨⟨-, grow⟩, cellsG⟩, fdated, flen, fgrew⟩ := rowsT hex
    obtain ⟨ex, s1, -, -, hx, -, -⟩ := TieTradeMonth.trade_ran I C s s3 x.m x.lv x.target x.sp
      oa ord horder ho traded
    have hY : a.date.taxYear = x.month.taxYear := TieDues.taxYear_of_toMonth (hin.order_in ex s1 hx).dated
    have e3 := TieRows.trade_kept I C s s3 x.m x.lv x.target x.sp oa ord horder ho traded
    refine ⟨s3, s4, _, ow', traded, hset, cA4, dc', bc, rw', clear',
      TieDues.step_dated plans identical assess x.month x.law x.before h a x.noEvents hin.pays_year hin.payouts_year dated,
      hin.pays_year, hin.payouts_year, clearR, hin.countries, by have := hin.year_two; omega, hin.calendar, fun k => (hin.paying k).2, hin.replacing, fresh, fun k t hk ht => ?_,
      fun m y hy => ⟨by rw [(fdated m y hy).1, hY], (fdated m y hy).2⟩, fun m => ?_, by rw [e3]; exact cellsG hfx, by
        rw [TieDied.received_register plans identical assess x.month x.law x.before h a x.o hin.no_contributions]
        exact grewB⟩
    · rw [e3]
      refine grow hfx (fun k t hk ht => ?_) k t hk ht
      have := hfit k t hk ht
      have := flen (Rl.who k)
      change (Year.rowsOf s.g.tallies.rows k t).length + _ ≤ _
      omega
    · rw [TieDied.received_register plans identical assess x.month x.law x.before h a x.o hin.no_contributions]
      exact fgrew m

/-- **The month's deaths of a spouse, of the ledger against the specification's `step`.** From the
state `s` standing for the household the month gives of the events `pre`, cash and taxable lots, its
register clear, the register the month settles clear, and the deaths told as `Spouses` says with what
follows told `K`: the deaths return in turn to a state at which `K` holds, standing for the household the
month gives of `pre` and the deaths' events, whose register is clear; and each of the events is dated in the
month's tax year, on the day the run dates the death. -/
theorem spouses (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (ow : books.ledger.Owing)
    (clearR : TieBasket.Clear identical (TieDied.received plans identical assess x.month x.law x.before h a x.o).register) :
    ∀ (pre : List (LifeEvent P Status)) (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
      (ds : List DeathArgs) (es : List (LifeEvent P Status))
      (K : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S → Prop),
      CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person x.month.taxYear R s
        (Merrillfront.step plans identical assess x.month x.law x.before h a { x.o with events := pre }).1 [] ow →
      TieBasket.Clear identical
        (Merrillfront.step plans identical assess x.month x.law x.before h a { x.o with events := pre }).1.register →
      Spouses Rl pool plans identical assess carry x h a pre s ds es K →
      ∃ s', deathsPhase Lots.inheritingBI s ds = Result.ok s' ∧ K s' ∧
        CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person x.month.taxYear R s'
          (Merrillfront.step plans identical assess x.month x.law x.before h a { x.o with events := pre ++ es }).1
          [] ow ∧
        TieBasket.Clear identical
          (Merrillfront.step plans identical assess x.month x.law x.before h a
            { x.o with events := pre ++ es }).1.register ∧
        ∀ e ∈ es, e.date.taxYear = x.month.taxYear ∧ carry.died e.person e.date
  | pre, s, [], [], K, corr, cl, sp => ⟨s, rfl, sp, by rw [List.append_nil]; exact corr, by rw [List.append_nil]; exact cl,
      fun _ he => absurd he List.not_mem_nil⟩
  | pre, s, da :: ds, e :: es, K, corr, _, ⟨ev, dead, din, nodeem, nostep, counts, countries, dd, rest⟩ => by
    obtain ⟨s1, hs1, c1, cl1⟩ := TieDied.died_after Rl pool (s.stepped da) person x.month.taxYear R plans identical assess
      x.month x.law x.before h a x.o ow pre (corr.stepped da) clearR da ev e dead din nodeem nostep counts countries
    obtain ⟨s', hs', k, c', cl', evs⟩ := spouses x h a ow clearR (pre ++ [e]) s1 ds es K c1 cl1 (rest s1 hs1)
    rw [List.append_assoc, List.singleton_append] at c' cl'
    refine ⟨s', by simp only [deathsPhase, hs1, bind_ok, hs'], k, c', cl', fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨din.dated, dd.1⟩
    · exact evs e' he'

  | _, _, [], _ :: _, _, _, _, sp => sp.elim
  | _, _, _ :: _, [], _, _, _, sp => sp.elim

/-- **The month's deaths of a spouse keep the gain tallies standing for the register**: from the state `s`
whose tallies stand for the register of the household the month gives of the events `pre`, the deaths
told as `Spouses` says return to a state whose tallies stand for the register the month gives of `pre`
and the deaths' events (`TieGains.died_gains`, each death in turn). -/
theorem spouses_gains (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (ow : books.ledger.Owing)
    (clearR : TieBasket.Clear identical (TieDied.received plans identical assess x.month x.law x.before h a x.o).register) :
    ∀ (pre : List (LifeEvent P Status)) (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
      (ds : List DeathArgs) (es : List (LifeEvent P Status))
      (K : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S → Prop),
      CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person x.month.taxYear R s
        (Merrillfront.step plans identical assess x.month x.law x.before h a { x.o with events := pre }).1 [] ow →
      Spouses Rl pool plans identical assess carry x h a pre s ds es K →
      ∀ s', deathsPhase Lots.inheritingBI s ds = Result.ok s' →
      TieGains.GainsCorr Rl x.month.taxYear s.g.tallies.gains s.g.tallies.rows
        (Merrillfront.step plans identical assess x.month x.law x.before h a { x.o with events := pre }).1.register →
      TieGains.GainsCorr Rl x.month.taxYear s'.g.tallies.gains s'.g.tallies.rows
        (Merrillfront.step plans identical assess x.month x.law x.before h a
          { x.o with events := pre ++ es }).1.register
  | pre, s, [], [], K, _, _, s', hs', c => by
    cases Result.ok_injective hs'
    rw [List.append_nil]
    exact c
  | pre, s, da :: ds, e :: es, K, corr, ⟨ev, dead, din, nodeem, nostep, counts, countries, _, rest⟩, s', hs', c => by
    simp only [deathsPhase] at hs'
    obtain ⟨s1, h1, hs'⟩ := bind_returned hs'
    obtain ⟨⟨x', ops⟩, hd⟩ := Option.isSome_iff_exists.mp
      ((Merrillfront.step plans identical assess x.month x.law x.before h a { x.o with events := pre }).1.die_isSome
        x.law (x.o.quote e.date) (x.o.counted e.date) e.date (Rl.person dead))
    have c1 := TieGains.died_gains Rl pool din.toDeathGain (corr.stepped da).2 nodeem counts countries h1 hd c
    obtain ⟨-, hreg, -⟩ := TieDied.step_died plans identical assess x.month x.law x.before h a x.o pre e din.died clearR
      (by rw [din.who]; exact hd)
    rw [← hreg] at c1
    obtain ⟨s5, hs5, corr5, -⟩ := TieDied.died_after Rl pool (s.stepped da) person x.month.taxYear R plans identical assess
      x.month x.law x.before h a x.o ow pre (corr.stepped da) clearR da ev e dead din nodeem nostep counts countries
    rw [h1] at hs5
    cases Result.ok_injective hs5
    have := spouses_gains x h a ow clearR (pre ++ [e]) s1 ds es K corr5 (rest s1 h1) s' hs' c1
    rwa [List.append_assoc, List.singleton_append] at this
  | _, _, [], _ :: _, _, _, sp, _, _, _ => sp.elim
  | _, _, _ :: _, [], _, _, sp, _, _, _ => sp.elim

/-- **The month's life events keep the gain tallies standing for the register**: from the state `s4` the
settlement leaves, whose tallies stand for the register of the household the month gives without its life
events, the events told as `Passes` says, the shell's death phase returns to a state whose tallies stand
for the register `step` gives. -/
theorem passes_gains (s4 s5 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (Q : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S → Prop) (ow' : books.ledger.Owing)
    (cA4 : CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person x.month.taxYear R s4
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1 [] ow')
    (clearR : TieBasket.Clear identical (TieDied.received plans identical assess x.month x.law x.before h a x.o).register)
    (ps : Passes Rl pool C plans identical assess carry s4 x h a Q)
    (hp : (modelBook I Lots.inheritingBI AI C).pass_at_death s4 x.m x.closing = Result.ok s5)
    (c : TieGains.GainsCorr Rl x.month.taxYear s4.g.tallies.gains s4.g.tallies.rows
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.register) :
    TieGains.GainsCorr Rl x.month.taxYear s5.g.tallies.gains s5.g.tallies.rows
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.register := by
  have run : ∀ ds, C.death s4 x.m x.closing = Result.ok ds → ds ≠ [] → ∃ s1,
      deathsPhase Lots.inheritingBI s4 ds = Result.ok s1 ∧ s5 = { s1 with shell := C.afterDeath s4 } := by
    intro ds hd ne
    simp only [modelBook, hd, bind_ok] at hp
    rcases ds with _ | ⟨d, rest⟩
    · exact absurd rfl ne
    · obtain ⟨s1, hrun, hp⟩ := bind_returned hp
      exact ⟨s1, hrun, (Result.ok_injective hp).symm⟩
  rcases ps with ⟨hev, ⟨alive, -⟩ | ⟨na, hd, hn, -⟩⟩ | ⟨da, ds, hd, sp⟩
  · rw [Args.noEvents_eq x hev] at c
    have h4 : (modelBook I Lots.inheritingBI AI C).pass_at_death s4 x.m x.closing = Result.ok s4 := by
      simp [modelBook, alive]
    rw [h4] at hp
    cases Result.ok_injective hp
    exact c
  · rw [Args.noEvents_eq x hev] at c
    obtain ⟨s1, hrun, rfl⟩ := run _ hd (List.cons_ne_nil _ _)
    simp only [deathsPhase] at hrun
    obtain ⟨s2, h2, hrun⟩ := bind_returned hrun
    have e := Result.ok_injective hrun
    subst e
    obtain ⟨hg, hr⟩ := TieGains.deathPhase_none_tallies hn h2
    simpa only [hg, hr, MState.stepped] using c
  · obtain ⟨s1, hrun, rfl⟩ := run _ hd (List.cons_ne_nil _ _)
    have := spouses_gains Rl pool person R plans identical assess carry x h a ow' clearR [] s4 (da :: ds) x.o.events _ cA4
      sp s1 hrun c
    rw [List.nil_append] at this
    exact this

/-- **The month's deaths of a spouse keep the months the owners died the household's**: from the state `s`
whose record stands for the memberships `facts`, the deaths told as `Spouses` says return to a state whose
record stands for the memberships the deaths' events leave. -/
theorem spouses_died (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election) :
    ∀ (pre : List (LifeEvent P Status)) (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
      (ds : List DeathArgs) (es : List (LifeEvent P Status))
      (K : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S → Prop),
      Spouses Rl pool plans identical assess carry x h a pre s ds es K →
      ∀ s', deathsPhase Lots.inheritingBI s ds = Result.ok s' → ∀ facts : P → Facts P Status,
      DiedCorr Rl carry x.month.taxYear s.g.who.died facts →
      DiedCorr Rl carry x.month.taxYear s'.g.who.died (es.foldl (fun facts e => e.apply facts) facts)
  | _, _, [], [], _, _, _, hs', _, c => by cases Result.ok_injective hs'; exact c
  | pre, s, da :: ds, e :: es, K, ⟨ev, dead, din, _, _, _, _, dd, rest⟩, s', hs', facts, c => by
    simp only [deathsPhase] at hs'
    obtain ⟨s1, h1, hs'⟩ := bind_returned hs'
    refine spouses_died x h a (pre ++ [e]) s1 ds es K (rest s1 h1) s' hs' _ ?_
    rw [TieRows.deathPhase_died h1, din.told]
    exact c.death Rl carry din.died din.who din.decedent dd.1 dd.2 din.dated
  | _, _, [], _ :: _, _, sp, _, _, _, _ => sp.elim
  | _, _, _ :: _, [], _, sp, _, _, _, _ => sp.elim

omit [FinEnum J] [FinEnum P] in
/-- **The month's trade and settlement keep the months the owners died.** -/
theorem settled_died (s s3 s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (ht : tradePhase I C s x.m x.lv x.target x.sp =
      Result.ok (core.result.Result.Ok (), s3))
    {r : core.result.Result Receipt E}
    (hset : monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) s3 x.m x.lv x.sp x.market =
      Result.ok (r, s4)) {Y : TaxYear} {facts : P → Facts P Status}
    (c : DiedCorr Rl carry Y s.g.who.died facts) : DiedCorr Rl carry Y s4.g.who.died facts := by
  rw [show s4.g.who.died = s3.g.who.died from
      congrArg (·.2.2.2.2) (TieRows.settle_rows I Lots.inheritingBI AI C s3 s4 x.m x.lv x.sp x.market r hset),
    (TieRows.trade_keeps I C s s3 x.m x.lv x.target x.sp ht).1]
  exact c

/-- **After the month's life events, of the ledger against the specification's `step`.** From the state
`s4` the settlement leaves, standing for the household the month gives without its life events, as
`settles` says, and the month's events told as `Passes` says with the close told `Q`: the shell's death
phase returns some state `s5` at which `Q` holds, standing for the household `step` gives, with the same
tax owing and the readings of its withholding, its register clear and its records dated in the month's
tax year; and each of the month's events is dated in its tax year, on the day the run dates the death. -/
theorem passes (s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (Q : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S → Prop) (ow' : books.ledger.Owing)
    (cA4 : CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person x.month.taxYear R s4
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1 [] ow')
    (dc' : TieDues.DuesAt R.country (TieDues.calendar x.month + 1) x.month.taxYear
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1 ow')
    (rw' : ∀ k : Fin 2,
      withheldFigure (R.withheld k) x.month.taxYear (person 0)
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.withheld +
        withheldFigure (R.withheld k) x.month.taxYear (person 1)
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.withheld =
      Withheld.toward (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.withheld
        (R.country k) x.month.taxYear)
    (clear' : TieBasket.Clear identical
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.register)
    (dt : TieDues.Dated x.month.taxYear (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1)
    (clearR : TieBasket.Clear identical (TieDied.received plans identical assess x.month x.law x.before h a x.o).register)
    (ps : Passes Rl pool C plans identical assess carry s4 x h a Q)
    (dd4 : DiedCorr Rl carry x.month.taxYear s4.g.who.died h.facts) :
    ∃ s5, (modelBook I Lots.inheritingBI AI C).pass_at_death s4 x.m x.closing = Result.ok s5 ∧ Q s5 ∧
      CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person x.month.taxYear R s5
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 [] ow' ∧
      TieDues.DuesAt R.country (TieDues.calendar x.month + 1) x.month.taxYear
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 ow' ∧
      (∀ k : Fin 2,
        withheldFigure (R.withheld k) x.month.taxYear (person 0)
            (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.withheld +
          withheldFigure (R.withheld k) x.month.taxYear (person 1)
            (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.withheld =
        Withheld.toward (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.withheld
          (R.country k) x.month.taxYear) ∧
      TieBasket.Clear identical (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.register ∧
      TieDues.Dated x.month.taxYear (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 ∧
      DiedCorr Rl carry x.month.taxYear s5.g.who.died (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.facts ∧
      ∀ e ∈ x.o.events, e.date.taxYear = x.month.taxYear ∧ carry.died e.person e.date := by
  rw [(Merrillfront.step_household plans identical assess x.month x.law x.before h a x.o).1]
  rcases ps with ⟨hev, ⟨alive, q⟩ | ⟨na, hd, hn, q⟩⟩ | ⟨da, ds, hd, sp⟩
  · have none : ∀ e ∈ x.o.events, e.date.taxYear = x.month.taxYear ∧ carry.died e.person e.date := by
      rw [hev]; exact fun _ he => absurd he List.not_mem_nil
    rw [Args.noEvents_eq x hev] at cA4 dc' rw' clear' dt
    exact ⟨s4, by simp [modelBook, alive], q, cA4, dc', rw', clear', dt, by rw [hev]; exact dd4, none⟩
  · rw [Args.noEvents_eq x hev] at cA4 dc' rw' clear' dt
    obtain ⟨s5, hs5⟩ := deathPhase_returns Lots.inheritingBI (Lots.inheritingBequest (W := W) (Z := Z) Rl pool)
      (s4.stepped na) na (fun ev he => by rw [hn] at he; cases he)
    have hp := pass_at_death_deaths I Lots.inheritingBI AI C (s' := s5) hd (List.cons_ne_nil _ _)
      (by simp only [deathsPhase, hs5, bind_ok])
    obtain ⟨hg, hpay, hann, hpo, how⟩ := Tie.deathPhase_keeps hs5
    have hl := deathPhase_none_lots hn hs5
    refine ⟨_, hp, q s5 hs5, ⟨Tie.corr_of_same cA4.1 hg hpay hann hpo how rfl (fun _ _ => rfl) rfl rfl rfl, ?_⟩,
      dc', rw', clear', dt, by rw [hev, show s5.g.who.died = _ from TieRows.deathPhase_died hs5, hn]; exact dd4,
      by rw [hev]; exact fun _ he => absurd he List.not_mem_nil⟩
    show (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).Rep s5.lots _
    rw [hl]
    exact cA4.2
  · obtain ⟨s5, hs5, q, cA5, clear5, evs⟩ := spouses Rl pool person R plans identical assess carry x h a ow' clearR [] s4
      (da :: ds) x.o.events _ cA4 clear' sp
    have hp := pass_at_death_deaths I Lots.inheritingBI AI C hd (List.cons_ne_nil _ _) hs5
    have ha : (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.assessed =
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.assessed := rfl
    have hd : (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.demanded =
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.demanded := rfl
    have hw : (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.withheld =
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.withheld := rfl
    have hpd : (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.paid =
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.paid := rfl
    refine ⟨_, hp, q, cA5, dc'.records ha hd hw, by rw [hw]; exact rw', clear5, ?_,
      spouses_died Rl pool plans identical assess carry x h a [] s4 (da :: ds) x.o.events _ sp _ hs5 _ dd4,
      fun e he => evs e (by simpa using he)⟩
    unfold TieDues.Dated
    rw [hpd, hw]
    exact dt

/-- **After the month's life events ending with the last death, of the ledger against the
specification's `step`.** As `passes`, the events told as `PassesLast` says: the shell's death phase
returns some state `s5` at which `Q` holds, standing for the household `step` gives in cash, figures,
payouts and tax owing (`Tie.Corr`), and not in its lots, with the same tax owing and readings of its
withholding, its register clear and its records dated in the month's tax year; and each of the month's events
is dated in its tax year, on the day the run dates the death. -/
theorem passes_last (s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (Q : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S → Prop) (ow' : books.ledger.Owing)
    (cA4 : CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person x.month.taxYear R s4
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1 [] ow')
    (dc' : TieDues.DuesAt R.country (TieDues.calendar x.month + 1) x.month.taxYear
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1 ow')
    (rw' : ∀ k : Fin 2,
      withheldFigure (R.withheld k) x.month.taxYear (person 0)
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.withheld +
        withheldFigure (R.withheld k) x.month.taxYear (person 1)
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.withheld =
      Withheld.toward (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.withheld
        (R.country k) x.month.taxYear)
    (clear' : TieBasket.Clear identical
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.register)
    (dt : TieDues.Dated x.month.taxYear (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1)
    (clearR : TieBasket.Clear identical (TieDied.received plans identical assess x.month x.law x.before h a x.o).register)
    (ps : PassesLast Rl pool C plans identical assess carry s4 x h a Q)
    (c : TieGains.GainsCorr Rl x.month.taxYear s4.g.tallies.gains s4.g.tallies.rows
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.register)
    (dd4 : DiedCorr Rl carry x.month.taxYear s4.g.who.died h.facts) :
    ∃ s5, (modelBook I Lots.inheritingBI AI C).pass_at_death s4 x.m x.closing = Result.ok s5 ∧ Q s5 ∧
      Tie.Corr (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person x.month.taxYear R s5
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 [] ow' ∧
      TieDues.DuesAt R.country (TieDues.calendar x.month + 1) x.month.taxYear
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 ow' ∧
      (∀ k : Fin 2,
        withheldFigure (R.withheld k) x.month.taxYear (person 0)
            (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.withheld +
          withheldFigure (R.withheld k) x.month.taxYear (person 1)
            (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.withheld =
        Withheld.toward (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.withheld
          (R.country k) x.month.taxYear) ∧
      TieBasket.Clear identical (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.register ∧
      TieDues.Dated x.month.taxYear (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 ∧
      TieGains.GainsCorr Rl x.month.taxYear s5.g.tallies.gains s5.g.tallies.rows
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.register ∧
      DiedCorr Rl carry x.month.taxYear s5.g.who.died (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.facts ∧
      ∀ e ∈ x.o.events, e.date.taxYear = x.month.taxYear ∧ carry.died e.person e.date := by
  obtain ⟨ds, da, es, e, hd, hev, sp⟩ := ps
  obtain ⟨s, hs, ⟨⟨ev, dead, din, nodeem, counts, countries, dd⟩, q⟩, cA, cl, evs⟩ := spouses Rl pool person R plans identical
    assess carry x h a ow' clearR [] s4 ds es _ cA4 clear' sp
  obtain ⟨s5, hs5, c5, cl5⟩ := TieDied.died_last Rl pool (s.stepped da) person x.month.taxYear R plans identical assess x.month
    x.law x.before h a x.o ow' es (cA.stepped da).1 clearR da e ⟨din.pre, din.died⟩
  have cS := spouses_gains Rl pool person R plans identical assess carry x h a ow' clearR [] s4 ds es _ cA4 sp s hs c
  rw [List.nil_append] at cS
  obtain ⟨⟨x', ops⟩, hdie⟩ := Option.isSome_iff_exists.mp
    ((Merrillfront.step plans identical assess x.month x.law x.before h a { x.o with events := es }).1.die_isSome
      x.law (x.o.quote e.date) (x.o.counted e.date) e.date (Rl.person dead))
  have cD := TieGains.died_gains Rl pool din (cA.stepped da).2 nodeem counts countries hs5 hdie cS
  obtain ⟨-, hreg, -⟩ := TieDied.step_died plans identical assess x.month x.law x.before h a x.o es e din.died clearR
    (by rw [din.who]; exact hdie)
  rw [← hreg] at cD
  have ho : ({ x.o with events := es ++ [e] } : Outside J P (Fin N) Sec W Status Rates Item) = x.o := by
    rw [← hev]
  rw [ho] at c5 cl5 cD
  have hp := pass_at_death_deaths I Lots.inheritingBI AI C hd (by simp) (deathsPhase_snoc hs hs5)
  have ha : (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.assessed =
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.assessed := rfl
  have hdm : (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.demanded =
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.demanded := rfl
  have hw : (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.withheld =
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.withheld := rfl
  have hpd : (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.paid =
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.paid := rfl
  refine ⟨_, hp, q s5 hs5, c5, dc'.records ha hdm hw, by rw [hw]; exact rw', cl5, ?_, cD, ?_, fun e' he' => ?_⟩
  rotate_left
  · rw [(Merrillfront.step_household plans identical assess x.month x.law x.before h a x.o).1, hev, List.foldl_append,
      show s5.g.who.died = _ from TieRows.deathPhase_died hs5, din.told]
    exact (spouses_died Rl pool plans identical assess carry x h a [] s4 ds es _ sp s hs _ dd4).death Rl carry din.died
      din.who din.decedent dd.1 dd.2 din.dated
  · rw [hev] at he'
    rcases List.mem_append.mp he' with he' | he'
    · exact evs e' he'
    · rw [List.mem_singleton.mp he']; exact ⟨din.dated, dd.1⟩
  unfold TieDues.Dated
  rw [hpd, hw]
  exact dt

/-- **The carry at a month's close is the carry of the household `step` gives**, in any month but January:
from the carry into the open year at the month's start (`TieCarry.CarryCorr`), the ledger's carry kept
through the month, and the law assessing the year before in February only (each country's period around a
sale the encoded law's). In January the household's carry is still the one into the year before. -/
theorem carried_step (s s5 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry)
    (x : Args J P Sec W Status Rates N Item Level Spending Market) (a : Action J (Fin N) Sec Election)
    (cc : TieCarry.CarryCorr carry assess x.month h s.g.tallies)
    (k : TieCarry.carriedOf s5.g.tallies = TieCarry.carriedOf s.g.tallies)
    (bij : Function.Bijective R.country) (hY : 1 ≤ x.month.year)
    (repl : ∀ k : Fin 2, (x.before (R.country k)).replacing = TieFallDue.replacingOf k)
    (c1 : TieDues.calendar x.month ≠ 1) :
    carry (s5.g.tallies.banks, s5.g.tallies.canada_owing) =
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.carried := by
  have e := (Merrillfront.step_tax plans identical assess x.month x.law x.before h a x.o).2.2.2.2
  have hc := cc x.before a.elections
  unfold TieCarry.carryInto at hc
  rw [e, TieFallDue.assessing_february R.country bij x.month x.before repl hY]
  simp only [TieCarry.carriedOf] at k
  rw [k]
  have hc1 : 1 ≤ TieDues.calendar x.month := by unfold TieDues.calendar; omega
  by_cases c2 : TieDues.calendar x.month = 2
  · simp only [c2, show (2 : ℕ) ≤ 2 by decide, ↓reduceIte, decide_true, Option.map_some,
      Option.getD_some] at hc ⊢
    exact hc.symm
  · simp only [c2, show ¬ TieDues.calendar x.month ≤ 2 by omega, ↓reduceIte, decide_false, Bool.false_eq_true,
      Option.map_none, Option.getD_none] at hc ⊢
    exact hc.symm

/-- **Any month of the ledger against the specification's `step`.** From a state that stands for a
household with a clear register at the start of the month (`Inv`), for any month and any kind of month
(`Case`): there are the month's sales (`Case.Sells`) such that for any action
of them told as the kind of month asks (`Case.For`), the ledger's month runs (`Ran`) to a state that
stands for the household `step` gives, whose register is clear, at the start of the next month (`Inv`
again). -/
theorem month
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Z) Rl pool))
    {assess' : Assess J P (Fin N) Sec W Status Item Carry Election Rates}
    {carry' : TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry)}
    (loc : YearLocal Rl assess carry) (ag : Agrees Rl AI person R assess carry C.dates)
    (ag' : Agrees Rl AI person R assess' carry' C.dates)
    (s s0 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (fol : Follows x.month assess assess' carry carry')
    (inv : Inv Rl pool person R identical assess carry x.month s h)
    (b : Begins Rl pool AI C R carry s s0 x h) (c : Case I Rl pool C s0 h x) :
    ∃ sells : List (Sell (Fin N)), c.Sells I Rl pool C sells ∧
      ∀ a : Action J (Fin N) Sec Election, a.sells = sells →
      c.For I Rl pool AI C person R plans identical assess carry assess' carry' a →
      ∃ s', Ran I Rl pool AI C s x s' ∧
        Inv Rl pool person R identical assess' carry' (x.month + 1) s'
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 := by
  have est := b.estimate Rl pool AI C person R identical assess carry ag inv
  replace inv := inv.begun Rl pool person R identical assess carry (beginPhase_keeps b.runs)
  obtain ⟨sells, hS, H⟩ := settles I Rl pool AI C person R plans identical assess carry hj s0 h x est inv c
  refine ⟨sells, hS, fun a hs hin => ?_⟩
  obtain ⟨s3, s4, r, ow', ht, hset, cA4, dc', bc, rw', clear', dt, pd, pod, clearR, bij, hY, cal, -, repl, fresh, fperm, fdated, fgrew, fcells,
    fgrewB⟩ := H a hs hin.1
  have dd4 := settled_died I Rl pool AI C carry s0 s3 s4 x ht hset inv.2.2.2.2.2.2.2.2.2.2
  obtain ⟨s5, hp, cin, cA5, dc5, rw5, clear5, dt5, dd5, evs⟩ := passes I Rl pool AI C person R plans identical assess carry s4 x
    h a _ ow' cA4 dc' rw' clear' dt clearR (hin.2 s3 _ s4 ht hset) dd4
  have jan : TieDues.calendar x.month = 1 → ∀ law' el, assess x.month.taxYear.before law'
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 el = assess x.month.taxYear.before law' h el :=
    fun c1 law' el => loc _ law' h _ el (keeps_january Rl R plans identical assess carry h x a clearR pd pod fresh fdated
      fgrew fgrewB evs bij hY repl c1)
  have hrg4 := TieRows.settle_rows I Lots.inheritingBI AI C s3 s4 x.m x.lv x.sp x.market _ hset
  have hr4 : s4.g.tallies.rows = s3.g.tallies.rows := congrArg Prod.fst hrg4
  have hg4 : s4.g.tallies.gains = s3.g.tallies.gains := congrArg (·.2.1) hrg4
  have hk5 := TieRows.pass_at_death_rows I Lots.inheritingBI AI C hp
  have hr5 : s5.g.tallies.rows = s4.g.tallies.rows := congrArg Prod.fst hk5
  have kl3 := TieCarry.trade_carried I C s0 s3 x.m x.lv x.target x.sp ht
  have k3 : TieCarry.carriedOf s3.g.tallies = TieCarry.carriedOf s0.g.tallies := congrArg Prod.fst kl3
  have k4 : TieCarry.carriedOf s4.g.tallies = TieCarry.carriedOf s3.g.tallies := congrArg (·.2.2.1) hrg4
  have k5 : TieCarry.carriedOf s5.g.tallies = TieCarry.carriedOf s4.g.tallies := congrArg (·.2.1) hk5
  have hlev5 : s5.g.tallies.level.val = carry.level x.month.taxYear := by
    rw [show s5.g.tallies.level = s4.g.tallies.level from congrArg (·.2.2) hk5,
      show s4.g.tallies.level = s3.g.tallies.level from congrArg (·.2.2.2.1) hrg4,
      show s3.g.tallies.level = s0.g.tallies.level from congrArg Prod.snd kl3]
    exact inv.2.2.2.2.2.2.2.2.1
  have hassess := TieFallDue.assessing_february R.country bij x.month x.before repl hY
  have grown : TieRows.RowsCorr Rl x.month.taxYear s5.g.tallies.rows
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.register.sold :=
    TieRows.RowsCorr.grow inv.2.2.2.2.1 (fun k t hk ht => by rw [hr5, hr4]; exact fperm k t hk ht) fdated
      (fun m => by rw [TieRows.step_sold plans identical assess x.month x.law x.before h a x.o clearR]; exact fgrew m)
  have c4 : TieGains.GainsCorr Rl x.month.taxYear s4.g.tallies.gains s4.g.tallies.rows
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.register := by
    rw [show (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.register =
        (TieDied.received plans identical assess x.month x.law x.before h a x.o).register from
      TieGains.step_register_nil plans identical assess x.month x.law x.before h a x.o clearR, hg4, hr4]
    exact TieGains.GainsCorr.grow inv.2.2.2.2.2.1 inv.2.2.2.2.1 fcells fperm (TieGains.yearSold_grow fgrew fdated)
      fgrewB
  have c5 := passes_gains I Rl pool AI C person R plans identical assess carry s4 s5 x h a _ ow' cA4 clearR
    (hin.2 s3 _ s4 ht hset) hp c4
  have hcar5 : TieDues.calendar x.month = 12 → carry (s5.g.tallies.banks, s5.g.tallies.canada_owing) =
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.carried := fun c12 =>
    carried_step Rl pool R plans identical assess carry s0 s5 h x a inv.2.2.2.2.2.2.2.1 (k5.trans (k4.trans k3))
      bij hY repl (by omega)
  obtain ⟨s', r', hc, cA, dA, dt', cl12, cln, aw12, own, cc12, lv12, died'⟩ := close_month I Lots.inheritingBI AI C s4 s5 x.m
    x.closing hp r person R assess' x.month _ ow' cA5 dc5 dt5 rw5 carry' cal cin
    (fun c12 tax hAI law el => ag'.close _ x.m x.month (CloseOk.stateOf s5.g) _ _ tax cal cA5.1.2.1 cA5.1.2.2.1 grown c5
      (by rw [fol.carry]; exact hcar5 c12) (by rw [fol.level]; exact hlev5) (fol.dead Rl assess carry dd5) (cin.told c12) (cin.fits c12) hAI law el)
  have aw' : TieDues.Awaiting R.country assess' (x.month + 1)
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 s'.g.owing := by
    by_cases c12 : TieDues.calendar x.month = 12
    · exact aw12 c12
    · obtain ⟨ec, ey⟩ := TieDues.next_month c12
      unfold TieDues.Awaiting
      rw [ec, ey]
      intro c2 cl hcl
      have hc1 : 1 ≤ TieDues.calendar x.month := by unfold TieDues.calendar; omega
      have c1 : TieDues.calendar x.month = 1 := by omega
      have hcl' : s'.g.owing.before.closed = some cl := by
        rw [c1] at hcl; simpa [TieDues.turned] using hcl
      rw [own c12, cA5.1.2.2.2, bc, c1] at hcl'
      obtain ⟨tax, level, hf, hi⟩ := inv.2.2.2.2.2.2.1 (by omega) cl
        (by rw [c1]; simpa [DuesFall.prepared, DuesFall.turnedL, TieDues.turned] using hcl')
      exact ⟨tax, level, hf, fun law el k => by rw [fol.before hY, jan c1 law el]; exact hi law el k⟩
  have cc' : TieCarry.CarryCorr carry' assess' (x.month + 1)
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 s'.g.tallies := by
    by_cases c12 : TieDues.calendar x.month = 12
    · exact cc12 c12
    · rw [fol.carry]
      suffices cn : TieCarry.CarryCorr carry assess (x.month + 1)
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 s'.g.tallies by
        unfold TieCarry.CarryCorr TieCarry.carryInto at cn ⊢
        rw [(TieDues.next_month c12).2] at cn ⊢
        intro law el
        rw [fol.before hY]
        exact cn law el
      refine TieCarry.CarryCorr.next plans identical assess carry x.month x.law x.before h a x.o
        hassess c12 jan _ _ ?_ inv.2.2.2.2.2.2.2.1
      rw [cln c12, k5, k4, k3]
  refine ⟨s', ⟨s3, s4, r, r', trade_begun b.runs ht, hset, hc⟩, cA, dA, clear5, dt', ?_⟩
  by_cases c12 : TieDues.calendar x.month = 12
  · rw [(TieDues.december_next c12).2]
    exact ⟨grown.turn (cl12 c12).2, c5.turn (cl12 c12).1 (cl12 c12).2, aw', cc',
      by rw [← (TieDues.december_next c12).2]; exact lv12 c12, withheld_later person R x.month.taxYear _ dt5,
      by rw [died']; exact (fol.dead Rl assess carry dd5).later Rl carry' (Nat.le_succ _)⟩
  · rw [(TieDues.next_month c12).2, cln c12]
    exact ⟨grown, c5, aw', cln c12 ▸ cc', by rw [fol.level]; exact hlev5, rw5, by rw [died']; exact fol.dead Rl assess carry dd5⟩

/-- **The ledger's last month ran from `s` to `s'`**: the book's `trade`, the driver's settlement and its
close of the run's last month returned in turn. -/
def RanLast (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (s' : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) : Prop :=
  ∃ (s3 s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (r r' : Receipt),
    (modelBook I Lots.inheritingBI AI C).trade s x.m x.lv x.target x.sp =
      Result.ok (core.result.Result.Ok (), s3) ∧
    monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) s3 x.m x.lv x.sp x.market =
      Result.ok (core.result.Result.Ok r, s4) ∧
    monthly.scheduled.settlement.close (modelBook I Lots.inheritingBI AI C) s4 x.m x.closing true r =
      Result.ok (r', s')

/-- **The year's assessment at the run's last close is the ledger's tax, indexed.** From the invariant at
the month's start, the month's trade, settlement and death phase (`s3`, `s4`, `s5`), the sale rows the trade
adds (`fresh`, as `settles` gives them), the state `s5` standing for the household `step` gives in figures,
payouts and gain tallies, its tax owing for that household's (`TieDues.DuesAt`), and the close told as
`LastIn` says: the last year's assessment of the household the ending assesses it on (`Household.atEnd`) is
the ledger's tax of the close, indexed, the pair agreeing (`Agrees`). In January that household carries
what the year before's assessment carries out, which the month leaves as it was (`keep`, from `YearLocal` and
`keeps_january`), as the ledger's carry is. -/
theorem last_indexed
    {assess' : Assess J P (Fin N) Sec W Status Item Carry Election Rates}
    {carry' : TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry)}
    (ag' : Agrees Rl AI person R assess' carry' C.dates)
    (s s3 s4 s5 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry)
    (x : Args J P Sec W Status Rates N Item Level Spending Market) (a : Action J (Fin N) Sec Election) (el : Election)
    (fol : Follows x.month assess assess' carry carry')
    (inv : Inv Rl pool person R identical assess carry x.month s h)
    (ht : tradePhase I C s x.m x.lv x.target x.sp =
      Result.ok (core.result.Result.Ok (), s3))
    {r : Receipt} (hset : monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) s3 x.m x.lv x.sp
      x.market = Result.ok (core.result.Result.Ok r, s4))
    (hp : (modelBook I Lots.inheritingBI AI C).pass_at_death s4 x.m x.closing = Result.ok s5)
    (fresh : P → List (Books.Sold J (Fin N)))
    (fperm : ∀ k t, k < 2 → t < 2 → (Year.rowsOf s3.g.tallies.rows k t).Perm
      (Year.rowsOf s.g.tallies.rows k t ++ Lots.soldRows Rl.us Rl.canada t (fresh (Rl.who k))))
    (fdated : ∀ m, ∀ y ∈ fresh m, y.date.taxYear.year = x.month.taxYear.year ∧ y.account = Rl.taxable)
    (fgrew : ∀ m, ((TieDied.received plans identical assess x.month x.law x.before h a x.o).register.sold m).filter
        (fun y => y.account = Rl.taxable) = (h.register.sold m).filter (fun y => y.account = Rl.taxable) ++ fresh m)
    (clearR : TieBasket.Clear identical (TieDied.received plans identical assess x.month x.law x.before h a x.o).register)
    (bij : Function.Bijective R.country) (hY : 1 ≤ x.month.year)
    (repl : ∀ k : Fin 2, (x.before (R.country k)).replacing = TieFallDue.replacingOf k)
    {ow' : books.ledger.Owing}
    (corr : Tie.Corr (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person x.month.taxYear R s5 (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 [] ow')
    (dc5 : TieDues.DuesAt R.country (TieDues.calendar x.month + 1) x.month.taxYear (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 ow')
    (gains : TieGains.GainsCorr Rl x.month.taxYear s5.g.tallies.gains s5.g.tallies.rows (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.register)
    (dd5 : DiedCorr Rl carry x.month.taxYear s5.g.who.died (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.facts)
    (cal : C.dates.start.val + x.m.val = x.month.index)
    (told : carry'.told (C.tables x.m) (C.closeArgs s5 x.m x.closing true).fx
      x.month.taxYear)
    (fits : carry'.fits x.month.taxYear ((Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.atEnd assess' x.month x.before el))
    (keep : TieDues.calendar x.month = 1 → ∀ law' el, assess x.month.taxYear.before law'
      (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 el = assess x.month.taxYear.before law' h el) :
    ∀ tax, books.ledger.assess_year AI (C.tables x.m) C.dates (CloseOk.stateOf s5.g) x.m false
      s5.g.tallies.gains (C.closeArgs s5 x.m x.closing true).fx = Result.ok (.Ok tax) →
      IndexedLaw.TodaysLawIndexed R.country
        (assess' x.month.taxYear x.law ((Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.atEnd assess' x.month x.before el) el).tax tax s5.g.tallies.level.val := by
  intro tax hAI
  have hrg4 := TieRows.settle_rows I Lots.inheritingBI AI C s3 s4 x.m x.lv x.sp x.market _ hset
  have hk5 := TieRows.pass_at_death_rows I Lots.inheritingBI AI C hp
  have kl3 := TieCarry.trade_carried I C s s3 x.m x.lv x.target x.sp ht
  have k : TieCarry.carriedOf s5.g.tallies = TieCarry.carriedOf s.g.tallies :=
    (congrArg (·.2.1) hk5).trans ((congrArg (·.2.2.1) hrg4).trans (congrArg Prod.fst kl3))
  have hlev5 : s5.g.tallies.level.val = carry.level x.month.taxYear := by
    rw [show s5.g.tallies.level = s4.g.tallies.level from congrArg (·.2.2) hk5,
      show s4.g.tallies.level = s3.g.tallies.level from congrArg (·.2.2.2.1) hrg4,
      show s3.g.tallies.level = s.g.tallies.level from congrArg Prod.snd kl3]
    exact inv.2.2.2.2.2.2.2.2.1
  have grown : TieRows.RowsCorr Rl x.month.taxYear s5.g.tallies.rows (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.register.sold :=
    TieRows.RowsCorr.grow inv.2.2.2.2.1 (fun k t hk ht => by
        rw [show s5.g.tallies.rows = s4.g.tallies.rows from congrArg Prod.fst hk5,
          show s4.g.tallies.rows = s3.g.tallies.rows from congrArg Prod.fst hrg4]
        exact fperm k t hk ht) fdated
      (fun m => by rw [TieRows.step_sold plans identical assess x.month x.law x.before h a x.o clearR]; exact fgrew m)
  obtain ⟨jan, later⟩ := TieLast.atEnd_of_dues R.country bij assess' x.month x.before (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 el ow' dc5
  have hcar : carry (s5.g.tallies.banks, s5.g.tallies.canada_owing) =
      ((Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.atEnd assess' x.month x.before el).carried := by
    by_cases c1 : TieDues.calendar x.month = 1
    · rw [jan c1]
      show _ = (assess' x.month.taxYear.before x.before (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 el).carried
      rw [fol.before hY, keep c1 x.before el]
      have hc := inv.2.2.2.2.2.2.2.1 x.before el
      unfold TieCarry.carryInto at hc
      simp only [show TieDues.calendar x.month ≤ 2 by omega, ↓reduceIte] at hc
      simp only [TieCarry.carriedOf] at k
      rw [hc, k]
    · rw [later c1]
      exact carried_step Rl pool R plans identical assess carry s s5 h x a inv.2.2.2.2.2.2.2.1 k bij hY repl c1
  obtain ⟨cE, hE⟩ : ∃ cE, (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.atEnd assess' x.month x.before el = { (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 with carried := cE } := by
    unfold Household.atEnd
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  rw [hE] at fits hcar ⊢
  exact (ag'.close _ x.m x.month (CloseOk.stateOf s5.g) _
    { (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 with carried := cE } tax cal
    ⟨corr.2.1.pay, corr.2.1.leave, corr.2.1.benefits, corr.2.1.withheld⟩ ⟨corr.2.2.1.payouts⟩ grown gains
    (by rw [fol.carry]; exact hcar) (by rw [fol.level]; exact hlev5) (fol.dead Rl assess carry dd5)
    told fits hAI x.law el).1

/-- **The run's last month of the ledger against the specification's `step` and `ending`.** From the
invariant (`Inv`), for any kind of month, ending at the quote `price` with the elections `el`: there are
month's sales (`Case.Sells`) such that for any action of them told as the kind of month asks, the ledger's last
month runs (`RanLast`) to a state whose bill is what the household `step` gives carried and the ending's
balances (`CashCorr`, with them as the dues), the rest of its cash standing for that household's; when
someone survives the month (`Case.ForLast`), its lots too. When the month ends with the last death
(`Case.ForLastDied`), nothing is said of the lots: the specification's heirs hold them, whom the ledger
does not name. -/
theorem last
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Z) Rl pool))
    {assess' : Assess J P (Fin N) Sec W Status Item Carry Election Rates}
    {carry' : TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry)}
    (loc : YearLocal Rl assess carry) (ag : Agrees Rl AI person R assess carry C.dates)
    (ag' : Agrees Rl AI person R assess' carry' C.dates)
    (s s0 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry)
    (x : Args J P Sec W Status Rates N Item Level Spending Market)
    (fol : Follows x.month assess assess' carry carry')
    (inv : Inv Rl pool person R identical assess carry x.month s h)
    (b : Begins Rl pool AI C R carry s s0 x h) (c : Case I Rl pool C s0 h x) (price : Sec → ℕ)
    (el : Election) :
    ∃ sells : List (Sell (Fin N)), c.Sells I Rl pool C sells ∧
      ∀ a : Action J (Fin N) Sec Election, a.sells = sells →
      (c.ForLast I Rl pool AI C person R plans identical assess carry assess' carry' price el a →
        ∃ s', RanLast I Rl pool AI C s x s' ∧
          CashCorr (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).taxable
            (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).held s'.g.cash
            (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1
            (ending assess' plans x.month x.law x.before
              (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 price el).balances ∧
          (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).Rep s'.lots
            (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1.books) ∧
      (c.ForLastDied I Rl pool AI C person R plans identical assess carry assess' carry' price el a →
        ∃ s', RanLast I Rl pool AI C s x s' ∧
          CashCorr (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).taxable
            (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).held s'.g.cash
            (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1
            (ending assess' plans x.month x.law x.before
              (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 price el).balances) := by
  have est := b.estimate Rl pool AI C person R identical assess carry ag inv
  replace inv := inv.begun Rl pool person R identical assess carry (beginPhase_keeps b.runs)
  obtain ⟨sells, hS, H⟩ := settles I Rl pool AI C person R plans identical assess carry hj s0 h x est inv c
  have ib : ∀ (a : Action J (Fin N) Sec Election) (ow' : books.ledger.Owing)
      (hh : Household J P (Fin N) Sec W Status Item Carry), 1 ≤ x.month.year →
      (TieDues.calendar x.month = 1 → ∀ law' el, assess x.month.taxYear.before law'
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 el = assess x.month.taxYear.before law' h el) →
      ow'.before.closed = (DuesFall.prepared s0.g.owing (TieDues.calendar x.month)).before.closed →
      TieDues.DuesAt R.country (TieDues.calendar x.month + 1) x.month.taxYear hh ow' →
      ow'.before.assessed = false → ∀ cl0, ow'.before.closed = some cl0 →
      ∃ tax0 level0, IndexedLaw.ClosedFrom cl0 tax0 level0 ∧
        IndexedLaw.TodaysLawIndexed R.country (assess' x.month.taxYear.before x.before
          (Merrillfront.step plans identical assess x.month x.law x.before h a x.o).1 el).tax tax0 level0 := by
    intro a ow' hh hY jan bc' d' ha cl0 hcl
    have hc1 : 1 ≤ TieDues.calendar x.month := by unfold TieDues.calendar; omega
    by_cases c1 : TieDues.calendar x.month = 1
    · rw [bc', c1] at hcl
      obtain ⟨tax, level, hf, hi⟩ := inv.2.2.2.2.2.2.1 (by omega) cl0
        (by rw [c1]; simpa [DuesFall.prepared, DuesFall.turnedL, TieDues.turned] using hcl)
      exact ⟨tax, level, hf, fun k => by rw [fol.before hY, jan c1 x.before el]; exact hi x.before el k⟩
    · have al := d'.assessed_late (by omega)
      simp only [TieDues.turned, show TieDues.calendar x.month + 1 ≠ 1 by omega, ↓reduceIte] at al
      rw [ha] at al
      cases al
  have gains4 : ∀ (a : Action J (Fin N) Sec Election) (s3 s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
      {r : Receipt},
      tradePhase I C s0 x.m x.lv x.target x.sp = Result.ok (core.result.Result.Ok (), s3) →
      monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI AI C) s3 x.m x.lv x.sp x.market =
        Result.ok (core.result.Result.Ok r, s4) →
      ∀ fresh : P → List (Books.Sold J (Fin N)),
      (∀ k t, k < 2 → t < 2 → (Year.rowsOf s3.g.tallies.rows k t).Perm
        (Year.rowsOf s0.g.tallies.rows k t ++ Lots.soldRows Rl.us Rl.canada t (fresh (Rl.who k)))) →
      (∀ m, ∀ y ∈ fresh m, y.date.taxYear.year = x.month.taxYear.year ∧ y.account = Rl.taxable) →
      (∀ m, ((TieDied.received plans identical assess x.month x.law x.before h a x.o).register.sold m).filter
          (fun y => y.account = Rl.taxable) = (h.register.sold m).filter (fun y => y.account = Rl.taxable) ++ fresh m) →
      Lots.CellsGrow Rl s0.g.tallies.gains s3.g.tallies.gains fresh →
      TieBasket.GrewBySales h.register (TieDied.received plans identical assess x.month x.law x.before h a x.o).register →
      TieBasket.Clear identical (TieDied.received plans identical assess x.month x.law x.before h a x.o).register →
      TieGains.GainsCorr Rl x.month.taxYear s4.g.tallies.gains s4.g.tallies.rows
        (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.register := by
    intro a s3 s4 r ht hset fresh fperm fdated fgrew fcells fgrewB clearR
    have hrg4 := TieRows.settle_rows I Lots.inheritingBI AI C s3 s4 x.m x.lv x.sp x.market _ hset
    rw [show (Merrillfront.step plans identical assess x.month x.law x.before h a x.noEvents).1.register =
        (TieDied.received plans identical assess x.month x.law x.before h a x.o).register from
      TieGains.step_register_nil plans identical assess x.month x.law x.before h a x.o clearR,
      show s4.g.tallies.gains = s3.g.tallies.gains from congrArg (·.2.1) hrg4,
      show s4.g.tallies.rows = s3.g.tallies.rows from congrArg Prod.fst hrg4]
    exact TieGains.GainsCorr.grow inv.2.2.2.2.2.1 inv.2.2.2.2.1 fcells fperm (TieGains.yearSold_grow fgrew fdated)
      fgrewB
  refine ⟨sells, hS, fun a hs => ⟨fun hin => ?_, fun hin => ?_⟩⟩
  · obtain ⟨s3, s4, r, ow', ht, hset, cA4, dc', bc, rw', clear', dt, pd, pod, clearR, bij, hY, cal, pays, repl, fresh, fperm, fdated,
      fgrew, fcells, fgrewB⟩ := H a hs hin.1
    obtain ⟨s5, hp, lin, cA5, dc5, rw5, -, -, dd5, evs⟩ := passes I Rl pool AI C person R plans identical assess carry s4 x h
      a _ ow' cA4 dc' rw' clear' dt clearR (hin.2 s3 _ s4 ht hset)
      (settled_died I Rl pool AI C carry s0 s3 s4 x ht hset inv.2.2.2.2.2.2.2.2.2.2)
    have jan := fun c1 law' el => loc _ law' h _ el (keeps_january Rl R plans identical assess carry h x a clearR pd pod
      fresh fdated fgrew fgrewB evs bij hY repl c1)
    have c5 := passes_gains I Rl pool AI C person R plans identical assess carry s4 s5 x h a _ ow' cA4 clearR
      (hin.2 s3 _ s4 ht hset) hp (gains4 a s3 s4 ht hset fresh fperm fdated fgrew fcells fgrewB clearR)
    obtain ⟨s', r', hc, cc, hl⟩ := close_last I Lots.inheritingBI AI C s4 s5 x.m x.closing hp r person R plans
      assess' x.month x.law x.before _ price el ow' cA5.1 dc5 rw5 bij hY pays (ib a ow' _ hY jan bc dc5) carry' lin
      (last_indexed I Rl pool AI C person R plans identical assess carry ag' s0 s3 s4 s5 h x a el fol inv ht hset hp
        fresh fperm fdated fgrew clearR bij hY repl cA5.1 dc5 c5 dd5 cal lin.told lin.year_fits jan)
    exact ⟨s', ⟨s3, s4, r, r', trade_begun b.runs ht, hset, hc⟩, cc, by rw [hl]; exact cA5.2⟩
  · obtain ⟨s3, s4, r, ow', ht, hset, cA4, dc', bc, rw', clear', dt, pd, pod, clearR, bij, hY, cal, pays, repl, fresh, fperm, fdated,
      fgrew, fcells, fgrewB⟩ := H a hs hin.1
    obtain ⟨s5, hp, lin, c5, dc5, rw5, -, -, g5, dd5, evs⟩ := passes_last I Rl pool AI C person R plans identical assess carry
      s4 x h a _ ow' cA4 dc' rw' clear' dt clearR (hin.2 s3 _ s4 ht hset)
      (gains4 a s3 s4 ht hset fresh fperm fdated fgrew fcells fgrewB clearR)
      (settled_died I Rl pool AI C carry s0 s3 s4 x ht hset inv.2.2.2.2.2.2.2.2.2.2)
    have jan := fun c1 law' el => loc _ law' h _ el (keeps_january Rl R plans identical assess carry h x a clearR pd pod
      fresh fdated fgrew fgrewB evs bij hY repl c1)
    obtain ⟨s', r', hc, cc, -⟩ := close_last I Lots.inheritingBI AI C s4 s5 x.m x.closing hp r person R plans
      assess' x.month x.law x.before _ price el ow' c5 dc5 rw5 bij hY pays (ib a ow' _ hY jan bc dc5) carry' lin
      (last_indexed I Rl pool AI C person R plans identical assess carry ag' s0 s3 s4 s5 h x a el fol inv ht hset hp
        fresh fperm fdated fgrew clearR bij hY repl c5 dc5 g5 dd5 cal lin.told lin.year_fits jan)
    exact ⟨s', ⟨s3, s4, r, r', trade_begun b.runs ht, hset, hc⟩, cc⟩

/-! ## 4. Runs of months -/

/-- **A run whose last month is `n` months after the month `now` ties from `s` and `h`**: the ledger's
state stands for the household with a clear register at the start of `now` (`Inv`), and whatever the
month `now` is told (`Args`), however it begins (`Begins`) and whatever kind of month it is (`Case`), there are the month's sales (`Case.Sells`) such that for any
action of them told as the kind of month asks: if `now` is the last month (`Case.ForLast`, ending at any
quote with any elections), the ledger's last month runs (`RanLast`) to a state whose bill is what was
carried and the ending's balances (`CashCorr`), its lots the household's, or, ending with the last death
(`Case.ForLastDied`), the same but its lots; otherwise (`Case.For`) the ledger's month runs (`Ran`) to a
state from which the rest of the run ties, from `now + 1`, for the household `step` gives. A month in
which none can hold (today: one with a life event other than a death) satisfies this vacuously, so
`Tied` is a whole run's tie only once every month can be told. The year's engine is the month's
(`engine now`), and the close reads the next month's (`Follows`): one engine for the run is the constant
one. -/
def Tied (engine : Month → Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (reads : Month → TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry)) : ℕ → Month → MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S →
    Household J P (Fin N) Sec W Status Item Carry → Prop
  | 0, now, s, h => Inv Rl pool person R identical (engine now) (reads now) now s h ∧
    ∀ (x : Args J P Sec W Status Rates N Item Level Spending Market)
      (s0 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (_ : Begins Rl pool AI C R (reads now) s s0 x h)
      (c : Case I Rl pool C s0 h x) (price : Sec → ℕ) (el : Election), x.month = now →
      ∃ sells : List (Sell (Fin N)), c.Sells I Rl pool C sells ∧
      ∀ a : Action J (Fin N) Sec Election, a.sells = sells →
        (c.ForLast I Rl pool AI C person R plans identical (engine now) (reads now) (engine (now + 1)) (reads (now + 1)) price el a →
          ∃ s', RanLast I Rl pool AI C s x s' ∧
            CashCorr (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).taxable
              (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).held s'.g.cash
              (Merrillfront.step plans identical (engine now) x.month x.law x.before h a x.o).1
              (ending (engine (now + 1)) plans x.month x.law x.before
                (Merrillfront.step plans identical (engine now) x.month x.law x.before h a x.o).1 price el).balances ∧
            (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).Rep s'.lots
              (Merrillfront.step plans identical (engine now) x.month x.law x.before h a x.o).1.books) ∧
        (c.ForLastDied I Rl pool AI C person R plans identical (engine now) (reads now) (engine (now + 1)) (reads (now + 1)) price el a →
          ∃ s', RanLast I Rl pool AI C s x s' ∧
            CashCorr (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).taxable
              (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).held s'.g.cash
              (Merrillfront.step plans identical (engine now) x.month x.law x.before h a x.o).1
              (ending (engine (now + 1)) plans x.month x.law x.before
                (Merrillfront.step plans identical (engine now) x.month x.law x.before h a x.o).1 price el).balances)
  | n + 1, now, s, h => Inv Rl pool person R identical (engine now) (reads now) now s h ∧
    ∀ (x : Args J P Sec W Status Rates N Item Level Spending Market)
      (s0 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S) (_ : Begins Rl pool AI C R (reads now) s s0 x h)
      (c : Case I Rl pool C s0 h x),
      x.month = now →
      ∃ sells : List (Sell (Fin N)), c.Sells I Rl pool C sells ∧
      ∀ a : Action J (Fin N) Sec Election, a.sells = sells →
        c.For I Rl pool AI C person R plans identical (engine now) (reads now) (engine (now + 1)) (reads (now + 1)) a →
        ∃ s', Ran I Rl pool AI C s x s' ∧
          Tied engine reads n (now + 1) s' (Merrillfront.step plans identical (engine now) x.month x.law x.before h a x.o).1

/-- **Runs of months tie, by induction on the months.** From a state that stands for a household with a
clear register, every run of months ties (`Tied`): each month's conclusion is the next month's
invariant, and the last month's is the ending's (`last`). `Tied` speaks only of months `Case.For`,
`Case.ForLast` and `Case.ForLastDied` can hold in: today, those whose life events are none or deaths (the
module's note), so this is not yet every run. -/
theorem tied
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Z) Rl pool))
    (engine : Month → Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (reads : Month → TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry))
    (loc : ∀ m, YearLocal Rl (engine m) (reads m)) (ag : ∀ m, Agrees Rl AI person R (engine m) (reads m) C.dates)
    (fol : ∀ m, Follows m (engine m) (engine (m + 1)) (reads m) (reads (m + 1))) :
    ∀ (n : ℕ) (now : Month) (s : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
      (h : Household J P (Fin N) Sec W Status Item Carry),
      Inv Rl pool person R identical (engine now) (reads now) now s h →
        Tied I Rl pool AI C person R plans identical engine reads n now s h
  | 0, _, s, h, inv => by
    unfold Tied
    refine ⟨inv, fun x s0 b c price el hm => ?_⟩
    subst hm
    exact last I Rl pool AI C person R plans identical (engine x.month) (reads x.month) hj (loc _) (ag _) (ag _) s s0 h x (fol _) inv b c price el
  | n + 1, now, s, h, inv => by
    unfold Tied
    refine ⟨inv, fun x s0 b c hm => ?_⟩
    subst hm
    obtain ⟨sells, hS, H⟩ := month I Rl pool AI C person R plans identical (engine x.month) (reads x.month) hj (loc _) (ag _) (ag _) s s0 h x (fol _) inv b c
    refine ⟨sells, hS, fun a hs hin => ?_⟩
    obtain ⟨s', ran, inv'⟩ := H a hs hin
    exact ⟨s', ran, tied hj engine reads loc ag fol n _ s' _ inv'⟩

end Month

/-- **Runs of months from the opening tie.** From the opening, cash (`OpeningIn`), taxable lots
(`LotsOpeningIn`), tax (`TieDues.OpeningIn`, at the opening month `now`, from the opening's tax position
`p` for the year before) and sale rows (`TieRows.RowsCorr`: those the opening writes of the year's months
before it stand for the opening household's taxable sales of the year) and gain tallies
(`TieGains.GainsCorr`: those it writes stand for those rows' gains and the opening household's records
beyond its sales), and, in an opening in January or February, the year before's close the opening states
being the year's assessment (`TieDues.Awaiting`, class (a): the opening's tax position for the year before
is the law's), and the carried losses and Canadian tax owing it states being the household's carry into
the open year (`TieCarry.CarryCorr`, class (a)), what the readings make of its withholding what it withheld
toward each country (`withheld`, class (a)), and the month each owner died the
household's (`DiedCorr`), for engines that read a year's records only (`YearLocal`), each month's following the month's before
(`Follows`; one engine for the run, `Follows.refl`, or one that reads each month's exchange rate,
`RealPair.real_follows`), every run
of months from `now` ties (`Tied`), whoever the two owners are and however the
readings read the records; as `tied` says, of months whose life events are none or deaths. -/
theorem opening_tied [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (I : books.postings.Lots Lots.Inheriting) (Rl : Lots.Reading J P Sec N) (pool : Fin 2 → ℕ)
    (AI : books.ledger.Engine A)
    (C : Conv (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S Level Spending Market Paid Receipt E A)
    (person : Fin 2 → P) (R : Readings J P (Fin N) Item) (plans : Plans J W)
    (identical : J → Sec → Sec → Bool)
    (engine : Month → Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (reads : Month → TieMonth.Reads A Carry P (Household J P (Fin N) Sec W Status Item Carry))
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool))
    (s : MState (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) S)
    (h : Household J P (Fin N) Sec W Status Item Carry) (lots0 : Lots.Inheriting)
    (units : Array (Array U64 2#usize) 3#usize) (os : List Lots.OpenLot) (title : ℕ → Ownership P)
    (xs : List (Lots.ShelterLot J Sec N))
    (now : Month)
    (opening : TieOpen.OpeningIn (Lots.inheritingSpec (W := W) (Z := Acct) Rl pool) now.taxYear s h person R)
    (lin : TieOpen.LotsOpeningIn Rl pool lots0 units os title xs s h) (p : books.ledger.Position)
    (tax : TieDues.OpeningIn R.country now h p s.g.owing)
    (rows : TieRows.RowsCorr Rl now.taxYear s.g.tallies.rows h.register.sold)
    (gains : TieGains.GainsCorr Rl now.taxYear s.g.tallies.gains s.g.tallies.rows h.register)
    (stated : TieDues.Awaiting R.country (engine now) now h s.g.owing)
    (carried : TieCarry.CarryCorr (reads now) (engine now) now h s.g.tallies)
    (level : s.g.tallies.level.val = (reads now).level now.taxYear)
    (withheld : ∀ k : Fin 2, withheldFigure (R.withheld k) now.taxYear (person 0) h.withheld +
      withheldFigure (R.withheld k) now.taxYear (person 1) h.withheld = Withheld.toward h.withheld (R.country k) now.taxYear)
    (died : DiedCorr Rl (reads now) now.taxYear s.g.who.died h.facts)
    (loc : ∀ m, YearLocal Rl (engine m) (reads m)) (ag : ∀ m, Agrees Rl AI person R (engine m) (reads m) C.dates)
    (fol : ∀ m, Follows m (engine m) (engine (m + 1)) (reads m) (reads (m + 1))) (n : ℕ) :
    Tied I Rl pool AI C person R plans identical engine reads n now s h := by
  obtain ⟨corr, cov⟩ := TieOpen.opening_corrAll Rl pool now.taxYear s h lots0 units os title xs opening lin
  have dc := TieDues.opening R.country tax
  exact tied I Rl pool AI C person R plans identical hj engine reads loc ag fol n now s h
    ⟨corr, dc, cov.clear identical, tax.dated, rows, gains, stated, carried, level, withheld, died⟩

end Merrillfront.Simulator.Ledger.TieAny
