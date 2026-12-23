module

public import Merrillfront.Simulator.Ledger.TieDeathMonth
public import Merrillfront.Simulator.Ledger.TieTradeMonth

/-!
# A death at the end of any month, against the specification's `step`

The ledger passes a death in the driver's close, after the month's settlement; the specification's `step`
runs the month's life events after its last receipt, before it settles. With the register the month
settles clear, the two orders agree: the household `step` gives has what the death leaves of the household
the month gives without its events (`step_died`).

* Section 1: the specification's month with a death: the household it settles (`received`), whose
  register is the basket's (`received_register`), and `step_died`: the month with one more death, from
  the month with the events before it.
* Section 2: the ledger's death after the settlement, told as `DeathAt` says, from a state standing for
  the household the month gives of the events before it (`died_after`): the death phase returns, and the
  state after stands for the household `step` gives with the death. The last death, told as `LastAt`
  says (`died_last`), keeps all of that but the lots, which after it stand for no one the specification
  names.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieDied

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.TieState
  Merrillfront.Simulator.Ledger.TieDeathMonth Merrillfront.RustBooks

variable {J P Sec W Status Item Carry Election : Type} {Rates : J → Type} {N : ℕ} {L S Z : Type}
  {Level Spending Market Paid Receipt E A : Type}

/-! ## 1. The specification's month with a death -/

section Died

variable [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]

/-- **The household the specification's month settles**: after the basket, the contributions, the
withdrawals, the receipts, the tax payment, the spending and the receipt of what comes later, as `step`
makes it, before the life events. It does not read the month's events. -/
def received (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) : Household J P (Fin N) Sec W Status Item Carry :=
  let assessed := if Laws.assessing month before then some (assess month.taxYear.before before h a.elections) else none
  let known := Assessed.record month assessed h.assessed
  let early : Date → Bool := fun d => decide (d.days ≤ (a.day month).days)
  let order := h.funding plans a.funding
  let traded := h.executeBasket law identical month o.quote o.permissions plans a o.counted
  let basket := traded.getD (h, [])
  let given := basket.1.contribute a.date (a.contributionsIn month)
  let taken := given.1.withdraw (o.quote a.date) a.date (a.withdrawals.filter (h.makes plans month a))
  let income := taken.1.receive (o.pays.filter (early ·.date)) (o.payouts.filter (early ·.date))
  let later := (o.pays.filter (!early ·.date), o.payouts.filter (!early ·.date))
  let withheld := h.withheld ++ (taken.2.2.2.1 ++ income.2.2.2 ++ later.1.flatMap Pay.withholdings)
  let dues := Laws.dues month law before h.assessed known (Household.estimates assess month law before h a.elections) h.demanded withheld
  let first := income.1.payTax order taken.1.books.holdings.cash (Household.sourcesOf income.2.1) a.refundTo
    (h.owed + (dues.map (·.amount)).sum)
  let spent := first.1.spendFrom order taken.1.books.holdings.cash (Household.sourcesOf income.2.1)
    (h.plan.essentials month + a.flexible) a.spending
  (spent.1.receive later.1 later.2).1

/-- **The household the month settles has the basket's register**, when the action contributes nothing:
the withdrawals, the receipts, the payment and the spending add no loss or acquisition. -/
theorem received_register (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (hc : a.contributions = []) :
    (received plans identical assess month law before h a o).register =
      ((h.executeBasket law identical month o.quote o.permissions plans a o.counted).getD (h, [])).1.register := by
  have e2 : a.contributionsIn month = [] := by simp [Action.contributionsIn, hc]
  unfold received
  simp only [e2, Household.contribute]
  refine ((Household.receive_cashOnly _ _ _).2.1.trans ?_)
  refine ((Household.spendFrom_cashOnly _ _ _ _ (Household.sourcesOf_nodup _) _ _).2.1.trans ?_)
  refine ((Household.payTax_cashOnly _ _ _ (Household.sourcesOf_nodup _) _ _ _).2.1.trans ?_)
  refine ((Household.receive_cashOnly _ _ _).2.1.trans ?_)
  exact TieTradeMonth.withdraw_register _ _ _ _

/-- The month's life events, the last one after the others. -/
theorem liveAll_snoc (law : Laws J P W Status Rates year) (quote : Date → Sec → ℕ) (exchange : Date → J → ℕ → ℕ) :
    ∀ (pre : List (LifeEvent P Status)) (e : LifeEvent P Status) (g : Household J P (Fin N) Sec W Status Item Carry),
      (g.liveAll law quote exchange (pre ++ [e])).1 =
        ((g.liveAll law quote exchange pre).1.liveAll law quote exchange [e]).1
  | [], _, _ => rfl
  | x :: pre, e, g => liveAll_snoc law quote exchange pre e (g.live law quote exchange x).1

/-- **The specification's month with one more death.** In a month whose life events are `pre` and then
the death `e`, with the register the month settles clear: the household `step` gives has the books and
the register the death leaves of the household `step` gives of the events `pre` alone. With `pre`
empty, it is the month without its events. -/
theorem step_died (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates) (month : Month)
    (law : Laws J P W Status Rates month.taxYear) (before : Laws J P W Status Rates month.taxYear.before)
    (h : Household J P (Fin N) Sec W Status Item Carry) (a : Action J (Fin N) Sec Election)
    (o : Outside J P (Fin N) Sec W Status Rates Item) (pre : List (LifeEvent P Status)) (e : LifeEvent P Status)
    (hk : e.kind = .died)
    (clear : TieBasket.Clear identical (received plans identical assess month law before h a o).register)
    {x' : Household J P (Fin N) Sec W Status Item Carry} {ops : List (Books.Op J P (Fin N) Sec)}
    (hd : (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1.die law
      (o.quote e.date) (o.counted e.date) e.date e.person = some (x', ops)) :
    (Merrillfront.step plans identical assess month law before h a { o with events := pre ++ [e] }).1.books =
        x'.books ∧
      (Merrillfront.step plans identical assess month law before h a { o with events := pre ++ [e] }).1.register =
        x'.register ∧
      TieBasket.Clear identical
        (Merrillfront.step plans identical assess month law before h a { o with events := pre ++ [e] }).1.register := by
  set g := received plans identical assess month law before h a o with hg
  set gp := (g.liveAll law o.quote o.counted pre).1 with hgp
  have clearp := clear_liveAll law o.quote o.counted pre g clear
  have s0 := TieMonth.settle_nothing gp law identical (month + 1).first clearp
  have eH : (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1 =
      { (gp.settle law identical (month + 1).first).1 with
        paid := (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1.paid,
        carried := (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1.carried,
        assessed := (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1.assessed,
        demanded := (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1.demanded,
        owed := (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1.owed,
        withheld := (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1.withheld } :=
    rfl
  rw [s0] at eH
  have alike : Household.Alike gp.books.holdings.cash gp
      (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1 := by
    rw [eH]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rcases Household.die_alike law (o.quote e.date) (o.counted e.date) e.date _ gp _ alike e.person with
    ⟨-, hn⟩ | ⟨x, x'', ops', hx, hx'', alx⟩
  · rw [hd] at hn; cases hn
  rw [hd] at hx''
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx'')
  obtain ⟨lb, lr⟩ := live_died gp law o.quote o.counted e hk hx
  have clear1 := clear_liveAll law o.quote o.counted (pre ++ [e]) g clear
  have s1 := TieMonth.settle_nothing (g.liveAll law o.quote o.counted (pre ++ [e])).1 law identical
    (month + 1).first clear1
  have e1 : (Merrillfront.step plans identical assess month law before h a { o with events := pre ++ [e] }).1.books =
      ((g.liveAll law o.quote o.counted (pre ++ [e])).1.settle law identical (month + 1).first).1.books := rfl
  have e2 : (Merrillfront.step plans identical assess month law before h a { o with events := pre ++ [e] }).1.register =
      ((g.liveAll law o.quote o.counted (pre ++ [e])).1.settle law identical (month + 1).first).1.register := rfl
  rw [s1] at e1 e2
  have cx := (die_keeps gp law (o.quote e.date) (o.counted e.date) e.date e.person hx).1
  refine ⟨?_, ?_, by rw [e2]; exact clear1⟩
  · rw [e1, liveAll_snoc, lb, alx.1, ← cx]; rfl
  · rw [e2, liveAll_snoc, lr, alx.2.1]


/-! ## 2. The ledger's death after the settlement -/

/-- **What a death at the end of a month is told on the two sides for its gain**, at the state `s4` the
death phase is called on, standing for the household `g` the month gives of the events before this one
(none, for the month's first), of the month's law `law`. The ledger's lots are the real sleeves; `da` is the
death's arguments the shell passes, `ev` the death in them, `e` the specification's life event and `dead` the
ledger's owner who dies. This is what the death's Canadian gain in the tallies reads (`TieGains.died_gains`),
and all the run's last death is told (`TieAny.PassesLast`); a death with a survivor is told the US step-up
besides (`DeathAt`).
* `told`, `decedent`: the death is `ev`, of the owner `dead`; `pre`: the ledger's passing is in range for
  the lots (`DeathPre`).
* `died`, `who`: the event is the death of the person the ledger's owner `dead` stands for.
* `deemed_iff`: the ledger is told to deem the pools sold exactly when Canada's law deems the dead owner's
  share sold.
* `price`: the specification's price of each pool on the day of the death is the ledger's quote.
* `fx_pos`, `ca_cents`: on the day of the death Canada counts cents at the lots' rate, which is not zero.
* `dated`: the death is dated in the tax year of the law it is told.
* `home`: of the dead owner's blocks in the accounts Canada does not shelter, each sits in the taxable
  account and is of the security of one of the ledger's pools (the household holds no unsheltered shares
  the ledger does not hold).
* `fits`: the dead owner's Canadian gain tally with `g0`, and with both, fits the range. -/
structure DeathGain [FinEnum J] [FinEnum P] {year : TaxYear} (Rl : Lots.Reading J P Sec N) (pool : Fin 2 → ℕ)
    (s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (law : Laws J P W Status Rates year) (g : Household J P (Fin N) Sec W Status Item Carry)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (da : DeathArgs) (ev : books.ledger.Death) (e : LifeEvent P Status) (dead : Fin 2) : Prop where
  told : da.death = some ev
  decedent : ev.decedent.val = dead.val
  pre : DeathPre Lots.inheritingBI (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) s4 da
  died : e.kind = .died
  who : e.person = Rl.person dead
  deemed_iff : ev.deemed = true ↔ ((law Rl.canada).shelters (g.books.holdings.wrapper Rl.taxable) = false ∧
    (law Rl.canada).passing (g.factsAt (Rl.person dead) (law Rl.canada).moment) (Rl.person dead)
      (g.successorsAt (g.death (Rl.person dead))) Rl.taxable = .deemSale)
  price : ∀ k p, o.quote e.date (Rl.secOf k p) = quoteAt da.quote k.val
  fx_pos : 0 < s4.lots.fx.val
  ca_cents : o.counted e.date Rl.canada =
    Quote.count (Currency := Unit) (c := ()) (d := ()) ⟨rate, s4.lots.fx.val, by simp [rate], fx_pos⟩
  dated : e.date.taxYear = year
  home : ∀ (acc : Fin N) (n : ℕ) (y : Block P Sec), (g.books.holdings.lots acc)[n]? = some (some y) →
    0 < y.owners.weightOf (Rl.person dead) → (law Rl.canada).shelters (g.books.holdings.wrapper acc) = false →
    acc = Rl.taxable ∧ ∃ (k : Fin 2) (p : ℕ), p < (s4.lots.sleeves k).index.pools.val.length ∧
      y.security = Rl.secOf k p
  fits : ∀ (q0 q1 : U64) (g0 g1 : I64) (l1 l2 : Lots.Inheriting), da.quote.val = [q0, q1] →
    Lots.inheritingBI.pass s4.lots 0#usize ev.decedent ev.deemed q0 = Result.ok (g0, l1) →
    Lots.inheritingBI.pass l1 1#usize ev.decedent ev.deemed q1 = Result.ok (g1, l2) →
    |Year.cell s4.g.tallies.gains dead.val 2 + g0.val| ≤ Merrillfront.Simulator.Ledger.hi ∧
      |Year.cell s4.g.tallies.gains dead.val 2 + g0.val + g1.val| ≤ Merrillfront.Simulator.Ledger.hi

/-- **What a death with a survivor is told on the two sides, and that they correspond**: what its gain
is told (`DeathGain`), and what the lots' correspondence after it reads, the passing to the survivor and the
US step-up (`died_after`):
* `common`: in a taxable account held in common, the dead owner's successors are the other owner alone.
* `share`: on every reading of the lots, the step the ledger is told for each holding is the fraction the
  US law counts.
* `us_cents`: on the day of the death the US counts cents as they are.
* `start`: a holding's step that gives the whole of a lot starts on the US inherited start of the day of
  the death (the shell's `DeathArgs`, `realization.rs`).

The steps are the lots' `steps`, which the Lean run takes as given: the shell writes them before each
death's pass (`owners.rs`, `pass_at_death`: the share the US counts at the first death, the whole at the
last), and that write is not in the model, so the run's lots carry one `steps` throughout. This is a class
(b) shell copy, like `ShellAssessor.ShellTold`'s; the shell's death conversion giving each death's steps,
set on the lots before `pass`, would discharge it (about 200-400 lines). Hence the run's last death is
told only `DeathGain`: of a lot Ada and Ben hold in equal shares, the US counts half at the first death and
the whole at the last, so no one `steps` would satisfy `share` at both; and after the last death nothing
reads the lots' passing (the run ends, and `TieAny.passes_last` keeps nothing of the lots), so neither
`share`, `start`, `us_cents` nor who succeeds (`common`) is asked of it. -/
structure DeathAt [FinEnum J] [FinEnum P] {year : TaxYear} (Rl : Lots.Reading J P Sec N) (pool : Fin 2 → ℕ)
    (s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (law : Laws J P W Status Rates year) (g : Household J P (Fin N) Sec W Status Item Carry)
    (o : Outside J P (Fin N) Sec W Status Rates Item)
    (da : DeathArgs) (ev : books.ledger.Death) (e : LifeEvent P Status) (dead : Fin 2) : Prop
    extends DeathGain Rl pool s4 law g o da ev e dead where
  common : ∀ c, g.books.holdings.holding Rl.taxable = Holding.inCommon c →
    (g.death (Rl.person dead)).successors.owners = [(Rl.person (1 - dead), 1)]
  share : ∀ (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ), s4.lots.Stand bs →
    Rl.Agree slotOf (fun k => (s4.lots.sleeves k).shards.length) bs g.books →
    StepShares Rl slotOf s4.lots bs g law dead
  us_cents : o.counted e.date Rl.us = id
  start : ∀ (a : Acct) (stp : books.lots.Step), Lots.stepOf s4.lots.steps a = some stp →
    books.postings.RATE.val ≤ stp.share.val →
    ∃ day, Law.US.inheritedHoldingStart e.date = some day ∧ stp.start_day.val = day.days

/-- **A death at the end of a month, of the ledger against the specification's `step`.** From the state
`s4` the death phase is called on, standing for the household the month gives of the events `pre` before
this death, cash and taxable lots (`CorrAll`), the register the month settles clear, and the death told
as `DeathAt` says: the ledger's death returns, and the state after stands for the household `step` gives
of `pre` and the death, whose register is clear. Facts about the law (`nodeem`, `nostep`, `counts`,
`countries`), as `TieDeathLift` takes them. -/
theorem died_after (Rl : Lots.Reading J P Sec N) (pool : Fin 2 → ℕ)
    (s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item) (plans : Plans J W)
    (identical : J → Sec → Sec → Bool) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (month : Month) (law : Laws J P W Status Rates month.taxYear)
    (before : Laws J P W Status Rates month.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (a : Action J (Fin N) Sec Election) (o : Outside J P (Fin N) Sec W Status Rates Item) (ow : books.ledger.Owing)
    (pre : List (LifeEvent P Status))
    (corr : CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person year R s4
      (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1 [] ow)
    (clear : TieBasket.Clear identical (received plans identical assess month law before h a o).register)
    (da : DeathArgs) (ev : books.ledger.Death) (e : LifeEvent P Status) (dead : Fin 2)
    (din : DeathAt Rl pool s4 law
      (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1 o da ev e dead)
    (nodeem : ∀ st sp, (law Rl.us).atDeath st sp ≠ .deemSale)
    (nostep : ∀ st sp, (law Rl.canada).atDeath st sp ≠ .stepUp)
    (counts : ∀ holding owners surv, (law Rl.canada).counts holding owners (Rl.person dead) surv = owners)
    (countries : ∀ j, j = Rl.us ∨ j = Rl.canada) :
    ∃ s5, deathPhase Lots.inheritingBI s4 da = Result.ok s5 ∧
      CorrAll (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person year R s5
        (Merrillfront.step plans identical assess month law before h a { o with events := pre ++ [e] }).1 [] ow ∧
      TieBasket.Clear identical
        (Merrillfront.step plans identical assess month law before h a { o with events := pre ++ [e] }).1.register := by
  obtain ⟨s5, hs5⟩ := deathPhase_returns Lots.inheritingBI (Lots.inheritingBequest (W := W) (Z := Z) Rl pool)
    s4 da din.pre
  obtain ⟨⟨x', ops⟩, hd⟩ := Option.isSome_iff_exists.mp
    ((Merrillfront.step plans identical assess month law before h a { o with events := pre }).1.die_isSome law
      (o.quote e.date) (o.counted e.date) e.date (Rl.person dead))
  have lots5 : LotsCorr (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) s5 x' :=
    death_keeps_lotsCorr_month Rl pool din.told din.pre (by unfold LotsCorr; exact corr.2) hs5 dead
      din.decedent hd din.common din.share din.deemed_iff din.price din.us_cents din.fx_pos din.ca_cents
      nodeem nostep counts countries din.start
  have hd' := hd
  rw [← din.who] at hd'
  obtain ⟨sb, sr, sc⟩ := step_died plans identical assess month law before h a o pre e din.died clear hd'
  obtain ⟨hg, hpay, hann, hpo, how⟩ := deathPhase_keeps hs5
  obtain ⟨hcash, hsh, -⟩ := die_keeps _ law (o.quote e.date) (o.counted e.date) e.date _ hd
  refine ⟨s5, hs5, ⟨?_, ?_⟩, sc⟩
  · refine corr_of_same corr.1 hg hpay hann hpo how (by rw [sb, hcash]) (fun acct sec => ?_) rfl rfl rfl
    show hshares (Merrillfront.step plans identical assess month law before h a
        { o with events := pre ++ [e] }).1.books.holdings acct sec =
      hshares (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1.books.holdings
        acct sec
    rw [sb]
    exact hsh acct sec
  · show (Lots.inheritingSpec (W := W) (Z := Z) Rl pool).Rep s5.lots
      (Merrillfront.step plans identical assess month law before h a { o with events := pre ++ [e] }).1.books
    rw [sb]
    exact lots5

/-- **What the last death is told on the two sides**: the ledger's passing `da` is in range for the
lots (`pre`), and the specification's event `e` is a death (`died`). Nothing more is asked: after the
last death the ledger's lots stand for no one the specification names (its heirs take them, where the
ledger keeps them in the other owner's place), so the tie keeps of the lots nothing, and the run ends
with the month. The Canadian gain its deemed sale realizes, like every gain, enters the year's
assessment only, under the forecast's assumption about the law (`IndexedLaw.TodaysLawIndexed`). -/
structure LastAt {M : Spec J P Sec W N L} (BI : books.ledger.Bequest L) (s4 : MState M S) (da : DeathArgs)
    (e : LifeEvent P Status) : Prop where
  pre : DeathPre BI M s4 da
  died : e.kind = .died

/-- **The last death at the end of a month, of the ledger against the specification's `step`.** From the
state `s4` the death phase is called on, standing for the household the month gives of the events `pre`
before it in cash, figures, payouts and tax owing (`Corr`), the register the month settles clear, and the
death told as `LastAt` says: the ledger's death returns, and the state after stands, in the same, for the
household `step` gives of `pre` and the death, whose register is clear. -/
theorem died_last (Rl : Lots.Reading J P Sec N) (pool : Fin 2 → ℕ)
    (s4 : MState (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) S)
    (person : Fin 2 → P) (year : TaxYear) (R : Readings J P (Fin N) Item) (plans : Plans J W)
    (identical : J → Sec → Sec → Bool) (assess : Assess J P (Fin N) Sec W Status Item Carry Election Rates)
    (month : Month) (law : Laws J P W Status Rates month.taxYear)
    (before : Laws J P W Status Rates month.taxYear.before) (h : Household J P (Fin N) Sec W Status Item Carry)
    (a : Action J (Fin N) Sec Election) (o : Outside J P (Fin N) Sec W Status Rates Item) (ow : books.ledger.Owing)
    (pre : List (LifeEvent P Status))
    (corr : Tie.Corr (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person year R s4
      (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1 [] ow)
    (clear : TieBasket.Clear identical (received plans identical assess month law before h a o).register)
    (da : DeathArgs) (e : LifeEvent P Status) (din : LastAt Lots.inheritingBI s4 da e) :
    ∃ s5, deathPhase Lots.inheritingBI s4 da = Result.ok s5 ∧
      Tie.Corr (Lots.inheritingSpec (W := W) (Z := Z) Rl pool) person year R s5
        (Merrillfront.step plans identical assess month law before h a { o with events := pre ++ [e] }).1 [] ow ∧
      TieBasket.Clear identical
        (Merrillfront.step plans identical assess month law before h a { o with events := pre ++ [e] }).1.register := by
  obtain ⟨s5, hs5⟩ := deathPhase_returns Lots.inheritingBI (Lots.inheritingBequest (W := W) (Z := Z) Rl pool)
    s4 da din.pre
  obtain ⟨⟨x', ops⟩, hd⟩ := Option.isSome_iff_exists.mp
    ((Merrillfront.step plans identical assess month law before h a { o with events := pre }).1.die_isSome law
      (o.quote e.date) (o.counted e.date) e.date e.person)
  obtain ⟨sb, -, sc⟩ := step_died plans identical assess month law before h a o pre e din.died clear hd
  obtain ⟨hg, hpay, hann, hpo, how⟩ := deathPhase_keeps hs5
  obtain ⟨hcash, hsh, -⟩ := die_keeps _ law (o.quote e.date) (o.counted e.date) e.date _ hd
  refine ⟨s5, hs5, corr_of_same corr hg hpay hann hpo how (by rw [sb, hcash]) (fun acct sec => ?_) rfl rfl rfl, sc⟩
  show hshares (Merrillfront.step plans identical assess month law before h a
      { o with events := pre ++ [e] }).1.books.holdings acct sec =
    hshares (Merrillfront.step plans identical assess month law before h a { o with events := pre }).1.books.holdings
      acct sec
  rw [sb]
  exact hsh acct sec

end Died

end Merrillfront.Simulator.Ledger.TieDied
