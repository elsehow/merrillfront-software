module

public import Merrillfront.Simulator.Ledger.RealClose

/-!
# What a year's close reads, from the month's own start

`TieAny.Case.For` asks, of the close of a December, that the engine's taxes fit it at whatever state the
month's settlement leaves (`TieMonth.CloseIn.assesses`), and `RealClose.real_assesses` gives that of a state
that stands for the household (`RealPair.Stands`). Here the second is had from the month's start: in a month
without life events, the state its settlement leaves stands for the household `step` gives
(`settled_stands`), from the invariant and what the month's settlement is told already. So a run's close asks
nothing of the state it finds. `Ledger/RealWinterExample.lean` closes its December so.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.RealMonth

open Merrillfront Merrillfront.Law Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.RealEngine Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.TieAny
  Merrillfront.Simulator.Ledger.HouseholdYear
  Merrillfront.Simulator.Ledger.RealPair

variable {J P Sec W Status Item Election : Type} {Rates : J → Type} {N : ℕ}

/-- **The state a December's settlement leaves stands for the household the month gives**, in a month
without life events: from the invariant at the month's start (`Inv`), the settlement's inputs (`Case.In`) and
the estimate it begins with (`EstimateOf`), as `TieAny.month` takes them. -/
theorem settled_stands [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P]
    (I : books.postings.Lots Lots.Inheriting) (c : Run J P Sec N Item) (L : ForecastLaw)
    (country : J → Fin 2) (pool : Fin 2 → ℕ)
    (C : Month.Run Tables)
    (plans : Plans J W) (identical : J → Sec → Sec → Bool)
    {U : Lots.Inheriting → ℕ → ℕ} (hj : Execute.ListedJournal I U (Lots.inheritingSpec (W := W) (Z := Acct) c.Rl pool))
    (s : MState (Lots.inheritingSpec (W := W) (Z := Acct) c.Rl pool))
    (h : Household J P (Fin N) Sec W Status Item CarryN)
    (x : Args J P Sec W Status Rates N Item) (hev : x.o.events = [])
    (late : TieDues.calendar x.month ≠ 1)
    (est : EstimateOf c.Rl pool C c.R (assessOf (Election := Election) (Rates := Rates) c L country) s x h)
    (inv : Inv c.Rl pool c.person c.R identical (assessOf (Election := Election) (Rates := Rates) c L country)
      (realReads c L) x.month s h)
    (k : Case I c.Rl pool C s h x) :
    ∃ sells : List (Sell (Fin N)), k.Sells I c.Rl pool C sells ∧
      ∀ a : Action J (Fin N) Sec Election, a.sells = sells →
      k.In I c.Rl pool C c.person c.R plans identical (assessOf c L country) a →
      ∀ s3 (r : books.ledger.Spent) s4,
        tradePhase I C s = Result.ok s3 →
        settlePhase C s3 =
          Result.ok (r, s4) →
        TieGains.YearFits c.Rl x.month.taxYear
          (Merrillfront.step plans identical (assessOf c L country) x.month x.law x.before h a x.o).1.register →
        Stands c (Merrillfront.step plans identical (assessOf c L country) x.month x.law x.before h a x.o).1
          x.month.taxYear (CloseOk.stateOf s4.g) := by
  obtain ⟨sells, hS, H⟩ := settles I c.Rl pool C c.person c.R plans identical (assessOf c L country)
    (realReads c L) hj s h x est inv k
  refine ⟨sells, hS, fun a hs hin s3 r s4 ht hset yf => ?_⟩
  obtain ⟨s3', s4', r', ow', ht', hset', cA4, -, -, -, -, -, -, -, clearR, bij, hY, -, -, repl, fresh, fperm, fdated, fgrew,
    fcells, fgrewB⟩ := H a hs hin
  rw [ht] at ht'
  obtain rfl : s3 = s3' := Result.ok_injective ht'
  rw [hset] at hset'
  obtain rfl : s4 = s4' := (Prod.mk.inj (Result.ok_injective hset')).2
  have dd := settled_died I c.Rl pool C (realReads c L) s s3 s4 ht hset inv.2.2.2.2.2.2.2.2.2.2
  have hrg4 := TieRows.settle_rows C s3 s4 _ hset
  have hr4 : s4.g.tallies.rows = s3.g.tallies.rows := congrArg Prod.fst hrg4
  have hg4 : s4.g.tallies.gains = s3.g.tallies.gains := congrArg (·.2.1) hrg4
  have kl3 := TieCarry.trade_carried I C s s3 ht
  have k3 : TieCarry.carriedOf s3.g.tallies = TieCarry.carriedOf s.g.tallies := congrArg Prod.fst kl3
  have k4 : TieCarry.carriedOf s4.g.tallies = TieCarry.carriedOf s3.g.tallies := congrArg (·.2.2.1) hrg4
  have hlev : s4.g.tallies.level.val = c.level x.month.taxYear := by
    rw [show s4.g.tallies.level = s3.g.tallies.level from congrArg (·.2.2.2.1) hrg4,
      show s3.g.tallies.level = s.g.tallies.level from congrArg Prod.snd kl3]
    exact inv.2.2.2.2.2.2.2.2.1
  have grown : TieRows.RowsCorr c.Rl x.month.taxYear s4.g.tallies.rows
      (Merrillfront.step plans identical (assessOf c L country) x.month x.law x.before h a x.o).1.register.sold :=
    TieRows.RowsCorr.grow inv.2.2.2.2.1 (fun k t hk ht => by rw [hr4]; exact fperm k t hk ht) fdated
      (fun m => by rw [TieRows.step_sold plans identical _ x.month x.law x.before h a x.o clearR]; exact fgrew m)
  have c4 : TieGains.GainsCorr c.Rl x.month.taxYear s4.g.tallies.gains s4.g.tallies.rows
      (Merrillfront.step plans identical (assessOf c L country) x.month x.law x.before h a x.o).1.register := by
    rw [← Args.noEvents_eq x hev,
      show (Merrillfront.step plans identical (assessOf c L country) x.month x.law x.before h a x.noEvents).1.register =
        (TieDied.received plans identical (assessOf c L country) x.month x.law x.before h a x.o).register from
      TieGains.step_register_nil plans identical _ x.month x.law x.before h a x.o clearR, hg4, hr4]
    exact TieGains.GainsCorr.grow inv.2.2.2.2.2.1 inv.2.2.2.2.1 fcells fperm (TieGains.yearSold_grow fgrew fdated)
      fgrewB
  have carr := carried_step c.Rl pool c.R plans identical (assessOf c L country) (realReads c L) s s4 h x a
    inv.2.2.2.2.2.2.2.1 (k4.trans k3) bij hY repl late
  rw [Args.noEvents_eq x hev] at cA4
  refine ⟨cA4.1.2.1, cA4.1.2.2.1, grown, c4.2.2 yf, carr, hlev, ?_⟩
  refine deaths_read c L ?_
  rw [(Merrillfront.step_household plans identical _ x.month x.law x.before h a x.o).1, hev]
  exact dd

/-- **A month's end with no death keeps it so.** -/
theorem ended_stands [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] {c : Run J P Sec N Item}
    {pool : Fin 2 → ℕ} {h : Household J P (Fin N) Sec W Status Item CarryN} {Y : TaxYear}
    {s s' : MState (Lots.inheritingSpec (W := W) (Z := Acct) c.Rl pool)} {a : DeathArgs} (sd : Stands c h Y (CloseOk.stateOf s.g))
    (none : a.death = none) (ran : deathPhase Lots.inheritingBI (s.stepped a) a = Result.ok s') :
    Stands c h Y (CloseOk.stateOf s'.g) := by
  obtain ⟨-, pay, annual, payouts, -⟩ := Tie.deathPhase_keeps ran
  have d := TieRows.deathPhase_died ran
  rw [none] at d
  have k := TieRows.deathPhase_rows ran
  obtain ⟨gains, rows⟩ := TieGains.deathPhase_none_tallies none ran
  constructor
  · show Tie.FigureCorr _ _ _ s'.g.pay s'.g.annual _
    rw [pay, annual]; exact sd.figures
  · constructor
    intro i k
    exact (congrArg (fun p => Tie.figureAt p i.val k.val) payouts).trans (sd.payouts.1 i k)
  · show TieRows.RowsCorr _ _ s'.g.tallies.rows _
    rw [rows]; exact sd.rows
  · show TieGains.Tallied _ _ s'.g.tallies.gains s'.g.tallies.rows _
    rw [gains, rows]; exact sd.gains
  · exact (congrArg (fun t => carryRead t.2.1) k).trans sd.carry
  · exact (congrArg (fun t => t.2.2.val) k).trans sd.level
  · have := sd.died
    unfold DeathsRead books.ledger.deaths at this ⊢
    rw [show (CloseOk.stateOf s'.g).who.died = (CloseOk.stateOf s.g).who.died from d]
    exact this

end Merrillfront.Simulator.Ledger.RealMonth
