module

public import Merrillfront.Simulator.Ledger.FinishMonth
public import Merrillfront.Simulator.Ledger.RealWinterExample
public import Merrillfront.Simulator.Ledger.TieGainJuly
public import Merrillfront.Simulator.Ledger.TieLastDeaths

/-!
# The examples' months as the simulator calls them

`FinishMonth.months_called` and `month_called` on months the other examples run: the six months from October 2027
(`winter_called`, from the request itself), the July that carries out an order (`g_called`), and the run's last
month, in which both owners die (`last_called`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.FinishExamples

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.FinishMonth Merrillfront.Simulator.Ledger.TieExamples
  Merrillfront.Simulator.Ledger.Lots Merrillfront.Monthly.Scheduled

/-- A month told of no death and not the last asks for its year and its withdrawals' rates only. -/
theorem quiet_asks {A : Type} {C : Month.Run A} (small : (RealEngine.dayOf C.terms.calendar C.month).year ≤ U32.max)
    (none : C.told.withdrawals.val = []) (first : C.told.first_death = Option.none) (last : C.told.last_death = false)
    (goes_on : C.told.last = false) (s s4 : MState spec) : Asks C s s4 where
  small := small
  rated w h := by rw [none] at h; cases h
  titles h := by rw [first, last] at h; simp at h
  first dead elects h := by rw [first] at h; cases h
  estate _ _ h := by rw [goes_on] at h; cases h

/-- **The winter is the simulator's calls**: the ledger opens the request of October 2027, and the two calls of each
of the six months take it to one that holds the state of April 2029. -/
theorem winter_called : ∃ (S : ℕ → MState spec) (runs : ℕ → books.ledger.Ledger books.Books),
    books.ledger.open ofBooks poolBook intake RealWinterExample.wRequest = Result.ok (.Ok (runs 0)) ∧
      (∀ i < 6, Called RealEngine.engine (RealWinterExample.winter i) (runs i) (runs (i + 1))) ∧
      Holds (runs 6) (S 6) ∧ RealWinterExample.InvAt 6 (S 6) := by
  obtain ⟨S, start, ran, inv⟩ := RealWinterExample.winter_ran realLots g_journal
  obtain ⟨runs, opened, called, holds⟩ := months_called (by rw [start]; exact RealWinterExample.w_opened) 6 ran
    fun i hi _ s3 s4 _ _ _ _ => quiet_asks (by
      have : ∀ i : Fin 6, (RealEngine.dayOf (RealWinterExample.winter i).terms.calendar (RealWinterExample.winter i).month).year ≤ 3000 := by
        decide +kernel
      exact (this ⟨i, hi⟩).trans (by simp [U32.max, U32.numBits])) rfl rfl rfl rfl s3 s4
  exact ⟨S, runs, opened, called, holds, inv⟩

/-- **The gain July is the simulator's calls**, its order carried out by `ledger::carry_out`. -/
theorem g_called {run : books.ledger.Ledger books.Books} (holds : Holds run gStart) :
    ∃ (s' : MState spec) (run' : _), Called zeroEngine gRun run run' ∧ Holds run' s' := by
  obtain ⟨s', ran, -⟩ := g_ran 0
  obtain ⟨run', called, holds'⟩ := month_called ran (fun _ s3 s4 _ _ _ _ => quiet_asks (by
    show 2027 ≤ _; simp [U32.max, U32.numBits]) rfl rfl rfl rfl s3 s4) holds
  exact ⟨s', run', called, holds'⟩

/-- **The last month is the simulator's calls**, Ben dying and then Ada, both alive as it begins. -/
theorem last_called {run : books.ledger.Ledger books.Books} (holds : Holds run mayState) :
    ∃ (s' : MState spec) (run' : _), Called zeroEngine lastRun run run' ∧ Holds run' s' := by
  obtain ⟨s', ran, -⟩ := last_ran realLots g_journal
  suffices asks : ∀ s0 s3 s4 spent, beginPhase zeroEngine lastRun mayState mayState.lots.fx = Result.ok s0 →
      tradePhase inheritingLots lastRun s0 = Result.ok s3 → settlePhase lastRun s3 = Result.ok (spent, s4) → Asks lastRun s3 s4 by
    obtain ⟨run', called, holds'⟩ := month_called ran asks holds
    exact ⟨s', run', called, holds'⟩
  intro s0 s3 s4 spent began traded settled
  obtain ⟨⟨_, g⟩, e, k⟩ := bind_returned began
  have est := BeginMonth.begin_only (accept_ok.mp e)
  obtain ⟨g0, l0⟩ := keep_state k
  obtain rfl : s0 = s3 := Result.ok_injective traded
  have alive : s4.g.who.died = mayState.g.who.died := (congrArg (·.2.2.2.2) (TieRows.settle_rows lastRun _ s4 spent settled)).trans
    (by rw [g0, est])
  exact {
    small := by show 2028 ≤ _; simp [U32.max, U32.numBits]
    rated := fun w h => by cases h
    titles := fun _ => ⟨by decide +kernel, by
      rw [l0]
      show ∀ t ∈ [(⟨units.val[0]!, true⟩ : books.ledger.Title), ⟨units.val[0]!, true⟩, ⟨units.val[0]!, true⟩], _
      decide +kernel⟩
    first := fun dead elects h => by
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by decide, fun _ => by rw [alive]; exact ⟨rfl, rfl⟩⟩
    estate := fun s5 h _ living => by
      obtain ⟨s1, h1, h⟩ := bind_returned (show (do
        let s1 ← deathPhase inheritingBI (s4.stepped (lastRun.death (spec.titles s4.lots) 1#usize _ false)) _
        deathsPhase inheritingBI s1 [lastRun.death (spec.titles s4.lots) 0#usize true false]) = Result.ok s5 from h)
      obtain ⟨s2, h2, h⟩ := bind_returned h
      obtain rfl := Result.ok_injective h
      have d1 := TieRows.deathPhase_died h1
      have d2 := TieRows.deathPhase_died h2
      rw [d2, show (s1.stepped _).g.who.died = s1.g.who.died from rfl, d1, show (s4.stepped _).g.who.died = _ from alive] at living
      have living : (((mayState.g.who.died.set 1#usize (some 0#usize)).set 0#usize (some 0#usize)).val[0]! = none ∨
        ((mayState.g.who.died.set 1#usize (some 0#usize)).set 0#usize (some 0#usize)).val[1]! = none) := living
      rw [show mayState.g.who.died = Array.repeat 2#usize none from rfl] at living
      exact absurd living (by decide +kernel) }

end Merrillfront.Simulator.Ledger.FinishExamples
