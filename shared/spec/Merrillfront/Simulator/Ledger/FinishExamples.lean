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

/-- A month in which both owners live, no one dies and the run goes on asks for its year and its withdrawals' rates
only. -/
theorem quiet_asks {A : Type} {C : Month.Run A} (small : (RealEngine.dayOf C.terms.calendar C.month).year ≤ U32.max)
    (none : C.told.withdrawals.val = []) (no_one : C.events = ⟨Option.none, false, false⟩) (s s4 : MState spec)
    (alive : s.g.who.died = Array.repeat 2#usize Option.none) : Asks C s s4 where
  small := small
  living := by simp [books.ledger.paid_living, alive, Array.index_usize, Array.repeat]
  rated w h := by rw [none] at h; cases h
  titles h := by rw [no_one] at h; simp at h
  first dead elects h := by rw [no_one] at h; cases h
  estate _ _ h := by rw [no_one] at h; cases h

/-- The estimate and the order leave the month each owner died. -/
theorem died_kept {A : Type} {AI : books.ledger.Engine A} {I : books.postings.Lots Lots.Inheriting} {C : Month.Run A}
    {s s0 s3 : MState spec} (began : beginPhase AI C s s.lots.fx = Result.ok s0) (traded : tradePhase I C s0 = Result.ok s3) :
    s3.g.who.died = s.g.who.died := by
  obtain ⟨⟨_, g⟩, e, k⟩ := bind_returned began
  rw [(TieTradeMonth.trade_keeps I C s0 s3 traded).1, (keep_state k).1, BeginMonth.begin_only (accept_ok.mp e)]

/-- **The winter is the simulator's calls**: the ledger opens the request of October 2028 at a dollar a share, with no
death stated and no end before 2070, and the two calls of each of the six months take it to one that holds the state of
April 2029. -/
theorem winter_called : ∃ (S : ℕ → MState spec) (run : _) (runs : ℕ → books.ledger.Ledger books.Books),
    books.ledger.open ofBooks poolBook intake RealWinterExample.wRequest = Result.ok (.Ok run) ∧
      runs 0 = { run with schedule := ⟨none, none, some 500#usize⟩ } ∧
      (∀ i < 6, Called RealEngine.engine (RealWinterExample.winter i) (runs i) (runs (i + 1))) ∧
      Holds (runs 6) (S 6) ∧ RealWinterExample.InvAt 6 (S 6) := by
  obtain ⟨S, start, ran, inv⟩ := RealWinterExample.winter_ran realLots g_journal
  obtain ⟨run, runs, opened, first, called, holds⟩ := months_called (by rw [start]; exact RealWinterExample.w_opened) 6
    ⟨none, none, some 500#usize⟩ rfl (by rw [start]; rfl) rfl (by rw [start]; rfl)
    (by simp [books.ledger.events_of, books.ledger.is_at]; rfl) (fun i hi => by
      have all : ∀ i : Fin 5, (RealWinterExample.winter (i + 1)).month.val = (RealWinterExample.winter i).month.val + 1 ∧
          books.ledger.events_of ⟨none, none, some 500#usize⟩ (RealWinterExample.winter (i + 1)).month =
            Result.ok ⟨none, false, false⟩ := fun i => by 
        fin_cases i <;> exact ⟨rfl, by simp [books.ledger.events_of, books.ledger.is_at, RealWinterExample.winter, RealWinterExample.mU]⟩
      exact ⟨(all ⟨i, by omega⟩).1, rfl, rfl, (all ⟨i, by omega⟩).2⟩) ran
    fun i hi s0 s3 s4 spent began traded _ => quiet_asks (by
      have : ∀ i : Fin 6, (RealEngine.dayOf (RealWinterExample.winter i).terms.calendar (RealWinterExample.winter i).month).year ≤ 3000 := by
        decide +kernel
      exact (this ⟨i, hi⟩).trans (by simp [U32.max, U32.numBits])) rfl rfl s3 s4 (by
      rw [died_kept began traded]
      have members : ∀ (i : Fin 6) (k : Fin 2), ((RealWinterExample.H i).facts (TieExamples.person k)).member = true := by
        decide +kernel
      have alive : ∀ k : Fin 2, (S i).g.who.died.val[k.val]! = none := fun k => by
        cases h : (S i).g.who.died.val[k.val]! with
        | none => rfl
        | some m => exact absurd (((inv i hi.le).2.2.2.2.2.2.2.2.2.2 k).2 m h).1 (by rw [show ((RealWinterExample.H i).facts (TieExamples.reading.person k)).member = true from members ⟨i, hi⟩ k]; decide)
      obtain ⟨x, y, h⟩ := List.length_eq_two.mp (S i).g.who.died.property
      have a0 := alive 0
      have a1 := alive 1
      rw [h] at a0 a1
      obtain rfl : x = none := a0
      obtain rfl : y = none := a1
      exact Std.Array.ext _ _ h)
  exact ⟨S, run, runs, opened, first, called, holds, inv 6 le_rfl⟩

/-- **The gain July is the simulator's calls**, its order carried out by `ledger::carry_out`. -/
theorem g_called {run : books.ledger.Ledger books.Books} (holds : Holds run gStart)
    (at_ : At run gRun) : ∃ (s' : MState spec) (run' : _), Called zeroEngine gRun run run' ∧ Holds run' s' := by
  obtain ⟨s', ran, -⟩ := g_ran 0
  obtain ⟨run', called, holds', -⟩ := month_called ran (fun _ s3 s4 _ began traded _ => quiet_asks (by
    show 2027 ≤ _; simp [U32.max, U32.numBits]) rfl rfl s3 s4
    (died_kept began traded)) holds at_
  exact ⟨s', run', called, holds'⟩

/-- **The last month is the simulator's calls**, Ben dying and then Ada, both alive as it begins. -/
theorem last_called {run : books.ledger.Ledger books.Books} (holds : Holds run mayState)
    (at_ : At run lastRun) : ∃ (s' : MState spec) (run' : _), Called zeroEngine lastRun run run' ∧ Holds run' s' := by
  obtain ⟨s', ran, -⟩ := last_ran realLots g_journal
  suffices asks : ∀ s0 s3 s4 spent, beginPhase zeroEngine lastRun mayState mayState.lots.fx = Result.ok s0 →
      tradePhase inheritingLots lastRun s0 = Result.ok s3 → settlePhase lastRun s3 = Result.ok (spent, s4) → Asks lastRun s3 s4 by
    obtain ⟨run', called, holds', -⟩ := month_called ran asks holds at_
    exact ⟨s', run', called, holds'⟩
  intro s0 s3 s4 spent began traded settled
  obtain ⟨⟨_, g⟩, e, k⟩ := bind_returned began
  have est := BeginMonth.begin_only (accept_ok.mp e)
  obtain ⟨g0, l0⟩ := keep_state k
  obtain rfl : s0 = s3 := Result.ok_injective traded
  have alive : s4.g.who.died = mayState.g.who.died := (congrArg (·.2.2.2.2) (TieRows.settle_rows lastRun _ s4 spent settled)).trans
    (by rw [g0, est])
  exact {
    living := by rw [show s0.g.who = mayState.g.who by rw [g0, est],
      show mayState.g.who.died = Array.repeat 2#usize none from rfl]
                 simp [books.ledger.paid_living, Array.index_usize, Array.repeat]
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
