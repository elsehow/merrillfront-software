module

public import Merrillfront.Simulator.Ledger.Closes
public import Merrillfront.Simulator.Ledger.DuesFall

/-!
# The start of a month

The ledger begins a month with the household's estimate of the open year's tax (`ledger::estimate_ahead`), which
caps the instalments of the open year that fall in it. It makes one only in a month in which an instalment
falls (`falling`), of the state as it stands, and touches nothing else (`begin_month_estimate`,
`begin_only`). The month of a run's month is the calendar's (`month_of_eq`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.BeginMonth

open Merrillfront Merrillfront.Simulator.Ledger Merrillfront.Monthly Merrillfront.Simulator.Ledger.Journal

variable {J P Sec W : Type} [DecidableEq P] [DecidableEq Sec] {N : ℕ}

/-- The place in its year, 1 to 12, of a run's month (`ledger::month_of`). -/
def monthOf (c : books.ledger.Calendar) (m : Usize) : U32 :=
  UScalar.ofNatCore ((c.start.val + m.val) % 12 + 1) (by
    have : (c.start.val + m.val) % 12 < 12 := Nat.mod_lt _ (by decide)
    simp [UScalarTy.numBits]; omega)

theorem monthOf_val (c : books.ledger.Calendar) (m : Usize) :
    (monthOf c m).val = (c.start.val + m.val) % 12 + 1 := by
  simp [monthOf]

/-- The run's month `m` is the specification's `month`, on the run's calendar: its place in its year. -/
theorem monthOf_calendar {c : books.ledger.Calendar} {m : Usize} {month : Month}
    (h : c.start.val + m.val = month.index) : (monthOf c m).val = month.index % 12 + 1 := by
  rw [monthOf_val, h]

theorem month_of_eq (c : books.ledger.Calendar) (m : Usize) :
    books.ledger.month_of c m = .ok (monthOf c m) := by
  have spec : books.ledger.month_of c m ⦃ r => r.val = (c.start.val + m.val) % 12 + 1 ⦄ := by
    have h1 : c.start.val < 2 ^ 64 := by scalar_tac
    have h2 : m.val < 2 ^ 64 := by
      have := m.hBounds
      rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e] at this <;> omega
    have e1 : (UScalar.cast UScalarTy.U128 c.start).val = c.start.val := by simp
    have e2 : (UScalar.cast UScalarTy.U128 m).val = m.val := by simp; omega
    unfold books.ledger.month_of books.ledger.day_of
    step*
  obtain ⟨r, hr, hv⟩ := Journal.ok_of_spec spec
  rw [hr]
  exact congrArg _ (UScalar.eq_of_val_eq (hv.trans (monthOf_val c m).symm))

theorem closes_year_eq (c : books.ledger.Calendar) (m : Usize) :
    books.ledger.closes_year c m = .ok (decide ((monthOf c m).val = 12)) := by
  unfold books.ledger.closes_year
  rw [month_of_eq]
  simp only [bind_ok, Result.ok.injEq, decide_eq_decide]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact UScalar.eq_of_val_eq h

/-- Whether an instalment of a year falls in the month `month` of the year itself, in the country `k`. -/
def fallsFor (k month : ℕ) : Bool :=
  (DuesFall.payingOf k).instalments.val.any fun x => !x.day.next && decide (x.day.month.val = month)

/-- Whether an instalment of the open year falls in the month `month` of its year, in either country. -/
def falling (month : ℕ) : Bool := fallsFor 0 month || fallsFor 1 month

theorem instalment_in_eq (k : ℕ) (m : U32) :
    books.ledger.instalment_in (DuesFall.payingOf k) m = .ok (fallsFor k m.val) := by
  have e : ∀ a : U32, (a = m) = (a.val = m.val) := fun a => propext ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩
  unfold books.ledger.instalment_in books.ledger.falls fallsFor DuesFall.payingOf
  split <;> simp [Array.index_usize, Array.make, e] <;> split_ifs <;> simp_all

/-- **Beginning a month touches the household's estimate alone**, and that only when an instalment of the
open year falls in it: then the estimate is what `estimate_open` makes of the tax
assessed of the state as it stands. -/
theorem begin_month_estimate {A : Type} (AI : books.ledger.Engine A) (st : books.ledger.State) (a : A)
    (c : books.ledger.Calendar) (m : Usize) (fx : U64) :
    books.ledger.estimate_ahead AI st a c m fx =
      if falling (monthOf c m).val then do
        let rt ← books.ledger.assess_year AI a c st m false st.tallies.gains fx
        match rt with
        | .Err f => .ok (.Err f, st)
        | .Ok tax => do
          let r ← books.ledger.estimate_open tax st
          match r with
          | .Ok (_, e) => .ok (.Ok (), { st with estimate := e })
          | .Err f => .ok (.Err f, st)
      else .ok (.Ok (), st) := by
  have us : (books.taxes.paying.US).val = 0 := by simp only [books.taxes.paying.US]; rfl
  have ca : (books.taxes.paying.CANADA).val = 1 := by simp only [books.taxes.paying.CANADA]; rfl
  unfold books.ledger.estimate_ahead falling
  rw [month_of_eq]
  simp only [bind_ok, DuesFall.of_eq, us, ca, instalment_in_eq]
  cases fallsFor 0 (monthOf c m).val <;> cases fallsFor 1 (monthOf c m).val <;>
    simp only [Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte] <;>
    (refine congrArg _ (funext fun rt => ?_)
     rcases rt with tax | f
     swap
     · simp [core.result.Result.Insts.CoreOpsTry.branch,
         core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
     refine congrArg _ (funext fun r => ?_)
     rcases r with ⟨t, e⟩ | f <;> simp [core.convert.FromSame.from,
       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])

/-- The start of a month on the state the journal reads: `ledger.begin_month` on the whole ledger state. It
posts nothing. -/
def _root_.Merrillfront.Simulator.Ledger.Journal.Ghost.begin {A : Type} (AI : books.ledger.Engine A)
    (s : Ghost J P Sec W N) (a : A) (c : books.ledger.Calendar) (month : Usize) (fx : U64) :
    Result (core.result.Result Unit books.postings.Fault × Ghost J P Sec W N) := do
  let (r, st') ← books.ledger.estimate_ahead AI ⟨s.cash, s.tallies, s.who, s.pay, s.annual, s.owing, s.estimate⟩ a c
    month fx
  let s' : Ghost J P Sec W N :=
    { s with cash := st'.cash, tallies := st'.tallies, who := st'.who, pay := st'.pay,
             annual := st'.annual, owing := st'.owing, estimate := st'.estimate }
  Result.ok (r, s')

/-- Beginning a month leaves all but the estimate. -/
theorem begin_only {A : Type} {AI : books.ledger.Engine A} {s : Ghost J P Sec W N} {a : A}
    {c : books.ledger.Calendar} {m : Usize} {fx : U64} {r : _} {g' : Ghost J P Sec W N}
    (h : s.begin AI a c m fx = .ok (r, g')) : g' = { s with estimate := g'.estimate } := by
  unfold Journal.Ghost.begin at h
  rw [begin_month_estimate] at h
  obtain ⟨⟨r', st'⟩, hb, h⟩ := bind_returned h
  have hg := (Prod.mk.inj (Result.ok_injective h)).2
  split at hb
  · obtain ⟨rt, -, hb⟩ := bind_returned hb
    rcases rt with tax | f
    · obtain ⟨e, -, hb⟩ := bind_returned hb
      cases e <;> (have e := (Prod.mk.inj (Result.ok_injective hb)).2; rw [← hg, ← e])
    · have e := (Prod.mk.inj (Result.ok_injective hb)).2; rw [← hg, ← e]
  · have e := (Prod.mk.inj (Result.ok_injective hb)).2
    rw [← hg, ← e]

end Merrillfront.Simulator.Ledger.BeginMonth
