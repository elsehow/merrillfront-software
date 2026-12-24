module

public import Merrillfront.Simulator.Ledger.LotsListed
public import Merrillfront.Simulator.Ledger.RealEngine

/-!
# An order and a death on the lots the ledger holds

The simulator calls `ledger::carry_out` with a month's order and `ledger::end_month` with a month's death,
on the ledger's state and the taxable lots beside it (`books::lots::Held`). Here each is the call the
month's model makes (`Month.executePhase`, `Month.deathPhase`) on the lots as the model sets them:

* `carry_out_eq`: the order is `ledger::execute` on the lots dated the first of the month and lent the
  year's gains and rows (`Spec.dated`, `Spec.lend`), which the state keeps after it (`Spec.kept`); each
  account's sleeve whose units rose is dated bought that day (`Bought`).
* `end_month_spec`: the death is `ledger::pass` on the lots stepped as `ledger::steps_at` says
  (`Spec.stepped`), deemed a sale when no other owner lives or the representative elects it.
* `steps_at_spec`: what the US steps up: the whole when no other owner lives, half of the spouses' joint
  holding, otherwise the dead owner's own share, held from the law's inherited start
  (`Law.US.inheritedHoldingStart`).
* `unrealized_spec`: what an estate would gain in Canada on the lots, `ledger::unrealized`, which the close
  of a horizon reached alive adds to the year.
-/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace Merrillfront.Simulator.Ledger.Lots.Held

open Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.Lots.SaleTerms
  Merrillfront.Simulator.Ledger.RealEngine

/-- **The quotes a run opens at**, a dollar a share. -/
def par : Array U64 2#usize := Array.repeat 2#usize books.ledger.PAR

/-- **The price level a run opens at**, one. -/
def opens : U64 := UScalar.cast .U64 books.postings.RATE

/-! ## 1. The day an order and a death are dated -/

/-- **The day count of a first of a month** is the date's; a year past the largest `u32` is refused. -/
theorem first_of_spec (year month : U128) (d : Date) (hy : d.year = year.val) (hm : d.month = month.val)
    (hd : d.day = 1) :
    books.ledger.first_of year month ⦃ r => if U32.max < year.val then r = .Err .Range else
      ∃ n : U64, r = .Ok n ∧ n.val = d.days ⦄ := by
  have cap : (UScalar.cast .U128 core.num.U32.MAX : U128).val = U32.max := by
    simp [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits]
  have m12 := d.month_valid
  unfold books.ledger.first_of
  simp only [lift, bind_ok]
  by_cases big : U32.max < year.val
  · rw [ite_eq_left (by scalar_tac)]
    simp [big]
  rw [ite_eq_right (by scalar_tac)]
  simp only [big, ↓reduceIte]
  have le : year.val ≤ U32.max := by scalar_tac
  have months : ∀ m ≤ 12, monthsDays year.val m ≤ 366 := fun m hm => by
    have := monthsDays_mono year.val hm
    rw [monthsDays_twelve] at this
    unfold daysInYear at this
    split_ifs at this <;> omega
  have start : yearStart year.val ≤ 366 * year.val + 1 := by unfold yearStart; omega
  have loop : ∀ days : U128, days.val = yearStart year.val →
      books.ledger.first_of_loop year month days 1#u128 ⦃ n => n.val = d.days ⦄ := by
    intro days hdays
    unfold books.ledger.first_of_loop
    apply loop.spec_decr_nat (measure := fun (_, m) => 13 - m.val)
      (inv := fun (n, m) => 1 ≤ m.val ∧ m.val ≤ month.val ∧ n.val = yearStart year.val + monthsDays year.val (m.val - 1))
    · rintro ⟨n, m⟩ ⟨m1, mle, hn⟩
      unfold books.ledger.first_of_loop.body
      simp only
      split_ifs with lt
      · have := months m.val (by scalar_tac)
        obtain ⟨k, hk⟩ : ∃ k, m.val = k + 1 := ⟨m.val - 1, by omega⟩
        rw [hk] at this
        simp only [monthsDays] at this
        rw [hk, Nat.add_sub_cancel] at hn
        step as ⟨i, hi⟩
        rw [hk] at hi
        step as ⟨n', hn'⟩
        step as ⟨m', hm'⟩
        refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
        rw [hm', hk, Nat.add_sub_cancel, monthsDays]
        omega
      · have e : m.val = month.val := by scalar_tac
        simp only [spec_ok]
        rw [hn, Date.days, hy, hm, hd, e]
        omega
    · exact ⟨le_rfl, by scalar_tac, by simp [hdays, monthsDays]⟩
  have value : d.days ≤ 366 * year.val + 367 := by
    have := months (month.val - 1) (by omega)
    rw [Date.days, hy, hm, hd]; omega
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  step as ⟨days, hdays⟩
  step with loop days (by unfold yearStart; scalar_tac) as ⟨n, hn⟩
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq, hn]
  exact Nat.mod_eq_of_lt (by simp [U32.max, U32.numBits] at le ⊢; omega)

/-- **The day a month's order is dated** (`Month.Run.day`) is the first of the month. -/
theorem run_day {A : Type} (C : Month.Run A) (small : (dayOf C.terms.calendar C.month).year ≤ U32.max) :
    C.day.val = (dayOf C.terms.calendar C.month).days := by
  obtain ⟨day, hd, hy, hm, -⟩ := spec_ok_val (day_of_spec C.terms.calendar C.month)
  obtain ⟨r, hr, h⟩ := spec_ok_val (first_of_spec day.year day.month (dayOf C.terms.calendar C.month) hy.symm hm.symm rfl)
  rw [ite_eq_right (by omega)] at h
  obtain ⟨n, rfl, hn⟩ := h
  simp only [Month.Run.day, Month.Run.date, hd, Month.got_ok, hr, Month.given?_ok, Option.getD_some, hn]

/-! ## 2. What the US steps up at a death -/

/-- What the US counts of a holding at the death of `dead`, over the rate: the whole when no other owner
lives (`alone`), half of the spouses' joint holding, otherwise the dead owner's own share. -/
def counted (t : books.ledger.Title) (dead : ℕ) (alone : Bool) : ℕ :=
  if alone then rate else if t.joint then rate / 2 else (t.units.val[dead]!).val * 10000

theorem counted_spec (t : books.ledger.Title) (dead : Usize) (hd : dead.val < 2) (alone : Bool)
    (units : (t.units.val[dead.val]!).val ≤ books.ledger.WHOLE.val) :
    books.ledger.counted t dead alone ⦃ r => r.val = counted t dead.val alone ⦄ := by
  simp only [books.ledger.WHOLE] at units
  unfold books.ledger.counted counted
  split_ifs
  · simp [books.postings.RATE, rate]
  · simp only [lift, bind_ok]
    step as ⟨r, hr⟩
    simp [hr, books.postings.RATE, rate]
  · step as ⟨u, hu⟩
    simp only [lift, bind_ok, books.ledger.WHOLE, books.postings.RATE]
    step as ⟨k, hk⟩
    have hk' : k.val = 10000 := by simpa using hk
    have hu' : u.val = (t.units.val[dead.val]!).val := by
      rw [hu, getElem!_pos t.units.val dead.val (by simpa using hd)]
    step as ⟨r, hr⟩
    rw [hr, hk', hu']

/-- **What the US steps up at a death**, on the first `d` of its month: of each holding what it counts
(`counted`), nothing when that is nothing, held from the law's inherited start. -/
theorem steps_at_spec (titles : Array books.ledger.Title 3#usize) (dead : Usize) (hd : dead.val < 2) (alone : Bool)
    (units : ∀ t ∈ titles.val, (t.units.val[dead.val]!).val ≤ books.ledger.WHOLE.val)
    (year month : U128) (d : Date) (hy : d.year = year.val) (hm : d.month = month.val) (first : d.day = 1)
    (two : 2 ≤ d.year) (small : d.year ≤ U32.max) :
    books.ledger.steps_at titles dead alone year month ⦃ r => ∃ steps start, r = .Ok steps ∧
      Law.US.inheritedHoldingStart d = some start ∧ ∀ a : Acct, ∀ t, titles.val[a.val]? = some t →
        stepShare steps a = (if counted t dead.val alone = 0 then none else some (counted t dead.val alone)) ∧
        ∀ stp, stepOf steps a = some stp → stp.start_day.val = start.days ⦄ := by
  obtain ⟨t0, t1, t2, ht⟩ := List.length_eq_three.mp titles.property
  have prior : (d.withYear (d.year - 1)).day = 1 := by
    simp only [Date.withYear, first]
    exact min_eq_left (one_le_daysIn _ _)
  have later : yearStart 1 ≤ (d.withYear (d.year - 1)).days :=
    (yearStart_mono (by show 1 ≤ d.year - 1; omega)).trans (Date.days_in_year _).1
  have pos : 0 < (d.withYear (d.year - 1)).days := lt_of_lt_of_le (by decide) later
  unfold books.ledger.steps_at
  split_ifs with old
  · scalar_tac
  step as ⟨y, hy'⟩
  step with first_of_spec y month (d.withYear (d.year - 1)) (by simp [Date.withYear]; omega) hm prior as ⟨r, hr⟩
  rw [ite_eq_right (by omega)] at hr
  obtain ⟨n, rfl, hn⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step as ⟨start, hs⟩
  have e0 : Array.index_usize titles 0#usize = .ok t0 := by simp [Array.index_usize, ht]
  have e1 : Array.index_usize titles 1#usize = .ok t1 := by simp [Array.index_usize, ht]
  have e2 : Array.index_usize titles 2#usize = .ok t2 := by simp [Array.index_usize, ht]
  have made : ∀ v : U64, books.ledger.step_of v start = .ok (if v = 0#u64 then none else some ⟨v, start⟩) := by
    intro v; unfold books.ledger.step_of; split_ifs <;> rfl
  simp only [e0, e1, e2, bind_ok, made]
  refine spec_bind (counted_spec t0 dead hd alone (units t0 (by simp [ht]))) fun v0 h0 => ?_
  refine spec_bind (counted_spec t1 dead hd alone (units t1 (by simp [ht]))) fun v1 h1 => ?_
  refine spec_bind (counted_spec t2 dead hd alone (units t2 (by simp [ht]))) fun v2 h2 => ?_
  simp only [spec_ok]
  refine ⟨_, (d.withYear (d.year - 1)).previous, rfl, by
    simp only [Law.US.inheritedHoldingStart]; rw [ite_eq_left ⟨by omega, pos⟩], ?_⟩
  have startDay : start.val = (d.withYear (d.year - 1)).previous.days := by
    rw [Date.days_previous, hs, hn]
  have one : ∀ (v : U64) (t : books.ledger.Title), v.val = counted t dead.val alone →
      ((if v = 0#u64 then none else some (⟨v, start⟩ : books.lots.Step)).map (·.share.val) =
        if counted t dead.val alone = 0 then none else some (counted t dead.val alone)) ∧
      ∀ stp, (if v = 0#u64 then none else some (⟨v, start⟩ : books.lots.Step)) = some stp →
        stp.start_day.val = (d.withYear (d.year - 1)).previous.days := by
    intro v t h
    rw [← h]
    by_cases z : v = 0#u64
    · simp [z]
    · have : v.val ≠ 0 := fun e => z (by scalar_tac)
      simp only [z, this, ↓reduceIte, Option.map_some, true_and, Option.some.injEq]
      rintro _ rfl
      exact startDay
  rintro ⟨k, hk⟩ t hat
  simp only [stepShare, stepOf, Array.make_val]
  rw [ht] at hat
  rcases k with _ | _ | _ | k <;> simp at hat <;> subst hat
  · exact one v0 _ h0
  · exact one v1 _ h1
  · exact one v2 _ h2

/-- **The start of every step** `ledger::steps_at` gives, for a death on the first `d` of its month. -/
theorem steps_at_start {titles : Array books.ledger.Title 3#usize} {dead : Usize} {alone : Bool} {year month : U128}
    {steps : Array (Option books.lots.Step) 3#usize} (h : books.ledger.steps_at titles dead alone year month = .ok (.Ok steps))
    (d : Date) (hy : d.year = year.val) (hm : d.month = month.val) (first : d.day = 1) (a : Acct) (stp : books.lots.Step)
    (hs : stepOf steps a = some stp) :
    ∃ start, Law.US.inheritedHoldingStart d = some start ∧ stp.start_day.val = start.days := by
  have prior : (d.withYear (d.year - 1)).day = 1 := by
    simp only [Date.withYear, first]
    exact min_eq_left (one_le_daysIn _ _)
  unfold books.ledger.steps_at at h
  split_ifs at h with old
  · simp at h
  obtain ⟨y, e, h⟩ := Monthly.bind_returned h
  obtain ⟨y', e', hy'⟩ := spec_ok_val (U128.sub_spec (x := year) (y := 1#u128) (by scalar_tac))
  obtain rfl := Result.ok_injective (e.symm.trans e')
  obtain ⟨r, e, h⟩ := Monthly.bind_returned h
  obtain ⟨r', e', hr⟩ := spec_ok_val (first_of_spec y month (d.withYear (d.year - 1)) (by simp [Date.withYear]; scalar_tac) hm prior)
  obtain rfl := Result.ok_injective (e.symm.trans e')
  split_ifs at hr
  · subst hr; simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  obtain ⟨n, rfl, hn⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  obtain ⟨start, e, h⟩ := Monthly.bind_returned h
  have later : 0 < (d.withYear (d.year - 1)).days :=
    lt_of_lt_of_le (b := yearStart 1) (by decide) ((yearStart_mono (by show 1 ≤ d.year - 1; scalar_tac)).trans (Date.days_in_year _).1)
  obtain ⟨start', e', hs'⟩ := spec_ok_val (U64.sub_spec (x := n) (y := 1#u64) (by scalar_tac))
  obtain rfl := Result.ok_injective (e.symm.trans e')
  obtain ⟨_, -, h⟩ := Monthly.bind_returned h
  obtain ⟨_, -, h⟩ := Monthly.bind_returned h
  obtain ⟨o0, m0, h⟩ := Monthly.bind_returned h
  obtain ⟨_, -, h⟩ := Monthly.bind_returned h
  obtain ⟨_, -, h⟩ := Monthly.bind_returned h
  obtain ⟨o1, m1, h⟩ := Monthly.bind_returned h
  obtain ⟨_, -, h⟩ := Monthly.bind_returned h
  obtain ⟨_, -, h⟩ := Monthly.bind_returned h
  obtain ⟨o2, m2, h⟩ := Monthly.bind_returned h
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective h)
  have made : ∀ {v o}, books.ledger.step_of v start = .ok o → o = some stp → stp.start_day = start := by
    rintro v o m rfl
    unfold books.ledger.step_of at m
    split_ifs at m
    · simp at m
    · rw [← Option.some.inj (Result.ok_injective m)]
  have : stp.start_day = start := by
    obtain ⟨k, hk⟩ := a
    rcases k with _ | _ | _ | k
    · exact made m0 (by simpa [stepOf, Array.make] using hs)
    · exact made m1 (by simpa [stepOf, Array.make] using hs)
    · exact made m2 (by simpa [stepOf, Array.make] using hs)
    · simp [stepOf, Array.make] at hs
  refine ⟨(d.withYear (d.year - 1)).previous, by
    simp only [Law.US.inheritedHoldingStart]; rw [ite_eq_left ⟨by scalar_tac, later⟩], ?_⟩
  rw [this, Date.days_previous, hs'.1, hn]
  rfl

/-- **Every step a run gives a month's deaths starts on the US inherited start** of the first of the month. -/
theorem deaths_start {A : Type} {J P Sec W L : Type} {N : ℕ} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
    {M : Spec J P Sec W N L} (C : Month.Run A) (s : MState M) (da : DeathArgs) (hda : da ∈ C.deaths s)
    (died : da.death ≠ none) (a : Acct) (stp : books.lots.Step) (h : stepOf da.steps a = some stp) :
    ∃ start, Law.US.inheritedHoldingStart (dayOf C.terms.calendar C.month) = some start ∧ stp.start_day.val = start.days := by
  have made : ∃ titles dead alone elects, da = C.death titles dead alone elects := by
    unfold Month.Run.deaths at hda
    simp only at hda
    split at hda <;> split_ifs at hda <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
    all_goals first
      | exact ⟨_, _, _, _, hda⟩
      | exact hda.elim (fun h => ⟨_, _, _, _, h⟩) fun h => ⟨_, _, _, _, h⟩
      | (subst hda; exact absurd rfl died)
  obtain ⟨titles, dead, alone, elects, rfl⟩ := made
  obtain ⟨day, hd, hy, hm, -⟩ := spec_ok_val (day_of_spec C.terms.calendar C.month)
  simp only [Month.Run.death, Month.Run.date, hd, Month.got_ok] at h
  cases e : Month.given? (books.ledger.steps_at titles dead alone day.year day.month) with
  | none =>
    rw [e] at h
    obtain ⟨k, hk⟩ := a
    rcases k with _ | _ | _ | k <;> simp [stepOf, Array.make] at h
  | some steps =>
    rw [e] at h
    exact steps_at_start (Month.given?_some e) _ hy.symm hm.symm rfl a stp h

/-- Ada's lots, Ben's, and the lots they bought as joint tenants, a quarter of them with her money. -/
def adaAndBen : Array books.ledger.Title 3#usize := Array.make 3#usize
  [⟨Array.make 2#usize [100_000_000#u64, 0#u64], false⟩, ⟨Array.make 2#usize [0#u64, 100_000_000#u64], false⟩,
    ⟨Array.make 2#usize [25_000_000#u64, 75_000_000#u64], true⟩]

/-- **At Ben's death in June 2028**, Ada living, the US steps up nothing of her lots, the whole of his and
half of their joint ones, held from May 31, 2027. -/
theorem ben_steps : books.ledger.steps_at adaAndBen 1#usize false 2028#u128 6#u128 ⦃ r => ∃ steps, r = .Ok steps ∧
    stepShare steps (Acct.of 0#usize) = none ∧ stepShare steps (Acct.of 1#usize) = some rate ∧
    stepShare steps (Acct.of 2#usize) = some (rate / 2) ∧
    ∀ stp, stepOf steps (Acct.of 1#usize) = some stp ∨ stepOf steps (Acct.of 2#usize) = some stp →
      stp.start_day.val = (Date.mk 2027 5 31).days ⦄ := by
  refine spec_mono (steps_at_spec adaAndBen 1#usize (by decide) false (by simp [adaAndBen, Array.make,
    books.ledger.WHOLE]) 2028#u128 6#u128 (Date.mk 2028 6 1) rfl rfl rfl (by decide)
    (by simp [U32.max, U32.numBits])) ?_
  rintro r ⟨steps, start, rfl, hs, each⟩
  have hs' : start = Date.mk 2027 5 31 := by
    have : Law.US.inheritedHoldingStart (Date.mk 2028 6 1) = some (Date.mk 2027 5 31) := by decide +kernel
    exact Option.some.inj (hs.symm.trans this)
  subst hs'
  have e0 := each (Acct.of 0#usize) ⟨Array.make 2#usize [100_000_000#u64, 0#u64], false⟩ (by simp [adaAndBen, Acct.of])
  have e1 := each (Acct.of 1#usize) ⟨Array.make 2#usize [0#u64, 100_000_000#u64], false⟩ (by simp [adaAndBen, Acct.of])
  have e2 := each (Acct.of 2#usize) ⟨Array.make 2#usize [25_000_000#u64, 75_000_000#u64], true⟩ (by simp [adaAndBen, Acct.of])
  refine ⟨steps, rfl, e0.1.trans (by decide +kernel), e1.1.trans (by decide +kernel), e2.1.trans (by decide +kernel), ?_⟩
  rintro stp (h | h)
  · exact e1.2 stp h
  · exact e2.2 stp h

/-! ## 3. The death -/

/-- **The end of a month is the model's death** (`Month.deathPhase`): `ledger::pass` on the lots at the
month's rate, stepped as `ledger::steps_at` says of the lots' titles, the death deemed a sale when no other
owner lives or the representative elects it. -/
theorem end_month_spec (st : books.ledger.State) (held : Inheriting) (last) {q lv sc} (cal : books.ledger.Calendar) (month : Usize)
    (dead : Usize) (hd : dead.val < 2) (elects : Bool) (quote : Array U64 2#usize) (fx : U64)
    {day : books.taxes.Date} (hday : books.ledger.day_of cal month = .ok day)
    {steps : Array (Option books.lots.Step) 3#usize}
    (stepped : books.ledger.steps_at held.titles dead (st.who.died.val[1 - dead.val]!).isSome day.year day.month =
      .ok (.Ok steps)) {who gains} {lots : Inheriting}
    (passed : books.ledger.pass inheritingBI st.who st.tallies.gains { held with fx := fx, steps := steps } month
      (some ⟨dead, (st.who.died.val[1 - dead.val]!).isSome || elects⟩) quote = .ok (who, gains, lots)) :
    books.ledger.end_month inheritBook poolBook ⟨st, held, last, q, lv, sc⟩ cal month (some (dead, elects)) quote fx ⦃ out =>
      out = (.Ok (), ⟨{ st with who := who, tallies := { st.tallies with gains := gains } }, lots, last, q, lv, sc⟩) ⦄ := by
  unfold books.ledger.end_month
  simp only
  step as ⟨i, hi⟩
  have hi' : i.val = 1 - dead.val := by scalar_tac
  step as ⟨o, ho⟩
  have eo : o = st.who.died.val[1 - dead.val]! := by
    rw [ho, ← hi', getElem!_pos st.who.died.val i.val (by simp; omega)]
  rw [← eo] at stepped passed
  clear ho eo
  cases o
  · simp only [Option.isSome_none, Bool.false_or] at stepped passed
    simp [hday, stepped, passed, core.result.Result.Insts.CoreOpsTry.branch]
  · simp only [Option.isSome_some, Bool.true_or] at stepped passed
    simp [hday, stepped, passed, core.result.Result.Insts.CoreOpsTry.branch]

/-- A month with no death passes no lot, and leaves the lots at the month's rate. -/
theorem end_month_none (st : books.ledger.State) (held : Inheriting) (last) {q lv sc} (cal : books.ledger.Calendar) (month : Usize)
    (quote : Array U64 2#usize) (fx : U64) :
    books.ledger.end_month inheritBook poolBook ⟨st, held, last, q, lv, sc⟩ cal month none quote fx = (do
      let (who, gains, held') ← books.ledger.pass inheritingBI st.who st.tallies.gains { held with fx := fx } month
        none quote
      .ok (.Ok (), ⟨{ st with who := who, tallies := { st.tallies with gains := gains } }, held', last, q, lv, sc⟩)) := rfl

/-! ## 4. The order -/

theorem units_held_spec (accounts : alloc.vec.Vec books.postings.Account) :
    books.ledger.units_held accounts ⦃ r => r.val = accounts.val.map (·.units) ⦄ := by
  unfold books.ledger.units_held books.ledger.units_held_loop
  apply loop.spec_decr_nat (measure := fun (_, a) => accounts.length - a.val)
    (inv := fun (units, a) => a.val ≤ accounts.length ∧ units.val = (accounts.val.take a.val).map (·.units))
  · rintro ⟨units, a⟩ ⟨le, so⟩
    unfold books.ledger.units_held_loop.body
    simp only
    split_ifs with lt
    · have lt' : a.val < accounts.val.length := by scalar_tac
      step as ⟨x, hx⟩
      have room : units.val.length < Usize.max := by rw [so]; simp; scalar_tac
      step with alloc.vec.Vec.push_spec _ _ room as ⟨units', hu⟩
      step as ⟨a', ha⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hu, ha, so, List.take_add_one, List.getElem?_eq_getElem lt', List.map_append, hx]
      rfl
    · have e : a.val = accounts.val.length := by scalar_tac
      simpa [e] using so
  · simp

/-- Each account's sleeves whose units rose from `before` to `after` are last bought `today`; the others as
they were. -/
def Bought (before after : List books.postings.Account) (last out : List (Array (Option U64) 2#usize))
    (today : U64) : Prop :=
  ∀ (a : ℕ) x y l, before[a]? = some x → after[a]? = some y → last[a]? = some l →
    ∃ l', out[a]? = some l' ∧ ∀ k < 2, l'.val[k]! =
      if (x.units.val[k]!).val < (y.units.val[k]!).val then some today else l.val[k]!

theorem rose_eq (before after : U64) (last : Option U64) (today : U64) :
    books.ledger.rose before after last today = .ok (if before.val < after.val then some today else last) := by
  unfold books.ledger.rose
  split_ifs <;> first | rfl | scalar_tac

theorem index_pair {α : Type} [Inhabited α] (v : Array α 2#usize) :
    Array.index_usize v books.postings.STOCK = .ok v.val[0]! ∧
      Array.index_usize v books.postings.BOND = .ok v.val[1]! := by
  obtain ⟨a, b, e⟩ := List.length_eq_two.mp v.property
  simp [Array.index_usize, books.postings.STOCK, books.postings.BOND, e]

theorem note_bought_spec (last : alloc.vec.Vec (Array (Option U64) 2#usize))
    (units : alloc.vec.Vec (Array U64 2#usize)) (before : List books.postings.Account)
    (was : units.val = before.map (·.units)) (accounts : alloc.vec.Vec books.postings.Account) (today : U64) :
    books.ledger.note_bought last units accounts today ⦃ out => Bought before accounts.val last.val out.val today ⦄ := by
  unfold books.ledger.note_bought books.ledger.note_bought_loop
  apply loop.spec_decr_nat (measure := fun (_, a) => units.length - a.val)
    (inv := fun (now, i) => now.val.length = last.val.length ∧ (∀ a, i.val ≤ a → now.val[a]? = last.val[a]?) ∧
      Bought (before.take i.val) accounts.val last.val now.val today)
  · rintro ⟨now, i⟩ ⟨len, rest, so⟩
    have ended : units.length ≤ i.val ∨ accounts.length ≤ i.val ∨ now.length ≤ i.val →
        Bought before accounts.val last.val now.val today := by
      intro out a x y l hx hy hl
      have a1 := (List.getElem?_eq_some_iff.mp hx).1
      have a2 := (List.getElem?_eq_some_iff.mp hy).1
      have a3 := (List.getElem?_eq_some_iff.mp hl).1
      have ul : units.val.length = before.length := by rw [was]; simp
      exact so a x y l (by rw [List.getElem?_take_of_lt (by simp_all; omega)]; exact hx) hy hl
    unfold books.ledger.note_bought_loop.body
    simp only
    split_ifs with c1 c2 c3
    · have l1 : i.val < units.val.length := by scalar_tac
      have l2 : i.val < accounts.val.length := by scalar_tac
      have l3 : i.val < now.val.length := by scalar_tac
      step as ⟨w, hw⟩
      step as ⟨y, hy⟩
      step as ⟨l, hl⟩
      simp only [(index_pair _).1, (index_pair _).2, rose_eq, bind_ok]
      simp only [vec_mut now i l3, bind_ok]
      step as ⟨i', hi⟩
      refine ⟨by simpa using len, fun a ha => ?_, fun a x y' l' hx hy' hl' => ?_, by scalar_tac⟩
      · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]
        exact rest a (by omega)
      · rw [alloc.vec.Vec.set_val_eq]
        have small : a < i.val + 1 := by
          have := (List.getElem?_eq_some_iff.mp hx).1
          simp only [List.length_take] at this
          omega
        rw [List.getElem?_take_of_lt (by omega)] at hx
        by_cases e : a = i.val
        · subst e
          have ex : w = x.units := by
            have : units.val[i.val]? = some x.units := by rw [was]; simp [hx]
            rw [List.getElem?_eq_getElem l1] at this
            rw [hw]; exact Option.some.inj this
          have ey : y = y' := by
            rw [List.getElem?_eq_getElem l2] at hy'
            rw [hy]; exact Option.some.inj hy'
          have el : l = l' := by
            rw [← rest i.val le_rfl, List.getElem?_eq_getElem l3] at hl'
            rw [hl]; exact Option.some.inj hl'
          subst ex ey el
          refine ⟨_, List.getElem?_set_self l3, fun k hk => ?_⟩
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [Array.make]
        · obtain ⟨o, ho, each⟩ := so a x y' l' (by rw [List.getElem?_take_of_lt (by omega)]; exact hx) hy' hl'
          exact ⟨o, by rw [List.getElem?_set_ne (Ne.symm e)]; exact ho, each⟩
    · simp only [spec_ok]; exact ended (by scalar_tac)
    · simp only [spec_ok]; exact ended (by scalar_tac)
    · simp only [spec_ok]; exact ended (by scalar_tac)
  · refine ⟨rfl, fun _ _ => rfl, fun a x y l hx => by simp at hx⟩

/-- **A month's order carried out is the model's order** (`Month.executePhase`): `ledger::execute` on the
lots at the month's rate, dated the first of the month (`day`), and lent the year's gains and rows, which
the state keeps as the lots leave them; the state is otherwise as it was but for the cash and the owners'
month. Each account's sleeve whose units rose is dated bought that day. -/
theorem carry_out_spec (st : books.ledger.State) (held : Inheriting) (last) {q lv sc} (cal : books.ledger.Calendar)
    (taxable month : Usize) (quote : Array U64 2#usize) (fx : U64) (order : books.ledger.Order)
    (small : (dayOf cal month).year ≤ U32.max) {r cash who} {lots : Inheriting}
    (done : ∀ day : U64, day.val = (dayOf cal month).days →
      books.ledger.execute inheritingLots st.cash st.who
        { held with fx := fx, day := day, gains := st.tallies.gains, rows := st.tallies.rows }
        taxable month quote order = .ok (r, cash, who, lots)) :
    books.ledger.carry_out saleBook poolBook intake ⟨st, held, last, q, lv, sc⟩ cal taxable month quote fx order ⦃ out =>
      ∃ rows bought, out = (r, ⟨{ st with
          cash := cash, who := who, tallies := { st.tallies with gains := lots.gains, rows := lots.rows } },
        { lots with rows := rows }, bought, q, lv, sc⟩) ∧
        Bought st.cash.accounts.val cash.accounts.val last.val bought.val lots.day ⦄ := by
  unfold books.ledger.carry_out
  step with day_of_spec as ⟨day, reads⟩
  obtain ⟨hy, hm, -⟩ := reads
  step with first_of_spec day.year day.month (dayOf cal month) hy.symm hm.symm rfl as ⟨n, hn⟩
  rw [ite_eq_right (by omega)] at hn
  obtain ⟨n, rfl, hn⟩ := hn
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, books.ledger.no_rows]
  step with units_held_spec as ⟨units, hu⟩
  rw [done n hn]
  simp only [bind_ok]
  step with note_bought_spec _ units _ hu as ⟨bought, hb⟩
  exact ⟨_, _, rfl, hb⟩

/-! ## 5. What an estate would gain -/

/-- An owner's Canadian gain were their holding of a sleeve sold at `quote`: its worth in Canadian cents at the
rate `fx`, as a death's deemed sale values it (`Year.deemed`), less its Canadian cost, by the index's totals;
none if the worth does not fit. -/
def unrealizedIn (index : books.lots.Index) (owner quote fx : ℕ) : Option ℤ :=
  (Year.deemed index.totals.val[owner]!.1.val quote fx).map (Year.gainOf · index.totals.val[owner]!.2.val)

theorem unrealized_in_spec (index : books.lots.Index) (owner : Usize) (quote fx : U64) (two : owner.val < 2) :
    books.ledger.unrealized_in index owner quote fx ⦃ r =>
      (∀ g, r = .Ok g → unrealizedIn index owner.val quote.val fx.val = some g.val) ∧
        ((unrealizedIn index owner.val quote.val fx.val).isSome → ∃ g, r = .Ok g) ⦄ := by
  unfold books.ledger.unrealized_in
  step with Array.index_usize_spec index.totals owner (by simpa using two) as ⟨e, he⟩
  obtain ⟨q, c⟩ := e
  have at_owner : index.totals.val[owner.val]! = (q, c) := by rw [Lots.get2 _ _ two]; exact he.symm
  step with Year.deemed_spec q quote fx as ⟨o, ho⟩
  unfold Year.Same at ho
  simp only [unrealizedIn, at_owner, ← ho]
  cases o with
  | none => simp
  | some v =>
    step with Year.deemed_gain_spec v c as ⟨g, hg⟩
    simp [hg]

/-- **What an estate would gain in Canada**: `ledger::unrealized` gives each owner's gain on the two sleeves,
held to `i64`, and refuses only a holding whose worth does not fit. -/
theorem unrealized_spec {S : Type} (pair : Array (books.lots.Sleeve S) 2#usize) (quote : Array U64 2#usize) (fx : U64) :
    books.ledger.unrealized pair quote fx ⦃ r =>
      (∀ g, r = .Ok g → ∀ i, i < 2 → ∃ s b,
        unrealizedIn (pair.val[0]'(by simp)).index i (quote.val[0]'(by simp)).val fx.val = some s ∧
        unrealizedIn (pair.val[1]'(by simp)).index i (quote.val[1]'(by simp)).val fx.val = some b ∧
        g.val[i]!.val = clampV (s + b)) ∧
      ((∀ i, i < 2 → (unrealizedIn (pair.val[0]'(by simp)).index i (quote.val[0]'(by simp)).val fx.val).isSome ∧
        (unrealizedIn (pair.val[1]'(by simp)).index i (quote.val[1]'(by simp)).val fx.val).isSome) →
        ∃ g, r = .Ok g) ⦄ := by
  unfold books.ledger.unrealized books.postings.STOCK books.postings.BOND
  step with Array.index_usize_spec pair 0#usize (by simp) as ⟨s, hs⟩
  step with Array.index_usize_spec pair 1#usize (by simp) as ⟨b, hb⟩
  step with Array.index_usize_spec quote 0#usize (by simp) as ⟨p, hp⟩
  change s = pair.val[0]'(by simp) at hs
  change b = pair.val[1]'(by simp) at hb
  change p = quote.val[0]'(by simp) at hp
  rw [← hs, ← hb, ← hp]
  step with unrealized_in_spec s.index 0#usize p fx (by decide) as ⟨r0, a0, v0⟩
  cases r0 with
  | Err f =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    rw [bind_tc_ok, WP.spec_ok]
    exact ⟨fun g e => (nomatch e), fun all => (nomatch v0 (all 0 (by decide)).1)⟩
  | Ok g0 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
  step with Array.index_usize_spec quote 1#usize (by simp) as ⟨q, hq⟩
  change q = quote.val[1]'(by simp) at hq
  rw [← hq]
  step with unrealized_in_spec b.index 0#usize q fx (by decide) as ⟨r1, a1, v1⟩
  cases r1 with
  | Err f =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    rw [bind_tc_ok, WP.spec_ok]
    exact ⟨fun g e => (nomatch e), fun all => (nomatch v1 (all 0 (by decide)).2)⟩
  | Ok g1 =>
  simp only [bind_ok]
  step as ⟨x, hx⟩
  step with unrealized_in_spec s.index 1#usize p fx (by decide) as ⟨r2, a2, v2⟩
  cases r2 with
  | Err f =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    rw [bind_tc_ok, WP.spec_ok]
    exact ⟨fun g e => (nomatch e), fun all => (nomatch v2 (all 1 (by decide)).1)⟩
  | Ok g2 =>
  simp only [bind_ok]
  step with unrealized_in_spec b.index 1#usize q fx (by decide) as ⟨r3, a3, v3⟩
  cases r3 with
  | Err f =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    rw [bind_tc_ok, WP.spec_ok]
    exact ⟨fun g e => (nomatch e), fun all => (nomatch v3 (all 1 (by decide)).2)⟩
  | Ok g3 =>
  simp only [bind_ok]
  step as ⟨y, hy⟩
  step with Year.clamp_spec x as ⟨m, hm⟩
  step with Year.clamp_spec y as ⟨n, hn⟩
  refine ⟨fun g e i lt => ?_, fun _ => ⟨_, rfl⟩⟩
  obtain rfl := core.result.Result.Ok.inj e
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact ⟨_, _, a0 _ rfl, a1 _ rfl, by simp [Array.make, hm, hx]⟩
  · exact ⟨_, _, a2 _ rfl, a3 _ rfl, by simp [Array.make, hn, hy]⟩

end Merrillfront.Simulator.Ledger.Lots.Held
