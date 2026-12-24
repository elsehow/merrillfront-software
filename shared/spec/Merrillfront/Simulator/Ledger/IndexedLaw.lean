module

public import Merrillfront.Simulator.Ledger.Corr

/-!
# The forecast's assumption about future tax law: today's law, indexed

This is an assumption of the forecast, not a statute. The specification's step is told the law of its
month's tax year and assesses each year under that year's law (`Laws`, `Assess`), whatever that law is;
it does not say what the law of a later year will be. A forecast must, and the simulator assumes one
thing: **the law of tax year `y` is today's law indexed by `L_y`**, the price level of the year's first
month. The year's amounts are deflated by `L_y`, assessed under today's law, and the assessment is
indexed back by `L_y` with the ledger's rounding: the ledger's tax engine gives the year's tax in real
cents (`ledger::assess_year`), and `ledger.close` takes it as nominal cents (`Closes.nominalV`).

It is exact by construction: the simulator's assessment of a later year is this computation, so the
statement defines the law the forecast runs under rather than estimating the law that will be enacted.
It is stated once, here (`TodaysLawIndexed`); a proof of a month that assesses a year takes it as a
hypothesis about the run's inputs.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.IndexedLaw

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger

/-- **A country's assessment of a year, indexed back from real cents**: of what the ledger's tax engine
gives for the year (`tax`, in real cents), the ledger's country `k`'s tax less what it refunds and the
base of the next year's instalments, each taken as nominal cents at the year's price level `level` as
`ledger.close` takes them (`Closes.nominalV`; the base no less than nothing, as the close keeps it). The
tax is split into what is due and what is refunded, one of them nothing. None when either does not fit
the ledger's range, which the close refuses. -/
def indexedAssessment (tax : books.ledger.Tax) (level : ℕ) (k : Fin 2) : Option Assessment :=
  match Closes.nominalV (tax.due.val[k.val]!).val level,
      Closes.nominalV (UScalar.hcast .I64 (tax.base.val[k.val]!)).val level with
  | some due, some base => some ⟨due.toNat, (-due).toNat, base.toNat⟩
  | _, _ => none

/-- **The forecast's assumption about future tax law, not a statute: the law of tax year `y` is today's
law indexed by the year's price level `level`** (`L_y`). Each country's assessment of the year under the
law of the year, as the specification's engine gives it (`assessed`, the `tax` of
`assess y law h elections`), is what today's law assesses on the year's amounts deflated by `level`, as
the ledger's tax engine gives it in real cents on the state that stands for the household (`tax`), indexed
back by `level` with the ledger's rounding (`indexedAssessment`). `country k` is the ledger's country
`k`: the US, then Canada.

Exact by construction: it is how the simulator assesses a later year, so it defines the law the forecast
assumes and approximates nothing. Taken as a hypothesis by a month that assesses a year. -/
def TodaysLawIndexed {J : Type} (country : Fin 2 → J) (assessed : J → Assessment)
    (tax : books.ledger.Tax) (level : ℕ) : Prop :=
  ∀ k : Fin 2, indexedAssessment tax level k = some (assessed (country k))

/-- Under the assumption, each country's tax less what it refunds is the ledger's, indexed back. -/
theorem TodaysLawIndexed.net {J : Type} {country : Fin 2 → J} {assessed : J → Assessment}
    {tax : books.ledger.Tax} {level : ℕ} (h : TodaysLawIndexed country assessed tax level) (k : Fin 2) :
    ∃ due, Closes.nominalV (tax.due.val[k.val]!).val level = some due ∧
      ((assessed (country k)).due : ℤ) - (assessed (country k)).refund = due := by
  have hk := h k
  unfold indexedAssessment at hk
  split at hk
  · rename_i due base hd hb
    refine ⟨due, hd, ?_⟩
    rw [← Option.some.inj hk]
    simp only
    omega
  · cases hk

/-- **What a year's close recorded of the ledger's tax** `tax`, at the year's price level `level`, as
`ledger.close` records it: each country's tax, nominal (`Closes.nominalV`), less what was withheld toward
it (`left`, held to `i64` as `Year.dueP` holds it), and the base of the next year's instalments, nominal,
no less than nothing (`next`). -/
def ClosedFrom (cl : books.ledger.Closing) (tax : books.ledger.Tax) (level : ℕ) : Prop :=
  ∀ k : Fin 2, ∃ due base, Closes.nominalV (tax.due.val[k.val]!).val level = some due ∧
    Closes.nominalV (UScalar.hcast .I64 (tax.base.val[k.val]!)).val level = some base ∧
    (cl.left.val[k.val]!).val = Year.dueP due (cl.withheld.val[k.val]!).val ∧
    (cl.next.val[k.val]!).val = base.toNat

/-- **Under the assumption, a close records the year's assessment**: of a close made from the ledger's
tax (`ClosedFrom`), each country's base of the next year's instalments is the assessment's base, and,
when it fits `i64`, its tax left is the assessment's tax less its refund and what the close records
withheld. -/
theorem TodaysLawIndexed.closed {J : Type} {country : Fin 2 → J} {assessed : J → Assessment}
    {tax : books.ledger.Tax} {level : ℕ} {cl : books.ledger.Closing}
    (h : TodaysLawIndexed country assessed tax level) (hc : ClosedFrom cl tax level) (k : Fin 2) :
    (cl.next.val[k.val]!).val = (assessed (country k)).base ∧
      (-2 ^ 63 ≤ ((assessed (country k)).due : ℤ) - (assessed (country k)).refund - (cl.withheld.val[k.val]!).val →
        ((assessed (country k)).due : ℤ) - (assessed (country k)).refund - (cl.withheld.val[k.val]!).val < 2 ^ 63 →
        (cl.left.val[k.val]!).val =
          ((assessed (country k)).due : ℤ) - (assessed (country k)).refund - (cl.withheld.val[k.val]!).val) := by
  obtain ⟨due, base, hd, hb, hl, hn⟩ := hc k
  have hk := h k
  unfold indexedAssessment at hk
  rw [hd, hb] at hk
  have e := (Option.some.inj hk).symm
  rw [e]
  refine ⟨hn, fun lo' hi' => ?_⟩
  rw [hl]
  simp only [Year.dueP, clampV, lo, hi] at lo' hi' ⊢
  have e1 : ((due.toNat : ℕ) : ℤ) - ((-due).toNat : ℕ) = due := by omega
  rw [e1] at lo' hi' ⊢
  omega

/-- A residual of a failed step is an error. -/
theorem residual_err {T : Type} {res : core.result.Result Never books.postings.Fault}
    {r : core.result.Result T books.postings.Fault}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame books.postings.Fault) res = Result.ok r) : ∃ e, r = .Err e := by
  cases res with
  | Ok x => cases x
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    exact ⟨e, h.symm⟩

theorem branch_ok {T : Type} {r : core.result.Result T books.postings.Fault} {v : T}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = Result.ok (.Continue v)) : r = .Ok v := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at h ⊢
  exact h

/-- What the close records of a tax from its values, country by country. -/
theorem closedFrom_of {tax : books.ledger.Tax} {level : ℕ} {cl : books.ledger.Closing}
    {du dc l0 l1 : I64} {bu bc wu wc n0 n1 : U64} {u c b0 b1 : ℤ}
    (hd : tax.due.val = [du, dc]) (hb : tax.base.val = [bu, bc])
    (hl : cl.left.val = [l0, l1]) (hw : cl.withheld.val = [wu, wc]) (hn : cl.next.val = [n0, n1])
    (gu : Closes.nominalV du.val level = some u) (gc : Closes.nominalV dc.val level = some c)
    (g0 : Closes.nominalV (UScalar.hcast .I64 bu).val level = some b0)
    (g1 : Closes.nominalV (UScalar.hcast .I64 bc).val level = some b1)
    (el0 : l0.val = Year.dueP u wu.val) (el1 : l1.val = Year.dueP c wc.val)
    (en0 : n0.val = b0.toNat) (en1 : n1.val = b1.toNat) : ClosedFrom cl tax level := by
  intro k
  rcases k with ⟨_ | _ | _, hk⟩
  · exact ⟨u, b0, by simp [hd, gu], by simpa [hb] using g0, by simp [hl, hw, el0], by simp [hn, en0]⟩
  · exact ⟨c, b1, by simp [hd, gc], by simpa [hb] using g1, by simp [hl, hw, el1], by simp [hn, en1]⟩
  · omega

/-- The close's base of the next year's instalments: nothing below nothing. -/
theorem clip_val {x : I64} {n : U64}
    (h : (if x < 0#i64 then Result.ok 0#u64 else Result.ok (IScalar.hcast .U64 x)) = Result.ok n) :
    n.val = x.val.toNat := by
  split at h
  · rename_i hlt
    rw [← Result.ok_injective h]
    have : x.val < 0 := hlt
    simp
    omega
  · rename_i hlt
    rw [← Result.ok_injective h]
    have : ¬ x.val < 0 := hlt
    have hx : x.val < 2 ^ 63 := by scalar_tac
    simp only [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]

/-- A table of zeros, `n` rows of `m`. -/
abbrev zeros (n m : Usize) : Array (Array U64 m) n := Array.repeat n (Array.repeat m 0#u64)

/-- **What a year's close that returns records**: the year's close (`this.closed`) made from the tax
the ledger's engine returns at the year's price level (`ClosedFrom`), its withholding toward each country the
year's (`Closes.withheldV`), the rest of the tax owing as it was; the carried losses and the Canadian
tax owing the engine's; the cash as it was; the year's pay
and income figures, payout tallies, gain tallies and sale rows cleared, and the next year's price level
`level`. -/
theorem close_records {A : Type} (AI : books.ledger.Engine A) (st : books.ledger.State) (a : A)
    (c : books.ledger.Calendar) (month : Usize) (level fx : U64) (marks : Option (Array I64 2#usize)) (closed : books.ledger.Closed)
    (st' : books.ledger.State)
    (h : books.ledger.close AI st a c month level fx marks = Result.ok (core.result.Result.Ok closed, st')) :
    ∃ (tax : books.ledger.Tax) (cl : books.ledger.Closing),
      books.ledger.assess_year AI a c st month false st.tallies.gains fx = Result.ok (.Ok tax) ∧
      ClosedFrom cl tax st.tallies.level.val ∧
      Closes.withheldV (Figures.rowsOf st.annual.withheld) =
        some ((cl.withheld.val[0]!).val, (cl.withheld.val[1]!).val) ∧
      st'.owing = { st.owing with this := { st.owing.this with closed := some cl } } ∧
      (st'.tallies.banks, st'.tallies.canada_owing) = (tax.banks, tax.owing) ∧
      st'.cash = st.cash ∧ st'.who.last_closed = st.who.last_closed ∧ st'.tallies.level = level ∧ st'.tallies.payouts = zeros 2#usize 2#usize ∧
      st'.annual = ⟨zeros 2#usize 4#usize, zeros 2#usize 2#usize, zeros 2#usize 2#usize⟩ ∧
      st'.pay = ⟨zeros 2#usize 2#usize⟩ ∧ (∀ i j, Year.cell st'.tallies.gains i j = 0) ∧
      ∀ k t, Year.rowsOf st'.tallies.rows k t = [] := by
  have cleared : ∀ z, books.year.clear st.tallies.gains st.tallies.rows = Result.ok z →
      (∀ i j, Year.cell z.1 i j = 0) ∧ ∀ k t, Year.rowsOf z.2 k t = [] := by
    intro z hz
    obtain ⟨v, hv, p⟩ := Journal.ok_of_spec (Year.clear_spec st.tallies.gains st.tallies.rows)
    rw [hz] at hv
    rw [Result.ok_injective hv]
    exact p
  unfold books.ledger.close at h
  obtain ⟨rt, hrt, h⟩ := bind_returned h
  obtain ⟨cf0, hcf0, h⟩ := bind_returned h
  cases cf0 with
  | Break res =>
    obtain ⟨r1, hr1, h⟩ := bind_returned h
    obtain ⟨e, rfl⟩ := residual_err hr1
    simp at h
  | Continue tax =>
  have htax := branch_ok hcf0 ▸ hrt
  obtain ⟨w, hw, h⟩ := bind_returned h
  obtain ⟨cf, hcf, h⟩ := bind_returned h
  cases cf with
  | Break res =>
    obtain ⟨r1, hr1, h⟩ := bind_returned h
    obtain ⟨e, rfl⟩ := residual_err hr1
    simp at h
  | Continue wv =>
  have gw : Year.Got (fun w : Array U64 2#usize => (w.val[0]!.val, w.val[1]!.val)) (.Ok wv)
      (Closes.withheldV (Figures.rowsOf st.annual.withheld)) := by
    obtain ⟨v, hv, p⟩ := Journal.ok_of_spec (Closes.withheld_toward_spec st.annual)
    rw [hw] at hv
    rw [← Result.ok_injective hv, branch_ok hcf] at p
    exact p
  obtain ⟨du, dc, hd⟩ := Figures.arr2v tax.due
  obtain ⟨bu, bc, hb⟩ := Figures.arr2v tax.base
  obtain ⟨wu, wc, hwv⟩ := Figures.arr2v wv
  obtain ⟨x1, -, h⟩ := bind_returned h
  obtain ⟨x2, -, h⟩ := bind_returned h
  obtain ⟨x3, -, h⟩ := bind_returned h
  obtain ⟨x4, -, h⟩ := bind_returned h
  obtain ⟨x5, -, h⟩ := bind_returned h
  obtain ⟨x6, -, h⟩ := bind_returned h
  obtain ⟨x7, -, h⟩ := bind_returned h
  obtain ⟨cf1, -, h⟩ := bind_returned h
  cases cf1 with
  | Break res =>
    obtain ⟨r1, hr1, h⟩ := bind_returned h
    obtain ⟨e, rfl⟩ := residual_err hr1
    simp at h
  | Continue v1 =>
  obtain ⟨r2, hr2, h⟩ := bind_returned h
  obtain ⟨cf2, hcf2, h⟩ := bind_returned h
  cases cf2 with
  | Break res =>
    obtain ⟨r1, hr1, h⟩ := bind_returned h
    obtain ⟨e, rfl⟩ := residual_err hr1
    simp at h
  | Continue v2 =>
  have gl : Year.Got (fun l : Array I64 2#usize => (l.val[0]!.val, l.val[1]!.val)) (.Ok v2)
      (Closes.leftV du.val dc.val wu.val wc.val st.tallies.level.val) := by
    obtain ⟨v, hv, p⟩ := Journal.ok_of_spec (Closes.left_of_spec tax wv st.tallies.level du dc hd wu wc hwv)
    rw [hr2] at hv
    rw [← Result.ok_injective hv, branch_ok hcf2] at p
    exact p
  obtain ⟨y1, -, h⟩ := bind_returned h
  obtain ⟨y2, -, h⟩ := bind_returned h
  obtain ⟨y3, -, h⟩ := bind_returned h
  obtain ⟨y4, -, h⟩ := bind_returned h
  obtain ⟨y5, -, h⟩ := bind_returned h
  obtain ⟨y6, -, h⟩ := bind_returned h
  obtain ⟨y7, -, h⟩ := bind_returned h
  obtain ⟨cf3, -, h⟩ := bind_returned h
  cases cf3 with
  | Break res =>
    obtain ⟨r1, hr1, h⟩ := bind_returned h
    obtain ⟨e, rfl⟩ := residual_err hr1
    simp at h
  | Continue v3 =>
  obtain ⟨i11, hi11, h⟩ := bind_returned h
  obtain ⟨i12, hi12, h⟩ := bind_returned h
  obtain ⟨r4, hr4, h⟩ := bind_returned h
  obtain ⟨cf4, hcf4, h⟩ := bind_returned h
  cases cf4 with
  | Break res =>
    obtain ⟨r1, hr1, h⟩ := bind_returned h
    obtain ⟨e, rfl⟩ := residual_err hr1
    simp at h
  | Continue v4 =>
  obtain ⟨i13, hi13, h⟩ := bind_returned h
  obtain ⟨i14, hi14, h⟩ := bind_returned h
  obtain ⟨r5, hr5, h⟩ := bind_returned h
  obtain ⟨cf5, hcf5, h⟩ := bind_returned h
  cases cf5 with
  | Break res =>
    obtain ⟨r1, hr1, h⟩ := bind_returned h
    obtain ⟨e, rfl⟩ := residual_err hr1
    simp at h
  | Continue v5 =>
  have e0 : i11 = bu := by
    rw [Closes.us_eq, Figures.ix0 _ hb] at hi11; exact (Result.ok_injective hi11).symm
  have e1 : i13 = bc := by
    rw [Closes.canada_eq, Figures.ix1 _ hb] at hi13; exact (Result.ok_injective hi13).symm
  have e2 : i12 = UScalar.hcast .I64 bu := by
    rw [← e0]; exact (Result.ok_injective hi12).symm
  have e3 : i14 = UScalar.hcast .I64 bc := by
    rw [← e1]; exact (Result.ok_injective hi14).symm
  have g4 : Closes.nominalV (UScalar.hcast .I64 bu).val st.tallies.level.val = some v4.val := by
    obtain ⟨v, hv, p⟩ := Journal.ok_of_spec (Closes.nominal_spec i12 st.tallies.level)
    rw [hr4] at hv
    rw [← Result.ok_injective hv, branch_ok hcf4, e2] at p
    exact Year.got_ok p
  have g5 : Closes.nominalV (UScalar.hcast .I64 bc).val st.tallies.level.val = some v5.val := by
    obtain ⟨v, hv, p⟩ := Journal.ok_of_spec (Closes.nominal_spec i14 st.tallies.level)
    rw [hr5] at hv
    rw [← Result.ok_injective hv, branch_ok hcf5, e3] at p
    exact Year.got_ok p
  have gw' := Year.got_ok gw
  have gl' := Year.got_ok gl
  obtain ⟨l0, l1, hl⟩ := Figures.arr2v v2
  unfold Closes.leftV at gl'
  split at gl'
  case h_2 => cases gl'
  rename_i u c gu gc
  have el := Option.some.inj gl'
  simp only [hl, Prod.mk.injEq] at el
  cases marks with
  | none =>
    obtain ⟨i15, hi15, h⟩ := bind_returned h
    obtain ⟨i16, hi16, h⟩ := bind_returned h
    obtain ⟨i17, hi17, h⟩ := bind_returned h
    obtain ⟨i18, hi18, h⟩ := bind_returned h
    obtain ⟨z1, hz1, h⟩ := bind_returned h
    obtain ⟨z2, -, h⟩ := bind_returned h
    rw [Closes.us_eq, Figures.ix0 _ rfl] at hi15
    rw [Closes.canada_eq, Figures.ix1 _ rfl] at hi17
    rw [← Result.ok_injective hi15] at hi16
    rw [← Result.ok_injective hi17] at hi18
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine ⟨tax, _, htax, closedFrom_of hd hb hl hwv rfl gu gc g4 g5 el.1.symm el.2.symm (clip_val hi16)
      (clip_val hi18), gw', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cleared z1 hz1⟩
  | some mk =>
    obtain ⟨m1, -, h⟩ := bind_returned h
    obtain ⟨m2, -, h⟩ := bind_returned h
    obtain ⟨m3, -, h⟩ := bind_returned h
    obtain ⟨m4, -, h⟩ := bind_returned h
    obtain ⟨m5, -, h⟩ := bind_returned h
    obtain ⟨cfd, -, h⟩ := bind_returned h
    cases cfd with
    | Break res =>
      obtain ⟨r1, hr1, h⟩ := bind_returned h
      obtain ⟨e, rfl⟩ := residual_err hr1
      simp at h
    | Continue dying =>
    obtain ⟨m6, -, h⟩ := bind_returned h
    obtain ⟨cf6, -, h⟩ := bind_returned h
    cases cf6 with
    | Break res =>
      obtain ⟨r1, hr1, h⟩ := bind_returned h
      obtain ⟨e, rfl⟩ := residual_err hr1
      simp at h
    | Continue v6 =>
    obtain ⟨n1, -, h⟩ := bind_returned h
    obtain ⟨n2, -, h⟩ := bind_returned h
    obtain ⟨n3, -, h⟩ := bind_returned h
    obtain ⟨n4, -, h⟩ := bind_returned h
    obtain ⟨n5, -, h⟩ := bind_returned h
    obtain ⟨n6, -, h⟩ := bind_returned h
    obtain ⟨n7, -, h⟩ := bind_returned h
    obtain ⟨n8, -, h⟩ := bind_returned h
    obtain ⟨n9, -, h⟩ := bind_returned h
    obtain ⟨n10, -, h⟩ := bind_returned h
    obtain ⟨n11, -, h⟩ := bind_returned h
    obtain ⟨n12, -, h⟩ := bind_returned h
    obtain ⟨i28, hi28, h⟩ := bind_returned h
    obtain ⟨i29, hi29, h⟩ := bind_returned h
    obtain ⟨i30, hi30, h⟩ := bind_returned h
    obtain ⟨i31, hi31, h⟩ := bind_returned h
    obtain ⟨z1, hz1, h⟩ := bind_returned h
    obtain ⟨z2, -, h⟩ := bind_returned h
    rw [Closes.us_eq, Figures.ix0 _ rfl] at hi28
    rw [Closes.canada_eq, Figures.ix1 _ rfl] at hi30
    rw [← Result.ok_injective hi28] at hi29
    rw [← Result.ok_injective hi30] at hi31
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine ⟨tax, _, htax, closedFrom_of hd hb hl hwv rfl gu gc g4 g5 el.1.symm el.2.symm (clip_val hi29)
      (clip_val hi31), gw', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cleared z1 hz1⟩

end Merrillfront.Simulator.Ledger.IndexedLaw
