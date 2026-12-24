module

public import Merrillfront.Simulator.Ledger.TieExamples
public import Merrillfront.Simulator.Ledger.TieDeathLaw
public import Merrillfront.Simulator.Ledger.LotsHeld

/-!
# Both owners die in the run's last month

May 2028, the opening month of `TieExamples` and the run's last: Ada's pay and the flexible spending
of May, and on May 20 Ben dies and then Ada, the household's heirs being their children as
`TieExamples.house` names them. The taxable account holds no share, so neither death realizes
anything; the RRSP's block is Ada's and sheltered by both countries. Ben's death, with Ada surviving
him, is told as `TieAny.Spouses` asks (`TieDied.DeathAt`); Ada's, the last, as `TieAny.PassesLast` asks
(`TieDied.DeathGain`). The ledger's side is the real lots of `TieExamples`, each sleeve opened by
`lots::open` and holding nothing, which each passing leaves holding nothing (`EmptySleeve`). So the
month is told as `Case.ForLastDied` asks (`last_for`), and the ledger's last month runs to a state whose
bill and cash are the specification's ending for that household (`last_ran`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieExamples

open Merrillfront Merrillfront.Law Merrillfront.Cast Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.TieState
  Merrillfront.Simulator.Ledger.TieMonth Merrillfront.Simulator.Ledger.TieAny
  Merrillfront.Simulator.Ledger.Lots Merrillfront.HouseholdExamples Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

/-! ## 1. Sleeves that hold nothing -/

/-- Two books a real shard stands for have as many slots in each holding. -/
theorem rep_len {raw : books.Books} {b b' : RustSpecBooks 2 Acct} (h : Represents 2 raw b)
    (h' : Represents 2 raw b') (a : Acct) : (b.holdings.lots a).length = (b'.holdings.lots a).length := by
  by_cases ha : raw.accounts.val.length ≤ a.val
  · rw [(h.1 a ha).2, (h'.1 a ha).2]
  · have lt : a.val < raw.accounts.val.length := by omega
    have hu : a.val < Usize.max + 1 := a.isLt
    have fits : a.val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    let u : Usize := Usize.ofNatCore a.val fits
    have uv : u.val = a.val := by simp [u]
    have ua : Acct.of u = a := Fin.ext (by simp [Acct.of, uv])
    have got : raw.accounts.val[u.val]? = some raw.accounts.val[a.val] := by
      rw [uv]; exact List.getElem?_eq_getElem lt
    have r := (h.2.1 u _ got).2.2.2.2
    have r' := (h'.2.1 u _ got).2.2.2.2
    rw [ua] at r r'
    rw [← r.length_eq, ← r'.length_eq]

/-- Books with no slot in any holding hold no entry in any record. -/
theorem get_none_of_empty {b : RustSpecBooks 2 Acct} (e : ∀ a, b.holdings.lots a = []) (j : Fin 2) (m : ℕ)
    (k : Key Acct ℕ) : (b.records j m).get k = none := by
  have ag := b.agrees j m k
  have z : b.holdings.sharesUnder (b.pools j) m k = 0 := by
    simp [Holdings.sharesUnder, Holdings.sum, e, Holdings.slotsSum]
  rw [z] at ag
  cases g : (b.records j m).get k with
  | none => rfl
  | some l =>
    simp only [Record.sharesAt, g, sharesIn, Option.elim] at ag
    exact absurd ag (Nat.pos_iff_ne_zero.mp l.held)

/-- **A sleeve that holds nothing**: every set of books its shards stand for has no slot in any holding
of any shard. -/
def EmptySleeve (sl : Sleeve) : Prop :=
  ∀ bs : ℕ → RustSpecBooks 2 Acct, LotsInv sl.index sl.shards bs → ∀ i, i < sl.shards.length →
    ∀ a, (bs i).holdings.lots a = []

/-- In a sleeve that holds nothing, no owner holds any of a cached pool. -/
theorem cacheQ_empty {sl : Sleeve} (E : EmptySleeve sl) {bs : ℕ → RustSpecBooks 2 Acct}
    (inv : LotsInv sl.index sl.shards bs) (p o : ℕ) (hp : p < sl.index.pools.val.length) (ho : o < 2) :
    cacheQ sl.index p o = 0 ∧ cacheC sl.index p o = 0 := by
  have e := get_none_of_empty (E bs inv _ (inv.routed p hp)) 1 o (.pool p)
  have c := inv.cache.entries p o hp ho
  simp only [poolEntry, e, sharesIn, basisIn, Option.elim] at c
  exact ⟨c.1, c.2⟩

/-- **The passing of a sleeve that holds nothing is in range**, whoever dies, at any quote. -/
theorem fits_empty {sl : Sleeve} (E : EmptySleeve sl) {bs : ℕ → RustSpecBooks 2 Acct}
    (inv : LotsInv sl.index sl.shards bs) {died : ℕ} (hd : died < 2) (quote fx : ℕ) :
    PassFits sl.index sl.shards.length bs died quote fx := by
  have zero : ∀ i, i < sl.shards.length → ∀ (j : Fin 2) m k, ((bs i).records j m).get k = none :=
    fun i hi => get_none_of_empty (E bs inv i hi)
  have units : ∀ o, o < 2 → (sl.index.totals.val[o]!).1.val = 0 := by
    intro o ho
    rw [totals_units inv o ho]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [unitsIn, Holdings.sum, E bs inv i i.isLt, Holdings.slotsSum]
  have cost : ∀ o, o < 2 → (sl.index.totals.val[o]!).2.val = 0 := by
    intro o ho
    rw [inv.cache.cost o ho]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [poolEntry, zero _ (inv.routed p p.isLt), basisIn]
  have wz : lotsWorth 0 quote = 0 := by simp [lotsWorth, worthV, ratioV, nearest, perCent, top]
  refine ⟨?_, fun i hi key => ?_, ?_, fun i hi key => ?_, fun i hi => ?_⟩
  · rw [units 0 (by decide), units 1 (by decide)]; simp [passBound]
  · simp [zero i hi, sharesIn, basisIn, passBound]
  · rw [cost 0 (by decide), cost 1 (by decide)]
    have : ∑ p ∈ Finset.range sl.index.pools.val.length, deemedAt sl.index died quote fx p = 0 :=
      Finset.sum_eq_zero fun p hp => by
        simp [deemedAt, (cacheQ_empty E inv p died (Finset.mem_range.mp hp) hd).1]
    rw [this]; simp [passBound]
  · simp [zero i hi, sharesIn, wz, passBound]
  · simp only [E bs inv i hi, List.length_nil, Finset.sum_const_zero]; scalar_tac

/-- **A passing of a sleeve that holds nothing realizes nothing and leaves every sleeve holding
nothing**, the rate and the steps as they were, the lots still standing for books. -/
theorem empty_pass {lots lots' : Inheriting} {bs : Fin 2 → ℕ → RustSpecBooks 2 Acct} (st : lots.Stand bs)
    (E : ∀ k, EmptySleeve (lots.sleeves k)) {sleeve died : Usize} (hs : sleeve.val < 2) (hd : died.val < 2)
    {deemed : Bool} {quote : U64} {gain : I64}
    (h : inheritingPass lots sleeve died deemed quote = Result.ok (gain, lots')) :
    gain.val = 0 ∧ (∀ k, EmptySleeve (lots'.sleeves k)) ∧ lots'.fx = lots.fx ∧ lots'.steps = lots.steps ∧
      ∃ bs' : Fin 2 → ℕ → RustSpecBooks 2 Acct, lots'.Stand bs' := by
  have fits := fits_empty (E ⟨sleeve.val, hs⟩) (st ⟨sleeve.val, hs⟩) hd quote.val lots.fx.val
  obtain ⟨out, hout, bm, e, k, w, other, li, -, -, hfx, hlen, -, -, passed, hsteps, -⟩ :=
    spec_ok_val (inheritingPass_spec lots bs st sleeve died hs hd deemed quote fits)
  rw [h] at hout
  cases Result.ok_injective hout
  have hg := inheritingPass_gain lots bs st sleeve died hs hd deemed quote fits h
  have none_bs : ∀ i, i < (lots.sleeves ⟨sleeve.val, hs⟩).shards.length → ∀ a,
      (bm i).holdings.lots a = [] := by
    intro i hi a
    refine List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ?_)
    refine List.getElem?_eq_none_iff.mp ?_
    rw [passed.lots i hi a 0, E _ (bs ⟨sleeve.val, hs⟩) (st _) i hi a]
    rfl
  refine ⟨?_, fun k => ?_, hfx, hsteps, Function.update bs ⟨sleeve.val, hs⟩ bm, fun k => ?_⟩
  · rw [hg]
    split
    · refine Finset.sum_eq_zero fun p hp => ?_
      simp [deemDelta, (cacheQ_empty (E _) (st _) p died.val (Finset.mem_range.mp hp) hd).1]
    · rfl
  · by_cases hk : k = ⟨sleeve.val, hs⟩
    · subst hk
      intro bs' inv' i hi a
      have hi' : i < (lots.sleeves ⟨sleeve.val, hs⟩).shards.length := by rw [← hlen]; exact hi
      have hraw : (gain, lots').2.sleeves ⟨sleeve.val, hs⟩ |>.shards.val[i]? =
          some ((gain, lots').2.sleeves ⟨sleeve.val, hs⟩ |>.shards.val[i]) :=
        List.getElem?_eq_getElem hi
      have l := rep_len (inv'.shard i _ hraw).represents (w.1 i _ hraw).represents a
      rw [none_bs i hi' a, List.length_nil] at l
      exact List.eq_nil_of_length_eq_zero l
    · rw [other k hk]; exact E k
  · by_cases hk : k = ⟨sleeve.val, hs⟩
    · subst hk; simpa using li
    · rw [Function.update_of_ne hk, other k hk]; exact st k

/-! ## 2. The month's phases on lots that hold nothing -/

/-- A settlement leaves the real lots, whatever it returns. -/
theorem settle_keeps_lots {J P Sec W : Type} {N : ℕ} {L S Level Spending Market Paid Receipt E A : Type}
    [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {M : Spec J P Sec W N L}
    (I : books.postings.Lots L) (BI : books.ledger.Bequest L) (AI : books.ledger.Engine A)
    (C : Conv M S Level Spending Market Paid Receipt E A) {s s' : MState M S} {m : Usize} {lv : Level}
    {sp : Spending} {mk : Market} {r : core.result.Result Receipt E}
    (hs : monthly.scheduled.settlement.settle (modelBook I BI AI C) s m lv sp mk = Result.ok (r, s')) :
    s'.lots = s.lots := by
  unfold monthly.scheduled.settlement.settle at hs
  obtain ⟨b1, h1, hs⟩ := bind_returned hs
  obtain ⟨b2, h2, hs⟩ := bind_returned hs
  obtain ⟨⟨r3, b3⟩, h3, hs⟩ := bind_returned hs
  obtain ⟨cf, -, hs⟩ := bind_returned hs
  have l3 : b3.lots = s.lots := by
    rw [TieDeathMonth.pay_keeps_lots I BI AI C b2 b3 m sp r3 h3,
      (TieDeathMonth.record_income_keeps I BI AI C b1 b2 lv sp h2).1,
      (TieDeathMonth.record_wages_keeps I BI AI C s b1 m lv sp h1).1]
  split at hs
  · obtain ⟨b4, h4, hs⟩ := bind_returned hs
    obtain ⟨t, -, hs⟩ := bind_returned hs
    cases (Prod.mk.inj (Result.ok_injective hs)).2
    rw [TieDeathMonth.grow_keeps_lots I BI AI C b3 _ sp mk h4, l3]
  · obtain ⟨r1, -, hs⟩ := bind_returned hs
    cases (Prod.mk.inj (Result.ok_injective hs)).2
    exact l3

/-- **A death on lots that hold nothing**: both sleeves' passings return and realize nothing, and the
state after it holds nothing in its lots, at the same rate and steps, its gain tallies as before but the
decedent's Canadian cell, held to the range. -/
theorem death_empty (s s1 : MState spec Unit) (E : ∀ k, EmptySleeve (s.lots.sleeves k)) (da : DeathArgs)
    (ev : books.ledger.Death) (hev : da.death = some ev) (hd : ev.decedent.val < 2) {q0 q1 : U64}
    (hq : da.quote.val = [q0, q1]) (h : deathPhase Lots.inheritingBI s da = Result.ok s1) :
    (∀ k, EmptySleeve (s1.lots.sleeves k)) ∧ s1.lots.fx = s.lots.fx ∧ s1.lots.steps = s.lots.steps ∧
      ∀ i j, Year.cell s1.g.tallies.gains i j = if i = ev.decedent.val ∧ j = 2 then
        clampV (clampV (Year.cell s.g.tallies.gains ev.decedent.val 2)) else Year.cell s.g.tallies.gains i j := by
  obtain ⟨bs, st, -⟩ := s.inv
  have z : (⟨(0#usize).val, by decide⟩ : Fin 2) = 0 := rfl
  obtain ⟨⟨g0, l1⟩, h0, -⟩ := spec_ok_val (inheritingPass_spec s.lots bs st 0#usize ev.decedent (by decide) hd
    ev.deemed q0 (fits_empty (E _) (st _) hd _ _))
  obtain ⟨z0, E1, fx1, st1, bs1, sb1⟩ := empty_pass st E (by decide) hd h0
  obtain ⟨⟨g1, l2⟩, h1, -⟩ := spec_ok_val (inheritingPass_spec l1 bs1 sb1 1#usize ev.decedent (by decide) hd
    ev.deemed q1 (fits_empty (E1 _) (sb1 _) hd _ _))
  obtain ⟨z1, E2, fx2, st2, -⟩ := empty_pass sb1 E1 (by decide) hd h1
  unfold deathPhase at h
  obtain ⟨out, hp, hf⟩ := bind_returned h
  rw [hev] at hp
  obtain ⟨out', hp', post⟩ := spec_ok_val (Closes.ledger_pass_death_spec Lots.inheritingBI s.g.who
    s.g.tallies.gains s.lots da.month ev da.quote hd q0 q1 hq g0 g1 l1 l2 h0 h1)
  rw [hp] at hp'
  cases Result.ok_injective hp'
  obtain ⟨-, -, -, -, hl, hc⟩ := post
  obtain ⟨-, p, -, hg, hls, -⟩ := finish_spec hf
  refine ⟨by rw [hls, hl]; exact E2, by rw [hls, hl, fx2, fx1], by rw [hls, hl, st2, st1], fun i j => ?_⟩
  rw [hg]
  show Year.cell out.2.1 i j = _
  rw [hc i j, z0, z1]
  simp

/-! ## 3. The month: May 2028, Ben's death and then Ada's

The opening month of `TieExamples` (`may`), told as May is, with the two deaths on May 20 at a quote of
nothing, and Canada counting a cent at the lots' rate. -/

/-- Ben dies on May 20, 2028. -/
def benDies : LifeEvent Person Status := ⟨.ben, Date.mk 2028 5 20, .died, by decide⟩

/-- Ada dies the same day, after him. -/
def adaDies : LifeEvent Person Status := ⟨.ada, Date.mk 2028 5 20, .died, by decide⟩

/-- How many cents of each country's currency a cent of the household's cash fetches: one in the US; in
Canada the lots' rate (`lotsAt`'s, a millionth of the ledger's scale). -/
def lastExchange : Date → (j : Country) → Quote (Currency := Option Country) none (some j)
  | _, .us => ⟨1, 1, by decide, by decide⟩
  | _, .canada => ⟨rate, 1_000_000, by simp [rate], by decide⟩

/-- What comes from outside in the last month: May's pay, the two deaths, and the exchange. -/
def lastOut : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item :=
  { quote := fun _ _ => 0, exchange := lastExchange, events := [benDies, adaDies], pays := [mayPay] }

/-- The shell's quote at the deaths: nothing, in each sleeve. -/
def deathQuote : Array U64 2#usize := Array.make 2#usize [0#u64, 0#u64]

/-- Ben's death as the shell passes it: the ledger's second owner, Ada surviving him, no deemed sale. -/
def benDeath : DeathArgs := ⟨0#usize, some ⟨1#usize, false⟩, deathQuote, 1_000_000#u64, Array.repeat 3#usize none⟩

/-- Ada's death as the shell passes it: the ledger's first owner, no spouse surviving her, a deemed sale. -/
def adaDeath : DeathArgs := ⟨0#usize, some ⟨0#usize, true⟩, deathQuote, 1_000_000#u64, Array.repeat 3#usize none⟩

/-- The shell in the last month: May's, passing the two deaths. -/
def lastConv : Conv spec Unit Unit Unit Unit Unit Unit Unit Unit :=
  { mayConv with death := fun _ _ _ => Result.ok [benDeath, adaDeath] }

/-- What the last month is told, on the two sides. -/
def lastArgs : Args Country Person ℕ Wrapper Status Rates 2 Item Unit Unit Unit :=
  { mayArgs with o := lastOut }

/-- The last month is quiet on the ledger's side until the deaths. -/
def lastCase (I : books.postings.Lots Lots.Inheriting) :
    Case I reading pool lastConv mayState (house 300_00 0) lastArgs :=
  .quiet 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx mayPa rfl

/-- Nothing falls due in the month. -/
theorem last_dues : freshDues zeroAssess may (StepExamples.law may.taxYear) (StepExamples.law may.taxYear.before)
    (house 300_00 0) mayAction lastArgs.noEvents = [] := by
  decide +kernel

/-- **The pay and the payment in the last month correspond**, as in May. -/
theorem last_income (I : books.postings.Lots Lots.Inheriting) :
    IncomeIn I Lots.inheritingBI zeroEngine lastConv { mayState with shell := () } 0#usize () () person
      may.taxYear zeroReadings (house 300_00 0)
      (freshDues zeroAssess may (StepExamples.law may.taxYear) (StepExamples.law may.taxYear.before)
        (house 300_00 0) mayAction lastArgs.noEvents)
      lastArgs.noEvents.pays [] StepExamples.plans mayAction.funding mayAction.refundTo
      ((house 300_00 0).plan.essentials may) mayAction.flexible 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx mayPa := by
  rw [last_dues]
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
      owner0 := ?_
      owner1 := ?_
      withheld := ?_
      fits := ?_
      quiet := fun _ _ => received_zero _ _ _ }
  · simp [PayCash.PayCashPre, mayState, state, ghost, mayPa]
  · decide
  · decide
  · decide
  · intro j; fin_cases j <;> decide
  · simp [PayCash.cashIn, PayCash.payOrder, mayState, state, ghost, mayPa, cashAt, account, top]
  · intro _; simp [cashAt, mayState, state, ghost, mayPa, account, house, mayAction, top]
  · decide
  · decide
  · exact noOwner _ _ _
  · exact noOwner _ _ _
  · intro k
    fin_cases k <;> simp [withheld_zero, Year.credit, Figures.wv, noFacts, Figures.rowsOf, part_zero, sumV, top]
  · exact noFits _ _ _

/-- The growth of nothing, as in May. -/
theorem last_grows (s : MState spec Unit) (Y : TaxYear) (g : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit) :
    GrowIn lastConv s () () person Y zeroReadings g [] [] where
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
    simp [Year.fineOf, Year.mulP, top] at hV hV1 hV2
    subst hV hV1 hV2
    have e0 := d0.1; have e1 := d1.1; have e2 := d2.1
    simp only [zeroReadings, received_zero]
    fin_cases i <;> fin_cases k <;> simp <;> omega
  no_pay _ _ := paid_zero _ _ _
  no_leave _ _ := paid_zero _ _ _
  no_benefit _ _ := paid_zero _ _ _
  no_withheld _ _ := withheld_zero _ _ _ _

/-- **The last month's settlement is told as May's**: its inputs (`MonthIn`), without its life events. -/
theorem last_in (I : books.postings.Lots Lots.Inheriting) :
    (lastCase I).In I reading pool zeroEngine lastConv person zeroReadings StepExamples.plans identical
      zeroAssess mayAction := by
  show MonthIn I Lots.inheritingBI zeroEngine lastConv { mayState with shell := () } 0#usize () () ()
    person may.taxYear zeroReadings StepExamples.plans zeroAssess may (StepExamples.law may.taxYear)
    (StepExamples.law may.taxYear.before) (house 300_00 0) mayAction lastArgs.noEvents 0#u64 0#u64 0#u64 0#u64
    noFacts noFacts fx mayPa
  refine
    { no_events := rfl
      year_two := by decide
      calendar := by decide
      countries := by decide
      paying := ?_
      replacing := ?_
      read_withheld := ?_
      pays_year := ?_
      payouts_year := ?_
      dues_fit := ?_
      bill_fits := ?_
      on_account_fit := ?_
      left_fits := fun h => absurd h (by decide)
      fits_jan := fun h => absurd h (by decide)
      no_sells := rfl
      no_buys := rfl
      no_transfers := rfl
      no_fee := rfl
      no_contributions := rfl
      no_withdrawals := rfl
      ordered := rfl
      pays_early := ?_
      payouts_late := ?_
      income := last_income I
      growth := fun _ _ _ s3 _ _ _ => last_grows s3 _ _ }
  · intro k; exact ⟨(law_paying _ (by decide) k).1, (law_paying _ (by decide) k).1⟩
  · intro k; exact (law_paying _ (by decide) k).2
  · intro k; simp [withheld_zero, house, lastArgs, Args.noEvents, lastOut, mayPay, Pay.withholdings, Withheld.toward]
  · simp [lastArgs, Args.noEvents, lastOut, mayPay]; decide
  · simp [lastArgs, Args.noEvents, lastOut]
  · rw [last_dues]; decide
  · rw [last_dues]; decide
  · intro k; rw [last_dues]; simp [house, TaxDue.onAccount]
  · intro p hp
    simp only [lastArgs, Args.noEvents, lastOut, List.mem_singleton] at hp
    subst hp
    decide
  · simp [lastArgs, Args.noEvents, lastOut]

/-! ## 4. The two deaths -/

/-- The opened lots hold nothing. -/
theorem empty_open (day : U64) (k : Fin 2) : EmptySleeve ((lotsAt day).sleeves k) := by
  obtain ⟨o, ho, post⟩ := Journal.ok_of_spec (open_spec 1#usize 0#usize units)
  rw [open_eq] at ho
  obtain rfl := Result.ok_injective ho
  obtain ⟨b, ok, none, -⟩ := post raw count index rfl
  rw [lotsAt_sleeves]
  intro bs inv i hi a
  have hraw : shards.val[i]? = some raw := by
    have hi' : i < (List.replicate count.val raw).length := by simpa [lotsAt, shards] using hi
    simp [shards, show i < count.val by simpa using hi']
  have l := rep_len (inv.shard i raw hraw).represents ok.represents a
  rw [none a, List.length_nil] at l
  exact List.eq_nil_of_length_eq_zero l

/-- **The ledger ends May 2028 with Ben's death** (`Lots.Held.end_month_spec`), from any state, on the
opening's lots: every fact asked of the death holds, and Ben is written dead in the month. -/
theorem ben_ends (st : books.ledger.State) : ∃ who gains lots, who.died = st.who.died.set 1#usize (some 0#usize) ∧
    books.ledger.end_month inheritBook poolBook st (lotsAt 0#u64)
      ⟨24340#u64, Array.repeat 2#usize ⟨1980#u128, 3#u128, 2#u128⟩⟩ 0#usize (some (1#usize, false)) deathQuote
      1_000_000#u64 ⦃ out => out = (.Ok (), { st with who := who, tallies := { st.tallies with gains := gains } },
        lots) ⦄ := by
  obtain ⟨day, hday, reads⟩ := spec_ok_val (RealEngine.day_of_spec
    ⟨24340#u64, Array.repeat 2#usize ⟨1980#u128, 3#u128, 2#u128⟩⟩ 0#usize)
  obtain ⟨_, stepped, steps, -, rfl, -⟩ := spec_ok_val (Lots.Held.steps_at_spec (lotsAt 0#u64).titles 1#usize
    (by decide) (st.who.died.val[1 - (1#usize).val]!).isSome
    (fun t ht => by
      obtain rfl : t = ⟨units.val[0]!, false⟩ := List.eq_of_mem_replicate (n := 3) ht
      simp [units, ones, Array.make, books.ledger.WHOLE]) day.year day.month _ reads.1.symm reads.2.1.symm rfl
    (by decide) (by simp [RealEngine.dayOf, U32.max, U32.numBits]))
  obtain ⟨bs, sb, -⟩ := mayState.inv
  let lots : Lots.Inheriting := { lotsAt 0#u64 with fx := 1_000_000#u64, steps := steps }
  have sb : lots.Stand bs := sb
  have E : ∀ k, EmptySleeve (lots.sleeves k) := empty_open 0#u64
  let ev : books.ledger.Death := ⟨1#usize, (st.who.died.val[1 - (1#usize).val]!).isSome || false⟩
  obtain ⟨⟨g0, l1⟩, h0, -⟩ := spec_ok_val (inheritingPass_spec lots bs sb 0#usize 1#usize (by decide) (by decide)
    ev.deemed 0#u64 (fits_empty (E _) (sb _) (by decide) _ _))
  obtain ⟨-, E1, -, -, bs1, sb1⟩ := empty_pass sb E (by decide) (by decide) h0
  obtain ⟨⟨g1, l2⟩, h1, -⟩ := spec_ok_val (inheritingPass_spec l1 bs1 sb1 1#usize 1#usize (by decide) (by decide)
    ev.deemed 0#u64 (fits_empty (E1 _) (sb1 _) (by decide) _ _))
  obtain ⟨⟨who, gains, lots'⟩, passed, -, -, died, -⟩ := spec_ok_val (Closes.ledger_pass_death_spec
    Lots.inheritingBI st.who st.tallies.gains lots 0#usize ev deathQuote (show 1 < 2 by decide) 0#u64 0#u64 rfl g0 g1 l1 l2 h0 h1)
  exact ⟨who, gains, lots', died, Lots.Held.end_month_spec st (lotsAt 0#u64) _ 0#usize 1#usize (by decide) false
    deathQuote 1_000_000#u64 hday stepped passed⟩

/-- **A death on lots that hold nothing is in range**, whoever of the two owners dies. -/
theorem pre_empty (s : MState spec Unit) (E : ∀ k, EmptySleeve (s.lots.sleeves k)) (da : DeathArgs)
    (hd : ∀ ev, da.death = some ev → ev.decedent.val < 2) : DeathPre Lots.inheritingBI spec s da := by
  intro ev hev
  have d := hd ev hev
  obtain ⟨bs, st, -⟩ := s.inv
  refine ⟨d, fun q0 q1 _ => ⟨fun bs' st' _ => fits_empty (E _) (st' _) d _ _, fun g0 l1 h0 => ?_⟩⟩
  obtain ⟨-, E1, -⟩ := empty_pass (sleeve := 0#usize) st E (by decide) d h0
  exact fun bs' st' _ => fits_empty (E1 _) (st' _) d _ _

/-- **A death on lots that hold nothing realizes nothing**: the decedent's Canadian gain cell stays as it
was, nothing being added to it. -/
theorem fits_cells (s : MState spec Unit) (E : ∀ k, EmptySleeve (s.lots.sleeves k)) (ev : books.ledger.Death)
    (hd : ev.decedent.val < 2) (dead : ℕ) (hc : Year.cell s.g.tallies.gains dead 2 = 0) :
    ∀ (q0 q1 : U64) (g0 g1 : I64) (l1 l2 : Lots.Inheriting), deathQuote.val = [q0, q1] →
      Lots.inheritingBI.pass s.lots 0#usize ev.decedent ev.deemed q0 = Result.ok (g0, l1) →
      Lots.inheritingBI.pass l1 1#usize ev.decedent ev.deemed q1 = Result.ok (g1, l2) →
      |Year.cell s.g.tallies.gains dead 2 + g0.val| ≤ Merrillfront.Simulator.Ledger.hi ∧
        |Year.cell s.g.tallies.gains dead 2 + g0.val + g1.val| ≤ Merrillfront.Simulator.Ledger.hi := by
  intro q0 q1 g0 g1 l1 l2 _ h0 h1
  obtain ⟨bs, st, -⟩ := s.inv
  obtain ⟨z0, E1, -, -, bs1, st1⟩ := empty_pass (sleeve := 0#usize) st E (by decide) hd h0
  obtain ⟨z1, -⟩ := empty_pass (sleeve := 1#usize) st1 E1 (by decide) hd h1
  rw [hc, z0, z1]
  simp [Merrillfront.Simulator.Ledger.hi]

/-- The month's trade and settlement leave the opening's lots and gain tallies. -/
theorem last_settled (I : books.postings.Lots Lots.Inheriting) {s3 s4 : MState spec Unit}
    {r : core.result.Result Unit Unit}
    (ht : tradePhase I lastConv mayState 0#usize () () () =
      Result.ok (core.result.Result.Ok (), s3))
    (hs : monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI zeroEngine lastConv) s3 0#usize
      () () () = Result.ok (r, s4)) :
    s4.lots = lotsAt 0#u64 ∧ s4.g.tallies.gains = mayState.g.tallies.gains := by
  obtain rfl : s3 = { mayState with shell := () } := ((Prod.mk.inj (Result.ok_injective ht)).2).symm
  exact ⟨settle_keeps_lots I Lots.inheritingBI zeroEngine lastConv hs,
    congrArg (·.2.1) (TieRows.settle_rows I Lots.inheritingBI zeroEngine lastConv _ s4 0#usize () () () r hs)⟩

/-- The household the month gives of the life events `es` before a death. -/
abbrev lastBefore (es : List (LifeEvent Person Status)) : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  (Merrillfront.step StepExamples.plans identical zeroAssess may (StepExamples.law may.taxYear)
    (StepExamples.law may.taxYear.before) (house 300_00 0) mayAction { lastOut with events := es }).1

/-- The household at the month's end. -/
abbrev lastEnded : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  (Merrillfront.step StepExamples.plans identical zeroAssess may (StepExamples.law may.taxYear)
    (StepExamples.law may.taxYear.before) (house 300_00 0) mayAction lastOut).1

/-- **Canada rolls Ben's share over to Ada**, his spouse surviving him, and deems no sale. -/
theorem ben_deemed : (false = true) ↔ ((StepExamples.law may.taxYear .canada).shelters
    ((lastBefore []).books.holdings.wrapper reading.taxable) = false ∧
    (StepExamples.law may.taxYear .canada).passing
      ((lastBefore []).factsAt (reading.person 1) (StepExamples.law may.taxYear .canada).moment) (reading.person 1)
      ((lastBefore []).successorsAt ((lastBefore []).death (reading.person 1))) reading.taxable = .deemSale) := by
  decide +kernel

/-- **Canada deems Ada's share sold**, no spouse surviving her. -/
theorem ada_deemed : (true = true) ↔ ((StepExamples.law may.taxYear .canada).shelters
    ((lastBefore [benDies]).books.holdings.wrapper reading.taxable) = false ∧
    (StepExamples.law may.taxYear .canada).passing
      ((lastBefore [benDies]).factsAt (reading.person 0) (StepExamples.law may.taxYear .canada).moment)
      (reading.person 0) ((lastBefore [benDies]).successorsAt ((lastBefore [benDies]).death (reading.person 0)))
      reading.taxable = .deemSale) := by
  decide +kernel

/-- **Ben's successor is Ada alone**, while she lives. -/
theorem ben_successor : ((lastBefore []).death (reading.person 1)).successors.owners = [(reading.person (1 - 1), 1)] := by
  decide +kernel

/-- Neither household before a death holds a block in the taxable account, and the RRSP is sheltered in
Canada: no unsheltered block is the dead owner's. -/
theorem home_none (L : Lots.Inheriting) (es : List (LifeEvent Person Status))
    (hl : (lastBefore es).books.holdings.lots reading.taxable = [])
    (hw : (StepExamples.law may.taxYear .canada).shelters ((lastBefore es).books.holdings.wrapper 1) = true) (m : Fin 2) :
    ∀ (acc : Fin 2) (n : ℕ) (y : Block Person ℕ), ((lastBefore es).books.holdings.lots acc)[n]? = some (some y) →
      0 < y.owners.weightOf (reading.person m) →
      (StepExamples.law may.taxYear reading.canada).shelters ((lastBefore es).books.holdings.wrapper acc) = false →
      acc = reading.taxable ∧ ∃ (k : Fin 2) (p : ℕ), p < (L.sleeves k).index.pools.val.length ∧
        y.security = reading.secOf k p := by
  intro acc n y hy _ hs
  fin_cases acc
  · change ((lastBefore es).books.holdings.lots reading.taxable)[n]? = _ at hy
    rw [hl] at hy; simp at hy
  · change (StepExamples.law may.taxYear .canada).shelters ((lastBefore es).books.holdings.wrapper 1) = false at hs
    rw [hw] at hs; cases hs

theorem lots0_none : (lastBefore []).books.holdings.lots reading.taxable = [] := by decide +kernel
theorem lots1_none : (lastBefore [benDies]).books.holdings.lots reading.taxable = [] := by decide +kernel
theorem rrsp0 : (StepExamples.law may.taxYear .canada).shelters ((lastBefore []).books.holdings.wrapper 1) = true := by
  decide +kernel
theorem rrsp1 : (StepExamples.law may.taxYear .canada).shelters ((lastBefore [benDies]).books.holdings.wrapper 1) = true := by
  decide +kernel

/-- The opening's gain tallies hold nothing. -/
theorem cells_zero (i : Fin 2) : Year.cell mayState.g.tallies.gains i.val 2 = 0 := by
  fin_cases i <;> rfl


/-- **Ben's death is told as a spouse's death is** (`TieDied.DeathAt`), at any state the month's trade
and settlement leave. -/
theorem ben_at (s4 : MState spec Unit) (l4 : s4.lots = lotsAt 0#u64)
    (g4 : s4.g.tallies.gains = mayState.g.tallies.gains) :
    TieDied.DeathAt reading pool s4 (StepExamples.law may.taxYear) (lastBefore []) lastOut benDeath ⟨1#usize, false⟩
      benDies 1 := by
  have E : ∀ k, EmptySleeve (s4.lots.sleeves k) := by rw [l4]; exact empty_open 0#u64
  have fxp : 0 < s4.lots.fx.val := by rw [l4]; decide
  exact
    { told := rfl
      decedent := rfl
      pre := pre_empty s4 E benDeath (fun ev h => by cases h; decide)
      died := rfl
      who := rfl
      deemed_iff := ben_deemed
      price := fun k _ => by fin_cases k <;> rfl
      fx_pos := fxp
      ca_cents := by
        funext c
        simp only [Outside.counted, Quote.count, lastOut, lastExchange, reading]
        rw [l4]; rfl
      dated := by decide
      home := home_none s4.lots [] lots0_none rrsp0 1
      fits := fits_cells s4 E _ (by decide) 1 (by rw [g4]; exact cells_zero 1)
      common := fun _ _ => ben_successor
      share := fun bs _ st _ s i a n _ hi hn _ => by
        rw [E s (bs s) (st s) i hi a] at hn; simp at hn
      us_cents := by
        funext c
        simp [Outside.counted, Quote.count, lastOut, lastExchange, reading, nearest, Nat.mod_one]
      start := fun a stp h => by
        rw [l4] at h
        simp only [lotsAt, stepOf, Array.repeat] at h
        change (List.replicate 3 (none : Option books.lots.Step))[a.val]?.join = some stp at h
        rw [List.getElem?_replicate] at h
        split at h <;> simp at h }

/-- **Ada's death, the last, is told its gain** (`TieDied.DeathGain`), at any state Ben's leaves. -/
theorem ada_at (s1 : MState spec Unit) (E : ∀ k, EmptySleeve (s1.lots.sleeves k)) (fx1 : s1.lots.fx = (lotsAt 0#u64).fx)
    (c1 : Year.cell s1.g.tallies.gains 0 2 = 0) :
    TieDied.DeathGain reading pool s1 (StepExamples.law may.taxYear) (lastBefore [benDies]) lastOut adaDeath
      ⟨0#usize, true⟩ adaDies 0 := by
  have fxp : 0 < s1.lots.fx.val := by rw [fx1]; decide
  exact
    { told := rfl
      decedent := rfl
      pre := pre_empty s1 E adaDeath (fun ev h => by cases h; decide)
      died := rfl
      who := rfl
      deemed_iff := ada_deemed
      price := fun k _ => by fin_cases k <;> rfl
      fx_pos := fxp
      ca_cents := by
        funext c
        simp only [Outside.counted, Quote.count, lastOut, lastExchange, reading]
        rw [fx1]; rfl
      dated := by decide
      home := home_none s1.lots [benDies] lots1_none rrsp1 0
      fits := fits_cells s1 E _ (by decide) 0 c1 }

/-! ## 5. The run's end -/

/-- **The last close is told as `LastIn` asks**, at any state the deaths leave: the ledger's engine and the
engine find no tax, nothing was withheld, and the ending's balances are nothing. -/
theorem last_close {s5 : MState spec Unit}
    (kr : s5.g.tallies.rows = mayState.g.tallies.rows) (kl : s5.g.tallies.level = twice) :
    LastIn zeroEngine lastConv s5 0#usize () zeroReadings StepExamples.plans zeroAssess zeroCarry may
      (StepExamples.law may.taxYear) (StepExamples.law may.taxYear.before) lastEnded (fun _ => 0) () where
  assesses := zero_assesses kr kl
  withheld_fits := by decide +kernel
  month_fits := by scalar_tac
  told := trivial
  year_fits := trivial
  fits := by decide +kernel
  fits_before := fun _ => by decide +kernel
  sum_fits := by decide +kernel
  bill_fits := by decide +kernel

/-- **The run's last month, both owners dying in it, is told as `Case.ForLastDied` asks**: May's
settlement, no estimate, Ben's death as a spouse's (`ben_at`), Ada's as the last (`ada_at`), and the close
(`last_close`). -/
theorem last_for (I : books.postings.Lots Lots.Inheriting) :
    (lastCase I).ForLastDied I reading pool zeroEngine lastConv person zeroReadings StepExamples.plans identical
      zeroAssess zeroCarry zeroAssess zeroCarry (fun _ => 0) () mayAction := by
  have laws := Tie.death_law_facts (StepExamples.law may.taxYear) Country.us Country.canada rfl rfl rfl
  have countries : ∀ j : Country, j = reading.us ∨ j = reading.canada := fun j => by cases j <;> simp [reading]
  refine ⟨last_in I,
    fun s3 r s4 ht hs => ?_⟩
  obtain ⟨l4, g4⟩ := last_settled I ht hs
  obtain ⟨kr, kl⟩ := quiet_kept I (s := mayState) rfl ht hs
  have k5 : ∀ {s1 : MState spec Unit}, deathPhase Lots.inheritingBI (s4.stepped benDeath) benDeath = Result.ok s1 → ∀ s5,
      deathPhase Lots.inheritingBI (s1.stepped adaDeath) adaDeath = Result.ok s5 →
      s5.g.tallies.rows = mayState.g.tallies.rows ∧ s5.g.tallies.level = twice := by
    intro s1 h1 s5 h5
    have a := TieRows.deathPhase_rows h1
    have b := TieRows.deathPhase_rows h5
    exact ⟨((congrArg (·.1) b).trans (congrArg (·.1) a)).trans kr,
      ((congrArg (·.2.2) b).trans (congrArg (·.2.2) a)).trans kl⟩
  have E4 : ∀ k, EmptySleeve (s4.lots.sleeves k) := by rw [l4]; exact empty_open 0#u64
  have l4' : (s4.stepped benDeath).lots = lotsAt 0#u64 := by
    show ({ s4.lots with fx := benDeath.fx, steps := benDeath.steps } : Lots.Inheriting) = _
    rw [l4]; rfl
  refine ⟨[benDeath], adaDeath, [benDies], adaDies, rfl, rfl, ?_⟩
  refine ⟨⟨1#usize, false⟩, 1, ben_at (s4.stepped benDeath) l4' g4, laws.1, laws.2.1, fun h o sv => laws.2.2 h o _ sv, countries,
    ⟨trivial, rfl⟩, fun s1 h1 => ?_⟩
  obtain ⟨E1, -, -, c1⟩ := death_empty (s4.stepped benDeath) s1 E4 benDeath _ rfl (by decide) (q0 := 0#u64) (q1 := 0#u64) rfl h1
  refine ⟨⟨⟨0#usize, true⟩, 0, ada_at (s1.stepped adaDeath) E1 rfl ?_, laws.1, fun h o sv => laws.2.2 h o _ sv,
    countries, trivial, rfl⟩, fun s5 h5 => last_close (k5 h1 s5 h5).1 (k5 h1 s5 h5).2⟩
  show Year.cell s1.g.tallies.gains 0 2 = 0
  rw [c1 0 2, show (s4.stepped benDeath).g.tallies.gains = mayState.g.tallies.gains from g4]
  exact cells_zero 0

/-- **The run of the one month ties**, from the opening of `TieExamples` in May 2028, for the shell that
passes the two deaths. -/
theorem last_tied (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) :
    Tied I reading pool zeroEngine lastConv person zeroReadings StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) 0
      may mayState (house 300_00 0) :=
  opening_tied I reading pool zeroEngine lastConv person zeroReadings StepExamples.plans identical (fun _ => zeroAssess)
    (fun _ => zeroCarry) hj mayState (house 300_00 0) (lotsAt 0#u64) units [] title [rrspLot] may (opening_cash _ _ _ _ _)
    (opening_lots _ _ _ _) zeroPos (opening_tax 300_00 0 may (by decide) (by decide))
    (TieRows.RowsCorr.empty _ _ (fun _ => rfl) fun k t _ _ => TieRows.rowsOf_new k t)
    (TieGains.GainsCorr.empty _ _ (fun _ _ => rfl) (fun _ => rfl) (fun i j _ _ => TieGains.cell_new i j)
      fun k t _ _ => TieRows.rowsOf_new k t) (fun h => absurd h (by decide)) (fun _ _ => rfl) rfl
    (house_withheld _ _ _) zero_alive (fun _ => zero_local) (fun _ => zero_agrees) (fun _ => Follows.refl _ _ _) 0

/-- **Both owners die in the run's last month, and the ledger's ending is the specification's**: from
the opening alone (`last_tied`), the household's month, Ben dying and then Ada, told as `Case.ForLastDied`
asks (`last_for`), is a last month the ledger runs (`RanLast`) to a state whose bill and cash stand for
the household `step` gives, with the ending's balances as its dues. Neither death is assumed away: each is
told on the two sides, with the children the heirs `house` names. -/
theorem last_ran (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) :
    ∃ s', RanLast I reading pool zeroEngine lastConv mayState lastArgs s' ∧
      CashCorr spec.taxable spec.held s'.g.cash lastEnded
        (ending zeroAssess StepExamples.plans may (StepExamples.law may.taxYear)
          (StepExamples.law may.taxYear.before) lastEnded (fun _ => 0) ()).balances := by
  obtain ⟨-, H⟩ := last_tied I hj
  obtain ⟨sells, named, R⟩ := H lastArgs _ (zero_begins (by decide)) (lastCase I) (fun _ => 0) () rfl
  have none : sells = [] := named
  subst none
  exact (R mayAction rfl).2 (last_for I)

/-- The ending of that household owes nothing to either country: the ledger's bill at the end is
nothing more than it carried. -/
theorem last_ending_nothing : ((ending zeroAssess StepExamples.plans may (StepExamples.law may.taxYear)
    (StepExamples.law may.taxYear.before) lastEnded (fun _ => 0) ()).balances.map (·.amount)).sum = 0 ∧
    lastEnded.owed = 0 := by
  decide +kernel

end Merrillfront.Simulator.Ledger.TieExamples
