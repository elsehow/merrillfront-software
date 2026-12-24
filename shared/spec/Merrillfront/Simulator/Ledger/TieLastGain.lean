module

public import Merrillfront.Simulator.Ledger.TieLastDeaths
public import Merrillfront.Simulator.Ledger.TieGainJuly

/-!
# Both owners die in the run's last month, holding a joint lot with a gain

May 2028, as in `TieLastDeaths`, but from the opening of `TieGainExamples`: the taxable account holds
the joint lot of 100,000 units of the stock sleeve's security, Ada's and Ben's in equal shares, bought
for $80 in each country, and the second account is a Roth IRA holding only cash. Every security is
quoted at a tenth of a cent a unit, so the lot is worth $100, and a cent of the household's cash fetches
a cent of either country's currency. On May 20 Ben dies and then Ada, their children the heirs.

At Ben's death the US steps up his half (the lots' step for the purchase holding is half the rate, as the
shell writes it before the pass: the opening's lots carry it, `lotsB`) and Canada rolls it over to Ada; at
Ada's, Canada deems the whole lot sold. Both deaths are told on the real lots, the passings computed on
every set of books the sleeves stand for (`records_congr`, `fits_congr`): Ben's passing realizes nothing
and leaves Ada the lot at $90 in the US and $80 in Canada (`ben_pass`), Ada's realizes $20.00 in Canada
(`ada_gain`), the figure the specification's register realizes (`ld_deemed`). The month is told as
`Case.ForLastDied` asks (`ld_for`), and the ledger's last month runs to a state whose bill and cash are
the specification's ending for that household (`ld_ran`). The examples' engine taxes nothing, so the
ending owes nothing (`ld_ending`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieExamples

open Merrillfront Merrillfront.Law Merrillfront.Cast Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.TieState
  Merrillfront.Simulator.Ledger.TieMonth Merrillfront.Simulator.Ledger.TieAny
  Merrillfront.Simulator.Ledger.Lots Merrillfront.HouseholdExamples Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

/-! ## 1. Books a real shard stands for, and a sleeve of one block -/

/-- Two lists of entries alike in key, shares and cost hold one entry under each key. -/
theorem find_congr (k : Key Acct ℕ) : ∀ {l l' : List (Key Acct ℕ × Lot)}, l.map specEntry = l'.map specEntry →
    Record.find k l = Record.find k l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | ⟨k1, ⟨s1, b1, h1⟩⟩ :: r, ⟨k2, ⟨s2, b2, h2⟩⟩ :: r', h => by
    simp only [List.map_cons, List.cons.injEq, specEntry, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, t⟩ := h
    simp only [Record.find]
    rw [find_congr k t]

/-- Two records one Rust record stands for hold one entry under each key. -/
theorem get_congr {v : books.Record} {r r' : Record (Key Acct ℕ)} (h : RecordRep v r) (h' : RecordRep v r')
    (k : Key Acct ℕ) : r.get k = r'.get k := by
  cases k with
  | pool p =>
    have e : ∀ q : Record (Key Acct ℕ), q.get (.pool p) = (poolsOf q).get (.pool p) := fun q => by
      rw [poolsOf_get]; rfl
    rw [e r, e r']
    exact find_congr _ (h.1.symm.trans h'.1)
  | lot a s =>
    have e := (h.2 a s).symm.trans (h'.2 a s)
    cases g : r.get (.lot a s) <;> cases g' : r'.get (.lot a s) <;> rw [g, g'] at e <;> simp [RustBooks.held] at e
    rename_i l l'
    cases l; cases l'
    simp only at e
    obtain ⟨rfl, rfl⟩ := e
    rfl

/-- **Two books one real shard stands for hold one entry under each key of each record.** -/
theorem records_congr {raw : books.Books} {b b' : RustSpecBooks 2 Acct} (h : Represents 2 raw b)
    (h' : Represents 2 raw b') (j : Fin 2) (m : ℕ) (k : Key Acct ℕ) :
    (b.records j m).get k = (b'.records j m).get k := by
  have len := h.2.2.1
  obtain ⟨pv, hpv⟩ : ∃ pv, raw.records.val[j.val]? = some pv :=
    ⟨_, List.getElem?_eq_getElem (by rw [len]; exact j.isLt)⟩
  have p := h.2.2.2 j pv hpv m
  have p' := h'.2.2.2 j pv hpv m
  cases hm : pv.val[m]? with
  | none =>
    rw [hm] at p p'
    simp only [Option.elim] at p p'
    simp [Record.get, p, p', Record.find]
  | some v =>
    rw [hm] at p p'
    exact get_congr p p' k

/-- **The passing of a sleeve is in range on every set of books the sleeve stands for, if on one.** -/
theorem fits_congr {index : books.lots.Index} {shards : Slice books.Books} {bs bs' : ℕ → RustSpecBooks 2 Acct}
    (inv : LotsInv index shards bs) (inv' : LotsInv index shards bs') {died quote fx : ℕ}
    (f : PassFits index shards.length bs died quote fx) : PassFits index shards.length bs' died quote fx := by
  have hrec : ∀ i, i < shards.length → ∀ j m k, ((bs' i).records j m).get k = ((bs i).records j m).get k := by
    intro i hi j m k
    have hraw : shards.val[i]? = some shards.val[i] := List.getElem?_eq_getElem hi
    exact records_congr (inv'.shard i _ hraw).represents (inv.shard i _ hraw).represents j m k
  have len : ∀ i, i < shards.length → ∀ a, ((bs' i).holdings.lots a).length = ((bs i).holdings.lots a).length := by
    intro i hi a
    have hraw : shards.val[i]? = some shards.val[i] := List.getElem?_eq_getElem hi
    exact rep_len (inv'.shard i _ hraw).represents (inv.shard i _ hraw).represents a
  refine ⟨f.units, fun i hi key => ?_, f.deemed, fun i hi key => ?_, fun i hi => ?_⟩
  · simpa only [hrec i hi] using f.usLot i hi key
  · simpa only [hrec i hi] using f.worth i hi key
  · simpa only [len i hi] using f.slots i hi

/-- Books whose one block sits in slot 0 of holding `A` hold no entry but under that block's key. -/
theorem get_one {b : RustSpecBooks 2 Acct} {A : Acct} {blk : Block ℕ ℕ}
    (h : ∀ a, b.holdings.lots a = if a = A then [some blk] else []) (j : Fin 2) (m : ℕ) (k : Key Acct ℕ)
    (hk : Key.of (b.pools j) b.holdings.wrapper A 0 blk.security ≠ k) : (b.records j m).get k = none := by
  have ag := b.agrees j m k
  have z : b.holdings.sharesUnder (b.pools j) m k = 0 := by
    simp only [Holdings.sharesUnder, Holdings.sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [h a]
    split
    · subst a; simp [Holdings.slotsSum, Holdings.under, hk]
    · rfl
  rw [z] at ag
  cases g : (b.records j m).get k with
  | none => rfl
  | some l =>
    simp only [Record.sharesAt, g, sharesIn, Option.elim] at ag
    exact absurd ag (Nat.pos_iff_ne_zero.mp l.held)

/-- **A sleeve of one block is in range** for a passing, when its totals, the deemed sale's cost and value,
and its block's US entries are. -/
theorem fits_one {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 Acct}
    (inv : LotsInv index shards bs) {blk : Block ℕ ℕ}
    (h0 : ∀ a, (bs 0).holdings.lots a = if a = Acct.of 2#usize then [some blk] else [])
    (hz : ∀ i, i ≠ 0 → i < shards.length → ∀ a, (bs i).holdings.lots a = []) {died quote fx : ℕ}
    (units : (index.totals.val[0]!).1.val + (index.totals.val[1]!).1.val ≤ passBound)
    (deemed : (index.totals.val[0]!).2.val + (index.totals.val[1]!).2.val +
      ∑ p ∈ Finset.range index.pools.val.length, deemedAt index died quote fx p ≤ passBound)
    (us : sharesIn (((bs 0).records 0 0).get (.lot (Acct.of 2#usize) 0)) +
        sharesIn (((bs 0).records 0 1).get (.lot (Acct.of 2#usize) 0)) ≤ passBound ∧
      basisIn (((bs 0).records 0 0).get (.lot (Acct.of 2#usize) 0)) +
        basisIn (((bs 0).records 0 1).get (.lot (Acct.of 2#usize) 0)) ≤ passBound)
    (worth : lotsWorth (sharesIn (((bs 0).records 0 0).get (.lot (Acct.of 2#usize) 0)) +
        sharesIn (((bs 0).records 0 1).get (.lot (Acct.of 2#usize) 0))) quote ≤ passBound) :
    PassFits index shards.length bs died quote fx := by
  have none : ∀ i, i < shards.length → ∀ m key, key ≠ .lot (Acct.of 2#usize) 0 →
      ((bs i).records 0 m).get key = none := by
    intro i hi m key hk
    by_cases e : i = 0
    · subst e
      have hraw : shards.val[0]? = some shards.val[0] := List.getElem?_eq_getElem hi
      have lk := (inv.shard 0 _ hraw).lotKeyed (Acct.of 2#usize) (by simp [Acct.of])
      exact get_one h0 0 m key (by simp [Key.of, lk]; exact fun h => hk h.symm)
    · exact get_none_of_empty (hz i e hi) 0 m key
  have wz : lotsWorth 0 quote = 0 := by simp [lotsWorth, worthV, ratioV, nearest, perCent, top]
  refine ⟨units, fun i hi key => ?_, deemed, fun i hi key => ?_, fun i hi => ?_⟩
  · by_cases hk : key = .lot (Acct.of 2#usize) 0 ∧ i = 0
    · obtain ⟨rfl, rfl⟩ := hk; exact us
    · by_cases e : key = .lot (Acct.of 2#usize) 0
      · have e' : i ≠ 0 := fun h => hk ⟨e, h⟩
        simp [get_none_of_empty (hz i e' hi), sharesIn, basisIn, passBound]
      · simp [none i hi 0 key e, none i hi 1 key e, sharesIn, basisIn, passBound]
  · by_cases hk : key = .lot (Acct.of 2#usize) 0 ∧ i = 0
    · obtain ⟨rfl, rfl⟩ := hk; exact worth
    · by_cases e : key = .lot (Acct.of 2#usize) 0
      · have e' : i ≠ 0 := fun h => hk ⟨e, h⟩
        simp [get_none_of_empty (hz i e' hi), sharesIn, wz, passBound]
      · simp [none i hi 0 key e, none i hi 1 key e, sharesIn, wz, passBound]
  · by_cases e : i = 0
    · subst e
      have : ∑ a : Acct, ((bs 0).holdings.lots a).length = 1 := by
        simp only [h0]
        rw [Finset.sum_eq_single (Acct.of 2#usize) (fun a _ ha => by simp [ha]) (by simp)]
        simp
      rw [this]; scalar_tac
    · simp only [hz i e hi, List.length_nil, Finset.sum_const_zero]; scalar_tac

/-! ## 2. The opening: the joint lot, with the first death's step -/

/-- The step the shell writes for the purchase holding before Ben's death: half the rate, the part of the
lot the US counts as his. Its start, the day of the death, is read only of a step of a whole lot
(`TieDied.DeathAt.start`). -/
def benStep : books.lots.Step := ⟨500_000_000_000#u64, UScalar.ofNat (Date.mk 2028 5 20).days⟩

/-- The steps of the three holdings: only the purchase holding's. -/
def benSteps : Array (Option books.lots.Step) 3#usize := Array.make 3#usize [none, none, some benStep]

/-- The steps the shell writes for Ada's death, the last: the whole of the lots of the purchase holding. -/
def adaSteps : Array (Option books.lots.Step) 3#usize :=
  Array.make 3#usize [none, none, some { benStep with share := 1_000_000_000_000#u64 }]

/-- The lots' rate: one, at the ledger's scale. -/
def parity : U64 := 1_000_000_000_000#u64

/-- The real lots at the opening, with Ben's step and the rate at one. -/
noncomputable def lotsB (day : U64) : Inheriting := { lotsAt day with steps := benSteps, fx := parity }

/-- The real lots after the opening lot is received, with Ben's step and the rate at one. -/
noncomputable def gainLotsB (day : U64) : Inheriting := { gainLots day with steps := benSteps, fx := parity }

theorem gainB_eq (day : U64) : (lotsB day).openLots [gainLot] = Result.ok (core.result.Result.Ok (), gainLotsB day) := by
  have h := gainLots_eq day
  unfold Inheriting.openLots Inheriting.receiveLot at h ⊢
  have e : (lotsB day).sleeves = (lotsAt day).sleeves := rfl
  rw [e]
  obtain ⟨⟨r, L1⟩, h1, h⟩ := bind_returned h
  obtain ⟨⟨r', i, sh⟩, hr, h1⟩ := bind_returned h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
  rw [hr]
  simp only [bind_ok] at h ⊢
  cases r' with
  | Ok u =>
    have h' := (Prod.mk.inj (Result.ok_injective h)).2
    rw [gainLotsB, ← h']
    simp [Inheriting.openLots, Inheriting.withSleeve, lotsB]
  | Err w => simp at h

theorem gainB_reads (cash roth : ℕ) (day : U64) :
    spec.LInv (gainLotsB day) ∧ spec.Rep (gainLotsB day) (gainBooks cash roth) :=
  gain_reads cash roth day

/-- **The household at the opening with the joint lot**: as `house`, its taxable account holding the
opening lot, its second account a Roth IRA holding `roth` and no shares. -/
def houseD (cash roth : ℕ) : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  { house cash roth with books := gainBooks cash roth }

/-- **The ledger's opening state** with the joint lot received and Ben's step. -/
noncomputable def stateB (cash roth level day : U64) : MState spec Unit where
  g := ghostG cash roth level
  lots := gainLotsB day
  inv := (gainB_reads cash.val roth.val day).1
  rep := (spec.rep_cash _ _ _).mpr (gainB_reads cash.val roth.val day).2
  shell := ()

theorem cashB (cash roth level day : U64) (year : TaxYear) {person : Fin 2 → Person}
    {R : Readings Country Person (Fin 2) Item} :
    TieOpen.OpeningIn spec year (stateB cash roth level day) (houseD cash.val roth.val) person R where
  no_bill := rfl
  no_overdue := rfl
  figures := (TieOpen.nothing_to_date year (stateB cash roth level day).g.pay (stateB cash roth level day).g.annual
    (stateB cash roth level day).g.tallies _ person R rfl rfl rfl rfl rfl (by simp [houseD, house])
    (by simp [houseD, house])).1
  payouts := (TieOpen.nothing_to_date year (stateB cash roth level day).g.pay (stateB cash roth level day).g.annual
    (stateB cash roth level day).g.tallies _ person R rfl rfl rfl rfl rfl (by simp [houseD, house])
    (by simp [houseD, house])).2
  accounts := by simp [stateB, ghostG]
  cash a := by
    show (gainBooks cash.val roth.val).holdings.cash a = _
    rw [(gain_fields _ _).2.2.1]
    fin_cases a <;> simp [stateB, ghostG, cashOfs, cashOf, account]
  units a ne k := by
    have a1 : a = 1 := by fin_cases a; exact absurd rfl ne; rfl
    subst a1
    show _ = (((((gainBooks cash.val roth.val).holdings.lots 1).filterMap id).filter
      (·.security = spec.held 1 k)).map (·.shares)).sum
    rw [(gain_fields _ _).2.2.2.2.1]
    fin_cases k <;> simp [stateB, ghostG, ledgerUnits, account, Array.repeat]
  nothing_owed := rfl
  no_acquisitions _ := rfl
  no_losses _ := rfl

theorem lotsB_open (cash roth level day : U64) :
    TieOpen.LotsOpeningIn reading pool (lotsB day) units [gainLot] title [] (stateB cash roth level day)
      (houseD cash.val roth.val) where
  shell _ := ⟨⟨1#usize, 0#usize, raw, count, open_eq, by simp [lotsB, lotsAt, shards]⟩⟩
  purchase := purchase_pool day
  holdings := by simp [gainLot]
  pools := by intro o ho; simp at ho; subst ho; show 0 < ((lotsAt day).sleeves 0).index.pools.val.length; simp [pools_one]
  days := by simp [gainLot, gainDate]
  received := gainB_eq day
  titled := titled
  opened := by
    show ∃ k, (Books.opening (gainBooks _ _).holdings.wrapper (gainBooks _ _).holdings.holding
      (gainBooks _ _).holdings.cash (gainBooks _ _).pools).run _ = _
    obtain ⟨hw, hh, hc, hp, -⟩ := gain_fields cash.val roth.val
    rw [hw, hh, hc, hp]
    exact gain_run cash.val roth.val
  us_lot := by
    show (gainBooks _ _).pools _ ((gainBooks _ _).holdings.wrapper _) = false
    rw [(gain_fields _ _).2.2.2.1, (gain_fields _ _).1]
    decide
  ca_pool := by
    show (gainBooks _ _).pools _ ((gainBooks _ _).holdings.wrapper _) = true
    rw [(gain_fields _ _).2.2.2.1, (gain_fields _ _).1]
    decide
  sheltered := by simp
  unpooled := by simp

theorem taxB (cash roth : ℕ) (now : Month) (after : 5 ≤ TieDues.calendar now)
    (year : now.taxYear.year = 2028) :
    TieDues.OpeningIn zeroReadings.country now (houseD cash roth) zeroPos zeroOwing where
  built := zero_opens _ after (by unfold TieDues.calendar; omega)
  assessed_before k := by
    simp only [show 3 ≤ TieDues.calendar now by omega, ↓reduceIte]
    rcases TieDues.fin2 k with rfl | rfl <;> simp [houseD, house, zeroPos, TaxYear.before, year]
  base_before k := by
    rcases TieDues.fin2 k with rfl | rfl <;> simp [houseD, house, zeroPos, TaxYear.before, year]
  this_unassessed k := by simp [houseD, house, year]
  withheld_before k := by rcases TieDues.fin2 k with rfl | rfl <;> simp [houseD, house, zeroPos, Withheld.toward]
  paid_before k := by rcases TieDues.fin2 k with rfl | rfl <;> simp [houseD, house, zeroPos, TaxDue.onAccount]
  paid_this k := by rcases TieDues.fin2 k with rfl | rfl <;> simp [houseD, house, zeroPos, TaxDue.onAccount]
  nothing_later _ Y hY := by simp [houseD, house, TaxDue.onAccount]; omega
  dated := by simp [TieDues.Dated, houseD, house]

/-! ## 3. The month: May 2028, Ben's death and then Ada's, the joint lot at a tenth of a cent a unit -/

/-- The quote of every security in the month: a tenth of a cent a unit, at the ledger's scale. -/
def gQ : U64 := 1_000_000_000_000_000#u64

/-- How many cents of each country's currency a cent of the household's cash fetches: one in each. -/
def gExchangeL : Date → (j : Country) → Quote (Currency := Option Country) none (some j)
  | _, .us => ⟨1, 1, by decide, by decide⟩
  | _, .canada => ⟨rate, parity.val, by simp [rate], by decide⟩

/-- What comes from outside in the last month: May's pay, the two deaths, the quote and the exchange. -/
def gOutL : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item :=
  { quote := fun _ _ => gQ.val, exchange := gExchangeL, events := [benDies, adaDies], pays := [mayPay] }

/-- The shell's quote at the deaths, in each sleeve. -/
def gDeathQuote : Array U64 2#usize := Array.make 2#usize [gQ, gQ]

/-- Ben's death as the shell passes it: the ledger's second owner, Ada surviving him, no deemed sale. -/
def benDeathG : DeathArgs := ⟨0#usize, some ⟨1#usize, false⟩, gDeathQuote, parity, benSteps⟩

/-- Ada's death as the shell passes it: the ledger's first owner, no spouse surviving her, a deemed sale. -/
def adaDeathG : DeathArgs := ⟨0#usize, some ⟨0#usize, true⟩, gDeathQuote, parity, adaSteps⟩

/-- The shell in the last month: May's, passing the two deaths. -/
def gConvL : Conv spec Unit Unit Unit Unit Unit Unit Unit Unit :=
  { mayConv with death := fun _ _ _ => Result.ok [benDeathG, adaDeathG] }

/-- What the last month is told, on the two sides. -/
def gArgsL : Args Country Person ℕ Wrapper Status Rates 2 Item Unit Unit Unit :=
  { mayArgs with o := gOutL }

/-- The ledger's opening state in May 2028. -/
noncomputable abbrev gStartL : MState spec Unit := stateB 300_00#u64 0#u64 twice 0#u64

/-- The last month is quiet on the ledger's side until the deaths. -/
def gCaseL (I : books.postings.Lots Lots.Inheriting) :
    Case I reading pool gConvL gStartL (houseD 300_00 0) gArgsL :=
  .quiet 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx mayPa rfl

theorem ld_dues : freshDues zeroAssess may (StepExamples.law may.taxYear) (StepExamples.law may.taxYear.before)
    (houseD 300_00 0) mayAction gArgsL.noEvents = [] := by
  decide +kernel

theorem ld_income (I : books.postings.Lots Lots.Inheriting) :
    IncomeIn I Lots.inheritingBI zeroEngine gConvL { gStartL with shell := () } 0#usize () () person
      may.taxYear zeroReadings (houseD 300_00 0)
      (freshDues zeroAssess may (StepExamples.law may.taxYear) (StepExamples.law may.taxYear.before)
        (houseD 300_00 0) mayAction gArgsL.noEvents)
      gArgsL.noEvents.pays [] StepExamples.plans mayAction.funding mayAction.refundTo
      ((houseD 300_00 0).plan.essentials may) mayAction.flexible 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx mayPa := by
  rw [ld_dues]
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
  · simp [PayCash.PayCashPre, stateB, ghostG, ghost, mayPa]
  · decide
  · decide
  · decide
  · intro j; fin_cases j <;> decide
  · simp [PayCash.cashIn, PayCash.payOrder, stateB, ghostG, ghost, mayPa, cashAt, account, top]
  · intro _; simp [cashAt, stateB, ghostG, ghost, mayPa, account, houseD, house, mayAction, top]
  · decide
  · decide
  · exact noOwner _ _ _
  · exact noOwner _ _ _
  · intro k
    fin_cases k <;> simp [withheld_zero, Year.credit, Figures.wv, noFacts, Figures.rowsOf, part_zero, sumV, top]
  · exact noFits _ _ _

/-- The growth of nothing, as in May. -/
theorem ld_grows (s : MState spec Unit) (Y : TaxYear) (g : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit) :
    GrowIn gConvL s () () person Y zeroReadings g [] [] where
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

theorem ld_in (I : books.postings.Lots Lots.Inheriting) :
    (gCaseL I).In I reading pool zeroEngine gConvL person zeroReadings StepExamples.plans identical
      zeroAssess mayAction := by
  show MonthIn I Lots.inheritingBI zeroEngine gConvL { gStartL with shell := () } 0#usize () () ()
    person may.taxYear zeroReadings StepExamples.plans zeroAssess may (StepExamples.law may.taxYear)
    (StepExamples.law may.taxYear.before) (houseD 300_00 0) mayAction gArgsL.noEvents 0#u64 0#u64 0#u64 0#u64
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
      income := ld_income I
      growth := fun _ _ _ s3 _ _ _ => ld_grows s3 _ _ }
  · intro k; exact ⟨(law_paying _ (by decide) k).1, (law_paying _ (by decide) k).1⟩
  · intro k; exact (law_paying _ (by decide) k).2
  · intro k; simp [withheld_zero, houseD, house, gArgsL, Args.noEvents, gOutL, mayPay, Pay.withholdings, Withheld.toward]
  · simp [gArgsL, Args.noEvents, gOutL, mayPay]; decide
  · simp [gArgsL, Args.noEvents, gOutL]
  · rw [ld_dues]; decide
  · rw [ld_dues]; decide
  · intro k; rw [ld_dues]; simp [houseD, house, TaxDue.onAccount]
  · intro p hp
    simp only [gArgsL, Args.noEvents, gOutL, List.mem_singleton] at hp
    subst hp
    decide
  · simp [gArgsL, Args.noEvents, gOutL]

/-! ## 4. The two deaths -/

/-- Each owner's US entry for the joint lot at the opening: half its units, at half its cost. -/
theorem books_us (m : Fin 2) : ((gainBooks 300_00 0).records (reading.country 0) (reading.person m)).get
    (.lot reading.taxable 0) = some ⟨50_000, 40_00, by decide⟩ := by
  fin_cases m <;> decide +kernel

/-- Each owner's Canadian entry for the lot's pool at the opening: half its units, at half its cost. -/
theorem books_ca (m : Fin 2) : ((gainBooks 300_00 0).records (reading.country 1) (reading.person m)).get
    (.pool (reading.secOf 0 0)) = some ⟨50_000, 40_00, by decide⟩ := by
  fin_cases m <;> decide +kernel

/-- **The stock sleeve at the opening**, on books it stands for: the joint lot's one block in slot 0 of
the purchase holding of the first shard, each owner holding half its units at half its cost in each
country; one pool; the bond sleeve holding nothing. -/
theorem open_sleeve (day : U64) : ∃ (bs : ℕ → RustSpecBooks 2 Acct) (blk : Block ℕ ℕ),
    LotsInv ((gainLotsB day).sleeves 0).index ((gainLotsB day).sleeves 0).shards bs ∧ blk.security = 0 ∧
    (∀ a, (bs 0).holdings.lots a = if a = Acct.of 2#usize then [some blk] else []) ∧
    (∀ i, i ≠ 0 → i < ((gainLotsB day).sleeves 0).shards.length → ∀ a, (bs i).holdings.lots a = []) ∧
    (∀ m, m < 2 → ((bs 0).records 0 m).get (.lot (Acct.of 2#usize) 0) = some ⟨50_000, 40_00, by decide⟩ ∧
       ((bs 0).records 1 m).get (.pool 0) = some ⟨50_000, 40_00, by decide⟩) ∧
    ((gainLotsB day).sleeves 0).index.pools.val.length = 1 ∧ EmptySleeve ((gainLotsB day).sleeves 1) := by
  obtain ⟨bs, blk, inv, hz, h0, sec, -, plen, s1, -, -⟩ := gain_receipt day
  obtain ⟨bsR, slotOf, st, ag, -, -⟩ := (gainB_reads 300_00 0 day).2
  have r0 : 0 < ((gainLotsB day).sleeves 0).shards.length := inv.routed 0 (by rw [plen]; decide)
  refine ⟨bs, blk, inv, sec, h0, fun i hi _ => hz i hi, fun m hm => ?_, plen, ?_⟩
  · have hraw := List.getElem?_eq_getElem r0
    have okR := (st 0).shard 0 _ hraw
    have ok := inv.shard 0 _ hraw
    have len : ((bsR 0 0).holdings.lots (Acct.of 2#usize)).length = 1 := by
      rw [rep_len okR.represents ok.represents, h0]; simp
    have sl : slotOf 0 0 (Acct.of 2#usize) 0 = 0 := by
      have lt := ag.slot_lt 0 0 _ 0 r0 (by rw [len]; decide)
      obtain ⟨-, -, -, -, -, b1, hb1, -⟩ := gain_fields 300_00 0
      have : ((gainBooks 300_00 0).holdings.lots reading.taxable).length = 1 := by
        show ((gainBooks 300_00 0).holdings.lots 0).length = 1
        rw [hb1]; rfl
      omega
    have cu := ag.recs 0 0 0 ⟨m, hm⟩ r0 (.lot (Acct.of 2#usize) 0) ⟨rfl, by rw [len]; decide⟩
    have cc := ag.recs 1 0 0 ⟨m, hm⟩ r0 (.pool 0) ⟨rfl, rfl⟩
    rw [← records_congr okR.represents ok.represents, ← records_congr okR.represents ok.represents]
    simp only [Reading.key, sl] at cu cc
    rw [cu, cc, books_us, books_ca]
    exact ⟨rfl, rfl⟩
  · have e : (gainLotsB day).sleeves 1 = (lotsAt day).sleeves 1 := s1
    rw [e]; exact empty_open day 1

/-- In a sleeve whose one block, of pool 0, is in slot 0 of the purchase holding of the first shard, no
owner holds anything under another pool. -/
theorem pool_none {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 Acct}
    (inv : LotsInv index shards bs) {blk : Block ℕ ℕ} (sec : blk.security = 0)
    (h0 : ∀ a, (bs 0).holdings.lots a = if a = Acct.of 2#usize then [some blk] else [])
    (hz : ∀ i, i ≠ 0 → i < shards.length → ∀ a, (bs i).holdings.lots a = []) {p : ℕ}
    (hp : p < index.pools.val.length) (hp0 : p ≠ 0) (o : ℕ) : poolEntry bs p o = none := by
  unfold poolEntry
  by_cases e : p / 8 = 0
  · rw [e]
    have r0 := inv.routed p hp
    rw [e] at r0
    have hraw : shards.val[0]? = some shards.val[0] := List.getElem?_eq_getElem r0
    have pl := (inv.shard 0 _ hraw).pooled (Acct.of 2#usize) (by simp [Acct.of])
    exact get_one h0 1 o _ (by simp [Key.of, pl, sec]; exact fun h => hp0 h)
  · exact get_none_of_empty (hz _ e (inv.routed p hp)) 1 o _

theorem sum_first {f : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (h : ∀ p, p < n → p ≠ 0 → f p = 0) :
    ∑ p ∈ Finset.range n, f p = f 0 :=
  Finset.sum_eq_single 0 (fun p hp h0 => h p (Finset.mem_range.mp hp) h0)
    (fun h0 => absurd (Finset.mem_range.mpr hn) h0)

/-- **A sleeve of one block of pool 0 is in range** for a passing, when the two owners' entries of the
block and of its pool are, with the deemed sale's value of the decedent's part. -/
theorem fits_block {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 Acct}
    (inv : LotsInv index shards bs) {blk : Block ℕ ℕ} (sec : blk.security = 0)
    (h0 : ∀ a, (bs 0).holdings.lots a = if a = Acct.of 2#usize then [some blk] else [])
    (hz : ∀ i, i ≠ 0 → i < shards.length → ∀ a, (bs i).holdings.lots a = []) {died quote fx : ℕ} (hd : died < 2)
    (us : sharesIn (((bs 0).records 0 0).get (.lot (Acct.of 2#usize) 0)) +
        sharesIn (((bs 0).records 0 1).get (.lot (Acct.of 2#usize) 0)) ≤ passBound ∧
      basisIn (((bs 0).records 0 0).get (.lot (Acct.of 2#usize) 0)) +
        basisIn (((bs 0).records 0 1).get (.lot (Acct.of 2#usize) 0)) ≤ passBound)
    (worth : lotsWorth (sharesIn (((bs 0).records 0 0).get (.lot (Acct.of 2#usize) 0)) +
        sharesIn (((bs 0).records 0 1).get (.lot (Acct.of 2#usize) 0))) quote ≤ passBound)
    (units : sharesIn (poolEntry bs 0 0) + sharesIn (poolEntry bs 0 1) ≤ passBound)
    (deemed : basisIn (poolEntry bs 0 0) + basisIn (poolEntry bs 0 1) +
      (if 0 < sharesIn (poolEntry bs 0 died) then (Year.deemed (sharesIn (poolEntry bs 0 died)) quote fx).getD top
        else 0) ≤ passBound) :
    PassFits index shards.length bs died quote fx := by
  have pos : 0 < index.pools.val.length := Nat.lt_of_le_of_lt (Nat.zero_le _) inv.purchase
  have fin : ∀ f : ℕ → ℕ, ∑ p : Fin index.pools.val.length, f p.val = ∑ p ∈ Finset.range index.pools.val.length, f p :=
    fun f => Fin.sum_univ_eq_sum_range f _
  have tot : ∀ o, o < 2 → (index.totals.val[o]!).1.val = sharesIn (poolEntry bs 0 o) ∧
      (index.totals.val[o]!).2.val = basisIn (poolEntry bs 0 o) := by
    intro o ho
    rw [inv.cache.units o ho, inv.cache.cost o ho, fin (fun p => sharesIn (poolEntry bs p o)),
      fin (fun p => basisIn (poolEntry bs p o))]
    refine ⟨sum_first pos fun p hp h => ?_, sum_first pos fun p hp h => ?_⟩ <;>
      simp [pool_none inv sec h0 hz hp h, sharesIn, basisIn]
  have dz : ∑ p ∈ Finset.range index.pools.val.length, deemedAt index died quote fx p =
      deemedAt index died quote fx 0 := sum_first pos fun p hp h => by
    have q := (inv.cache.entries p died hp hd).1
    rw [pool_none inv sec h0 hz hp h] at q
    unfold deemedAt cacheQ
    rw [q]; rfl
  have d0 : deemedAt index died quote fx 0 = if 0 < sharesIn (poolEntry bs 0 died) then
      (Year.deemed (sharesIn (poolEntry bs 0 died)) quote fx).getD top else 0 := by
    simp only [deemedAt, cacheQ, (inv.cache.entries 0 died pos hd).1]
  refine fits_one inv h0 hz ?_ ?_ us worth
  · rw [(tot 0 (by decide)).1, (tot 1 (by decide)).1]; exact units
  · rw [(tot 0 (by decide)).2, (tot 1 (by decide)).2, dz, d0]; exact deemed

theorem pe0 (bs : ℕ → RustSpecBooks 2 Acct) (o : ℕ) : poolEntry bs 0 o = ((bs 0).records 1 o).get (.pool 0) := rfl

/-- Half the lot is worth $50, at a tenth of a cent a unit, in either country. -/
theorem deemed_half : Year.deemed 50_000 gQ.val parity.val = some 50_00 := by
  unfold Year.deemed worthV convertV ratioV perCent rate top nearest gQ parity
  decide +kernel

/-- The whole lot is worth $100. -/
theorem deemed_whole : Year.deemed 100_000 gQ.val parity.val = some 100_00 := by
  unfold Year.deemed worthV convertV ratioV perCent rate top nearest gQ parity
  decide +kernel

theorem worth_gQ' : worthV 100_000 gQ.val = some 100_00 := by
  unfold worthV ratioV perCent top nearest gQ
  decide +kernel

theorem worth_whole : lotsWorth 100_000 gQ.val = 100_00 := by
  unfold lotsWorth worthV ratioV perCent top nearest gQ
  decide +kernel

/-- **Either owner's passing of the stock sleeve at the opening is in range**, on every set of books the
sleeve stands for. -/
theorem open_fits (day : U64) {died : ℕ} (hd : died < 2) (bs : ℕ → RustSpecBooks 2 Acct)
    (inv' : LotsInv ((gainLotsB day).sleeves 0).index ((gainLotsB day).sleeves 0).shards bs) :
    PassFits ((gainLotsB day).sleeves 0).index ((gainLotsB day).sleeves 0).shards.length bs died gQ.val
      parity.val := by
  obtain ⟨b0, blk, inv, sec, h0, hz, recs, -, -⟩ := open_sleeve day
  refine fits_congr inv inv' (fits_block inv sec h0 hz hd ?_ ?_ ?_ ?_)
  · rw [(recs 0 (by decide)).1, (recs 1 (by decide)).1]; simp [sharesIn, basisIn, passBound]
  · rw [(recs 0 (by decide)).1, (recs 1 (by decide)).1]; simp only [sharesIn, Option.elim]
    rw [worth_whole]; simp [passBound]
  · rw [pe0, pe0, (recs 0 (by decide)).2, (recs 1 (by decide)).2]; simp [sharesIn, passBound]
  · rw [pe0, pe0, pe0, (recs 0 (by decide)).2, (recs 1 (by decide)).2, (recs died hd).2]
    simp only [sharesIn, basisIn, Option.elim]
    rw [deemed_half]; simp [passBound]

/-- Ben's US step of the joint lot: the two owners' $80 moved halfway to the $100 the lot is worth. -/
theorem ben_step : Year.stepUp 80_00 100_00 500_000_000_000 = 90_00 := by
  unfold Year.stepUp rate nearest
  decide +kernel

/-- **Ben's passing of the stock sleeve**, the first death, deeming nothing sold: it realizes nothing,
leaves the bond sleeve, the rate and the steps, and on books the sleeve then stands for, Ada holds the
whole lot: in the US at $90, the cost Ben's half steps up to, and in Canada at the two halves' $80. -/
theorem ben_pass {g0 : I64} {l1 : Inheriting}
    (h : inheritingPass (gainLotsB 0#u64) 0#usize 1#usize false gQ = Result.ok (g0, l1)) :
    g0.val = 0 ∧ l1.sleeves 1 = (gainLotsB 0#u64).sleeves 1 ∧ l1.fx = parity ∧ l1.steps = benSteps ∧
    (∃ bs1 : Fin 2 → ℕ → RustSpecBooks 2 Acct, l1.Stand bs1) ∧ ∃ (bm : ℕ → RustSpecBooks 2 Acct) (blk : Block ℕ ℕ), LotsInv (l1.sleeves 0).index (l1.sleeves 0).shards bm ∧
      blk.security = 0 ∧
      (∀ a, (bm 0).holdings.lots a = if a = Acct.of 2#usize then [some blk] else []) ∧
      (∀ i, i ≠ 0 → i < (l1.sleeves 0).shards.length → ∀ a, (bm i).holdings.lots a = []) ∧
      sharesIn (((bm 0).records 0 0).get (.lot (Acct.of 2#usize) 0)) = 100_000 ∧
      basisIn (((bm 0).records 0 0).get (.lot (Acct.of 2#usize) 0)) = 90_00 ∧
      ((bm 0).records 0 1).get (.lot (Acct.of 2#usize) 0) = none ∧
      sharesIn (poolEntry bm 0 0) = 100_000 ∧ basisIn (poolEntry bm 0 0) = 80_00 ∧ poolEntry bm 0 1 = none := by
  obtain ⟨b0, blk, inv, sec, h0, hz, recs, plen, -⟩ := open_sleeve 0#u64
  obtain ⟨bsS, st, -⟩ := (gainB_reads 300_00 0 0#u64).1
  let bs : Fin 2 → ℕ → RustSpecBooks 2 Acct := Function.update bsS 0 b0
  have hb : bs ⟨(0#usize).val, by decide⟩ = b0 := by simp [bs]
  have st' : (gainLotsB 0#u64).Stand bs := fun k => by
    by_cases hk : k = 0
    · subst hk; simpa [bs] using inv
    · simpa [bs, Function.update_of_ne hk] using st k
  have fits := open_fits 0#u64 (died := 1) (by decide) _ (st' ⟨(0#usize).val, by decide⟩)
  obtain ⟨out, hout, bm, e, k, w, other, li, -, -, hfx, hlen, -, -, passed, hsteps, -⟩ :=
    spec_ok_val (inheritingPass_spec (gainLotsB 0#u64) bs st' 0#usize 1#usize (by decide) (by decide) false gQ fits)
  rw [h] at hout
  cases Result.ok_injective hout
  have hg := inheritingPass_gain (gainLotsB 0#u64) bs st' 0#usize 1#usize (by decide) (by decide) false gQ fits h
  rw [hb] at passed
  have one : (1#usize).val = 1 := rfl
  simp only [one, Nat.sub_self] at passed
  have r0 : 0 < ((gainLotsB 0#u64).sleeves ⟨(0#usize).val, by decide⟩).shards.length :=
    inv.routed 0 (by rw [plen]; decide)
  have at0 : ((b0 0).holdings.lots (Acct.of 2#usize))[0]? = some (some blk) := by rw [h0]; simp
  obtain ⟨us0, us1⟩ := passed.us 0 r0 (Acct.of 2#usize) 0 blk at0
  obtain ⟨ca0, ca1⟩ := passed.canada 0 r0 0 rfl
  have r00 := recs 0 (by decide)
  have r01 := recs 1 (by decide)
  have st1 : l1.Stand (Function.update bsS 0 bm) := fun k => by
    by_cases hk : k = 0
    · subst hk; simpa using li
    · rw [Function.update_of_ne hk, other k hk]; exact st k
  refine ⟨by simpa using hg, other 1 (by decide), hfx, hsteps, ⟨_, st1⟩, bm, blk.pass 1 (sole 0), li, by simp [Block.pass, sec],
    fun a => ?_, fun i hi hl a => ?_, ?_, ?_, passed.gone 0 r0 0 _, ?_, ?_, passed.gone 0 r0 1 _⟩
  · refine List.ext_getElem? fun n => ?_
    rw [passed.lots 0 r0 a n, h0 a]
    split <;> rcases n with _ | n <;> simp
  · have hl' : i < ((gainLotsB 0#u64).sleeves ⟨(0#usize).val, by decide⟩).shards.length := by rw [← hlen]; exact hl
    refine List.ext_getElem? fun n => ?_
    rw [passed.lots i hl' a n, hz i hi hl' a]
    simp
  · rw [us0]; simp [pairS, r00.1, r01.1, sharesIn]
  · rw [us1]
    simp only [passTarget, lotCost, pairS, pairC, stepShare, r00.1, r01.1, sharesIn, basisIn, Option.elim]
    rw [show (50_000 + 50_000 : ℕ) = 100_000 from rfl, worth_gQ']
    exact ben_step
  · rw [pe0, ca0]; simp [pairS, r00.2, r01.2, sharesIn]
  · rw [pe0, ca1]; simp [passTarget, pairC, r00.2, r01.2, basisIn]

/-- **Ada's passing of the stock sleeve Ben's leaves is in range**, on every set of books it stands for. -/
theorem ada_fits {g0 : I64} {l1 : Inheriting}
    (h : inheritingPass (gainLotsB 0#u64) 0#usize 1#usize false gQ = Result.ok (g0, l1)) (bs : ℕ → RustSpecBooks 2 Acct)
    (inv' : LotsInv (l1.sleeves 0).index (l1.sleeves 0).shards bs) :
    PassFits (l1.sleeves 0).index (l1.sleeves 0).shards.length bs 0 gQ.val parity.val := by
  obtain ⟨-, -, -, -, -, bm, blk, li, sec, h0, hz, s0, b0, n1, p0, c0, p1⟩ := ben_pass h
  refine fits_congr li inv' (fits_block li sec h0 hz (by decide) ?_ ?_ ?_ ?_)
  · rw [s0, b0, n1]; simp [sharesIn, basisIn, passBound]
  · rw [s0, n1]; simp only [sharesIn, Option.elim, Nat.add_zero]; rw [worth_whole]; simp [passBound]
  · rw [p0, p1]; simp [sharesIn, passBound]
  · rw [c0, p1, p0]; simp only [basisIn, Option.elim]; rw [deemed_whole]; simp [passBound]

/-- **Ada's passing of the stock sleeve, the last death, deems the lot sold**: it realizes $20.00 in
Canada, the $100 the lot is worth less the $80 it cost. -/
theorem ada_gain {g0 : I64} {l1 : Inheriting}
    (h : inheritingPass (gainLotsB 0#u64) 0#usize 1#usize false gQ = Result.ok (g0, l1)) {L : Inheriting}
    {bsL : Fin 2 → ℕ → RustSpecBooks 2 Acct} (st : L.Stand bsL) (hs0 : L.sleeves 0 = l1.sleeves 0) (hfx : L.fx = parity)
    {g : I64} {L' : Inheriting} (hp : inheritingPass L 0#usize 0#usize true gQ = Result.ok (g, L')) :
    g.val = 20_00 ∧ L'.sleeves 1 = L.sleeves 1 ∧ ∃ bs' : Fin 2 → ℕ → RustSpecBooks 2 Acct, L'.Stand bs' := by
  obtain ⟨-, -, -, -, -, bm, blk, li, sec, h0, hz, -, -, -, p0, c0, -⟩ := ben_pass h
  let bs : Fin 2 → ℕ → RustSpecBooks 2 Acct := Function.update bsL 0 bm
  have st' : L.Stand bs := fun k => by
    by_cases hk : k = 0
    · subst hk; simp only [bs, Function.update_self]; rw [hs0]; exact li
    · simpa [bs, Function.update_of_ne hk] using st k
  have fits : PassFits (L.sleeves ⟨(0#usize).val, by decide⟩).index (L.sleeves ⟨(0#usize).val, by decide⟩).shards.length
      (bs ⟨(0#usize).val, by decide⟩) (0#usize).val gQ.val L.fx.val := by
    have e : (⟨(0#usize).val, by decide⟩ : Fin 2) = 0 := rfl
    rw [e, hfx, hs0]
    exact ada_fits h _ (by rw [← hs0]; exact st' 0)
  obtain ⟨out, hout, bm', -, -, -, other, li', -⟩ :=
    spec_ok_val (inheritingPass_spec L bs st' 0#usize 0#usize (by decide) (by decide) true gQ fits)
  rw [hp] at hout
  cases Result.ok_injective hout
  refine ⟨?_, other 1 (by decide), Function.update bs 0 bm', fun k => ?_⟩
  rotate_left
  · by_cases hk : k = 0
    · subst hk; simpa using li'
    · rw [Function.update_of_ne hk, other k hk]; exact st' k
  rw [inheritingPass_gain L bs st' 0#usize 0#usize (by decide) (by decide) true gQ fits hp]
  have e : (⟨(0#usize).val, by decide⟩ : Fin 2) = 0 := rfl
  simp only [↓reduceIte, e, hs0, hfx]
  have pos : 0 < (l1.sleeves 0).index.pools.val.length := Nat.lt_of_le_of_lt (Nat.zero_le _) li.purchase
  rw [Finset.sum_eq_single 0 (fun p hp hp0 => ?_) (fun h0 => absurd (Finset.mem_range.mpr pos) h0)]
  · have q := li.cache.entries 0 0 pos (by decide)
    have z : (0#usize).val = 0 := rfl
    unfold deemDelta deemValue cacheQ cacheC
    rw [z, q.1, q.2, p0, c0, deemed_whole]
    rfl
  · have q := (li.cache.entries p 0 (Finset.mem_range.mp hp) (by decide)).1
    rw [pool_none li sec h0 hz (Finset.mem_range.mp hp) hp0] at q
    have z : (0#usize).val = 0 := rfl
    unfold deemDelta cacheQ
    rw [z, q]
    rfl

/-- **A passing of a sleeve that holds nothing**: it realizes nothing and leaves that sleeve holding nothing,
the other sleeve, the rate and the steps as they were, the lots still standing for books. -/
theorem pass_empty {lots lots' : Inheriting} {bs : Fin 2 → ℕ → RustSpecBooks 2 Acct} (st : lots.Stand bs)
    {sleeve died : Usize} (hs : sleeve.val < 2) (hd : died.val < 2) (E : EmptySleeve (lots.sleeves ⟨sleeve.val, hs⟩))
    {deemed : Bool} {quote : U64} {gain : I64}
    (h : inheritingPass lots sleeve died deemed quote = Result.ok (gain, lots')) :
    gain.val = 0 ∧ EmptySleeve (lots'.sleeves ⟨sleeve.val, hs⟩) ∧
      (∀ k, k ≠ ⟨sleeve.val, hs⟩ → lots'.sleeves k = lots.sleeves k) ∧ lots'.fx = lots.fx ∧
      lots'.steps = lots.steps ∧ ∃ bs' : Fin 2 → ℕ → RustSpecBooks 2 Acct, lots'.Stand bs' := by
  have fits := fits_empty E (st ⟨sleeve.val, hs⟩) hd quote.val lots.fx.val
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
    rw [passed.lots i hi a 0, E (bs ⟨sleeve.val, hs⟩) (st _) i hi a]
    rfl
  refine ⟨?_, fun bs' inv' i hi a => ?_, other, hfx, hsteps, Function.update bs ⟨sleeve.val, hs⟩ bm, fun k => ?_⟩
  · rw [hg]
    split
    · refine Finset.sum_eq_zero fun p hp => ?_
      simp [deemDelta, (cacheQ_empty E (st _) p died.val (Finset.mem_range.mp hp) hd).1]
    · rfl
  · have hi' : i < (lots.sleeves ⟨sleeve.val, hs⟩).shards.length := by rw [← hlen]; exact hi
    have hraw : (gain, lots').2.sleeves ⟨sleeve.val, hs⟩ |>.shards.val[i]? =
        some ((gain, lots').2.sleeves ⟨sleeve.val, hs⟩ |>.shards.val[i]) :=
      List.getElem?_eq_getElem hi
    have l := rep_len (inv'.shard i _ hraw).represents (w.1 i _ hraw).represents a
    rw [none_bs i hi' a, List.length_nil] at l
    exact List.eq_nil_of_length_eq_zero l
  · by_cases hk : k = ⟨sleeve.val, hs⟩
    · subst hk; simpa using li
    · rw [Function.update_of_ne hk, other k hk]; exact st k

/-- **A death on the real lots**: the state after it holds the lots the second sleeve's passing leaves, its
gain tallies as before but the decedent's Canadian cell. -/
theorem death_real (s s1 : MState spec Unit) (da : DeathArgs) (ev : books.ledger.Death) (hev : da.death = some ev)
    (hd : ev.decedent.val < 2) {q0 q1 : U64} (hq : da.quote.val = [q0, q1]) {g0 g1 : I64} {l1 l2 : Inheriting}
    (h0 : inheritingPass s.lots 0#usize ev.decedent ev.deemed q0 = Result.ok (g0, l1))
    (h1 : inheritingPass l1 1#usize ev.decedent ev.deemed q1 = Result.ok (g1, l2))
    (h : deathPhase Lots.inheritingBI s da = Result.ok s1) :
    s1.lots = l2 ∧ ∀ i j, ¬ (i = ev.decedent.val ∧ j = 2) →
      Year.cell s1.g.tallies.gains i j = Year.cell s.g.tallies.gains i j := by
  unfold deathPhase at h
  obtain ⟨out, hp, hf⟩ := bind_returned h
  rw [hev] at hp
  obtain ⟨out', hp', post⟩ := spec_ok_val (Closes.ledger_pass_death_spec Lots.inheritingBI s.g.who
    s.g.tallies.gains s.lots da.month ev da.quote hd q0 q1 hq g0 g1 l1 l2 h0 h1)
  rw [hp] at hp'
  cases Result.ok_injective hp'
  obtain ⟨-, -, -, -, hl, hc⟩ := post
  obtain ⟨-, p, -, hg, hls, -⟩ := finish_spec hf
  refine ⟨by rw [hls, hl], fun i j hij => ?_⟩
  rw [hg]
  show Year.cell out.2.1 i j = _
  rw [hc i j]
  simp [hij]

/-- The household the month gives of the life events `es` before a death. -/
abbrev gBefore (es : List (LifeEvent Person Status)) : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  (Merrillfront.step StepExamples.plans identical zeroAssess may (StepExamples.law may.taxYear)
    (StepExamples.law may.taxYear.before) (houseD 300_00 0) mayAction { gOutL with events := es }).1

/-- The household at the month's end. -/
abbrev gEnded : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  (Merrillfront.step StepExamples.plans identical zeroAssess may (StepExamples.law may.taxYear)
    (StepExamples.law may.taxYear.before) (houseD 300_00 0) mayAction gOutL).1

/-- **Canada rolls Ben's half over to Ada**, his spouse surviving him, and deems no sale. -/
theorem ben_deemedG : (false = true) ↔ ((StepExamples.law may.taxYear .canada).shelters
    ((gBefore []).books.holdings.wrapper reading.taxable) = false ∧
    (StepExamples.law may.taxYear .canada).passing
      ((gBefore []).factsAt (reading.person 1) (StepExamples.law may.taxYear .canada).moment) (reading.person 1)
      ((gBefore []).successorsAt ((gBefore []).death (reading.person 1))) reading.taxable = .deemSale) := by
  decide +kernel

/-- **Canada deems Ada's lot sold**, no spouse surviving her. -/
theorem ada_deemedG : (true = true) ↔ ((StepExamples.law may.taxYear .canada).shelters
    ((gBefore [benDies]).books.holdings.wrapper reading.taxable) = false ∧
    (StepExamples.law may.taxYear .canada).passing
      ((gBefore [benDies]).factsAt (reading.person 0) (StepExamples.law may.taxYear .canada).moment)
      (reading.person 0) ((gBefore [benDies]).successorsAt ((gBefore [benDies]).death (reading.person 0)))
      reading.taxable = .deemSale) := by
  decide +kernel

/-- **Ben's successor is Ada alone**, while she lives. -/
theorem ben_successorG : ((gBefore []).death (reading.person 1)).successors.owners = [(reading.person (1 - 1), 1)] := by
  decide +kernel

/-- Before either death, and between them, the taxable account holds one block, of the stock sleeve's
security, and the Roth IRA is sheltered in Canada. -/
theorem lot_one (es : List (LifeEvent Person Status)) (he : es = [] ∨ es = [benDies]) :
    ((gBefore es).books.holdings.lots reading.taxable).length = 1 ∧
      ((gBefore es).books.holdings.lots reading.taxable).all (fun o => o.all (·.security == 0)) = true ∧
      (StepExamples.law may.taxYear .canada).shelters ((gBefore es).books.holdings.wrapper 1) = true := by
  rcases he with rfl | rfl <;> decide +kernel

/-- **The US steps up half the lot at Ben's death**: his half, which Ada takes. -/
theorem ben_reach : ((gBefore []).books.holdings.lots reading.taxable)[0]?.join.map (fun y =>
    (stepReach (gBefore []) (StepExamples.law may.taxYear) (reading.person 1) reading.us (reading.person 1)
        (.lot reading.taxable 0) reading.taxable 0 y +
      stepReach (gBefore []) (StepExamples.law may.taxYear) (reading.person 1) reading.us (reading.person (1 - 1))
        (.lot reading.taxable 0) reading.taxable 0 y) * rate) =
    ((gBefore []).books.holdings.lots reading.taxable)[0]?.join.map (fun y =>
      500_000_000_000 * (y.shares * stepParts (gBefore []) (StepExamples.law may.taxYear) (reading.person 1) reading.us)) := by
  decide +kernel

theorem ben_reach_at (y : Block Person ℕ) (hy : ((gBefore []).books.holdings.lots reading.taxable)[0]? = some (some y)) :
    (stepReach (gBefore []) (StepExamples.law may.taxYear) (reading.person 1) reading.us (reading.person 1)
        (.lot reading.taxable 0) reading.taxable 0 y +
      stepReach (gBefore []) (StepExamples.law may.taxYear) (reading.person 1) reading.us (reading.person (1 - 1))
        (.lot reading.taxable 0) reading.taxable 0 y) * rate =
      500_000_000_000 * (y.shares * stepParts (gBefore []) (StepExamples.law may.taxYear) (reading.person 1) reading.us) := by
  have r := ben_reach
  rw [hy, Option.join_some, Option.map_some, Option.map_some] at r
  exact Option.some.inj r

/-- Of the dead owner's blocks in an account Canada does not shelter, each is the taxable account's
block of the stock sleeve's security. -/
theorem home_lot (L : Inheriting) (hp : 0 < (L.sleeves 0).index.pools.val.length) (es : List (LifeEvent Person Status))
    (he : es = [] ∨ es = [benDies]) (m : Fin 2) :
    ∀ (acc : Fin 2) (n : ℕ) (y : Block Person ℕ), ((gBefore es).books.holdings.lots acc)[n]? = some (some y) →
      0 < y.owners.weightOf (reading.person m) →
      (StepExamples.law may.taxYear reading.canada).shelters ((gBefore es).books.holdings.wrapper acc) = false →
      acc = reading.taxable ∧ ∃ (k : Fin 2) (p : ℕ), p < (L.sleeves k).index.pools.val.length ∧
        y.security = reading.secOf k p := by
  obtain ⟨-, all, roth⟩ := lot_one es he
  intro acc n y hy _ hs
  fin_cases acc
  · refine ⟨rfl, 0, 0, hp, ?_⟩
    have mem : some y ∈ (gBefore es).books.holdings.lots reading.taxable := List.mem_of_getElem? hy
    have := List.all_eq_true.mp all _ mem
    simpa [reading] using this
  · change (StepExamples.law may.taxYear .canada).shelters ((gBefore es).books.holdings.wrapper 1) = false at hs
    rw [roth] at hs; cases hs

theorem quote_g {q0 q1 : U64} (hq : gDeathQuote.val = [q0, q1]) : q0 = gQ ∧ q1 = gQ := by
  have h : [gQ, gQ] = [q0, q1] := hq
  injection h with h1 h2
  injection h2 with h3
  exact ⟨h1.symm, h3.symm⟩

/-- **Ben's death is told as a spouse's death is** (`TieDied.DeathAt`), at any state the month's trade
and settlement leave: the joint lot, half of which the US steps up and Canada rolls over to Ada. -/
theorem ben_atG (s4 : MState spec Unit) (l4 : s4.lots = gainLotsB 0#u64)
    (g4 : s4.g.tallies.gains = gStartL.g.tallies.gains) :
    TieDied.DeathAt reading pool s4 (StepExamples.law may.taxYear) (gBefore []) gOutL benDeathG ⟨1#usize, false⟩
      benDies 1 := by
  obtain ⟨-, -, -, -, -, -, -, plen, E1⟩ := open_sleeve 0#u64
  have fxp : 0 < s4.lots.fx.val := by rw [l4]; decide
  exact
    { told := rfl
      decedent := rfl
      pre := fun ev hev => by
        cases hev
        refine ⟨by decide, fun q0 q1 hq => ?_⟩
        obtain ⟨rfl, rfl⟩ := quote_g hq
        refine ⟨fun bs st _ => ?_, fun g0 l1 h0 bs st _ => ?_⟩
        · have st0 := st 0
          rw [l4] at st0 ⊢
          exact open_fits 0#u64 (died := 1) (by decide) _ st0
        · rw [l4] at h0
          obtain ⟨-, s1, fx1, -⟩ := ben_pass h0
          have st1 := st 1
          have E : EmptySleeve (l1.sleeves 1) := by rw [s1]; exact E1
          exact fits_empty E st1 (by decide) _ _
      died := rfl
      who := rfl
      deemed_iff := ben_deemedG
      price := fun k _ => by fin_cases k <;> rfl
      fx_pos := fxp
      ca_cents := by
        funext c
        simp only [Outside.counted, Quote.count, gOutL, gExchangeL, reading]
        rw [l4]; rfl
      dated := by decide
      home := home_lot s4.lots (by rw [l4, plen]; decide) [] (.inl rfl) 1
      fits := fun q0 q1 g0 g1 l1 l2 hq h0 h1 => by
        obtain ⟨rfl, rfl⟩ := quote_g hq
        rw [l4] at h0
        obtain ⟨z0, s1, -, -, ⟨bs1, st1⟩, -⟩ := ben_pass h0
        have E : EmptySleeve (l1.sleeves ⟨(1#usize).val, by decide⟩) := by
          show EmptySleeve (l1.sleeves 1); rw [s1]; exact E1
        obtain ⟨z1, -⟩ := pass_empty st1 (sleeve := 1#usize) (by decide) (by decide) E h1
        have c : Year.cell s4.g.tallies.gains (1 : Fin 2).val 2 = 0 := by rw [g4]; rfl
        rw [c, z0, z1]
        simp [Merrillfront.Simulator.Ledger.hi]
      common := fun _ _ => ben_successorG
      share := fun bs slotOf st _ s i a n y hi hn hy => by
        obtain ⟨b0, blk, inv, -, h0, hz, -, -, E1⟩ := open_sleeve 0#u64
        have st' : (gainLotsB 0#u64).Stand bs := by rw [← l4]; exact st
        rw [l4] at hi ⊢
        obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
        · have hraw := List.getElem?_eq_getElem hi
          have len := rep_len ((st' 0).shard i _ hraw).represents (inv.shard i _ hraw).represents a
          by_cases hi0 : i = 0
          · subst hi0
            rw [len, h0] at hn
            by_cases ha : a = Acct.of 2#usize
            · subst ha
              simp only [↓reduceIte, List.length_singleton, Nat.lt_one_iff] at hn
              subst hn
              obtain ⟨len1, -, -⟩ := lot_one [] (.inl rfl)
              generalize slotOf 0 0 (Acct.of 2#usize) 0 = k at hy ⊢
              have hk : k < 1 := by rw [← len1]; exact (List.getElem?_eq_some_iff.mp hy).1
              obtain rfl : k = 0 := by omega
              have e : (stepShare (gainLotsB 0#u64).steps (Acct.of 2#usize)).getD 0 = 500_000_000_000 := rfl
              rw [e]
              exact ben_reach_at y hy
            · simp [ha] at hn
          · rw [len, hz i hi0 hi] at hn; simp at hn
        · rw [E1 (bs 1) (st' 1) i hi a] at hn; simp at hn
      us_cents := by
        funext c
        simp [Outside.counted, Quote.count, gOutL, gExchangeL, reading, nearest, Nat.mod_one]
      start := fun a stp h hr => by
        rw [l4] at h
        have e : stp = benStep := by
          simp only [gainLotsB, stepOf, benSteps, Array.make] at h
          rcases ha : a.val with _ | _ | _ | n <;> rw [ha] at h <;> simp at h
          exact h.symm
        subst e
        simp [benStep, books.postings.RATE] at hr }

/-- **Ben's death on the lots the month leaves**: both passings return; after it the stock sleeve is what
Ben's passing leaves, the bond sleeve holds nothing, the rate is one, and only Ben's Canadian gain cell
may move. -/
theorem ben_death (s4 s1 : MState spec Unit) (l4 : s4.lots = gainLotsB 0#u64)
    (h : deathPhase Lots.inheritingBI s4 benDeathG = Result.ok s1) :
    ∃ g0 l1, inheritingPass (gainLotsB 0#u64) 0#usize 1#usize false gQ = Result.ok (g0, l1) ∧
      s1.lots.sleeves 0 = l1.sleeves 0 ∧ EmptySleeve (s1.lots.sleeves 1) ∧ s1.lots.fx = parity ∧
      ∀ i j, ¬ (i = 1 ∧ j = 2) → Year.cell s1.g.tallies.gains i j = Year.cell s4.g.tallies.gains i j := by
  obtain ⟨-, -, -, -, -, -, -, -, E1⟩ := open_sleeve 0#u64
  obtain ⟨bs, st, -⟩ := s4.inv
  rw [l4] at st
  obtain ⟨⟨g0, l1⟩, h0, -⟩ := spec_ok_val (inheritingPass_spec (gainLotsB 0#u64) bs st 0#usize 1#usize (by decide)
    (by decide) false gQ (open_fits 0#u64 (died := 1) (by decide) _ (st 0)))
  obtain ⟨-, s1', fx1, -, ⟨bs1, st1⟩, -⟩ := ben_pass h0
  have E : EmptySleeve (l1.sleeves ⟨(1#usize).val, by decide⟩) := by
    show EmptySleeve (l1.sleeves 1); rw [s1']; exact E1
  obtain ⟨⟨g1, l2⟩, h1, -⟩ := spec_ok_val (inheritingPass_spec l1 bs1 st1 1#usize 1#usize (by decide) (by decide)
    false gQ (fits_empty E (st1 _) (by decide) _ _))
  obtain ⟨-, E2, other2, fx2, -⟩ := pass_empty st1 (sleeve := 1#usize) (by decide) (by decide) E h1
  rw [← l4] at h0
  obtain ⟨hl, hc⟩ := death_real s4 s1 benDeathG ⟨1#usize, false⟩ rfl (by decide) (q0 := gQ) (q1 := gQ) rfl h0 h1 h
  rw [l4] at h0
  exact ⟨g0, l1, h0, by rw [hl]; exact other2 0 (by decide), by rw [hl]; exact E2, by rw [hl, fx2, fx1],
    fun i j hij => hc i j hij⟩

/-- **Ada's death, the last, is told its gain** (`TieDied.DeathGain`), at any state Ben's leaves. -/
theorem ada_atG (s1 : MState spec Unit) {g0 : I64} {l1 : Inheriting}
    (h0 : inheritingPass (gainLotsB 0#u64) 0#usize 1#usize false gQ = Result.ok (g0, l1))
    (hs0 : s1.lots.sleeves 0 = l1.sleeves 0) (E : EmptySleeve (s1.lots.sleeves 1)) (fx1 : s1.lots.fx = parity)
    (c1 : Year.cell s1.g.tallies.gains 0 2 = 0) :
    TieDied.DeathGain reading pool s1 (StepExamples.law may.taxYear) (gBefore [benDies]) gOutL adaDeathG
      ⟨0#usize, true⟩ adaDies 0 := by
  have fxp : 0 < s1.lots.fx.val := by rw [fx1]; decide
  obtain ⟨-, -, -, -, -, bm, -, li, -⟩ := ben_pass h0
  have pos : 0 < (s1.lots.sleeves 0).index.pools.val.length := by
    rw [hs0]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) li.purchase
  exact
    { told := rfl
      decedent := rfl
      pre := fun ev hev => by
        cases hev
        refine ⟨by decide, fun q0 q1 hq => ?_⟩
        obtain ⟨rfl, rfl⟩ := quote_g hq
        refine ⟨fun bs st _ => ?_, fun g l h bs st _ => ?_⟩
        · have st0 := st 0
          rw [hs0] at st0
          show PassFits (s1.lots.sleeves 0).index (s1.lots.sleeves 0).shards.length (bs 0) 0 gQ.val s1.lots.fx.val
          rw [hs0, fx1]
          exact ada_fits h0 _ st0
        · obtain ⟨bsS, stS, -⟩ := s1.inv
          obtain ⟨-, o1, -⟩ := ada_gain h0 stS hs0 fx1 h
          have E' : EmptySleeve (l.sleeves 1) := by rw [o1]; exact E
          exact fits_empty E' (st 1) (by decide) _ _
      died := rfl
      who := rfl
      deemed_iff := ada_deemedG
      price := fun k _ => by fin_cases k <;> rfl
      fx_pos := fxp
      ca_cents := by
        funext c
        simp only [Outside.counted, Quote.count, gOutL, gExchangeL, reading]
        rw [fx1]
      dated := by decide
      home := home_lot s1.lots pos [benDies] (.inr rfl) 0
      fits := fun q0 q1 g g1 l l2 hq h h1 => by
        obtain ⟨rfl, rfl⟩ := quote_g hq
        obtain ⟨bsS, stS, -⟩ := s1.inv
        obtain ⟨z0, o1, bs', st'⟩ := ada_gain h0 stS hs0 fx1 h
        have E' : EmptySleeve (l.sleeves ⟨(1#usize).val, by decide⟩) := by
          show EmptySleeve (l.sleeves 1); rw [o1]; exact E
        obtain ⟨z1, -⟩ := pass_empty st' (sleeve := 1#usize) (by decide) (by decide) E' h1
        have c : Year.cell s1.g.tallies.gains (0 : Fin 2).val 2 = 0 := c1
        rw [c, z0, z1]
        simp [Merrillfront.Simulator.Ledger.hi] }

/-! ## 5. The run's end -/

/-- The month's trade and settlement leave the opening's lots and gain tallies. -/
theorem ld_settled (I : books.postings.Lots Lots.Inheriting) {s3 s4 : MState spec Unit}
    {r : core.result.Result Unit Unit}
    (ht : tradePhase I gConvL gStartL 0#usize () () () =
      Result.ok (core.result.Result.Ok (), s3))
    (hs : monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI zeroEngine gConvL) s3 0#usize
      () () () = Result.ok (r, s4)) :
    s4.lots = gainLotsB 0#u64 ∧ s4.g.tallies.gains = gStartL.g.tallies.gains := by
  obtain rfl : s3 = { gStartL with shell := () } := ((Prod.mk.inj (Result.ok_injective ht)).2).symm
  exact ⟨settle_keeps_lots I Lots.inheritingBI zeroEngine gConvL hs,
    congrArg (·.2.1) (TieRows.settle_rows I Lots.inheritingBI zeroEngine gConvL _ s4 0#usize () () () r hs)⟩

/-- **The last close is told as `LastIn` asks**, at any state the deaths leave: the ledger's engine and the
engine find no tax, nothing was withheld, and the ending's balances are nothing. -/
theorem ld_close {s5 : MState spec Unit}
    (kr : s5.g.tallies.rows = gStartL.g.tallies.rows) (kl : s5.g.tallies.level = twice) :
    LastIn zeroEngine gConvL s5 0#usize () zeroReadings StepExamples.plans zeroAssess zeroCarry may
      (StepExamples.law may.taxYear) (StepExamples.law may.taxYear.before) gEnded (fun _ => 0) () where
  assesses := zero_assesses kr kl
  withheld_fits := by decide +kernel
  month_fits := by scalar_tac
  told := trivial
  year_fits := trivial
  fits := by decide +kernel
  fits_before := fun _ => by decide +kernel
  sum_fits := by decide +kernel
  bill_fits := by decide +kernel

/-- **The run's last month, both owners dying in it with the joint lot, is told as `Case.ForLastDied`
asks**: May's settlement, no estimate, Ben's death as a spouse's (`ben_atG`), Ada's as the last
(`ada_atG`), and the close (`ld_close`). -/
theorem ld_for (I : books.postings.Lots Lots.Inheriting) :
    (gCaseL I).ForLastDied I reading pool zeroEngine gConvL person zeroReadings StepExamples.plans identical
      zeroAssess zeroCarry zeroAssess zeroCarry (fun _ => 0) () mayAction := by
  have laws := Tie.death_law_facts (StepExamples.law may.taxYear) Country.us Country.canada rfl rfl rfl
  have countries : ∀ j : Country, j = reading.us ∨ j = reading.canada := fun j => by cases j <;> simp [reading]
  refine ⟨ld_in I,
    fun s3 r s4 ht hs => ?_⟩
  obtain ⟨l4, g4⟩ := ld_settled I ht hs
  obtain ⟨kr, kl⟩ := quiet_kept I (s := gStartL) rfl ht hs
  have k5 : ∀ {s1 : MState spec Unit}, deathPhase Lots.inheritingBI (s4.stepped benDeathG) benDeathG = Result.ok s1 → ∀ s5,
      deathPhase Lots.inheritingBI (s1.stepped adaDeathG) adaDeathG = Result.ok s5 →
      s5.g.tallies.rows = gStartL.g.tallies.rows ∧ s5.g.tallies.level = twice := by
    intro s1 h1 s5 h5
    have a := TieRows.deathPhase_rows h1
    have b := TieRows.deathPhase_rows h5
    exact ⟨((congrArg (·.1) b).trans (congrArg (·.1) a)).trans kr,
      ((congrArg (·.2.2) b).trans (congrArg (·.2.2) a)).trans kl⟩
  refine ⟨[benDeathG], adaDeathG, [benDies], adaDies, rfl, rfl, ?_⟩
  have l4' : (s4.stepped benDeathG).lots = gainLotsB 0#u64 := by
    show ({ s4.lots with fx := benDeathG.fx, steps := benDeathG.steps } : Inheriting) = _
    rw [l4]; rfl
  refine ⟨⟨1#usize, false⟩, 1, ben_atG (s4.stepped benDeathG) l4' g4, laws.1, laws.2.1, fun h o sv => laws.2.2 h o _ sv, countries,
    ⟨trivial, rfl⟩, fun s1 h1 => ?_⟩
  obtain ⟨g0, l1, h0, hs0, E, -, hc⟩ := ben_death (s4.stepped benDeathG) s1 l4' h1
  have c1 : Year.cell s1.g.tallies.gains 0 2 = 0 := by
    rw [hc 0 2 (by decide), show (s4.stepped benDeathG).g.tallies.gains = gStartL.g.tallies.gains from g4]; rfl
  exact ⟨⟨⟨0#usize, true⟩, 0, ada_atG (s1.stepped adaDeathG) h0 hs0 E rfl c1, laws.1, fun h o sv => laws.2.2 h o _ sv,
    countries, trivial, rfl⟩, fun s5 h5 => ld_close (k5 h1 s5 h5).1 (k5 h1 s5 h5).2⟩

/-- **The run of the one month ties**, from the opening with the joint lot in May 2028, for the shell
that passes the two deaths. -/
theorem ld_tied (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) :
    Tied I reading pool zeroEngine gConvL person zeroReadings StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) 0
      may gStartL (houseD 300_00 0) :=
  opening_tied I reading pool zeroEngine gConvL person zeroReadings StepExamples.plans identical (fun _ => zeroAssess)
    (fun _ => zeroCarry) hj gStartL (houseD 300_00 0) (lotsB 0#u64) units [gainLot] title [] may (cashB _ _ _ _ _)
    (lotsB_open _ _ _ _) zeroPos (taxB 300_00 0 may (by decide) (by decide))
    (TieRows.RowsCorr.empty _ _ (fun _ => rfl) fun k t _ _ => TieRows.rowsOf_new k t)
    (TieGains.GainsCorr.empty _ _ (fun _ _ => rfl) (fun _ => rfl) (fun i j _ _ => TieGains.cell_new i j)
      fun k t _ _ => TieRows.rowsOf_new k t) (fun h => absurd h (by decide)) (fun _ _ => rfl) rfl
    (house_withheld 300_00 0 _) zero_alive (fun _ => zero_local) (fun _ => zero_agrees) (fun _ => Follows.refl _ _ _) 0

/-- **Both owners die in the run's last month holding a joint lot with a gain, and the ledger's ending
is the specification's**: from the opening alone (`ld_tied`), the household's month, Ben dying and then
Ada, told as `Case.ForLastDied` asks (`ld_for`), is a last month the ledger runs (`RanLast`) to a state
whose bill and cash stand for the household `step` gives, with the ending's balances as its dues. Each
death is told on the two sides on the real lots: Ben's half stepped up in the US and rolled over in
Canada, Ada's whole lot deemed sold in Canada (`ld_deemed`). -/
theorem ld_ran (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) :
    ∃ s', RanLast I reading pool zeroEngine gConvL gStartL gArgsL s' ∧
      CashCorr spec.taxable spec.held s'.g.cash gEnded
        (ending zeroAssess StepExamples.plans may (StepExamples.law may.taxYear)
          (StepExamples.law may.taxYear.before) gEnded (fun _ => 0) ()).balances := by
  obtain ⟨-, H⟩ := ld_tied I hj
  obtain ⟨sells, named, R⟩ := H gArgsL _ (zero_begins (by decide)) (gCaseL I) (fun _ => 0) () rfl
  have none : sells = [] := named
  subst none
  exact (R mayAction rfl).2 (ld_for I)

/-- **The deemed gain, on the specification's side**: at the month's end Ada's Canadian record has
realized $20.00 on May 20, 2028, the lot's $100 less its $80, and nothing else; the US realizes nothing
of hers. The ledger's passing of her lot returns the same $20.00 (`ada_gain`). -/
theorem ld_deemed : ((gEnded.register.realized .canada .ada).map fun r => (r.date, r.gain)) =
      [(Date.mk 2028 5 20, 20_00)] ∧ gEnded.register.realized .us .ada = [] := by
  decide +kernel

/-- The ending of that household owes nothing to either country, the examples' engine taxing nothing, and
its taxable account holds $900: the opening's $300, May's pay of $1,000, less $400 spent. -/
theorem ld_ending : ((ending zeroAssess StepExamples.plans may (StepExamples.law may.taxYear)
    (StepExamples.law may.taxYear.before) gEnded (fun _ => 0) ()).balances.map (·.amount)).sum = 0 ∧
    gEnded.owed = 0 ∧ gEnded.books.holdings.cash 0 = 900_00 := by
  decide +kernel

end Merrillfront.Simulator.Ledger.TieExamples
