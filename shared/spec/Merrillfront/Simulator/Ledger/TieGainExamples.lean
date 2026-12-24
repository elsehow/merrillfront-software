module

public import Merrillfront.Simulator.Ledger.TieExamples

/-!
# A household that opens with a taxable lot

The worked months of `TieExamples` open with no share in the taxable account. Here the same household
opens with one taxable lot, 100,000 units of the stock sleeve's security bought in March 2027 for $80 in
each country and held by Ada and Ben in equal shares, and its second account is a Roth IRA, read as
the ledger's third treatment (`rothAccount`), holding only cash. The ledger's side is the real lots
of `TieExamples`, each sleeve opened by `lots::open`, with the shell's receipt of the lot
(`gain_accepted`: `receive` refuses none of a fresh sleeve's). The three openings `TieAny.opening_tied`
takes hold (`gain_cash`, `gain_lots`, `gain_tax`, a year before of no tax), so a run from it ties
(`gain_tied`) in any month of 2027 after April, whatever the shell's conversions.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieExamples

open Merrillfront Merrillfront.Law Merrillfront.Cast Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.TieState
  Merrillfront.Simulator.Ledger.TieMonth Merrillfront.Simulator.Ledger.TieAny
  Merrillfront.Simulator.Ledger.Lots Merrillfront.HouseholdExamples Merrillfront.RustBooks

/-- The day the opening lot was bought. -/
def gainDate : Date := Date.mk 2027 3 2
/-- The opening lot's units: 100,000 of the stock sleeve's security. -/
def gainUnits : U64 := 100_000#u64
/-- The opening lot's basis, US then Canadian: $80 in each country. -/
def gainBasis : Array U64 2#usize := Array.make 2#usize [80_00#u64, 80_00#u64]
/-- **The opening lot**: received into the purchase holding, Ada's and Ben's in equal shares, of the
stock sleeve's first pool. -/
def gainLot : OpenLot := ⟨0, 2#usize, 0#usize, gainDate, UScalar.ofNat gainDate.days, gainUnits, gainBasis, 80_00#u64⟩

/-- The opened sleeve's index has one pool, has received nothing and totals nothing, and stands for
books. -/
theorem fresh : ∃ b : RustSpecBooks 2 Acct, LotsInv index shards (fun _ => b) ∧ index.pools.val.length = 1 ∧
    index.received.val = 0 ∧ ∀ o, o < 2 → (index.totals.val[o]!).1.val = 0 ∧ (index.totals.val[o]!).2.val = 0 := by
  obtain ⟨o, ho, post⟩ := Journal.ok_of_spec (open_spec 1#usize 0#usize units)
  rw [open_eq] at ho
  obtain rfl := Result.ok_injective ho
  obtain ⟨b, -, -, -, -, len, -, -, rec, -, tot, -, -, linv⟩ := post raw count index rfl
  exact ⟨b, linv shards (by simp [shards]), by simpa using len, rec, tot⟩

/-- The lots' receipt of the opening lot is `lots::receive` on the stock sleeve. -/
theorem gain_received {day : U64} {i' s'} (h : books.lots.receive intake Scheduled.poolBook ((lotsAt day).sleeves 0).index
    ((lotsAt day).sleeves 0).shards gainLot.holding gainLot.pool gainLot.day gainLot.q gainLot.basis gainLot.cost =
      Result.ok (core.result.Result.Ok (), i', s')) :
    (lotsAt day).openLots [gainLot] = Result.ok (core.result.Result.Ok (), (lotsAt day).withSleeve 0 i' s') := by
  have one : (lotsAt day).receiveLot gainLot = Result.ok (core.result.Result.Ok (), (lotsAt day).withSleeve 0 i' s') :=
    Inheriting.receiveLot_eq (lotsAt day) gainLot h
  rw [Inheriting.openLots, one]
  simp [Inheriting.openLots]

/-- **The shell's receipt of the opening lot is accepted**: none of `receive`'s refusals holds of a fresh
sleeve. -/
theorem gain_accepted (day : U64) : ∃ lots', (lotsAt day).openLots [gainLot] = Result.ok (core.result.Result.Ok (), lots') := by
  obtain ⟨b, inv, len, rec, tot⟩ := fresh
  have inv' : LotsInv ((lotsAt day).sleeves 0).index ((lotsAt day).sleeves 0).shards (fun _ => b) := inv
  obtain ⟨out, hout, post⟩ := spec_ok_val (receive_spec inv' gainLot.holding gainLot.pool gainLot.acquired gainLot.day
    gainLot.q gainLot.cost gainLot.basis (by decide) (by rw [lotsAt_sleeves]; simp [gainLot, len]) (by simp [gainLot, gainDate]))
  rcases post with ⟨r, -⟩ | ⟨-, ok, -⟩
  · exfalso
    have t0 := tot 0 (by decide); have t1 := tot 1 (by decide)
    change Refuses index gainLot.q gainLot.basis at r
    have m : Usize.max ≥ 2 ^ 32 - 1 := by rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
    simp only [Refuses, gainLot, gainUnits, gainBasis, rec, t0.1, t0.2, t1.1, t1.2] at r
    simp [U64.max, U64.numBits, Array.make] at r
    omega
  · obtain ⟨r, i', s'⟩ := out
    simp only at ok
    subst ok
    exact ⟨_, gain_received hout⟩

/-- The accounts' wrappers: an ordinary account, then a Roth IRA read as the ledger's third treatment
(`rothAccount`). -/
def wrapperG : Fin 2 → Wrapper := ![.ordinary, rothAccount]

/-- The books before the opening lot: the two accounts holding `cash` and `roth`, no shares. -/
def emptyG (cash roth : ℕ) : Books Country Person (Fin 2) ℕ Wrapper :=
  .opening wrapperG holdingOf (cashOfs cash roth) fun j => (law2026 j).pools

/-- The opening lot's cost in each country. -/
def gainCost : Country → ℕ := reading.proceeds fun j => (gainBasis.val[j.val]!).val

theorem gain_acquires (cash roth : ℕ) : ((emptyG cash roth).acquire 0 0 gainDate 100_000 0 gainCost).isSome := by
  rw [Books.acquire_isSome]
  exact ⟨by decide, Nat.zero_le _⟩

/-- **The books at the opening**: the empty books with the opening lot acquired into the taxable
account. -/
def gainBooks (cash roth : ℕ) : Books Country Person (Fin 2) ℕ Wrapper :=
  (((emptyG cash roth).acquire 0 0 gainDate 100_000 0 gainCost).get (gain_acquires cash roth)).1

theorem gain_acquired (cash roth : ℕ) :
    (emptyG cash roth).acquire 0 0 gainDate 100_000 0 gainCost =
      some (gainBooks cash roth, (((emptyG cash roth).acquire 0 0 gainDate 100_000 0 gainCost).get (gain_acquires cash roth)).2) :=
  (Option.some_get (gain_acquires cash roth)).symm

/-- Retitling the taxable account to the purchase holding's owners leaves the holdings as they are. -/
theorem retitled : Function.update holdingOf reading.taxable (Holding.inCommon (title 2)) = holdingOf := by
  funext a; fin_cases a <;> rfl

/-- The opening's operations (`Lots.openingOps`, one lot, no sheltered block) give the books at the
opening. -/
theorem gain_run (cash roth : ℕ) : ∃ k,
    (emptyG cash roth).run (Lots.openingOps reading holdingOf title [gainLot] []) = some (gainBooks cash roth, k) := by
  have r : ∀ b : Books Country Person (Fin 2) ℕ Wrapper, b.holdings.holding = holdingOf → b.retitle holdingOf = b := by
    intro b hb; cases b; simp only [Books.retitle]; congr 1; simp only at hb; rw [← hb]
  simp only [Lots.openingOps, Lots.taxableOps, Lots.openOps, Lots.lotOps, Lots.shelterOps, List.flatMap_cons,
    List.flatMap_nil, List.map_nil, List.append_nil, List.cons_append, List.nil_append, retitled]
  have t : Function.update holdingOf reading.taxable (Holding.inCommon (title gainLot.holding.val)) = holdingOf :=
    retitled
  have q : gainLot.q.val = 100_000 := rfl
  have hold : (gainBooks cash roth).holdings.holding = holdingOf := by
    obtain ⟨pos, paidFor, drawn, hh, -, -⟩ := TieShelter.acquire_facts (gain_acquired cash roth)
    obtain ⟨-, hpf⟩ := Holdings.withdraw_accepted _ _ _ _ drawn
    rw [hh, hpf]; rfl
  rw [t, q]
  simp only [Books.run, Books.step, Option.bind_some, Option.map_some]
  rw [r _ rfl]
  change ∃ k, Option.map _ (((emptyG cash roth).acquire 0 0 gainDate 100_000 0 gainCost).bind _) = _
  rw [gain_acquired]
  simp only [Option.bind_some, r _ hold, Option.map_some]
  exact ⟨_, rfl⟩


/-- The real lots after the opening lot is received. -/
noncomputable def gainLots (day : U64) : Lots.Inheriting := (gain_accepted day).choose

theorem gainLots_eq (day : U64) : (lotsAt day).openLots [gainLot] = Result.ok (core.result.Result.Ok (), gainLots day) :=
  (gain_accepted day).choose_spec

theorem pools_one (day : U64) (s : Fin 2) : ((lotsAt day).sleeves s).index.pools.val.length = 1 := by
  obtain ⟨-, -, len, -⟩ := fresh
  rw [lotsAt_sleeves]
  exact len

theorem gain_taxable_run (cash roth : ℕ) : ∃ k,
    (emptyG cash roth).run (Lots.taxableOps reading holdingOf title [gainLot]) = some (gainBooks cash roth, k) := by
  obtain ⟨k, hk⟩ := gain_run cash roth
  rw [Lots.openingOps, Books.run_append] at hk
  cases e : (emptyG cash roth).run (Lots.taxableOps reading holdingOf title [gainLot]) with
  | none => rw [e] at hk; simp at hk
  | some x =>
    rw [e] at hk
    simp only [Lots.shelterOps, List.map_nil, Books.run, Option.bind_some, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hk
    exact ⟨x.2, by rw [← hk.1]⟩

/-- **The real lots after the opening lot stand for the books at the opening.** -/
theorem gain_reads (cash roth : ℕ) (day : U64) :
    spec.LInv (gainLots day) ∧ spec.Rep (gainLots day) (gainBooks cash roth) := by
  obtain ⟨linv, b', k, hrun, rep⟩ := Lots.opening_reads reading pool (lotsAt day) units (shell_opening day)
    (purchase_pool day) (emptyG cash roth) (by show (law2026 .us).pools .ordinary = false; decide)
    (by show (law2026 .canada).pools .ordinary = true; decide) rfl title titled [gainLot]
    (by simp [gainLot]) (by simp [gainLot, gainDate]) (by simp [gainLot, pools_one, -lotsAt_sleeves]) (gainLots day) (gainLots_eq day)
  obtain ⟨k', hk'⟩ := gain_taxable_run cash roth
  have e := hrun.symm.trans hk'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨linv, rep⟩


/-- **The books at the opening**: the accounts' wrappers, owners, cash and pooling as at the start,
nothing in the Roth IRA, and in the taxable account one block of 100,000 units of the stock sleeve's
security. -/
theorem gain_fields (cash roth : ℕ) :
    (gainBooks cash roth).holdings.wrapper = wrapperG ∧ (gainBooks cash roth).holdings.holding = holdingOf ∧
      (gainBooks cash roth).holdings.cash = cashOfs cash roth ∧
      (gainBooks cash roth).pools = (fun j => (law2026 j).pools) ∧
      (gainBooks cash roth).holdings.lots 1 = [] ∧
      ∃ blk : Block Person ℕ, (gainBooks cash roth).holdings.lots 0 = [some blk] ∧ blk.security = 0 ∧
        blk.shares = 100_000 := by
  obtain ⟨pos, paidFor, drawn, hh, hp, -⟩ := TieShelter.acquire_facts (gain_acquired cash roth)
  obtain ⟨-, hpf⟩ := Holdings.withdraw_accepted _ _ _ _ drawn
  rw [hh, hp, hpf]
  refine ⟨rfl, rfl, ?_, rfl, rfl, (emptyG cash roth).holdings.block 0 0 gainDate 100_000 pos,
    by simp [Holdings.addBlock, emptyG, Books.opening], rfl, ?_⟩
  · funext a; simp [Function.update_eq_self, emptyG, Books.opening, Holdings.addBlock]
  · simp [Holdings.block, Block.shares, Ownership.total_apportion]

/-- **The household at the opening with a taxable lot**: as `house`, its taxable account holding the
opening lot, its second account a Roth IRA holding `roth` and no shares; every year before 2027 assessed at
no tax and no base, as an opening in 2027 states its year before. -/
def houseG (cash roth : ℕ) : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit :=
  { house cash roth with books := gainBooks cash roth, assessed := fun _ Y => if Y.year < 2027 then some ⟨0, 0, 0⟩ else none }

/-- **The ledger's opening figures**: as `ghost`, the second account holding `roth` and no units. -/
def ghostG (cash roth : U64) (level : U64) : Ghost Country Person ℕ Wrapper 2 :=
  { ghost cash 0#u64 level with
    cash := ⟨alloc.vec.Vec.from [account cash, account roth] (by simp; scalar_tac), 0#i64, 0#u64⟩
    lots := gainBooks cash.val roth.val }

/-- **The ledger's opening state** with the taxable lot received, the lots dated `day`. -/
noncomputable def stateG (cash roth level day : U64) : MState spec Unit where
  g := ghostG cash roth level
  lots := gainLots day
  inv := (gain_reads cash.val roth.val day).1
  rep := (spec.rep_cash _ _ _).mpr (gain_reads cash.val roth.val day).2
  shell := ()

/-- **The opening, cash and figures** (`TieOpen.OpeningIn`), in any tax year, nothing of it before the
opening (`TieOpen.nothing_to_date`), whoever the owners are and however the readings read the records. -/
theorem gain_cash (cash roth level day : U64) (year : TaxYear) {person : Fin 2 → Person}
    {R : Readings Country Person (Fin 2) Item} :
    TieOpen.OpeningIn spec year (stateG cash roth level day) (houseG cash.val roth.val) person R where
  no_bill := rfl
  no_overdue := rfl
  figures := (TieOpen.nothing_to_date year (stateG cash roth level day).g.pay (stateG cash roth level day).g.annual (stateG cash roth level day).g.tallies _ person R rfl rfl rfl
    rfl rfl (by simp [houseG, house]) (by simp [houseG, house])).1
  payouts := (TieOpen.nothing_to_date year (stateG cash roth level day).g.pay (stateG cash roth level day).g.annual (stateG cash roth level day).g.tallies _ person R rfl rfl rfl
    rfl rfl (by simp [houseG, house]) (by simp [houseG, house])).2
  accounts := by simp [stateG, ghostG]
  cash a := by
    show (gainBooks cash.val roth.val).holdings.cash a = _
    rw [(gain_fields _ _).2.2.1]
    fin_cases a <;> simp [stateG, ghostG, cashOfs, cashOf, account]
  units a ne k := by
    have a1 : a = 1 := by fin_cases a; exact absurd rfl ne; rfl
    subst a1
    show _ = (((((gainBooks cash.val roth.val).holdings.lots 1).filterMap id).filter
      (·.security = spec.held 1 k)).map (·.shares)).sum
    rw [(gain_fields _ _).2.2.2.2.1]
    fin_cases k <;> simp [stateG, ghostG, ledgerUnits, account, Array.repeat]
  nothing_owed := rfl
  no_acquisitions _ := rfl
  no_losses _ := rfl

/-- **The opening of the lots** (`TieOpen.LotsOpeningIn`): the one taxable lot, no sheltered block. -/
theorem gain_lots (cash roth level day : U64) :
    TieOpen.LotsOpeningIn reading pool (lotsAt day) units [gainLot] title [] (stateG cash roth level day)
      (houseG cash.val roth.val) where
  shell := shell_opening day
  purchase := purchase_pool day
  holdings := by simp [gainLot]
  pools := by simp [gainLot, pools_one, -lotsAt_sleeves]
  days := by simp [gainLot, gainDate]
  received := gainLots_eq day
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

/-- **The opening of the tax** (`TieDues.OpeningIn`), in a month of 2027 after April: the year before
with no tax (`zeroPos`). -/
theorem gain_tax (cash roth : ℕ) (now : Month) (after : 5 ≤ TieDues.calendar now)
    (year : now.taxYear.year = 2027) :
    TieDues.OpeningIn zeroReadings.country now (houseG cash roth) zeroPos zeroOwing where
  built := zero_opens _ after (by unfold TieDues.calendar; omega)
  assessed_before k := by
    simp only [show 3 ≤ TieDues.calendar now by omega, ↓reduceIte]
    rcases TieDues.fin2 k with rfl | rfl <;> simp [houseG, zeroPos, TaxYear.before, year]
  base_before k := by
    rcases TieDues.fin2 k with rfl | rfl <;> simp [houseG, zeroPos, TaxYear.before, year]
  this_unassessed k := by simp [houseG, year]
  withheld_before k := by
    rcases TieDues.fin2 k with rfl | rfl <;> simp [houseG, house, zeroPos, Withheld.toward]
  paid_before k := by rcases TieDues.fin2 k with rfl | rfl <;> simp [houseG, house, zeroPos, TaxDue.onAccount]
  paid_this k := by rcases TieDues.fin2 k with rfl | rfl <;> simp [houseG, house, zeroPos, TaxDue.onAccount]
  nothing_later _ Y hY := by simp [houseG, house, TaxDue.onAccount]; omega
  dated := by simp [TieDues.Dated, houseG, house]

/-- **A run from the opening with a taxable lot ties**, from any month of 2027 after April, whatever the
shell's conversions `C`. -/
theorem gain_tied (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) {Level Spending Market Paid Receipt E : Type}
    (C : Conv spec Unit Level Spending Market Paid Receipt E Unit) (cash roth level day : U64) (now : Month)
    (after : 5 ≤ TieDues.calendar now) (year : now.taxYear.year = 2027) (n : ℕ) :
    Tied I reading pool zeroEngine C person zeroReadings StepExamples.plans identical (fun _ => zeroAssess)
      (fun _ => zeroReads level.val) n now (stateG cash roth level day) (houseG cash.val roth.val) :=
  opening_tied I reading pool zeroEngine C person zeroReadings StepExamples.plans identical (fun _ => zeroAssess)
    (fun _ => zeroReads level.val) hj
    (stateG cash roth level day) (houseG cash.val roth.val) (lotsAt day) units [gainLot] title [] now
    (gain_cash _ _ _ _ _) (gain_lots _ _ _ _) zeroPos (gain_tax _ _ now after year)
    (TieRows.RowsCorr.empty _ _ (fun _ => rfl) fun k t _ _ => TieRows.rowsOf_new k t)
    (TieGains.GainsCorr.empty _ _ (fun _ _ => rfl) (fun _ => rfl) (fun i j _ _ => TieGains.cell_new i j)
      fun k t _ _ => TieRows.rowsOf_new k t) (fun h => absurd h (by omega)) (fun _ _ => rfl) rfl (house_withheld cash.val roth.val _) zero_alive (fun _ => zero_local) (fun _ => zero_agrees) (fun _ => Follows.refl _ _ _) n

end Merrillfront.Simulator.Ledger.TieExamples
