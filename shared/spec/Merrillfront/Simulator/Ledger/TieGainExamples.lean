module

public import Merrillfront.Simulator.Ledger.TieExamples

/-!
# A household that opens with a taxable lot

The worked months of `TieExamples` open with no share in the taxable account. Here the same household
opens with one taxable lot, 100,000 units of the stock sleeve's security bought in March 2027 for $80 in
each country and held by Ada and Ben in equal shares, and its second account is a Roth IRA, read as
the ledger's third treatment (`rothAccount`), holding only cash. The ledger's side is the real lots
of `TieExamples`, each sleeve opened by `lots::open`, with the lot received (`gain_accepted`: `receive`
refuses none of a fresh sleeve's). The ledger opens the request that states the lot (`gain_opened`), and
the three openings `TieAny.opening_tied` takes hold of it (`gain_cash`, `gain_lots`, `gain_tax`, a year
before of no tax), so a run from it ties (`gain_tied`) in any month of 2027 after April, whatever the
shell's conversions.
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
def gainLot : OpenLot := ⟨0, 2#usize, 0#usize, gainDate, UScalar.ofNat gainDate.days, gainUnits, gainBasis, 800_000_000_000_000#u64⟩

/-- **The opening lot as the request states it**: ten ten-thousandths of a share, at the stock pool's ten
thousand ticks a share. -/
def gainStated : books.ledger.Lot := ⟨0#usize, 2#usize, ⟨2027#u128, 3#u128, 2#u128⟩, 10#u64, gainBasis⟩

/-- **The receipt of the opening lot is accepted**: none of `receive`'s refusals holds of a fresh
sleeve. -/
theorem gain_accepted : ∃ i' s', books.lots.receive intake Scheduled.poolBook (sleeve 0).index
    (sleeve 0).shards.slice gainLot.holding gainLot.pool gainLot.day gainLot.q gainLot.basis gainLot.cost =
      Result.ok (core.result.Result.Ok (), i', s') := by
  obtain ⟨b, inv, -, len, -, rec, tot⟩ := fresh 0
  obtain ⟨out, hout, post⟩ := spec_ok_val (receive_spec inv gainLot.holding gainLot.pool gainLot.acquired gainLot.day
    gainLot.q gainLot.cost gainLot.basis (by decide) (by simp [gainLot, len]) (by simp [gainLot, gainDate]))
  rcases post with ⟨r, -⟩ | ⟨-, ok, -⟩
  · exfalso
    have t0 := tot 0 (by decide); have t1 := tot 1 (by decide)
    have m : Usize.max ≥ 2 ^ 32 - 1 := by rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
    simp only [Refuses, gainLot, gainUnits, gainBasis, rec, t0.1, t0.2, t1.1, t1.2] at r
    simp [U64.max, U64.numBits, Array.make] at r
    omega
  · obtain ⟨r, i', s'⟩ := out
    simp only at ok
    subst ok
    exact ⟨i', s', hout⟩

/-- The real lots after the opening lot is received. -/
noncomputable def gainLots (day : U64) : Lots.Inheriting :=
  (lotsAt day).withSleeve 0 gain_accepted.choose gain_accepted.choose_spec.choose

theorem gainLots_eq (day : U64) : (lotsAt day).openLots [gainLot] = Result.ok (core.result.Result.Ok (), gainLots day) := by
  have one : (lotsAt day).receiveLot gainLot = Result.ok (core.result.Result.Ok (), gainLots day) :=
    Inheriting.receiveLot_eq (lotsAt day) gainLot (by
      rw [show gainLot.sleeve = 0 from rfl, lotsAt_sleeves]
      exact gain_accepted.choose_spec.choose_spec)
  rw [Inheriting.openLots, one]
  simp [Inheriting.openLots]

/-- **The ledger receives the stated lot** into the opened sleeves as the opening lot. -/
theorem gain_received (accounts : alloc.vec.Vec books.postings.Account) (level : U64) (lots : alloc.vec.Vec books.ledger.Lot)
    (month : U32) (held : Lots.Inheriting) (pair : held.pair = (lotsAt 0#u64).pair) :
    books.ledger.receive_lot Scheduled.poolBook Lots.intake held (request accounts level lots month).pools gainStated =
      Result.ok (.Ok (), held.withSleeve 0 gain_accepted.choose gain_accepted.choose_spec.choose) := by
  have mul : U64.checked_mul 10#u64 10_000#u64 = some gainUnits := by
    have h := U64.checked_mul_bv_spec 10#u64 10_000#u64
    cases e : U64.checked_mul 10#u64 10_000#u64 with
    | none => rw [e] at h; exact absurd h (by scalar_tac)
    | some u => rw [e] at h; exact congrArg some (UScalar.eq_of_val_eq (by rw [h.2.1]; rfl))
  obtain ⟨c, hc, cost⟩ := spec_ok_val (cost_of_a_share_spec 80_00#u64 gainUnits)
  have value : costOfAShareV (80_00#u64 : U64).val gainUnits.val = some 800_000_000_000_000 := by decide +kernel
  rw [value] at cost
  obtain ⟨c, rfl, hval⟩ := Option.map_eq_some_iff.mp cost
  obtain rfl : c = gainLot.cost := UScalar.eq_of_val_eq hval
  obtain ⟨r, first, post⟩ := spec_ok_val (Held.first_of_spec 2027#u128 3#u128 (Date.mk 2027 3 1) rfl rfl rfl)
  rw [ite_eq_right (by simp [U32.max, U32.numBits])] at post
  obtain ⟨n, rfl, hn⟩ := post
  have next : (Date.mk 2027 3 1).days + 1 = gainDate.days ∧ gainDate.days < 2 ^ 32 := by decide +kernel
  have day : n + 1#u64 = Result.ok gainLot.day := by
    obtain ⟨d, hd, e⟩ := spec_ok_val (U64.add_spec (x := n) (y := 1#u64) (by scalar_tac))
    rw [hd]
    refine congrArg Result.ok (UScalar.eq_of_val_eq ?_)
    rw [e, hn, show (1#u64 : U64).val = 1 from rfl, next.1]
    simp [gainLot]
  have two : (UScalar.cast .U64 2#u128 : U64) = 2#u64 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
  have sub : (2#u64 : U64) - 1#u64 = Result.ok 1#u64 := by
    obtain ⟨d, hd, e⟩ := spec_ok_val (U64.sub_spec (x := 2#u64) (y := 1#u64) (by scalar_tac))
    rw [hd]
    exact congrArg Result.ok (UScalar.eq_of_val_eq (by scalar_tac))
  have at0 : alloc.vec.Vec.index_usize (request accounts level lots month).pools 0#usize = Result.ok ⟨0#usize, 10_000#u64⟩ := rfl
  have b0 : gainBasis.index_usize 0#usize = Result.ok 80_00#u64 := rfl
  have pairs : held.sleeves 0 = ⟨(sleeve 0).index, (sleeve 0).shards.slice⟩ := by
    rw [← lotsAt_sleeves 0#u64 0]; simp only [Lots.Inheriting.sleeves, pair]
  unfold books.ledger.receive_lot
  rw [ite_eq_right (by simp [gainStated, request]), ite_eq_right (by rw [purchase_eq]; simp [gainStated])]
  simp only [gainStated, alloc.vec.Vec.index_slice_index, at0, bind_ok, lift, mul, b0, hc, first,
    core.result.Result.Insts.CoreOpsTry.branch, two, sub, day, pair_index held 0#usize (by decide), alloc.vec.Vec.deref_mut]
  have ran : books.lots.receive intake Scheduled.poolBook (held.sleeves 0).index (held.sleeves 0).shards gainLot.holding
      gainLot.pool gainLot.day gainLot.q gainLot.basis gainLot.cost = Result.ok (core.result.Result.Ok (),
        gain_accepted.choose, gain_accepted.choose_spec.choose) := by
    rw [pairs]; exact gain_accepted.choose_spec.choose_spec
  show Std.bind (books.lots.receive intake Scheduled.poolBook (held.sleeves 0).index (held.sleeves 0).shards
    gainLot.holding gainLot.pool gainLot.day gainLot.q gainLot.basis gainLot.cost) _ = _
  rw [ran, bind_ok]
  rfl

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


theorem pools_two (day : U64) (s : Fin 2) : ((lotsAt day).sleeves s).index.pools.val.length = 2 := by
  obtain ⟨-, -, -, len, -⟩ := fresh s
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
    (by simp [gainLot]) (by simp [gainLot, gainDate]) (by simp [gainLot, pools_two, -lotsAt_sleeves]) (gainLots day) (gainLots_eq day)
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

/-- **The request of the opening** with `cash` in the taxable account, `roth` in the Roth IRA and the taxable
lot. -/
def gainOf (cash roth level : U64) (month : U32) : books.ledger.Opening :=
  request (alloc.vec.Vec.from [account cash, account roth] (by simp; scalar_tac)) level
    (alloc.vec.Vec.from [gainStated] (by simp; scalar_tac)) month

/-- **The ledger opens that request to the examples' figures and the lots after the lot's receipt.** -/
theorem gain_opens (cash roth level : U64) (month : U32) (after : 5 ≤ month.val) (le : month.val ≤ 12) :
    ∃ held : Lots.Inheriting, books.ledger.open Lots.ofBooks Scheduled.poolBook Lots.intake (gainOf cash roth level month) =
      Result.ok (.Ok ⟨CloseOk.stateOf (ghostG cash roth level), held⟩) ∧ (gainLots 0#u64).sleeves = held.sleeves := by
  refine request_opens _ level _ month after le (gainLots 0#u64).sleeves fun held pair =>
    ⟨held.withSleeve 0 gain_accepted.choose gain_accepted.choose_spec.choose, ?_, ?_⟩
  · have got := gain_received (alloc.vec.Vec.from [account cash, account roth] (by simp; scalar_tac)) level
      (alloc.vec.Vec.from [gainStated] (by simp; scalar_tac)) month held pair
    obtain ⟨one, next, e1⟩ := spec_ok_val (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    set pools := (request (alloc.vec.Vec.from [account cash, account roth] (by simp; scalar_tac)) level
      (alloc.vec.Vec.from [gainStated] (by simp; scalar_tac)) month).pools
    set held1 := held.withSleeve 0 gain_accepted.choose gain_accepted.choose_spec.choose
    let stated : alloc.vec.Vec books.ledger.Lot := alloc.vec.Vec.from [gainStated] (by simp; scalar_tac)
    have first : books.ledger.receive_lots_loop.body Scheduled.poolBook intake pools stated held 0#usize =
        Result.ok (.cont (held1, one)) := by
      have item : alloc.vec.Vec.index_usize stated 0#usize = Result.ok gainStated := rfl
      simp only [books.ledger.receive_lots_loop.body, alloc.vec.Vec.index_slice_index, item, bind_ok, got, next]
      rw [ite_eq_left (by simp [stated])]
      rfl
    have last : books.ledger.receive_lots_loop.body Scheduled.poolBook intake pools stated held1 one =
        Result.ok (.done (held1, none)) := by
      simp only [books.ledger.receive_lots_loop.body]
      rw [ite_eq_right (fun lt => by
        have below : one.val < 1 := lt
        rw [e1] at below
        exact absurd below (by decide))]
    have run : books.ledger.receive_lots_loop Scheduled.poolBook intake held pools stated 0#usize =
        Result.ok (held1, none) := by
      unfold books.ledger.receive_lots_loop
      rw [loop]
      show Std.bind (books.ledger.receive_lots_loop.body Scheduled.poolBook intake pools stated held 0#usize) _ = _
      rw [first, bind_ok]
      dsimp only
      rw [loop]
      show Std.bind (books.ledger.receive_lots_loop.body Scheduled.poolBook intake pools stated held1 one) _ = _
      rw [last, bind_ok]
    unfold books.ledger.receive_lots
    show Std.bind (books.ledger.receive_lots_loop Scheduled.poolBook intake held pools stated 0#usize) _ = _
    rw [run, bind_ok]
    rfl
  · funext s
    simp only [gainLots, Lots.Inheriting.sleeves, Lots.Inheriting.withSleeve, pair]

theorem gain_opened (cash roth level day : U64) (month : U32) (after : 5 ≤ month.val) (le : month.val ≤ 12) :
    TieOpen.Opened (gainOf cash roth level month) (stateG cash roth level day) :=
  gain_opens cash roth level month after le

/-- **The request states the household's cash and figures** (`TieOpen.OpeningIn`), in any tax year, nothing
of it before the opening (`TieOpen.nothing_to_date`), whoever the owners are and however the readings read
the records; the household being any with the books at the opening and nothing on record. -/
theorem gain_cash (cash roth level : U64) (month : U32) (year : TaxYear) {person : Fin 2 → Person}
    {R : Readings Country Person (Fin 2) Item} {h : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit}
    (books : h.books = gainBooks cash.val roth.val) (paid : h.paid = []) (withheld : h.withheld = [])
    (owed : h.owed = 0) (register : h.register = .empty) :
    TieOpen.OpeningIn spec year (gainOf cash roth level month) h person R where
  figures := (TieOpen.nothing_to_date year (gainOf cash roth level month).pay (gainOf cash roth level month).annual
    (gainOf cash roth level month).tallies _ person R rfl rfl rfl
    rfl rfl (by simp [paid]) (by simp [withheld])).1
  payouts := (TieOpen.nothing_to_date year (gainOf cash roth level month).pay (gainOf cash roth level month).annual
    (gainOf cash roth level month).tallies _ person R rfl rfl rfl
    rfl rfl (by simp [paid]) (by simp [withheld])).2
  cash := by
    rw [books, (gain_fields _ _).2.2.1]
    simp [gainOf, request, cashOfs, account]
  units a ne k := by
    have a1 : a = 1 := by fin_cases a; exact absurd rfl ne; rfl
    subst a1
    unfold blockShares
    rw [books, (gain_fields _ _).2.2.2.2.1]
    fin_cases k <;> simp [gainOf, request, ledgerUnits, account, Array.repeat]
  nothing_owed := owed
  no_acquisitions _ := by rw [register]; rfl
  no_losses _ := by rw [register]; rfl

/-- **The request states the household's lots** (`TieOpen.LotsOpeningIn`): the one taxable lot, no
sheltered block. -/
theorem gain_lots (cash roth level : U64) (month : U32) {h : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit}
    (books : h.books = gainBooks cash.val roth.val) :
    TieOpen.LotsOpeningIn reading pool (gainOf cash roth level month) [gainLot] title [] h where
  stated := .cons ⟨rfl, rfl, ⟨_, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ .nil
  purchase k := by fin_cases k <;> rfl
  titled := titled
  opened := by
    obtain ⟨hw, hh, hc, hp, -⟩ := gain_fields cash.val roth.val
    rw [books, hw, hh, hc, hp]
    exact gain_run cash.val roth.val
  us_lot := by
    rw [books, (gain_fields _ _).2.2.2.1, (gain_fields _ _).1]
    decide
  ca_pool := by
    rw [books, (gain_fields _ _).2.2.2.1, (gain_fields _ _).1]
    decide
  sheltered := by simp
  unpooled := by simp

/-- **The opening of the tax** (`TieDues.OpeningIn`), in a month of 2027 after April: the year before
with no tax (`zeroPos`). -/
theorem gain_tax (cash roth : ℕ) (now : Month) (after : 5 ≤ TieDues.calendar now)
    (year : now.taxYear.year = 2027) {month : U32} (at_month : month.val = TieDues.calendar now) :
    TieDues.OpeningIn zeroReadings.country now (houseG cash roth) month zeroPos where
  month := at_month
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
    (after : 5 ≤ TieDues.calendar now) (year : now.taxYear.year = 2027) (month : U32)
    (at_month : month.val = TieDues.calendar now) (n : ℕ) :
    Tied I reading pool zeroEngine C person zeroReadings StepExamples.plans identical (fun _ => zeroAssess)
      (fun _ => zeroReads level.val) n now (stateG cash roth level day) (houseG cash.val roth.val) :=
  opening_tied I reading pool zeroEngine C person zeroReadings StepExamples.plans identical (fun _ => zeroAssess)
    (fun _ => zeroReads level.val) hj
    (stateG cash roth level day) (houseG cash.val roth.val) (gainOf cash roth level month) [gainLot] title [] now
    (gain_opened _ _ _ _ _ (at_month ▸ after) (by rw [at_month]; unfold TieDues.calendar; omega))
    (gain_cash _ _ _ _ _ rfl rfl rfl rfl rfl) (gain_lots _ _ _ _ rfl) (gain_tax _ _ now after year at_month)
    (TieRows.RowsCorr.empty _ _ (fun _ => rfl) fun k t _ _ => TieRows.rowsOf_new k t)
    (TieGains.GainsCorr.empty _ _ (fun _ _ => rfl) (fun _ => rfl) (fun i j _ _ => TieGains.cell_new i j)
      fun k t _ _ => TieRows.rowsOf_new k t) (fun h => absurd h (by omega)) (fun _ _ => rfl) rfl (house_withheld cash.val roth.val _) zero_alive (fun _ => zero_local) (fun _ => zero_agrees) (fun _ => Follows.refl _ _ _) n

end Merrillfront.Simulator.Ledger.TieExamples
