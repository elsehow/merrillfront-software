module

public import Merrillfront.Simulator.Ledger.LotsPriced
public import Merrillfront.Simulator.Ledger.RealEngine
public import Merrillfront.Simulator.Ledger.RealSales
public import Merrillfront.Simulator.Ledger.TieAny
public import Merrillfront.Simulator.Step.Examples

/-!
# Months the tie reaches: worked examples

`TieAny.Tied` speaks of every month whose `Case.For` holds and says nothing of a month whose `Case.For`
cannot hold. Here, for an invented household, concrete months are shown to satisfy every hypothesis.

The household: Ada and Ben (`Core/Cast.lean`), US citizens resident in Canada, with two accounts: an
ordinary taxable account they hold in common in equal shares, kept by the US by lot and by Canada by
pool under the encoded law (`StepExamples.law`), and Ada's RRSP, which opens with one block of the stock
sleeve's security (`rrspLot`), sheltered by both countries and pooled by neither, as the tie takes
every account but the taxable one to be (`TieTradeMonth.GateIn.sheltered`); no month here draws from
it. The ledger's side is the real lots, each sleeve opened by `lots::open` (section 1), and a shell
whose conversions are constants (section 3).

* Section 2: the household and the ledger's opening state, and the three openings `opening_tied` takes
  (`opening_cash`, `opening_lots`, `opening_tax`), the year before of no tax (`zeroPos`, `zeroOwing`);
  openings with a year before that had tax are in `TieOpeningExamples`.
* Section 4: **a quiet May** (`may_for`), the opening month: a pay into the taxable account and flexible
  spending paid from it, no order, no life event; the run from it ties (`may_tied`), and May is fed to that tie
  from its statement alone, its sales named there as none (`may_ran`).
* Section 5: **a July that trades in the RRSP** (`july_for`), the opening month: the order sells half of
  the RRSP's block and buys as much of the bond sleeve's security (`july_trade`, `july_returns`), the pay
  and spending as in May; the run from it ties (`july_tied`), and July is fed to that tie from its
  statement alone, its sales named there as the RRSP's one sale (`july_shelter`) and no taxable one
  (`july_taxable`) (`july_ran`). Its basket leaves nothing to match: the RRSP, which both countries
  shelter, leaves no loss, and the rule's two proved checks accept its one purchase (`july_gate`, as
  `TieTradeMonth.GateIn` asks).
* Section 6: **a December that closes the year** (`dec_for`), the opening month, quiet as May but for its
  close (`TieMonth.CloseIn`: the ledger closes in December and the ledger's taxes fit the close,
  `zero_assesses`); the run from it, January on, ties (`dec_tied`), and December is fed to that tie from
  its statement alone (`dec_ran`).
* Section 7: **a February that assesses the year before** (`feb_for`), from a state built to stand for the
  household with 2028 closed (`feb_inv`), a balance of Canadian tax left to pay: the assessment is the
  close's tax indexed (`feb_indexed`, `IndexedLaw.TodaysLawIndexed`), and the month is fed to
  `TieAny.month`, to a state that stands for the household with 2028 assessed (`feb_ran`).

What the examples do not show, each a choice made to keep them small:
* the readings read nothing (`zeroReadings`): the ledger's pay, leave, benefit, withholding and payout
  figures stay at nothing, whatever is paid; so nothing is withheld from the pay;
* the tax engine assesses nothing, and so does the ledger's tax engine, but for 2028 in February
  (`febAssess`): Canada's tax of 300 dollars, given, not derived from the household's records of 2028,
  which are empty;
* February starts from a built state (`febState`), not one a run reached, the examples' shell keeping
  one calendar month (`TieChain` chains December, January and February from the opening, its shell
  counting the months);
* the taxable account holds no shares (`TieGainExamples` opens one that holds a lot, from which a run
  ties, and `TieGainJuly` sells half of it), and the growth pays no interest and no payout;
* July's order trades only in the RRSP, with no fee and no charge (a sheltered trade is charged nothing,
  `ShelterGiven.free`), so its taxable sales, purchases and fee are none; `TieGainJuly`'s sells and buys
  in the taxable account, with a fee and charges, at a gain, so its gate is told of no loss sale.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieExamples

open Merrillfront Merrillfront.Law Merrillfront.Cast Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.TieState
  Merrillfront.Simulator.Ledger.TieMonth Merrillfront.Simulator.Ledger.TieAny
  Merrillfront.HouseholdExamples Merrillfront.RustBooks

/-! ## 1. The opening of the real lots -/

section Open

open Merrillfront.Simulator.Ledger.Lots

/-- Each owner's units of a holding: one each. -/
def ones : Array U64 2#usize := Array.make 2#usize [1#u64, 1#u64]

/-- The units of the three holdings of each sleeve: one each to Ada and Ben. -/
def units : Array (Array U64 2#usize) 3#usize := Array.make 3#usize [ones, ones, ones]

theorem title_ones_some : books.lots.title ones ⦃ out => out.isSome ⦄ := by
  unfold books.lots.title
  rw [Figures.ix0 ones rfl, Figures.ix1 ones rfl]
  have sum := U64.checked_add_bv_spec 1#u64 1#u64
  simp only [lift, bind_ok]
  cases added : U64.checked_add 1#u64 1#u64 with
  | none => rw [added] at sum; exact absurd sum (by scalar_tac)
  | some total =>
    rw [added] at sum
    have ne : total ≠ 0#u64 := fun e => by rw [e] at sum; simp at sum
    have one : (1#u64 != 0#u64) = true := by decide
    simp only [ne, ↓reduceIte, one]
    step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new books.Part) _ (by simp; scalar_tac) as ⟨o1, h1⟩
    step with alloc.vec.Vec.push_spec o1 _ (by simp [h1]; scalar_tac) as ⟨o2, h2⟩
    simp

theorem title_ones : books.lots.title ones ⦃ out => ∃ v, out = some v ∧ OwnersOk v ∧ parts v = titleOf ones ⦄ := by
  obtain ⟨o, ho, post⟩ := Journal.ok_of_spec (title_spec ones)
  obtain ⟨o', ho', some⟩ := Journal.ok_of_spec title_ones_some
  rw [ho] at ho'
  obtain rfl := Result.ok_injective ho'
  rw [ho]
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.mp some
  exact (WP.spec_ok _).mpr ⟨v, rfl, post v rfl⟩

theorem units_ix (i : Usize) (hi : i.val < 3) : units.index_usize i = Result.ok ones := by
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases this with h | h | h <;> simp [Array.index_usize, units, h]

/-- **`blank` makes the books of the units.** -/
theorem blank_units : ∃ raw, books.lots.blank units = Result.ok (some raw) := by
  suffices h : books.lots.blank units ⦃ out => out.isSome ⦄ by
    obtain ⟨o, ho, isSome⟩ := Journal.ok_of_spec h
    obtain ⟨raw, rfl⟩ := Option.isSome_iff_exists.mp isSome
    exact ⟨raw, ho⟩
  unfold books.lots.blank
  rw [units_ix 0#usize (by decide)]
  step with title_ones as ⟨o0, first, e0, g0, _⟩
  subst e0
  simp only
  rw [units_ix 1#usize (by decide)]
  step with title_ones as ⟨o1, second, e1, g1, _⟩
  subst e1
  simp only
  rw [units_ix 2#usize (by decide)]
  step with title_ones as ⟨o2, purchase, e2, g2, _⟩
  subst e2
  simp only
  let dummy : Holding ℕ := Holding.inCommon g0.ownership
  step with new_spec (J := 2) (W := Acct) 2#usize rfl id (fun _ => dummy) (fun j _ => decide (j.val = 1))
    as ⟨shard, len, rep⟩
  have st0 : Opened' shard (Books.opening id (fun _ => dummy) (fun _ => 0) (fun j _ => decide (j.val = 1))) 0 [] :=
    ⟨⟨rep, len, rfl, rfl, fun _ _ => rfl, fun a lt => absurd lt (Nat.not_lt_zero _)⟩, rfl, rfl,
      fun a lt => absurd lt (Nat.not_lt_zero _)⟩
  step with Lots.pooled_spec as ⟨flags, hflags⟩
  step with open_next' st0 flags hflags first g0 (by omega) as ⟨_, shard1, b1, st1⟩
  step with open_next' st1 flags hflags second g1 (by omega) as ⟨_, shard2, b2, st2⟩
  step with open_next' st2 flags hflags purchase g2 (by omega) as ⟨_, shard3, b3, st3⟩
  simp

/-- The pool each sleeve buys: the first for stock, the second for bonds. -/
def purchase : Array Usize 2#usize := Array.make 2#usize [0#usize, 1#usize]

/-- **`lots::open` opens each sleeve of two pools for the units**, with the pool it buys. -/
theorem opened (s : Fin 2) : ∃ sl, books.lots.open ofBooks 2#usize (purchase.val[s.val]'(by simp; omega)) units =
    Result.ok (some sl) := by
  suffices h : books.lots.open ofBooks 2#usize (purchase.val[s.val]'(by simp; omega)) units ⦃ out => out.isSome ⦄ by
    obtain ⟨o, ho, isSome⟩ := Journal.ok_of_spec h
    obtain ⟨sl, rfl⟩ := Option.isSome_iff_exists.mp isSome
    exact ⟨sl, ho⟩
  have inside : ¬ purchase.val[s.val]'(by simp; omega) ≥ 2#usize := by fin_cases s <;> decide
  unfold books.lots.open
  simp only [inside, ↓reduceIte]
  step with open_cache 2#usize as ⟨cache, losses, hcache⟩
  unfold books.lots.GROUP
  step as ⟨rest, hrest⟩
  have ne : rest ≠ 0#usize := fun e => by rw [e] at hrest; simp at hrest
  simp only [ne, ↓reduceIte, bind_ok]
  step as ⟨whole, hwhole⟩
  step as ⟨count, hcount⟩
  obtain ⟨raw, made⟩ := blank_units
  obtain ⟨v, hv, -⟩ := blanks_some made count.val count (alloc.vec.Vec.new _) rfl (by simp; scalar_tac)
  rw [hv]
  simp

/-- The sleeve `lots::open` opens. -/
noncomputable def sleeve (s : Fin 2) : books.lots.Sleeve books.Books := (opened s).choose

theorem open_eq (s : Fin 2) :
    books.lots.open ofBooks 2#usize (purchase.val[s.val]'(by simp; omega)) units = Result.ok (some (sleeve s)) :=
  (opened s).choose_spec

/-- **What an opened sleeve is**: it stands for books with no block and no record, has two pools and buys
its own, and has received nothing and totals nothing. -/
theorem fresh (s : Fin 2) : ∃ b : RustSpecBooks 2 Acct,
    LotsInv (sleeve s).index (sleeve s).shards.slice (fun _ => b) ∧ (∀ a, b.holdings.lots a = []) ∧
      (sleeve s).index.pools.val.length = 2 ∧ (sleeve s).index.purchase_pool = purchase.val[s.val]'(by simp; omega) ∧
      (sleeve s).index.received.val = 0 ∧
      ∀ o, o < 2 → ((sleeve s).index.totals.val[o]!).1.val = 0 ∧ ((sleeve s).index.totals.val[o]!).2.val = 0 := by
  obtain ⟨o, ho, post⟩ := Journal.ok_of_spec (open_spec 2#usize (purchase.val[s.val]'(by simp; omega)) units)
  rw [open_eq] at ho
  obtain rfl := Result.ok_injective ho
  obtain ⟨b, inv, empty, -, -, len, buys, rec, tot⟩ := post _ rfl
  exact ⟨b, inv, empty, by simpa using len, buys, rec, tot⟩

/-- **The real lots at the opening**, each sleeve opened by `lots::open`, the month's date `day`. -/
noncomputable def lotsAt (day : U64) : Inheriting where
  pair := Array.make 2#usize [sleeve 0, sleeve 1]
  bought := alloc.vec.Vec.new _
  titles := Array.repeat 3#usize ⟨units.val[0]!, false⟩
  steps := Array.repeat 3#usize none
  fx := 1_000_000#u64
  day := day
  gains := Array.repeat 2#usize (Array.repeat 3#usize 0#i64)
  rows := Array.repeat 2#usize (Array.repeat 2#usize (alloc.vec.Vec.new _))

@[simp] theorem lotsAt_sleeves (day : U64) (s : Fin 2) :
    (lotsAt day).sleeves s = ⟨(sleeve s).index, (sleeve s).shards.slice⟩ := by
  fin_cases s <;> rfl

theorem shell_opening (day : U64) (s : Fin 2) : ShellOpening (lotsAt day) s units :=
  ⟨⟨2#usize, _, sleeve s, open_eq s, lotsAt_sleeves day s⟩⟩

theorem purchase_pool (day : U64) (s : Fin 2) : ((lotsAt day).sleeves s).index.purchase_pool.val = s.val := by
  obtain ⟨-, -, -, -, buys, -⟩ := fresh s
  rw [lotsAt_sleeves, buys]
  fin_cases s <;> rfl

end Open

/-! ## 2. The household and the ledger's opening state -/

/-- Ada and Ben, in equal shares. -/
def joint : Ownership Person := ⟨[(.ada, 1), (.ben, 1)], by decide, by decide⟩

/-- The two owners of the ledger: Ada, then Ben. -/
def person : Fin 2 → Person := ![.ada, .ben]

/-- **How the ledger's lots read the household**: the taxable account is the first; sleeve `s`'s pool
`p` is the security `2 p + s`; the RRSP holds of each sleeve the security of its first pool. -/
def reading : Lots.Reading Country Person ℕ 2 where
  us := .us
  canada := .canada
  taxable := 0
  person := person
  secOf s p := 2 * p + s.val
  held _ k := k.val
  us_ne_canada := by decide
  person_inj := by decide
  secOf_inj s p s' p' e := by
    have := s.isLt; have := s'.isLt
    constructor
    · ext; omega
    · omega

/-- The stock sleeve buys the first pool, the bond sleeve the second (`purchase`). -/
def pool : Fin 2 → ℕ := fun k => k.val

/-- The household's owners of each of the three holdings of a sleeve. -/
def title (_ : ℕ) : Ownership Person := joint

/-- The accounts: the taxable one held in common by Ada and Ben in equal shares, the RRSP Ada's. -/
def holdingOf : Fin 2 → Holding Person := ![Holding.inCommon joint, Holding.inCommon (.sole .ada)]

/-- The accounts' wrappers: an ordinary account, then an RRSP. -/
def wrapperOf : Fin 2 → Wrapper := ![.ordinary, .rrsp]

/-- **How an account of the ledger's third treatment is read**, neither taxable nor pretax: as a Roth
IRA whose owner's election under Art. XVIII(7) of the treaty is in force, to which nothing has been
contributed while its owner was resident in Canada, and whose every payout is a qualified
distribution (`Law.Wrapper.rothIra`). These are the household's facts, not the ledger's
(`TieAny`'s reach note). -/
def rothAccount : Wrapper := .rothIra true false true

/-- **The reading exists, and both laws shelter it under its facts**: the step's plans do not count a
`rothAccount` a plan, pay out of it withholding nothing toward either country, and neither return reads
its payout (`Law.Wrapper.pension`); every year's US and Canadian law shelters it, as a trading month
takes of every account but the taxable one (`TieTradeMonth.GateIn.sheltered`). -/
theorem roth_reading : StepExamples.plans.plan rothAccount = false ∧ StepExamples.plans.payout rothAccount = true ∧
    (∀ amount j, StepExamples.plans.minimum rothAccount amount j = 0) ∧ rothAccount.pension = none ∧
    ∀ y j, (StepExamples.law y j).shelters rothAccount = true := by
  refine ⟨by decide, by decide, fun amount j => by cases j <;> rfl, rfl, fun y j => ?_⟩
  by_cases e : y = 2026
  · subst e; cases j <;> rfl
  · cases j <;> simp only [StepExamples.law, e, ↓reduceDIte] <;> exact rfl

/-- The accounts' cash: `cash` in the taxable account, `rrsp` in the RRSP. -/
def cashOfs (cash rrsp : ℕ) : Fin 2 → ℕ := ![cash, rrsp]

/-- The books before the RRSP's block: the two accounts holding `cash` and `rrsp` and no shares, each
country keeping its records as its 2026 law pools. -/
def emptyBooks (cash rrsp : ℕ) : Books Country Person (Fin 2) ℕ Wrapper :=
  .opening wrapperOf holdingOf (cashOfs cash rrsp) fun j => (law2026 j).pools

/-- The units the RRSP opens with of the stock sleeve's security. -/
def rrspUnits : ℕ := 1_000

/-- **The RRSP's opening block**: `rrspUnits` units of the stock sleeve's security, bought in March 2027
at one dollar in each country. -/
def rrspLot : Lots.ShelterLot Country ℕ 2 := ⟨1, 0, Date.mk 2027 3 2, rrspUnits, fun _ => 1_00⟩

theorem rrsp_acquires (cash rrsp : ℕ) :
    ((emptyBooks cash rrsp).acquire 1 0 (Date.mk 2027 3 2) rrspUnits 0 fun _ => 1_00).isSome := by
  rw [Books.acquire_isSome]
  exact ⟨by decide, Nat.zero_le _⟩

/-- **The books at the opening**: the empty books with the RRSP's block acquired into them. -/
def openBooks (cash rrsp : ℕ) : Books Country Person (Fin 2) ℕ Wrapper :=
  (((emptyBooks cash rrsp).acquire 1 0 (Date.mk 2027 3 2) rrspUnits 0 fun _ => 1_00).get
    (rrsp_acquires cash rrsp)).1

/-- **The household at the opening**, with `cash` in the taxable account and `rrsp` in the RRSP: Ada and
Ben married, everyone a US citizen resident in Canada, their heirs their children, no payment, tax or
withholding on record; every year before 2028 assessed at no tax and no base, as an opening in 2028
states its year before. -/
def house (cash rrsp : ℕ) : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit where
  facts p := ⟨p ≠ .eve, Cast.spouse p, inCanada p⟩
  heirs
    | .ada | .ben => children
    | .cy => ⟨[(.di, 1), (.eve, 1)], by decide, by decide⟩
    | .di | .eve => .sole .cy
  spouse_other := by intro p; cases p <;> simp [Cast.spouse]
  books := openBooks cash rrsp
  register := .empty
  carried := ()
  assessed _ Y := if Y.year < 2028 then some ⟨0, 0, 0⟩ else none

/-- **A year before with no tax**, as an opening states it (`ledger::Position`): nothing assessed, withheld
or paid toward it, no base, and nothing paid toward the opening year. -/
def zeroPos : books.ledger.Position :=
  ⟨Array.repeat 2#usize 0#i64, Array.repeat 2#usize 0#u64, Array.repeat 2#usize 0#u64,
    Array.repeat 2#usize 0#u64, Array.repeat 2#usize 0#u64, Array.repeat 2#usize 0#u64⟩

/-- The close of a year with no tax: nothing left, withheld or to base the next year's instalments on. -/
def zeroClose : books.ledger.Closing :=
  ⟨Array.repeat 2#usize 0#i64, Array.repeat 2#usize 0#u64, Array.repeat 2#usize 0#u64⟩

/-- **The tax owing an opening after April makes of a year before with no tax** (`ledger::opening_owing`):
the year before closed with nothing left, assessed and its balances fallen due; nothing of this year. -/
def zeroOwing : books.ledger.Owing :=
  ⟨{ base := Array.repeat 2#usize 0#u64, demanded := Array.repeat 2#usize 0#u64, closed := some zeroClose,
      assessed := true, settled := Array.repeat 2#usize true }, books.ledger.EMPTY_DUES⟩

/-- **An opening after April with no tax the year before opens owing `zeroOwing`**, in its month of the
calendar. -/
theorem zero_opens (c : ℕ) (after : 5 ≤ c) (le : c ≤ 12) :
    ∃ m : U32, m.val = c ∧ books.ledger.opening_owing m zeroPos = Result.ok (core.result.Result.Ok zeroOwing) := by
  have b : c ≤ UScalar.cMax .U32 := by
    have : UScalar.cMax .U32 = 4294967295 := by decide
    omega
  refine ⟨UScalar.ofNat c b, by simp [UScalar.ofNat, UScalar.ofNatCore_val_eq], ?_⟩
  have hm : (UScalar.ofNat c b : U32).val = c := by simp [UScalar.ofNat, UScalar.ofNatCore_val_eq]
  have fits : TieDues.OpeningFits (UScalar.ofNat c b : U32).val zeroPos := by
    rw [hm]
    refine ⟨by omega, le, fun h => absurd h (by omega), fun k => ?_⟩
    rcases TieDues.fin2 k with rfl | rfl <;> simp [zeroPos, TieDues.LeftFits]
  rw [TieDues.opening_owing_eq _ zeroPos fits (by omega) (Array.repeat 2#usize 0#i64)
    (fun k => by rcases TieDues.fin2 k with rfl | rfl <;> simp [zeroPos])]
  unfold TieDues.openedBefore TieDues.openedThis zeroOwing zeroClose books.ledger.EMPTY_DUES
  simp [hm, show 2 < c by omega, show 4 < c by omega, zeroPos]
  rfl

/-- The ledger's taxable account, holding `cash` and no units. -/
def account (cash : U64) : books.postings.Account := ⟨cash, Array.repeat 2#usize 0#u64⟩

/-- The ledger's RRSP, holding `rrsp` and `rrspUnits` units of the stock sleeve. -/
def rrspAccount (rrsp : U64) : books.postings.Account := ⟨rrsp, Array.make 2#usize [1_000#u64, 0#u64]⟩

/-- **The ledger's opening figures**: the two accounts, nothing billed, owed, paid, withheld or
received, the year before closed with no tax (`zeroOwing`), at the price level `level`. -/
def ghost (cash rrsp : U64) (level : U64) : Ghost Country Person ℕ Wrapper 2 where
  cash := ⟨alloc.vec.Vec.from [account cash, rrspAccount rrsp] (by simp; scalar_tac), 0#i64, 0#u64⟩
  tallies := ⟨Array.repeat 2#usize (Array.repeat 3#usize 0#i64),
    Array.repeat 2#usize (Array.repeat 2#usize (alloc.vec.Vec.new _)), Array.repeat 2#usize (Array.repeat 2#usize 0#u64),
    Array.repeat 2#usize (Array.repeat 3#usize 0#u64), Array.repeat 2#usize 0#u64, level⟩
  who := ⟨0#usize, none, Array.repeat 2#usize 1#u64, Array.repeat 2#usize none⟩
  pay := ⟨Array.repeat 2#usize (Array.repeat 2#usize 0#u64)⟩
  annual := ⟨Array.repeat 2#usize (Array.repeat 4#usize 0#u64), Array.repeat 2#usize (Array.repeat 2#usize 0#u64),
    Array.repeat 2#usize (Array.repeat 2#usize 0#u64)⟩
  owing := zeroOwing
  estimate := Array.repeat 2#usize 0#u64
  lots := openBooks cash.val rrsp.val
  posted := []

/-- The real lots' specification for this household. -/
abbrev spec := Lots.inheritingSpec (W := Wrapper) (Z := Acct) reading pool

theorem rrsp_acquired (cash rrsp : ℕ) :
    (emptyBooks cash rrsp).acquire 1 0 (Date.mk 2027 3 2) rrspUnits 0 (fun _ => 1_00) =
      some (openBooks cash rrsp, (((emptyBooks cash rrsp).acquire 1 0 (Date.mk 2027 3 2) rrspUnits 0
        fun _ => 1_00).get (rrsp_acquires cash rrsp)).2) :=
  (Option.some_get (rrsp_acquires cash rrsp)).symm

/-- **The books at the opening**: the accounts' wrappers, owners, cash and pooling as at the start, no
lot in the taxable account, and in the RRSP one block of `rrspUnits` units of the stock sleeve's
security. -/
theorem open_fields (cash rrsp : ℕ) :
    (openBooks cash rrsp).holdings.wrapper = wrapperOf ∧ (openBooks cash rrsp).holdings.holding = holdingOf ∧
      (openBooks cash rrsp).holdings.cash = cashOfs cash rrsp ∧
      (openBooks cash rrsp).pools = (fun j => (law2026 j).pools) ∧
      (openBooks cash rrsp).holdings.lots 0 = [] ∧
      ∃ blk : Block Person ℕ, (openBooks cash rrsp).holdings.lots 1 = [some blk] ∧ blk.security = 0 ∧
        blk.shares = rrspUnits := by
  obtain ⟨pos, paidFor, drawn, hh, hp, -⟩ := TieShelter.acquire_facts (rrsp_acquired cash rrsp)
  obtain ⟨-, hpf⟩ := Holdings.withdraw_accepted _ _ _ _ drawn
  rw [hh, hp, hpf]
  refine ⟨rfl, rfl, ?_, rfl, rfl, (emptyBooks cash rrsp).holdings.block 1 0 (Date.mk 2027 3 2) rrspUnits pos,
    by simp [Holdings.addBlock, emptyBooks, Books.opening], rfl, ?_⟩
  · funext a; simp [Function.update_eq_self, emptyBooks, Books.opening, Holdings.addBlock]
  · simp [Holdings.block, Block.shares, Ownership.total_apportion]

theorem opening_eq (cash rrsp : ℕ) :
    Books.opening (openBooks cash rrsp).holdings.wrapper (openBooks cash rrsp).holdings.holding
      (openBooks cash rrsp).holdings.cash (openBooks cash rrsp).pools = emptyBooks cash rrsp := by
  obtain ⟨hw, hh, hc, hp, -⟩ := open_fields cash rrsp
  rw [hw, hh, hc, hp]
  rfl

theorem taxable_run (cash rrsp : ℕ) :
    (emptyBooks cash rrsp).run (Lots.taxableOps reading holdingOf title []) = some (emptyBooks cash rrsp, 0) := by
  have e : Function.update holdingOf reading.taxable (Holding.inCommon (title 2)) = holdingOf := by
    funext a; fin_cases a <;> rfl
  simp only [Lots.taxableOps, Lots.openOps, List.flatMap_nil, List.nil_append, Books.run, Books.step,
    Option.bind_some, Option.map_some, e]
  rfl

theorem shelter_ran (cash rrsp : ℕ) :
    ∃ ch, (emptyBooks cash rrsp).run (Lots.shelterOps [rrspLot]) = some (openBooks cash rrsp, ch) := by
  simp only [Lots.shelterOps, List.map_cons, List.map_nil, Books.run, Books.step, rrspLot]
  rw [rrsp_acquired]
  exact ⟨_, rfl⟩

theorem opening_run (cash rrsp : ℕ) :
    ∃ k, (Books.opening (openBooks cash rrsp).holdings.wrapper (openBooks cash rrsp).holdings.holding
      (openBooks cash rrsp).holdings.cash (openBooks cash rrsp).pools).run
      (Lots.openingOps reading (openBooks cash rrsp).holdings.holding title [] [rrspLot]) =
        some (openBooks cash rrsp, k) := by
  obtain ⟨ch, hs⟩ := shelter_ran cash rrsp
  refine ⟨0 + ch, ?_⟩
  rw [opening_eq, (open_fields cash rrsp).2.1, Lots.openingOps, Books.run_append, taxable_run, Option.bind_some]
  dsimp only
  rw [hs]
  rfl

theorem titled : ∀ i, i < 3 → (title i).owners =
    (Lots.titleOf (units.val[i]!)).map fun e => (reading.who e.1, e.2) := by
  intro i hi
  have : units.val[i]! = ones := by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  rw [this]
  simp [title, joint, Lots.titleOf, ones, reading, Lots.Reading.who, person]

theorem us_lot (cash rrsp : ℕ) :
    (emptyBooks cash rrsp).pools reading.us ((emptyBooks cash rrsp).holdings.wrapper reading.taxable) = false := by
  show (law2026 .us).pools .ordinary = false
  decide

theorem ca_pool (cash rrsp : ℕ) :
    (emptyBooks cash rrsp).pools reading.canada ((emptyBooks cash rrsp).holdings.wrapper reading.taxable) = true := by
  show (law2026 .canada).pools .ordinary = true
  decide

/-- Neither country pools an RRSP's blocks. -/
theorem rrsp_unpooled (c : Country) : (law2026 c).pools .rrsp = false := by
  cases c <;> decide

theorem opening_reads (cash rrsp : ℕ) (day : U64) :
    spec.LInv (lotsAt day) ∧ spec.Rep (lotsAt day) (openBooks cash rrsp) := by
  obtain ⟨linv, b', k, hrun, rep⟩ := Lots.opening_reads reading pool (lotsAt day) units (shell_opening day)
    (purchase_pool day) (emptyBooks cash rrsp) (us_lot cash rrsp) (ca_pool cash rrsp) rfl title titled []
    (by simp) (by simp) (by simp) (lotsAt day) rfl
  have e := (taxable_run cash rrsp).symm.trans hrun
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨ch, hs⟩ := shelter_ran cash rrsp
  obtain ⟨hl, hh, hw, hp, hr⟩ := TieOpen.shelter_run reading.taxable [rrspLot] _ _ ch hs (by simp [rrspLot, reading])
    (fun c x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      rw [(open_fields cash rrsp).2.2.2.1, (open_fields cash rrsp).1]
      exact rrsp_unpooled c)
  exact ⟨linv, spec.rep_frame _ _ _ rep hl (by rw [hh]) hw hp hr⟩

/-- **The ledger's opening state**, with `cash` in the taxable account and `rrsp` in the RRSP, at the
price level `level`, the lots dated `day`. -/
noncomputable def state (cash rrsp level day : U64) : MState spec Unit where
  g := ghost cash rrsp level
  lots := lotsAt day
  inv := (opening_reads cash.val rrsp.val day).1
  rep := (spec.rep_cash _ _ _).mpr (opening_reads cash.val rrsp.val day).2
  shell := ()

/-- **The request of an opening** in the month `month` of the calendar, with the accounts `accounts` and the
taxable lots `lots`, at the price level `level`: the two pools, of stock at a dollar a share and of bonds at
ten cents, the three holdings of each sleeve Ada's and Ben's in equal shares, and no tax the year before. -/
def request (accounts : alloc.vec.Vec books.postings.Account) (level : U64) (lots : alloc.vec.Vec books.ledger.Lot)
    (month : U32) : books.ledger.Opening where
  month := month
  accounts := accounts
  tallies := (ghost 0#u64 0#u64 level).tallies
  pay := (ghost 0#u64 0#u64 level).pay
  annual := (ghost 0#u64 0#u64 level).annual
  cash_weights := Array.repeat 2#usize 1#u64
  position := zeroPos
  pools := alloc.vec.Vec.from [⟨0#usize, 10_000#u64⟩, ⟨1#usize, 1_000#u64⟩] (by simp; scalar_tac)
  purchase := purchase
  titles := Array.make 3#usize [⟨ones, false⟩, ⟨ones, false⟩, ⟨ones, false⟩]
  lots := lots
  fx := 1_000_000#u64

theorem no_days_ok (n : Usize) : ∃ v, books.ledger.no_days n = Result.ok v := by
  suffices h : books.ledger.no_days n ⦃ _ => True ⦄ by
    obtain ⟨v, e, -⟩ := Journal.ok_of_spec h
    exact ⟨v, e⟩
  unfold books.ledger.no_days books.ledger.no_days_loop
  apply loop.spec_decr_nat (measure := fun (x : alloc.vec.Vec (Array (Option U64) 2#usize) × Usize) => n.val - x.2.val)
    (inv := fun (x : alloc.vec.Vec (Array (Option U64) 2#usize) × Usize) => x.2.val ≤ n.val ∧ x.1.val.length = x.2.val)
  · rintro ⟨days, a⟩ ⟨le, len⟩
    simp only at le len ⊢
    unfold books.ledger.no_days_loop.body
    split
    · step with alloc.vec.Vec.push_spec days _ (by rw [len]; scalar_tac) as ⟨days1, h1⟩
      step as ⟨a1, h2⟩
      exact ⟨by scalar_tac, by rw [h1]; simp [len, h2], by scalar_tac⟩
    · simp
  · exact ⟨by scalar_tac, rfl⟩

/-- **The ledger opens the request** with any figures of the year and any tax position, to those figures and
the owing the position makes, when its lots are received into the opened sleeves (`received`). -/
theorem figures_open (accounts : alloc.vec.Vec books.postings.Account) (level : U64)
    (lots : alloc.vec.Vec books.ledger.Lot) (month : U32) (tallies : books.ledger.Tallies) (pay : books.ledger.Pay)
    (annual : books.ledger.Annual) (position : books.ledger.Position) (owes : books.ledger.Owing)
    (owing : books.ledger.opening_owing month position = Result.ok (.Ok owes)) (sleeves : Fin 2 → Lots.Sleeve)
    (received : ∀ held : Lots.Inheriting, held.pair = (lotsAt 0#u64).pair → ∃ held' : Lots.Inheriting,
      books.ledger.receive_lots Scheduled.poolBook Lots.intake held (request accounts level lots month).pools lots =
        Result.ok (.Ok (), held') ∧ held'.sleeves = sleeves) :
    ∃ held : Lots.Inheriting, books.ledger.open Lots.ofBooks Scheduled.poolBook Lots.intake
      { request accounts level lots month with tallies, pay, annual, position } =
        Result.ok (.Ok (⟨⟨accounts, 0#i64, 0#u64⟩, tallies, (ghost 0#u64 0#u64 level).who, pay, annual, owes,
          (ghost 0#u64 0#u64 level).estimate⟩, held)) ∧
      sleeves = held.sleeves := by
  obtain ⟨days, hdays⟩ := no_days_ok (alloc.vec.Vec.len accounts)
  have stock := open_eq 0
  have bond := open_eq 1
  unfold books.ledger.open
  simp only [request, owing, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    Lots.index_ok _ 0#usize (show (0#usize).val < (3#usize).val by decide),
    Lots.index_ok _ 1#usize (show (1#usize).val < (3#usize).val by decide),
    Lots.index_ok _ 2#usize (show (2#usize).val < (3#usize).val by decide), books.postings.STOCK, books.postings.BOND,
    Lots.index_ok purchase 0#usize (by decide), Lots.index_ok purchase 1#usize (by decide),
    alloc.vec.Vec.index_slice_index]
  erw [stock]
  simp only [bind_ok]
  erw [bond]
  simp only [bind_ok]
  obtain ⟨held, ran, same⟩ := received
    { lotsAt 0#u64 with
      bought := days
      titles := Array.make 3#usize [⟨ones, false⟩, ⟨ones, false⟩, ⟨ones, false⟩]
      steps := Array.make 3#usize [none, none, none] } rfl
  refine ⟨held, ?_, same.symm⟩
  have first : alloc.vec.Vec.index_usize (request accounts level lots month).pools 0#usize = Result.ok ⟨0#usize, 10_000#u64⟩ := rfl
  have second : alloc.vec.Vec.index_usize (request accounts level lots month).pools 1#usize = Result.ok ⟨1#usize, 1_000#u64⟩ := rfl
  erw [first]
  simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  erw [second]
  simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdays, books.ledger.no_rows]
  erw [ran]
  simp only [bind_ok]
  show Std.bind (Result.ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
  rw [bind_ok]
  rfl

/-- **The ledger opens the request** after April to the examples' figures and lots (`figures_open`). -/
theorem request_opens (accounts : alloc.vec.Vec books.postings.Account) (level : U64)
    (lots : alloc.vec.Vec books.ledger.Lot) (month : U32) (after : 5 ≤ month.val) (le : month.val ≤ 12)
    (sleeves : Fin 2 → Lots.Sleeve)
    (received : ∀ held : Lots.Inheriting, held.pair = (lotsAt 0#u64).pair → ∃ held' : Lots.Inheriting,
      books.ledger.receive_lots Scheduled.poolBook Lots.intake held (request accounts level lots month).pools lots =
        Result.ok (.Ok (), held') ∧ held'.sleeves = sleeves) :
    ∃ held : Lots.Inheriting, books.ledger.open Lots.ofBooks Scheduled.poolBook Lots.intake
      (request accounts level lots month) = Result.ok (.Ok (⟨⟨accounts, 0#i64, 0#u64⟩,
        (ghost 0#u64 0#u64 level).tallies, (ghost 0#u64 0#u64 level).who, (ghost 0#u64 0#u64 level).pay,
        (ghost 0#u64 0#u64 level).annual, zeroOwing, (ghost 0#u64 0#u64 level).estimate⟩, held)) ∧
      sleeves = held.sleeves := by
  obtain ⟨m, hm, owing⟩ := zero_opens month.val after le
  obtain rfl : m = month := UScalar.eq_of_val_eq hm
  exact figures_open accounts level lots m _ _ _ zeroPos zeroOwing owing sleeves received

/-- A request of no lot receives none, and the opened sleeves stay. -/
theorem none_received (day : U64) (pools : alloc.vec.Vec books.ledger.Pool) (held : Lots.Inheriting)
    (pair : held.pair = (lotsAt 0#u64).pair) : ∃ held' : Lots.Inheriting,
      books.ledger.receive_lots Scheduled.poolBook Lots.intake held pools (alloc.vec.Vec.new _) =
        Result.ok (.Ok (), held') ∧ held'.sleeves = (lotsAt day).sleeves := by
  refine ⟨held, ?_, ?_⟩
  · unfold books.ledger.receive_lots books.ledger.receive_lots_loop
    rw [loop]
    simp [books.ledger.receive_lots_loop.body]
  · funext s
    simp only [Lots.Inheriting.sleeves, pair]
    rfl

/-- **The request of the opening** with `cash` in the taxable account and `rrsp` in the RRSP, no taxable
lot. -/
def openingOf (cash rrsp level : U64) (month : U32) : books.ledger.Opening :=
  request (alloc.vec.Vec.from [account cash, rrspAccount rrsp] (by simp; scalar_tac)) level (alloc.vec.Vec.new _) month

/-- **The state is the one the ledger opens** for that request. -/
theorem opening_opened (cash rrsp level day : U64) (month : U32) (after : 5 ≤ month.val) (le : month.val ≤ 12) :
    TieOpen.Opened (openingOf cash rrsp level month) (state cash rrsp level day) :=
  request_opens _ level (alloc.vec.Vec.new _) month after le (lotsAt day).sleeves (none_received day _)

/-- **The request states the household's cash and figures** (`TieOpen.OpeningIn`), in any tax year, nothing
of it before the opening (`TieOpen.nothing_to_date`), whoever the owners are and however the readings read
the records. -/
theorem opening_cash (cash rrsp level : U64) (month : U32) (year : TaxYear) {person : Fin 2 → Person}
    {R : Readings Country Person (Fin 2) Item} :
    TieOpen.OpeningIn spec year (openingOf cash rrsp level month) (house cash.val rrsp.val) person R where
  figures := (TieOpen.nothing_to_date year (openingOf cash rrsp level month).pay (openingOf cash rrsp level month).annual
    (openingOf cash rrsp level month).tallies _ person R rfl rfl rfl
    rfl rfl (by simp [house]) (by simp [house])).1
  payouts := (TieOpen.nothing_to_date year (openingOf cash rrsp level month).pay (openingOf cash rrsp level month).annual
    (openingOf cash rrsp level month).tallies _ person R rfl rfl rfl
    rfl rfl (by simp [house]) (by simp [house])).2
  cash := by
    show _ = List.ofFn (openBooks cash.val rrsp.val).holdings.cash
    rw [(open_fields _ _).2.2.1]
    simp [openingOf, request, cashOfs, account, rrspAccount]
  units a ne k := by
    obtain ⟨-, -, -, -, -, blk, hl, hs, hn⟩ := open_fields cash.val rrsp.val
    have a1 : a = 1 := by fin_cases a; exact absurd rfl ne; rfl
    subst a1
    show _ = (((((openBooks cash.val rrsp.val).holdings.lots 1).filterMap id).filter (·.security = k.val)).map
      (·.shares)).sum
    rw [hl]
    fin_cases k <;> simp [openingOf, request, ledgerUnits, rrspAccount, hs, hn, rrspUnits]
  nothing_owed := rfl
  no_acquisitions _ := rfl
  no_losses _ := rfl

/-- **The request states the household's lots** (`TieOpen.LotsOpeningIn`): no taxable lot, and the RRSP's
block. -/
theorem opening_lots (cash rrsp level : U64) (month : U32) :
    TieOpen.LotsOpeningIn reading pool (openingOf cash rrsp level month) [] title [rrspLot] (house cash.val rrsp.val) where
  stated := .nil
  purchase k := by fin_cases k <;> rfl
  titled := titled
  opened := opening_run cash.val rrsp.val
  us_lot := by
    show (openBooks _ _).pools _ ((openBooks _ _).holdings.wrapper _) = false
    rw [(open_fields _ _).2.2.2.1, (open_fields _ _).1]
    decide
  ca_pool := by
    show (openBooks _ _).pools _ ((openBooks _ _).holdings.wrapper _) = true
    rw [(open_fields _ _).2.2.2.1, (open_fields _ _).1]
    decide
  sheltered := by simp [rrspLot, reading]
  unpooled c x hx := by
    simp only [List.mem_singleton] at hx
    subst hx
    show (openBooks _ _).pools _ ((openBooks _ _).holdings.wrapper _) = false
    rw [(open_fields _ _).2.2.2.1, (open_fields _ _).1]
    exact rrsp_unpooled c

/-! ## 3. The two sides' fixed parts -/

/-- The readings read nothing, of any payment, withholding or receipt; the ledger's countries are the
US, then Canada. -/
def zeroReadings : Readings Country Person (Fin 2) Item where
  pay _ _ := 0
  leave _ _ := 0
  benefit _ _ := 0
  drawn _ _ := 0
  withheld _ _ := 0
  payout _ _ := 0
  country := ![.us, .canada]

/-- **The opening of the tax** (`TieDues.OpeningIn`), in a month of 2028 after April: the year before
with no tax (`zeroPos`). -/
theorem opening_tax (cash rrsp : ℕ) (now : Month) (after : 5 ≤ TieDues.calendar now)
    (year : now.taxYear.year = 2028) {month : U32} (at_month : month.val = TieDues.calendar now) :
    TieDues.OpeningIn zeroReadings.country now (house cash rrsp) month zeroPos where
  month := at_month
  assessed_before k := by
    simp only [show 3 ≤ TieDues.calendar now by omega, ↓reduceIte]
    rcases TieDues.fin2 k with rfl | rfl <;> simp [house, zeroPos, TaxYear.before, year]
  base_before k := by
    rcases TieDues.fin2 k with rfl | rfl <;> simp [house, zeroPos, TaxYear.before, year]
  this_unassessed k := by simp [house, year]
  withheld_before k := by rcases TieDues.fin2 k with rfl | rfl <;> simp [house, zeroPos, Withheld.toward]
  paid_before k := by rcases TieDues.fin2 k with rfl | rfl <;> simp [house, zeroPos, TaxDue.onAccount]
  paid_this k := by rcases TieDues.fin2 k with rfl | rfl <;> simp [house, zeroPos, TaxDue.onAccount]
  nothing_later _ Y hY := by simp [house, TaxDue.onAccount]; omega
  dated := by simp [TieDues.Dated, house]

/-- No two securities are identical. -/
def identical : Country → ℕ → ℕ → Bool := fun _ _ _ => false

/-- The tax engine assesses nothing. -/
def zeroAssess : Assess Country Person (Fin 2) ℕ Wrapper Status Item Unit Unit Rates :=
  fun _ _ _ _ => ⟨fun _ => ⟨0, 0, 0⟩, ()⟩

/-- The assessment of no tax, both owners keeping nothing for a later year. -/
def zeroAssessment : books.taxes.account.Assessment :=
  ⟨0#i128, 0#i128, 0#i128, 0#u128, 0#u128, alloc.vec.Vec.from (List.replicate 2 ⟨0#u128, 0#u128, 0#u128, 0#u128⟩)
    (by simp; scalar_tac)⟩

/-- The tax engine the ledger is handed finds no tax. -/
def zeroEngine : books.ledger.Engine Unit := ⟨fun _ _ => Result.ok (some zeroAssessment)⟩

/-- **The examples' price level**: two, at the ledger's scale, so that every amount of the ledger's year
deflates to a real amount within `u64`. -/
def twice : U64 := 2_000_000_000_000#u64

/-- The household's carry is nothing to read, the price level `lvl` throughout, the engine is handed
nothing that matters, no death date matters, and a death is dated on May 20, 2028, the day the examples' deaths are. -/
def zeroReads (lvl : ℕ) : TieMonth.Reads Unit Unit Person (Household Country Person (Fin 2) ℕ Wrapper Status Item Unit) :=
  ⟨fun _ => (), fun _ => lvl, fun _ _ _ => True,
    fun _ _ => True, fun _ _ => True, fun _ => Date.mk 2028 5 20⟩

/-- The examples' reading, at the examples' price level. -/
abbrev zeroCarry := zeroReads 2_000_000_000_000

/-- The exchange rate the shell passes: one, at the ledger's scale. -/
def fx : U64 := 1_000_000_000_000#u64

/-- An owner's income facts: nothing withheld, no benefit. -/
def noFacts : books.ledger.Facts := ⟨Array.repeat 2#usize (Array.repeat 2#usize 0#u64), 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩

/-- The growth's arguments: the taxable account, no units, no quote, no interest and no payout. -/
def growArgs : GrowArgs :=
  ⟨0#usize, Array.repeat 2#usize 0#u64, Array.repeat 2#usize 0#u64,
    ⟨1_000_000_000_000#u64, 0#u64, Array.repeat 2#usize 0#u64⟩,
    ⟨Array.make 2#usize [1#u64, 1#u64], Array.make 2#usize [1#u64, 1#u64], Array.make 2#usize [1#u64, 1#u64]⟩⟩

/-- **The shell, its conversions constants**: the order `order`, the month `start` the run's months count from,
the payment's arguments `pa` and the close's price level `level`. Each conversion goes through. -/
def conv (order : Option OrderArgs) (start : U64) (pa : PayCashArgs) (level : U64) :
    Conv spec Unit Unit Unit Unit Unit Unit Unit Unit where
  order _ _ _ _ _ := order
  executed _ _ _ := .Ok ()
  unexecuted _ := ()
  drawn _ _ _ := .Ok ()
  undrawn _ _ _ := ()
  afterOrder _ := ()
  refuse _ := ()
  wages _ _ _ _ := Result.ok (some (Array.make 2#usize [Array.make 2#usize [0#u64, 0#u64],
    Array.make 2#usize [0#u64, 0#u64]], fx))
  income _ _ _ := Result.ok (some (Array.make 2#usize [noFacts, noFacts], fx))
  afterIncome _ _ := ()
  dates := ⟨start, Array.repeat 2#usize ⟨1980#u128, 3#u128, 2#u128⟩⟩
  rate _ := fx
  payArgs _ _ _ := pa
  afterPay _ _ := ()
  report _ _ := ()
  growArgs _ _ _ := growArgs
  growShell _ _ _ := ()
  receipt _ _ := ()
  death _ _ _ := Result.ok []
  afterDeath _ := ()
  tables _ := ()
  closeArgs _ _ _ _ := ⟨level, fx, none⟩
  afterClose _ _ := ()
  estate _ _ r := r
  terminal _ r := r

/-- The encoded law of a year after 2026 keeps 2026's paying and periods. -/
theorem law_paying (y : TaxYear) (h : y ≠ 2026) (k : Fin 2) :
    TieFallDue.PaysAs (DuesFall.payingOf k.val) (StepExamples.law y (zeroReadings.country k)).paying ∧
      (StepExamples.law y (zeroReadings.country k)).replacing = TieFallDue.replacingOf k := by
  fin_cases k
  · simp only [zeroReadings, StepExamples.law, h, ↓reduceDIte]
    exact ⟨TieFallDue.us_pays, rfl⟩
  · simp only [zeroReadings, StepExamples.law, h, ↓reduceDIte]
    exact ⟨TieFallDue.canada_pays, rfl⟩

/-- The readings make nothing of any withholding. -/
theorem withheld_zero (k : Fin 2) (Y : TaxYear) (p : Person) (ws : List (Withheld Country Person)) :
    withheldFigure (zeroReadings.withheld k) Y p ws = 0 := by
  simp [withheldFigure, zeroReadings]

/-- The household withheld nothing toward any year, as the readings read it too. -/
theorem house_withheld (cash rrsp : ℕ) (Y : TaxYear) (k : Fin 2) :
    withheldFigure (zeroReadings.withheld k) Y (person 0) (house cash rrsp).withheld +
      withheldFigure (zeroReadings.withheld k) Y (person 1) (house cash rrsp).withheld =
      Withheld.toward (house cash rrsp).withheld (zeroReadings.country k) Y := by
  simp [withheld_zero, house, Withheld.toward]

section Zero

variable {A : Type} (Y : TaxYear) (p : Person) (paid : List (Payment Person A Item))

theorem paid_zero : paidFigure (fun _ => 0) Y p paid = 0 := by simp [paidFigure]
theorem received_zero : receivedFigure (fun _ => 0) Y p paid = 0 := by simp [receivedFigure]
theorem drawn_zero : drawnFigure (fun _ => 0) Y p paid = 0 := by simp [drawnFigure]

end Zero

theorem part_zero (r : ℕ) : partV 0 r = some 0 := by simp [partV, ratioV, rate, nearest, top]

/-! ### Growth of nothing

With no interest, no payout and no units, the month's growth receives nothing, and goes through
whatever the accounts and the tallies. -/

section Grow

open Merrillfront.Simulator.Ledger.Year

theorem row_zero (x y : U64) : ∃ D I, rowTally x.val y.val 0 0 0 D I :=
  ⟨x.val, y.val, by simp [sumV, top]; scalar_tac, y.val, by simp [sumV, top]; scalar_tac,
    by simp [sumV, top]; scalar_tac⟩

theorem row_zero_eq {x y D I : ℕ} (h : rowTally x y 0 0 0 D I) : D = x ∧ I = y := by
  obtain ⟨h1, F, h2, h3⟩ := h
  simp only [sumV, add_zero] at h1 h2 h3
  split at h1 <;> split at h2 <;> simp_all

/-- Adding nothing to each owner's tallies goes through. -/
theorem tally_loop_zero (payouts : Array (Array U64 2#usize) 2#usize) (stock bond cash : Array U64 2#usize)
    (hs : stock.val.map (·.val) = [0, 0]) (hb : bond.val.map (·.val) = [0, 0])
    (hc : cash.val.map (·.val) = [0, 0]) :
    books.year.tally_payouts_loop payouts stock bond cash 0#usize ⦃ r => r.2 = none ⦄ := by
  unfold books.year.tally_payouts_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => 2 - i.val)
    (inv := fun (o, i) => i.val ≤ 2)
  · rintro ⟨o, i⟩ h
    simp only at h ⊢
    by_cases hi : i.val < 2
    · obtain ⟨r0, r1, hr⟩ := Figures.arr2v o
      obtain ⟨x0, y0, h0⟩ := Figures.arr2v r0
      obtain ⟨x1, y1, h1⟩ := Figures.arr2v r1
      have hrow : ∃ x y : U64, (tallyVals o)[i.val]? = some [x.val, y.val] := by
        rcases (by omega : i.val = 0 ∨ i.val = 1) with e | e
        · exact ⟨x0, y0, by simp [tallyVals, hr, h0, e]⟩
        · exact ⟨x1, y1, by simp [tallyVals, hr, h1, e]⟩
      obtain ⟨x, y, hrow⟩ := hrow
      have z : ∀ (v : Array U64 2#usize), v.val.map (·.val) = [0, 0] → (v.val.map (·.val))[i.val]? = some 0 := by
        intro v hv; rw [hv]; rcases (by omega : i.val = 0 ∨ i.val = 1) with e | e <;> simp [e]
      apply WP.spec_mono (tally_body_spec stock bond cash o i hi x.val y.val 0 0 0 hrow (z _ hs) (z _ hb) (z _ hc))
      rintro (⟨o', j⟩ | ⟨o', f⟩) hr
      · obtain ⟨hj, -⟩ := hr
        exact ⟨by show j.val ≤ 2; omega, by show 2 - j.val < 2 - i.val; omega⟩
      · obtain ⟨-, -, hn⟩ := hr
        exact absurd (row_zero x y) hn
    · simp only [books.year.tally_payouts_loop.body]
      have nl : ¬ i < 2#usize := by scalar_tac
      simp only [nl, ↓reduceIte, WP.spec_ok]
  · show (0#usize).val ≤ 2
    simp

theorem divide_zero {v : U64} (hv : v.val = 0) (weights : Array U64 2#usize) :
    books.year.divide v weights ⦃ r => ∃ p, r = .Ok p ∧ p.val.map (·.val) = [0, 0] ⦄ := by
  obtain ⟨w0, w1, hw⟩ := row2 weights
  apply WP.spec_mono (divide_spec v weights w0 w1 hw)
  rintro (p | f) h
  · obtain ⟨p0, p1, hp, hsum, -⟩ := h
    exact ⟨p, rfl, by simp [hp]; omega⟩
  · exact absurd hv h.2

theorem fine_zero (c : U64) (hc : c.val = 0) :
    (lift (U64.checked_mul c books.year.FINE) : Result (Option U64)) ⦃ r => ∃ v : U64, r = some v ∧ v.val = 0 ⦄ := by
  apply WP.spec_mono (fine_of_spec c)
  rintro (_ | v) h
  · simp [Same, fineOf, mulP, hc, top] at h
  · simp [Same, fineOf, mulP, hc, top] at h
    exact ⟨v, rfl, by omega⟩

/-- **Tallying a receipt of nothing goes through.** -/
theorem tally_zero (payouts : Array (Array U64 2#usize) 2#usize) (got : books.postings.Got)
    (hs : got.stock.val = 0) (hb : got.bond.val = 0) (hi : got.interest.val = 0) (weights : books.year.Weights) :
    books.year.tally_payouts payouts got weights ⦃ r => r.1 = .Ok () ⦄ := by
  unfold books.year.tally_payouts
  step with fine_zero got.stock hs as ⟨o, v, e, hv⟩
  subst e
  simp only
  step with fine_zero got.bond hb as ⟨o1, v1, e1, hv1⟩
  subst e1
  simp only
  step with fine_zero got.interest hi as ⟨o2, v2, e2, hv2⟩
  subst e2
  simp only
  step with divide_zero hv weights.stock as ⟨r, p, e3, hp⟩
  subst e3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with divide_zero hv1 weights.bond as ⟨r1, q, e4, hq⟩
  subst e4
  simp only [bind_ok]
  step with divide_zero hv2 weights.cash as ⟨r2, c, e5, hc⟩
  subst e5
  simp only [bind_ok]
  apply WP.spec_bind (tally_loop_zero payouts p q c hp hq hc)
  rintro ⟨o', f⟩ hf
  simp only at hf
  subst hf
  simp [WP.spec_ok]

theorem paying_zero (s : ℕ) (hs : s < 2) : payingAt growArgs.rates growArgs.quote s = some 0 := by
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    simp [payingAt, growArgs, partV, ratioV, nearest, rate, top, Array.repeat]

theorem worth_zero (u : ℕ) : worthV u 0 = some 0 := by simp [worthV, ratioV, nearest, perCent, top]

/-- **The receipts are nothing**: no interest, and no payout from units worth nothing. -/
theorem receipt_zero (L : List books.postings.Account) (j : ℕ) (r : ℕ × ℕ × ℕ)
    (h : receiptAt L growArgs.taxable.val growArgs.units growArgs.rates growArgs.quote j = some r) :
    r = (0, 0, 0) := by
  unfold receiptAt at h
  rw [paying_zero 0 (by omega), paying_zero 1 (by omega)] at h
  cases e : L[j]? with
  | none => simp [e] at h
  | some acct =>
    simp only [e, worth_zero, growV, partV, ratioV, growArgs, nearest] at h
    simp [top, sumV, sumAllV, rate] at h
    split at h <;> simp_all

theorem growAt_some (L : List books.postings.Account) (ps : Array U64 2#usize) (hps : ps.val.map (·.val) = [0, 0])
    (k : ℕ) (hk : k < L.length) :
    growAt L growArgs.taxable.val growArgs.units ps growArgs.rates.interest.val k ≠ none := by
  obtain ⟨a, b, hab⟩ := Figures.arr2v ps
  rw [hab] at hps
  simp at hps
  unfold growAt
  rw [List.getElem?_eq_getElem hk]
  simp [growV, payoutsOf, payoutAt, hab, hps, worth_zero, partV, ratioV, nearest, rate, top, sumV, sumAllV,
    growArgs]
  scalar_tac

/-- **The month's growth of nothing goes through**, whatever the accounts and the tallies. -/
theorem grow_goes (cash : books.ledger.Cash) (tallies : books.ledger.Tallies)
    (p : core.result.Result Unit books.postings.Fault × books.ledger.Cash × books.ledger.Tallies)
    (h : books.ledger.grow cash tallies growArgs.taxable growArgs.units growArgs.quote growArgs.rates
      growArgs.weights = Result.ok p) : p.1 = .Ok () := by
  unfold books.ledger.grow at h
  obtain ⟨q, eq, hq⟩ := Journal.ok_of_spec
    (grow_spec cash.accounts growArgs.taxable growArgs.units growArgs.quote growArgs.rates)
  obtain ⟨q', eq', hq'⟩ := Journal.ok_of_spec
    (Journal.grow_books (N := 2) cash.accounts growArgs.taxable growArgs.units growArgs.quote growArgs.rates)
  rw [eq] at eq'
  obtain rfl := Result.ok_injective eq'
  rw [eq] at h
  obtain ⟨r, v⟩ := q
  cases r with
  | Err f =>
    exfalso
    obtain ⟨-, hp | ⟨ps, hps, k, i, i1, i2, -, hk, hnone⟩⟩ := hq.2 f rfl
    · obtain ⟨-, i, hi2, hi⟩ := hp
      rw [paying_zero i hi2] at hi
      cases hi
    · have : ps.val.map (·.val) = [0, 0] := by
        obtain ⟨x0, h0, p0⟩ := hps 0 (by omega)
        obtain ⟨x1, h1, p1⟩ := hps 1 (by omega)
        rw [paying_zero 0 (by omega)] at p0
        rw [paying_zero 1 (by omega)] at p1
        obtain ⟨a, b, hab⟩ := Figures.arr2v ps
        rw [hab] at h0 h1 ⊢
        simp at h0 h1
        subst h0 h1
        simp at p0 p1
        simp [p0, p1]
      exact growAt_some _ ps this k hk hnone
  | Ok got =>
    obtain ⟨k, -, hok, -⟩ := hq'
    obtain ⟨-, -, -, htax, hfar⟩ := hok got rfl
    have zero : got.stock.val = 0 ∧ got.bond.val = 0 ∧ got.interest.val = 0 := by
      by_cases lt : growArgs.taxable.val < cash.accounts.val.length
      · have := receipt_zero _ _ _ (htax lt)
        simp only [Prod.mk.injEq] at this
        exact ⟨this.2.1, this.2.2, this.1⟩
      · obtain ⟨a, b, c⟩ := hfar (by omega)
        exact ⟨a, b, c⟩
    obtain ⟨t, et, ht⟩ := Journal.ok_of_spec (tally_zero tallies.payouts got zero.1 zero.2.1 zero.2.2 growArgs.weights)
    simp [core.result.Result.Insts.CoreOpsTry.branch, et] at h
    obtain ⟨t1, t2⟩ := t
    obtain rfl := Result.ok_injective h
    exact ht

/-- **The growth of nothing corresponds**, at any state, for any household receiving nothing more. -/
theorem grows (order : Option OrderArgs) (start : U64) (pa : PayCashArgs) (level : U64)
    (s : MState spec Unit) (Y : TaxYear) (g : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit) :
    GrowIn (conv order start pa level) s () () person Y zeroReadings g [] [] where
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
    simp [fineOf, mulP, top] at hV hV1 hV2
    subst hV hV1 hV2
    have e0 := d0.1; have e1 := d1.1; have e2 := d2.1
    simp only [zeroReadings, received_zero]
    fin_cases i <;> fin_cases k <;> simp <;> omega
  no_pay _ _ := paid_zero _ _ _
  no_leave _ _ := paid_zero _ _ _
  no_benefit _ _ := paid_zero _ _ _
  no_withheld _ _ := withheld_zero _ _ _ _

end Grow

/-! ## 4. A quiet May

May 2028, the opening month: a pay of 1,000 dollars to Ada into the taxable account, and 400 dollars of
flexible spending; no order, no life event. -/

/-- May 2028. -/
def may : Month := (Date.mk 2028 5 1).toMonth

/-- Ada's pay in May. -/
def mayPay : Pay Country Person (Fin 2) Item :=
  { person := .ada, date := Date.mk 2028 5 1, account := 0, amount := 1_000_00, item := .wages false false }

/-- What comes from outside in May. -/
def mayOut : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item :=
  { quote := fun _ _ => 0, events := [], pays := [mayPay] }

/-- What the household does in May: it spends 400 dollars of flexible spending from the taxable account. -/
def mayAction : Action Country (Fin 2) ℕ Unit :=
  { date := Date.mk 2028 5 15, flexible := 400_00, funding := ⟨[0], by simp⟩, refundTo := 0, feeFrom := 0,
    elections := () }

/-- The payment's arguments in May: the pay's income, the flexible spending asked, the taxable account. -/
def mayPa : PayCashArgs :=
  ⟨0#usize, 0#usize, 1_000_00#i64, Array.make 3#usize [0#u64, 400_00#u64, 0#u64],
    alloc.vec.Vec.from [0#usize] (by simp; scalar_tac), alloc.vec.Vec.from [false] (by simp; scalar_tac)⟩

/-- The shell in May. -/
def mayConv : Conv spec Unit Unit Unit Unit Unit Unit Unit Unit := conv none 24340#u64 mayPa twice

/-- What May is told, on the two sides. -/
def mayArgs : Args Country Person ℕ Wrapper Status Rates 2 Item Unit Unit Unit :=
  { m := 0#usize, lv := (), target := (), closing := (), sp := (), market := (), month := may,
    law := StepExamples.law may.taxYear, before := StepExamples.law may.taxYear.before, o := mayOut }

/-- The opening state in May: 300 dollars in the taxable account, nothing in the RRSP. -/
noncomputable def mayState : MState spec Unit := state 300_00#u64 0#u64 twice 0#u64

/-- May is quiet on the ledger's side. -/
def mayCase (I : books.postings.Lots Lots.Inheriting) :
    Case I reading pool mayConv mayState (house 300_00 0) mayArgs :=
  .quiet 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx mayPa rfl

/-- Nothing falls due in May: no instalment's day is in May, and no year is assessed. -/
theorem may_dues : freshDues zeroAssess may (StepExamples.law may.taxYear) (StepExamples.law may.taxYear.before)
    (house 300_00 0) mayAction mayOut = [] := by
  decide +kernel

theorem convert_zero (r : ℕ) (h : r ≠ 0) : convertV 0 r = some 0 := by
  simp [convertV, ratioV, h, nearest, top]

/-- An owner of no pay and no income facts, as the readings read the payments. -/
theorem noOwner (paid : List (Payment Person (Fin 2) Item)) (Y : TaxYear) (p : Person) :
    TieIncome.OwnerIn zeroReadings Y p 0#u64 0#u64 noFacts fx paid where
  us := ⟨0, part_zero _, by simp [zeroReadings, paid_zero]⟩
  canadian := ⟨0, convert_zero _ (by decide), by simp [zeroReadings, paid_zero]⟩
  parental := by simp [noFacts, part_zero, zeroReadings, paid_zero]
  top_up := by simp [noFacts, part_zero, zeroReadings, paid_zero]
  cpp := by simp [noFacts, part_zero, zeroReadings, paid_zero]
  oas := by simp [noFacts, part_zero, zeroReadings, paid_zero]
  social_security := by simp [noFacts, zeroReadings, paid_zero]
  governmental := by simp [noFacts, zeroReadings, paid_zero]

/-- Whatever is paid and withheld, the readings' figures are nothing, and fit. -/
theorem noFits (paid : List (Payment Person (Fin 2) Item)) (ws : List (Withheld Country Person)) (Y : TaxYear) :
    TieIncome.FiguresFit person Y zeroReadings paid ws where
  pay _ _ := by simp [zeroReadings, paid_zero]
  leave _ _ := by simp [zeroReadings, paid_zero]
  benefits _ _ := by simp [zeroReadings, paid_zero, drawn_zero]
  credit _ := by simp [withheld_zero]
  toward _ := by simp [withheld_zero]

/-- **The pay and the payment in May correspond.** -/
theorem may_income (I : books.postings.Lots Lots.Inheriting) :
    IncomeIn I Lots.inheritingBI zeroEngine mayConv { mayState with shell := () } 0#usize () () person
      may.taxYear zeroReadings (house 300_00 0)
      (freshDues zeroAssess may (StepExamples.law may.taxYear) (StepExamples.law may.taxYear.before)
        (house 300_00 0) mayAction mayOut)
      mayOut.pays [] StepExamples.plans mayAction.funding mayAction.refundTo ((house 300_00 0).plan.essentials may)
      mayAction.flexible 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx mayPa := by
  rw [may_dues]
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

/-- **A quiet May is told as `Case.For` asks.** -/
theorem may_for (I : books.postings.Lots Lots.Inheriting) :
    (mayCase I).For I reading pool zeroEngine mayConv person zeroReadings StepExamples.plans identical
      zeroAssess zeroCarry zeroAssess zeroCarry mayAction := by
  refine ⟨?_, fun s3 r s4 _ _ => Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
  · show MonthIn I Lots.inheritingBI zeroEngine mayConv { mayState with shell := () } 0#usize () () ()
      person may.taxYear zeroReadings StepExamples.plans zeroAssess may (StepExamples.law may.taxYear)
      (StepExamples.law may.taxYear.before) (house 300_00 0) mayAction mayOut 0#u64 0#u64 0#u64 0#u64 noFacts
      noFacts fx mayPa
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
        income := may_income I
        growth := fun _ _ _ s3 _ _ _ => grows _ _ _ _ s3 _ _ }
    · intro k; exact ⟨(law_paying _ (by decide) k).1, (law_paying _ (by decide) k).1⟩
    · intro k; exact (law_paying _ (by decide) k).2
    · intro k; simp [withheld_zero, house, mayOut, mayPay, Pay.withholdings, Withheld.toward]
    · simp [mayOut, mayPay]; decide
    · simp [mayOut]
    · rw [may_dues]; decide
    · rw [may_dues]; decide
    · intro k; rw [may_dues]; simp [house, TaxDue.onAccount]
    · intro p hp
      simp only [mayOut, List.mem_singleton] at hp
      subst hp
      decide
    · simp [mayOut]
  · beta_reduce
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩

/-- **The engine reads the year's records only**, assessing nothing whatever it reads. -/
theorem zero_local {r : TieMonth.Reads Unit Unit Person (Household Country Person (Fin 2) ℕ Wrapper Status Item Unit)} :
    YearLocal reading zeroAssess r := fun _ _ _ _ _ _ => rfl

theorem nominal_zero (level : ℕ) : CloseOk.Nominal level 0 := by
  simp only [CloseOk.Nominal, Closes.nominalV, Year.postBill, Year.inflate, Year.scaledI, Year.scaleU,
    Nat.zero_mul, Int.natAbs_zero]
  have : ratioV 0 rate = some 0 := by simp [ratioV, rate, nearest, top]
  rw [this]
  simp [Ledger.hi]

/-- The tax the ledger's tax engine gives: nothing. -/
def zeroTax : books.ledger.Tax := ⟨0#i64, Array.repeat 2#usize 0#i64, Array.repeat 2#usize 0#u64,
    Array.repeat 2#usize 0#u64, Array.repeat 2#usize (Array.repeat 3#usize 0#u64)⟩

theorem zero_dueFits (level : ℕ) : CloseOk.DueFits zeroTax level := by
  intro du dc h
  simp [zeroTax, Array.repeat] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨nominal_zero level, nominal_zero level⟩

theorem twice_val : twice.val = 2 * rate := by decide

/-- At the examples' price level, a real amount is half the ledger's. -/
theorem halved {level : ℕ} (hd : level = 2 * rate) {c : ℕ} (hc : c ≤ top) :
    ratioV (c * rate) level = some (nearest (c * rate) level) ∧ nearest (c * rate) level ≤ c := by
  have hr : 0 < rate := by decide
  have le : nearest (c * rate) level ≤ c :=
    Lots.nearest_le_of (by omega) (by rw [hd, Nat.mul_comm]; exact Nat.mul_le_mul (by omega) le_rfl)
  exact ⟨by rw [ratioV, ite_eq_right (by omega), ite_eq_left (le.trans hc)], le⟩

theorem halved_u {level : ℕ} (hd : level = 2 * rate) (c : U64) :
    Year.deflateU c.val level = some (nearest (c.val * rate) level) :=
  (halved hd (by unfold top; scalar_tac)).1

/-- Every signed amount deflates at the examples' price level, the least included. -/
theorem halved_i {level : ℕ} (hd : level = 2 * rate) (c : I64) : ∃ v, Year.deflate c.val level = some v := by
  have hr : c.val.natAbs ≤ 2 * 2 ^ 62 := by scalar_tac
  have pos : 0 < rate := by decide
  have le : nearest (c.val.natAbs * rate) level ≤ 2 ^ 62 := Lots.nearest_le_of (by omega) (by
    rw [hd, Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ hr)
  have q := (halved hd (c := c.val.natAbs) (by unfold top; omega)).1
  generalize nearest (c.val.natAbs * rate) level = n at le q
  unfold Year.deflate Year.scaledI Year.scaleU
  rw [q]
  simp only [ite_eq_right (show ¬ (n : ℤ) > Ledger.hi by unfold Ledger.hi; omega), Option.some.injEq, exists_eq']

theorem fine_le (n : ℕ) : nearest n Year.FINE ≤ n :=
  Lots.nearest_le_of (by decide) (Nat.le_mul_of_pos_left n (by decide))

/-- Every payout converts, at the examples' price level and rate. -/
theorem halved_payout {level : ℕ} (hd : level = 2 * rate) (c : U64) :
    ∃ v, AccountReturn.payoutV c.val level rate = some v := by
  have hc : c.val ≤ top := by unfold top; scalar_tac
  have h := (halved hd hc).2
  rw [AccountReturn.payoutV, halved_u hd c, Option.bind_some, convert_whole (((fine_le _).trans h).trans hc)]
  exact ⟨_, Option.map_some _ _⟩

/-- **Any owner's year deflates**, at the examples' price level and rate. -/
theorem halved_owner (r : books.ledger.Return) (hl : r.level = twice) (hx : r.fx = fx) (k : ℕ) (hk : k < 2) :
    ∃ o, AccountReturn.realOwner r k = some o := by
  rw [AccountReturn.realOwner_at r k hk, hl, hx, show fx.val = rate by decide]
  unfold AccountReturn.ownerOf
  obtain ⟨i, hi⟩ := halved_payout twice_val ((r.payouts.val[k]'(by simpa using hk)).val[1]!)
  obtain ⟨d, hd⟩ := halved_payout twice_val ((r.payouts.val[k]'(by simpa using hk)).val[0]!)
  obtain ⟨g0, h0⟩ := halved_i twice_val ((r.gains.val[k]'(by simpa using hk)).val[0]!)
  obtain ⟨g1, h1⟩ := halved_i twice_val ((r.gains.val[k]'(by simpa using hk)).val[1]!)
  obtain ⟨g2, h2⟩ := halved_i twice_val ((r.gains.val[k]'(by simpa using hk)).val[2]!)
  simp only [halved_u twice_val, hi, hd, h0, h1, h2, Option.bind_eq_bind, Option.bind_some]
  exact ⟨_, rfl⟩

theorem got_some {T α : Type} {f : T → α} {r : core.result.Result T books.postings.Fault} {v : α}
    (h : Year.Got f r (some v)) : ∃ t, r = .Ok t ∧ f t = v := by
  rcases r with t | e
  · exact ⟨t, rfl, (Option.some_inj.mp (Year.got_ok h)).symm⟩
  · exact absurd (Year.got_err h).2 (by simp)

/-- The assessment of no tax is the ledger's tax of nothing, at any price level. -/
theorem zero_tax_of (level : U64) : books.ledger.tax_of zeroAssessment level = Result.ok (.Ok zeroTax) := by
  have carried : books.ledger.carried 0#u128 level = Result.ok (.Ok 0#u64) := by
    obtain ⟨r, hr, g⟩ := Journal.ok_of_spec (AccountReturn.carried_spec 0#u128 level)
    have e : AccountReturn.carriedV (0#u128 : U128).val level.val = some 0 := by
      simp [AccountReturn.carriedV, AccountReturn.unsignedV, Year.carryUs, Year.inflateU, Year.scaleU, ratioV, rate,
        nearest, top]
    rw [e] at g
    obtain ⟨t, rfl, ht⟩ := got_some g
    rw [hr, UScalar.eq_of_val_eq (i := t) (j := 0#u64) (by simpa using ht)]
  have signed : books.ledger.signed 0#i128 = Result.ok (.Ok 0#i64) := by
    simp only [books.ledger.signed, lift, bind_ok]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]; rfl
  have unsigned : books.ledger.unsigned 0#u128 = Result.ok (.Ok 0#u64) := by
    simp only [books.ledger.unsigned, lift, bind_ok]
    rw [ite_eq_right (by decide)]; rfl
  have i0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice books.taxes.account.Kept) zeroAssessment.kept 0#usize =
      Result.ok ⟨0#u128, 0#u128, 0#u128, 0#u128⟩ := by rfl
  have i1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice books.taxes.account.Kept) zeroAssessment.kept 1#usize =
      Result.ok ⟨0#u128, 0#u128, 0#u128, 0#u128⟩ := by rfl
  unfold books.ledger.tax_of
  simp only [i0, i1, bind_ok]
  simp only [zeroAssessment, signed, unsigned, carried, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rfl

/-- Whatever the engine of nothing assesses is the tax of nothing. -/
theorem zero_of {r : books.ledger.Return} {tax : books.ledger.Tax}
    (h : books.ledger.assess zeroEngine () r = Result.ok (.Ok tax)) : tax = zeroTax := by
  unfold books.ledger.assess at h
  obtain ⟨y, -, h⟩ := bind_returned h
  rcases y with y | f
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, zeroEngine, bind_ok, zero_tax_of] at h
    simpa using h.symm
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at h

/-- Tables of nothing: the examples' engine reads none. -/
def noTables : taxes.canada.Rates :=
  let band : taxes.schedule.Schedule := ⟨alloc.vec.Vec.new _, 0#u128⟩
  let tapered : taxes.canada.Tapered := ⟨0#u128, 0#u128, 0#u128⟩
  let part : taxes.canada.Part := ⟨band, 0#u128, 0#u128, 0#u128, 0#u128, tapered, 0#u128, 0#u128, tapered,
    ⟨0#u128, 1#u128⟩, ⟨0#u128, 1#u128⟩, 0#u128, 0#u128⟩
  ⟨0#u128, part, part, ⟨0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128⟩, 0#u128, 0#u128, 0#u128⟩

/-- **The year of any state of the examples is assessed, and has no tax**: no sale is on its tables, its
price level is the examples', and the exchange rate is one. -/
theorem zero_year {st : books.ledger.State} {c : books.ledger.Calendar} {m : Usize} {estate : Bool}
    {gains : Array (Array I64 3#usize) 2#usize}
    (hr : st.tallies.rows = Array.repeat 2#usize (Array.repeat 2#usize (alloc.vec.Vec.new _)))
    (hl : st.tallies.level = twice) :
    books.ledger.assess_year zeroEngine () c st m estate gains fx = Result.ok (.Ok zeroTax) := by
  have rows0 : ∀ k t, k < 2 → t < 2 → Year.rowsOf st.tallies.rows k t = [] := by
    intro k t hk ht
    rw [hr]
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    all_goals rfl
  obtain ⟨s, hs, gs⟩ := Journal.ok_of_spec (Year.real_sales_spec st.tallies.rows st.tallies.level fx (by
    intro k hk; rw [rows0 k 0 hk (by omega), rows0 k 1 hk (by omega)]; simp))
  rw [Year.realSalesV, rows0 0 0 (by omega) (by omega), rows0 0 1 (by omega) (by omega), rows0 1 0 (by omega) (by omega),
    rows0 1 1 (by omega) (by omega)] at gs
  obtain ⟨sales, rfl, -⟩ := got_some gs
  obtain ⟨died, hd⟩ : ∃ d, books.ledger.deaths c st.who = Result.ok d := by
    have one : ∀ x, ∃ d, books.ledger.death_day c x = Result.ok d := by
      rintro (_ | x)
      · exact ⟨_, rfl⟩
      · obtain ⟨d, hd, -⟩ := Journal.ok_of_spec (RealEngine.day_of_spec c x)
        exact ⟨some d, by simp [books.ledger.death_day, hd]⟩
    obtain ⟨a, b, hab⟩ := Figures.arr2v st.who.died
    obtain ⟨d0, h0⟩ := one a
    obtain ⟨d1, h1⟩ := one b
    unfold books.ledger.deaths
    simp only [Figures.ix0 _ hab, Figures.ix1 _ hab, h0, h1, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨r, hy⟩ := RealEngine.year_return_returns m estate gains (fx := fx) hd hs
  rw [RealEngine.assess_year_ran hy]
  obtain ⟨_, _, _, -, -, -, er⟩ := RealEngine.year_return_read hy
  have rl : r.level = twice := by rw [er]; exact hl
  have rx : r.fx = fx := by rw [er]; rfl
  obtain ⟨o0, h0⟩ := halved_owner r rl rx 0 (by omega)
  obtain ⟨o1, h1⟩ := halved_owner r rl rx 1 (by omega)
  obtain ⟨y, hy, gy⟩ := Journal.ok_of_spec (AccountReturn.account_year_spec r noTables)
  rw [AccountReturn.realYear, h0, h1] at gy
  obtain ⟨y, rfl, -⟩ := got_some gy
  unfold books.ledger.assess
  simp only [hy, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, zeroEngine]
  exact zero_tax_of _

/-- **The taxes the ledger assesses fit any close**, being nothing. -/
theorem zero_assesses {g : Journal.Ghost Country Person ℕ Wrapper 2} {c : books.ledger.Calendar} {m : Usize}
    {marks : Option (Array I64 2#usize)}
    (hr : g.tallies.rows = Array.repeat 2#usize (Array.repeat 2#usize (alloc.vec.Vec.new _)))
    (hl : g.tallies.level = twice) : CloseOk.Assesses zeroEngine g () c m fx marks := by
  refine ⟨?_, fun _ _ _ _ => ?_⟩
  swap
  · rw [zero_year (st := CloseOk.stateOf g) hr hl]
    exact (WP.spec_ok _).mpr ⟨_, rfl, zero_dueFits _⟩
  rw [zero_year (st := CloseOk.stateOf g) hr hl]
  refine (WP.spec_ok _).mpr ⟨_, rfl, zero_dueFits _, ?_, ?_, ?_⟩
  · intro du dc h
    simp [zeroTax, Array.repeat] at h
    obtain ⟨rfl, rfl⟩ := h
    have : clampV ((0#i64 : I64).val + (0#i64 : I64).val) = 0 := by
      simp [clampV, Ledger.lo, Ledger.hi]
    rw [this]
    exact nominal_zero _
  · simpa [zeroTax] using nominal_zero _
  · intro bu bc h
    simp [zeroTax, Array.repeat] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using nominal_zero _

/-- Nothing is nothing at any level. -/
theorem nominalV_zero (level : ℕ) : Closes.nominalV 0 level = some 0 := by
  simp only [Closes.nominalV, Year.postBill, Year.inflate, Year.scaledI, Year.scaleU,
    Nat.zero_mul, Int.natAbs_zero]
  have : ratioV 0 rate = some 0 := by simp [ratioV, rate, nearest, top]
  rw [this]
  simp [Ledger.hi, clampV, Ledger.lo]

/-- **The year's assessment is the close's tax, indexed**: the ledger's tax of nothing, at any level, is
the engine's assessment of nothing, under any law and of any household. -/
theorem zero_assessed {Y : TaxYear} {h : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit}
    {a : Unit} {c : books.ledger.Calendar} {m : Usize} {estate : Bool} {st : books.ledger.State}
    {gains : Array (Array I64 3#usize) 2#usize} {level fx : U64} :
    ∀ tax, books.ledger.assess_year zeroEngine a c st m estate gains fx = Result.ok (.Ok tax) →
      ∀ (law : Laws Country Person Wrapper Status Rates Y) el,
        IndexedLaw.TodaysLawIndexed zeroReadings.country (zeroAssess Y law h el).tax tax level.val := by
  intro tax ht _ _ k
  obtain ⟨r, -, hr⟩ := RealEngine.return_of_ok ht
  obtain rfl := zero_of hr
  have z0 : ((zeroTax.due.val[k.val]!) : I64).val = 0 := by fin_cases k <;> rfl
  have zb : (UScalar.hcast .I64 (zeroTax.base.val[k.val]!) : I64).val = 0 := by fin_cases k <;> rfl
  change IndexedLaw.indexedAssessment zeroTax _ k = _
  unfold IndexedLaw.indexedAssessment
  rw [z0, zb, nominalV_zero]
  rfl

/-- **The examples' pair agrees**: the ledger's engine finds no tax, the shell estimates nothing, and the engine
assesses nothing and carries nothing. -/
theorem zero_agrees {lvl : ℕ} {c : books.ledger.Calendar} :
    Agrees reading zeroEngine person zeroReadings zeroAssess (zeroReads lvl) c :=
  ⟨fun _ _ _ _ _ _ tax _ _ _ _ _ _ _ _ _ _ ht _ _ => ⟨zero_assessed tax ht _ _, rfl⟩⟩

/-- A month in which no instalment of the open year falls begins with the state as it is. -/
theorem zero_begins {C : Conv spec Unit Unit Unit Unit Unit Unit Unit Unit} {s : MState spec Unit} {lvl : ℕ}
    {x : Args Country Person ℕ Wrapper Status Rates 2 Item Unit Unit Unit}
    {h : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit}
    (idle : BeginMonth.falling ((C.dates.start.val + x.m.val) % 12 + 1) = false) :
    Begins reading pool zeroEngine C zeroReadings (zeroReads lvl) s s x h :=
  ⟨beginPhase_idle s (by rw [BeginMonth.monthOf_val]; exact idle), fun _ _ => ⟨trivial, trivial⟩⟩

/-- Nobody has died, and both owners are members. -/
theorem zero_alive {lvl : ℕ} {Y : TaxYear} :
    DiedCorr reading (zeroReads lvl) Y (Array.repeat 2#usize none) (house 300_00 0).facts :=
  fun i => ⟨fun _ => by fin_cases i <;> rfl, fun m hm => by fin_cases i <;> cases hm⟩

/-- **The run from May ties**, for any number of months: the three openings hold of the household and
the ledger's state in May. -/
theorem may_tied (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) (n : ℕ) :
    Tied I reading pool zeroEngine mayConv person zeroReadings StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) n may
      mayState (house 300_00 0) :=
  opening_tied I reading pool zeroEngine mayConv person zeroReadings StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) hj
    mayState (house 300_00 0) (openingOf 300_00#u64 0#u64 twice 5#u32) [] title [rrspLot] may
    (opening_opened _ _ _ _ _ (by decide) (by decide)) (opening_cash _ _ _ _ _) (opening_lots _ _ _ _)
    (opening_tax 300_00 0 may (by decide) (by decide) (by decide))
    (TieRows.RowsCorr.empty _ _ (fun _ => rfl) fun k t _ _ => TieRows.rowsOf_new k t)
    (TieGains.GainsCorr.empty _ _ (fun _ _ => rfl) (fun _ => rfl) (fun i j _ _ => TieGains.cell_new i j)
      fun k t _ _ => TieRows.rowsOf_new k t) (fun h => absurd h (by decide)) (fun _ _ => rfl) rfl (house_withheld _ _ _) zero_alive (fun _ => zero_local) (fun _ => zero_agrees) (fun _ => Follows.refl _ _ _) n

/-- **May, fed to the tie from its statement alone**: `Tied` names May's sales (none, a quiet month),
so the household's action in May, told as `Case.For` asks (`may_for`), is a month the ledger runs, to a
state from which the rest of the run ties. -/
theorem may_ran (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) (n : ℕ) :
    ∃ s', Ran I reading pool zeroEngine mayConv mayState mayArgs s' ∧
      Tied I reading pool zeroEngine mayConv person zeroReadings StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) n
        (may + 1) s'
        (Merrillfront.step StepExamples.plans identical zeroAssess may (StepExamples.law may.taxYear)
          (StepExamples.law may.taxYear.before) (house 300_00 0) mayAction mayOut).1 := by
  obtain ⟨-, H⟩ := may_tied I hj (n + 1)
  obtain ⟨sells, named, R⟩ := H mayArgs _ (zero_begins (by decide)) (mayCase I) rfl
  have none : sells = [] := named
  subst none
  exact R mayAction rfl (may_for I)

/-! ## 5. A July that trades in the RRSP

July 2028, the opening month: the order sells 50 cents of the RRSP's stock fund and buys 50 cents of
its bond fund, each unit quoted at a tenth of a cent; nothing is sold or bought in the taxable
account, and there is no fee. Ada is paid and the household spends as in May. -/

/-- July 2028. -/
def july : Month := (Date.mk 2028 7 1).toMonth

/-- The order's day: July 15, 2028. -/
def julyDate : Date := Date.mk 2028 7 15

/-- The quote of each sleeve: a tenth of a cent a unit. -/
def julyQuote : Array U64 2#usize := Array.make 2#usize [1_000_000_000_000_000#u64, 1_000_000_000_000_000#u64]

/-- The plan: the taxable account trades nothing; the RRSP sells 50 cents of its stock fund and buys
50 cents of its bond fund. -/
def julyPlan : alloc.vec.Vec (Array I64 2#usize) :=
  alloc.vec.Vec.from [Array.make 2#usize [0#i64, 0#i64], Array.make 2#usize [(-50)#i64, 50#i64]]
    (by simp; scalar_tac)

/-- **The ledger's order in July**: the plan, no taxable lot listed, no fee, no unit bought in the
taxable account. -/
def julyOrder : books.ledger.Order :=
  ⟨julyPlan, Array.make 2#usize [alloc.vec.Vec.new _, alloc.vec.Vec.new _], 0#u64,
    Array.make 2#usize [0#u64, 0#u64], Array.make 2#usize [0#u64, 0#u64]⟩

/-- The opening state in July: 300 dollars in the taxable account, nothing in the RRSP's cash, the lots
dated the order's day. -/
noncomputable def julyState : MState spec Unit := state 300_00#u64 0#u64 twice (UScalar.ofNat julyDate.days)

/-- The accounts after the plan's trades: the RRSP holds 500 units of each fund and no cash. -/
def julyTraded : alloc.vec.Vec books.postings.Account :=
  alloc.vec.Vec.from [account 300_00#u64, ⟨0#u64, Array.make 2#usize [500#u64, 500#u64]⟩] (by simp; scalar_tac)

/-- The plan's trades, of the model: the quote and the plan as numbers. -/
def julyQ : ℕ → ℕ := fun _ => 1_000_000_000_000_000
def julyPl : ℕ → ℕ → ℤ := fun a s => if a = 1 then (if s = 0 then -50 else 50) else 0

theorem july_sell1 (m0 : MS) (u10 : m0.units 1 0 = 1_000) :
    sellM julyQ 1 0 50 m0 = ((m0.setUnits 1 0 500).addPay 1 0 50, some 50) := by
  have e1 : soldV 1_000 50 1_000_000_000_000_000 = some 500 := by
    unfold soldV worthV ratioV unitsSoldV unitsToRaiseV ratioUpV perCent top nearest
    decide +kernel
  have e2 : worthV 500 1_000_000_000_000_000 = some 50 := by
    unfold worthV ratioV perCent top nearest
    decide +kernel
  have q : julyQ 0 = 1_000_000_000_000_000 := rfl
  rw [sellM, u10, q, e1]
  simp only [e2]

theorem s0 (m0 : MS) (c1 : m0.cash 1 = 0) (u10 : m0.units 1 0 = 1_000) :
    saleStep julyQ julyPl 1 0 m0 = (((m0.setUnits 1 0 500).addPay 1 0 50).setCash 1 50, none) := by
  have lt : julyPl 1 0 < 0 := by decide
  have e : (-(julyPl 1 0)).toNat = 50 := rfl
  have c1' : (((m0.setUnits 1 0 500).addPay 1 0 50)).cash 1 = 0 := c1
  have sv : sumV 0 50 = some 50 := by unfold sumV top; decide +kernel
  simp only [saleStep, lt, ↓reduceIte]
  rw [e, july_sell1 m0 u10]
  simp only [c1', sv]

theorem july_sales1 (m0 : MS) (c1 : m0.cash 1 = 0) (u10 : m0.units 1 0 = 1_000) :
    salesN julyQ julyPl 1 2 0 m0 = (((m0.setUnits 1 0 500).addPay 1 0 50).setCash 1 50, none) := by
  have s1 : ∀ m : MS, saleStep julyQ julyPl 1 1 m = (m, none) := by
    intro m
    have : ¬ julyPl 1 1 < 0 := by decide
    simp only [saleStep, this, ↓reduceIte]
  rw [salesN, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), s0 m0 c1 u10]
  dsimp only
  rw [salesN, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), s1]
  dsimp only
  rw [salesN]

theorem july_acc0 (m0 m2 : MS) (g : Option books.postings.Fault) (h : tradeAccR julyQ julyPl 0 m0 m2 g) :
    m2 = m0 ∧ g = none := by
  have s : ∀ s, saleStep julyQ julyPl 0 s m0 = (m0, none) := by
    intro s
    have : ¬ julyPl 0 s < 0 := by simp [julyPl]
    simp only [saleStep, this, ↓reduceIte]
  have b : ∀ s m' f, buyStepR julyQ julyPl 0 s m0 m' f ↔ m' = m0 ∧ f = none := by
    intro s m' f
    have : ¬ 0 < julyPl 0 s := by simp [julyPl]
    simp only [buyStepR, this, ↓reduceIte]
  have sales : salesN julyQ julyPl 0 2 0 m0 = (m0, none) := by
    rw [salesN, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), s]
    dsimp only
    rw [salesN, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), s]
    dsimp only
    rw [salesN]
  rw [tradeAccR, sales] at h
  dsimp only at h
  rw [purchN, ite_eq_left_of_eq_true _ _ (eq_true (by decide))] at h
  obtain ⟨m4, g4, h4, h⟩ := h
  obtain ⟨rfl, rfl⟩ := (b _ _ _).mp h4
  dsimp only at h
  rw [purchN, ite_eq_left_of_eq_true _ _ (eq_true (by decide))] at h
  obtain ⟨m5, g5, h5, h⟩ := h
  obtain ⟨rfl, rfl⟩ := (b _ _ _).mp h5
  dsimp only at h
  rw [purchN] at h
  exact h


theorem july_buy1 (m3 m1 : MS) (g : Option books.postings.Fault) (c1 : m3.cash 1 = 50)
    (u11 : m3.units 1 1 = 0) (h : purchN julyQ julyPl 1 2 0 m3 m1 g) :
    m1 = m3.bought 1 1 50 500 ∧ g = none := by
  have e : unitsForV 50 1_000_000_000_000_000 = some 500 := by
    unfold unitsForV ratioV perCent top nearest
    decide +kernel
  have t : (0 : ℕ) + 500 ≤ top := by unfold top; decide +kernel
  have big : ¬ top < 0 + 500 := by unfold top; decide +kernel
  have b0 : ∀ m' f, buyStepR julyQ julyPl 1 0 m3 m' f ↔ m' = m3 ∧ f = none := by
    intro m' f
    have : ¬ 0 < julyPl 1 0 := by decide
    simp only [buyStepR, this, ↓reduceIte]
  have b1 : ∀ m' f, buyStepR julyQ julyPl 1 1 m3 m' f ↔ m' = m3.bought 1 1 50 500 ∧ f = none := by
    have pos : 0 < julyPl 1 1 := by decide
    have mn : min (julyPl 1 1).toNat (m3.cash 1) = 50 := by rw [c1]; rfl
    have q : julyQ 1 = 1_000_000_000_000_000 := rfl
    intro m' f
    simp only [buyStepR, pos, ↓reduceIte]
    rw [mn]
    simp only [BuyR, q, e, c1, u11]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨u, hu, -, hb, -⟩ | ⟨u, hu, -, -, hm, hf⟩⟩)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · cases h
      · cases h
      · cases hu; exact absurd hb big
      · cases hu; exact ⟨hm, hf⟩
    · rintro ⟨rfl, rfl⟩
      exact Or.inr (Or.inr ⟨by decide, le_rfl, Or.inr (Or.inr (Or.inr ⟨500, rfl, by decide, t, rfl, rfl⟩))⟩)
  rw [purchN, ite_eq_left_of_eq_true _ _ (eq_true (by decide))] at h
  obtain ⟨m4, g4, h4, h⟩ := h
  obtain ⟨rfl, rfl⟩ := (b0 _ _).mp h4
  dsimp only at h
  rw [purchN, ite_eq_left_of_eq_true _ _ (eq_true (by decide))] at h
  obtain ⟨m5, g5, h5, h⟩ := h
  obtain ⟨rfl, rfl⟩ := (b1 _ _).mp h5
  dsimp only at h
  rw [purchN] at h
  exact h

theorem july_tf0 (m0 m1 : MS) (f : Option books.postings.Fault) (h : tradeFrom julyQ julyPl 2 0 m0 m1 f) :
    tradeFrom julyQ julyPl 1 1 m0 m1 f := by
  rw [tradeFrom] at h
  obtain ⟨m2, g, h0, h⟩ := h
  obtain ⟨rfl, rfl⟩ := july_acc0 _ _ _ h0
  exact h

theorem july_tf1 (m0 m1 : MS) (f : Option books.postings.Fault) (c1 : m0.cash 1 = 0)
    (u10 : m0.units 1 0 = 1_000) (u11 : m0.units 1 1 = 0) (h : tradeFrom julyQ julyPl 1 1 m0 m1 f) :
    m1 = (((m0.setUnits 1 0 500).addPay 1 0 50).setCash 1 50).bought 1 1 50 500 ∧ f = none := by
  rw [tradeFrom] at h
  obtain ⟨m3, g3, h1, h⟩ := h
  rw [tradeAccR, july_sales1 m0 c1 u10] at h1
  dsimp only at h1
  have c' : (((m0.setUnits 1 0 500).addPay 1 0 50).setCash 1 50).cash 1 = 50 := by simp [MS.setCash]
  have u' : (((m0.setUnits 1 0 500).addPay 1 0 50).setCash 1 50).units 1 1 = 0 := by
    simp only [MS.setCash, MS.addPay, MS.setUnits]
    simpa using u11
  obtain ⟨rfl, rfl⟩ := july_buy1 _ _ _ c' u' h1
  dsimp only at h
  rw [tradeFrom] at h
  exact h

theorem july_values (m0 : MS) (c0 : m0.cash 0 = 300_00) (u00 : m0.units 0 0 = 0) (u01 : m0.units 0 1 = 0)
    (u11 : m0.units 1 1 = 0) :
    let m1 := (((m0.setUnits 1 0 500).addPay 1 0 50).setCash 1 50).bought 1 1 50 500
    m1.cash 0 = 300_00 ∧ m1.cash 1 = 0 ∧ m1.units 0 0 = 0 ∧ m1.units 0 1 = 0 ∧
      m1.units 1 0 = 500 ∧ m1.units 1 1 = 500 := by
  intro m1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (MS.bought _ 1 1 50 500).cash 0 = _
    rw [bought_cash]
    simp only [show (0 : ℕ) ≠ 1 from by decide, ↓reduceIte, MS.setCash, MS.addPay, MS.setUnits]
    rw [Function.update_of_ne (by decide)]
    exact c0
  · show (MS.bought _ 1 1 50 500).cash 1 = _
    rw [bought_cash]
    simp [MS.setCash]
  · show (MS.bought _ 1 1 50 500).units 0 0 = _
    rw [bought_units]
    simpa [MS.setCash, MS.addPay, MS.setUnits] using u00
  · show (MS.bought _ 1 1 50 500).units 0 1 = _
    rw [bought_units]
    simpa [MS.setCash, MS.addPay, MS.setUnits] using u01
  · show (MS.bought _ 1 1 50 500).units 1 0 = _
    rw [bought_units]
    simp [MS.setCash, MS.addPay, MS.setUnits]
  · show (MS.bought _ 1 1 50 500).units 1 1 = _
    rw [bought_units]
    simpa [MS.setCash, MS.addPay, MS.setUnits] using u11

/-- An account of the ledger is its cash and its units of the two sleeves. -/
theorem account_eq (x : books.postings.Account) (c u0 u1 : U64) (hc : x.cash.val = c.val)
    (h0 : unitsAt x 0 = u0.val) (h1 : unitsAt x 1 = u1.val) :
    x = ⟨c, Array.make 2#usize [u0, u1]⟩ := by
  obtain ⟨xc, xu⟩ := x
  have hc' : xc = c := UScalar.eq_of_val_eq hc
  subst hc'
  congr 1
  apply Aeneas.Std.Array.ext
  have len : xu.val.length = 2 := xu.property
  obtain ⟨a, b, hab⟩ : ∃ a b, xu.val = [a, b] := by
    match e : xu.val, len with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  simp only [unitsAt, hab] at h0 h1
  have ha : a = u0 := UScalar.eq_of_val_eq (by simpa using h0)
  have hb : b = u1 := UScalar.eq_of_val_eq (by simpa using h1)
  rw [hab, ha, hb]
  rfl

theorem july_start_values : (mStart [account 300_00#u64, rrspAccount 0#u64]).cash 0 = 300_00 ∧
    (mStart [account 300_00#u64, rrspAccount 0#u64]).cash 1 = 0 ∧
    (mStart [account 300_00#u64, rrspAccount 0#u64]).units 0 0 = 0 ∧
    (mStart [account 300_00#u64, rrspAccount 0#u64]).units 0 1 = 0 ∧
    (mStart [account 300_00#u64, rrspAccount 0#u64]).units 1 0 = 1_000 ∧
    (mStart [account 300_00#u64, rrspAccount 0#u64]).units 1 1 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The plan's trades go through in July**, to the accounts `julyTraded`. -/
theorem july_trade :
    books.postings.trade julyState.g.cash.accounts julyQuote julyPlan = Result.ok (.Ok (), julyTraded) := by
  have A : julyState.g.cash.accounts.val = [account 300_00#u64, rrspAccount 0#u64] := rfl
  obtain ⟨c0, c1, u00, u01, u10, u11⟩ := july_start_values
  have hq : ∀ s, s < 2 → julyQuote.val[s]!.val = julyQ s := by
    intro s hs
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
  have hpl : ∀ a s, a < julyPlan.val.length → s < 2 → julyPlan.val[a]!.val[s]!.val = julyPl a s := by
    intro a s ha hs
    have ha' : a < 2 := ha
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
  obtain ⟨p, hp, m1, f, tf, hres, hrep, hlen⟩ := spec_ok_val (trade_spec julyState.g.cash.accounts julyQuote julyPlan
    julyQ julyPl (mStart julyState.g.cash.accounts.val) hq hpl (by rw [A]; rfl) (mStart_accRep _))
  rw [A] at tf hlen
  have tf1 := july_tf1 _ _ _ c1 u10 u11 (july_tf0 _ _ _ tf)
  obtain ⟨rfl, rfl⟩ := tf1
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := july_values _ c0 u00 u01 u11
  rw [hp]
  obtain ⟨r, B⟩ := p
  simp only at hres hrep hlen
  subst hres
  congr 2
  apply alloc.vec.Vec.ext
  obtain ⟨x0, e0, xc0, xu0⟩ := hrep 0 (by rw [hlen]; decide)
  obtain ⟨x1, e1, xc1, xu1⟩ := hrep 1 (by rw [hlen]; decide)
  have hB : B.val = [x0, x1] := by
    match hB : B.val, hlen, e0, e1 with
    | [y0, y1], _, e0, e1 =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at e0 e1
      rw [e0, e1]
  rw [hB, account_eq x0 300_00#u64 0#u64 0#u64 (by rw [xc0, v0]; rfl) (by rw [xu0 0 (by decide), v2]; rfl)
      (by rw [xu0 1 (by decide), v3]; rfl),
    account_eq x1 0#u64 500#u64 500#u64 (by rw [xc1, v1]; rfl) (by rw [xu1 0 (by decide), v4]; rfl)
      (by rw [xu1 1 (by decide), v5]; rfl)]
  rfl

/-- What `execute` returns of July's order: nothing sold or bought in the taxable account. -/
def julyEx : books.ledger.Executed :=
  ⟨Array.make 2#usize [0#u64, 0#u64], Array.make 2#usize [0#u64, 0#u64]⟩

/-- **July's order is carried out**: the plan fits and trades through, and the order lists no taxable
lot, buys no unit there and has no fee; the state after has the traded accounts and the order's month
recorded, and is the state before otherwise, but for its lots and journal. -/
theorem july_execute (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) :
    ∃ s1, executePhase I julyState 0#usize 0#usize julyQuote julyOrder = Result.ok (.Ok julyEx, s1) ∧
      (s1.g.cash = ⟨julyTraded, julyState.g.cash.bill, julyState.g.cash.overdue⟩ ∧
        s1.g.who = ⟨0#usize, julyState.g.who.last_closed, julyState.g.who.cash_weights, julyState.g.who.died⟩) ∧
      s1.g = { julyState.g with cash := s1.g.cash, who := s1.g.who, tallies := spec.kept s1.lots julyState.g.tallies,
                                lots := s1.g.lots, posted := s1.g.posted } ∧
      s1.shell = julyState.shell := by
  have A : julyState.g.cash.accounts.val = [account 300_00#u64, rrspAccount 0#u64] := rfl
  exact Execute.executePhase_of_ok hj julyState 0#usize 0#usize julyQuote julyOrder rfl (by rw [A]; decide)
    (by rw [A]; decide) (ex := julyEx)
    (fun (c : books.ledger.Cash) (w : books.ledger.Who) =>
      c = ⟨julyTraded, julyState.g.cash.bill, julyState.g.cash.overdue⟩ ∧
        w = ⟨0#usize, julyState.g.who.last_closed, julyState.g.who.cash_weights, julyState.g.who.died⟩)
    (Execute.execute_sheltered_ok hj julyState.g.cash julyState.g.who (spec.lend julyState.lots julyState.g.tallies)
      0#usize 0#usize julyQuote julyOrder (spec.lend_inv _ _ julyState.inv) (by rw [A]; decide) (by rw [A]; decide) ⟨by rw [A]; rfl, fun _ => ⟨rfl, rfl⟩⟩
      julyTraded july_trade (fun s => by fin_cases s <;> rfl) (fun s => by fin_cases s <;> rfl) rfl)

/-- The state after July's order. -/
noncomputable def julyS1 (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) : MState spec Unit :=
  (july_execute I hj).choose

/-- The arguments of July's order: the taxable account, the plan's order at the quote, no withdrawal. -/
def julyOA : OrderArgs := ⟨0#usize, 0#usize, julyQuote, some julyOrder, [], 1_000_000#u64, UScalar.ofNat julyDate.days⟩

/-- The payment's arguments in July, as in May: the pay's income, the flexible spending asked, the
taxable account. -/
def julyPa : PayCashArgs :=
  ⟨0#usize, 0#usize, 1_000_00#i64, Array.make 3#usize [0#u64, 400_00#u64, 0#u64],
    alloc.vec.Vec.from [0#usize] (by simp; scalar_tac), alloc.vec.Vec.from [false] (by simp; scalar_tac)⟩

/-- The shell in July. -/
def julyConv : Conv spec Unit Unit Unit Unit Unit Unit Unit Unit := conv (some julyOA) 24342#u64 julyPa twice

/-- **July's order fits in every part**: the plan fits and trades through, the two listed sales of no
picks are met paying nothing, and there is no fee and nothing to buy in the taxable account. -/
theorem july_returns (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) :
    Execute.OrderReturns I (spec.lend julyState.lots julyState.g.tallies) julyState.g.cash.accounts 0#usize julyQuote julyOrder := by
  have A : julyState.g.cash.accounts.val = [account 300_00#u64, rrspAccount 0#u64] := rfl
  obtain ⟨lots1, h1, inv1⟩ := hj.listed_none (spec.lend julyState.lots julyState.g.tallies) (spec.lend_inv _ _ julyState.inv) books.postings.STOCK
    (alloc.vec.Vec.deref julyOrder.sales.val[0]!) julyQuote.val[0]! (by simp [books.postings.STOCK]) rfl
  obtain ⟨lots2, h2, -⟩ := hj.listed_none lots1 inv1 books.postings.BOND
    (alloc.vec.Vec.deref julyOrder.sales.val[1]!) julyQuote.val[1]! (by simp [books.postings.BOND]) rfl
  refine ⟨⟨by rw [A]; rfl, fun _ => ⟨rfl, rfl⟩⟩, julyTraded, 0#u64, 0#u64, lots1, lots2, july_trade, h1, h2,
    ?_, ?_, .inl ⟨rfl, .inl ⟨rfl, trivial⟩⟩⟩
  · have := TiePayCash.cashAt_le julyTraded.val 0
    show cashAt julyTraded.val 0 + 0 + 0 ≤ top
    omega
  · exact Nat.zero_le _

/-- **The shell takes July's order**: it accepts what the order carried out, and the order withdraws
nothing, to the state after it. -/
theorem july_accepts (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) :
    ∀ ex s1, executePhase I julyState julyOA.taxable julyOA.month julyOA.quote julyOrder = Result.ok (.Ok ex, s1) →
      ∃ sh s2, julyConv.executed julyState s1 ex = .Ok sh ∧
        drawAll julyConv { s1 with shell := sh } julyOA.draws = Result.ok (core.result.Result.Ok (), s2) ∧
        { julyS1 I hj with shell := () } = { s2 with shell := julyConv.afterOrder s2 } := by
  intro ex s1 hx
  have e : executePhase I julyState 0#usize 0#usize julyQuote julyOrder = Result.ok (.Ok julyEx, julyS1 I hj) :=
    (july_execute I hj).choose_spec.1
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (e.symm.trans hx))
  exact ⟨(), _, rfl, rfl, rfl⟩

/-- Ada's pay in July. -/
def julyPay : Pay Country Person (Fin 2) Item :=
  { person := .ada, date := Date.mk 2028 7 1, account := 0, amount := 1_000_00, item := .wages false false }

/-- What comes from outside in July: every security quoted at a tenth of a cent a unit. -/
def julyOut : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item :=
  { quote := fun _ _ => 1_000_000_000_000_000, events := [], pays := [julyPay] }

/-- The RRSP's sale: 500 units of its block. -/
def julySell : Sell (Fin 2) := ⟨1, 0, 500⟩

/-- The RRSP's purchase: 500 units of the bond sleeve's security. -/
def julyBuy : Buy (Fin 2) ℕ := ⟨1, 1, 500, 0⟩

/-- What the household does in July: the RRSP's trade, on the order's day, and 400 dollars of flexible
spending from the taxable account. -/
def julyAction : Action Country (Fin 2) ℕ Unit :=
  { date := julyDate, sells := [julySell], buys := [julyBuy], flexible := 400_00, funding := ⟨[0], by simp⟩,
    refundTo := 0, feeFrom := 0, elections := () }

/-- What July is told, on the two sides. -/
def julyArgs : Args Country Person ℕ Wrapper Status Rates 2 Item Unit Unit Unit :=
  { m := 0#usize, lv := (), target := (), closing := (), sp := (), market := (), month := july,
    law := StepExamples.law july.taxYear, before := StepExamples.law july.taxYear.before, o := julyOut }

theorem july_day : julyDate.days = spec.day (spec.lend julyState.lots julyState.g.tallies) := by
  show julyDate.days = (UScalar.ofNat julyDate.days : U64).val
  simp [UScalar.ofNat, UScalar.ofNatCore_val_eq]

/-- **What the RRSP is told at the order.** -/
theorem july_given : TieTradeMonth.ShelterGiven spec julyQuote (house 300_00 0) julyOut.quote julyDate (fun _ _ => 0) where
  two := by decide
  quoted j s _ := by fin_cases s <;> rfl
  small s := by
    have : (1_000_000_000_000_000 : ℕ) < perCent := by unfold perCent; decide +kernel
    fin_cases s <;> exact this
  free _ _ _ := rfl
  unpooled c j _ := by
    obtain ⟨hw, -, -, hp, -⟩ := open_fields 300_00 0
    show (openBooks 300_00 0).pools c ((openBooks 300_00 0).holdings.wrapper j) = false
    rw [hw, hp]
    have : j = 1 := by revert j; decide
    subst this
    exact rrsp_unpooled c

/-- July trades, on the ledger's side. -/
noncomputable def julyCase (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) :
    Case I reading pool julyConv julyState (house 300_00 0) julyArgs :=
  .trading julyOA julyOrder (fun _ => 0) (fun _ => 0) (fun _ => .us) 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx
    julyPa { julyS1 I hj with shell := () } rfl rfl rfl (july_returns I hj) (july_accepts I hj) julyDate july_day
    (fun _ _ => 0) july_given


/-- **A sale of no picks sells no lot**: the lots' `Picked` of an empty list of picks is empty. -/
theorem picked_nil {lots : Lots.Inheriting} {s : ℕ} {picks : Slice books.lots.Pick}
    {b : Books Country Person (Fin 2) ℕ Wrapper} {slots : List (ℕ × ℕ)} (h : spec.Picked lots s picks b slots)
    (hp : picks.val = []) : slots = [] := by
  obtain ⟨hs, bs, slotOf, -, -, tickets, ht, hsl⟩ := h
  rw [hp, List.map_nil] at ht
  have : tickets = [] := List.map_eq_nil_iff.mp ht
  subst this
  rw [hsl]
  simp

/-- July's order sells nothing in the taxable account. -/
theorem july_taxable (I : books.postings.Lots Lots.Inheriting) (tx : List (Sell (Fin 2)))
    (h : TieOrder.TaxableSales spec I (house 300_00 0).books (spec.lend julyState.lots julyState.g.tallies) julyQuote julyOrder tx) :
    tx = [] := by
  obtain ⟨ps0, ps1, b0, b1, k, o1, lots1, -, p0, -, -, p1, rfl⟩ := h
  have e0 := List.map_eq_nil_iff.mp (picked_nil p0 rfl)
  have e1 := List.map_eq_nil_iff.mp (picked_nil p1 rfl)
  subst e0 e1
  rfl

/-- **July's sheltered sale**: the RRSP sells 500 units of its block. -/
theorem july_shelter :
    TieOrder.shelterOf spec (house 300_00 0).books julyState.g.cash.accounts julyQuote julyOrder = [julySell] := by
  unfold TieOrder.shelterOf
  rw [show julyOrder.plan = julyPlan from rfl, TieOrder.tradedAccounts_eq july_trade]
  have g : TieOrder.shelterGroups spec julyOrder = [(1, 0), (1, 1)] := by decide
  have u0 : TieOrder.soldUnits julyState.g.cash.accounts julyTraded (1 : Fin 2).val (0 : Fin 2).val = 500 := rfl
  have u1 : TieOrder.soldUnits julyState.g.cash.accounts julyTraded (1 : Fin 2).val (1 : Fin 2).val = 0 := rfl
  have h0 : spec.held 1 0 = 0 := rfl
  have h1 : spec.held 1 1 = 1 := rfl
  obtain ⟨-, -, -, -, -, blk, hl, hs, hn⟩ := open_fields 300_00 0
  have hl' : (house 300_00 0).books.holdings.lots 1 = [some blk] := hl
  rw [g]
  simp only [TieShelterAll.shelterSales, List.flatMap_cons, List.flatMap_nil, hl', u0, u1,
    TieShelter.takeSells, TieShelter.takeFrom, hs, hn, h0, h1]
  rfl

section JulyFor

open Merrillfront.Simulator.Ledger.TieTradeMonth

/-- **The household July's order leaves** is the opening household with other books and register. -/
theorem july_ordered : ∃ b r, orderedOf (house 300_00 0) (StepExamples.law july.taxYear) identical july
    StepExamples.plans julyAction julyOut = { house 300_00 0 with books := b, register := r } := by
  obtain ⟨b, r, e⟩ := basketOf_shape (house 300_00 0) (StepExamples.law july.taxYear) identical july
    StepExamples.plans julyAction julyOut
  refine ⟨b, r, ?_⟩
  simp only [orderedOf, TieDrawMonth.kept, e]
  rfl

/-- Nothing falls due in July. -/
theorem july_fresh : freshDues zeroAssess july (StepExamples.law july.taxYear) (StepExamples.law july.taxYear.before)
    (house 300_00 0) julyAction julyOut = [] := by
  decide +kernel

theorem july_dues : orderedDues zeroAssess (house 300_00 0) july (StepExamples.law july.taxYear)
    (StepExamples.law july.taxYear.before) identical StepExamples.plans julyAction julyOut = [] := by
  obtain ⟨b, r, e⟩ := july_ordered
  rw [← july_fresh]
  simp only [orderedDues, e, freshDues]

/-- The gate's inputs of July: no sale, no lot, the RRSP's purchase of the bond sleeve's security
(security 1, pool 0), no pair, no recent loss, nothing barred. -/
def noSales : Slice books.basket.Sale := Slice.from [] (by simp)
/-- No lot is near July's order. -/
def noLots : Slice books.basket.HeldLot := Slice.from [] (by simp)
/-- July's one purchase, as the loss check reads it. -/
def oneBuy : Slice books.basket.Bought := Slice.from [⟨1#usize, 0#usize⟩] (by simp; scalar_tac)
/-- No security is related to another. -/
def noRelated : Slice books.basket.Related := Slice.from [] (by simp)
/-- No loss is recent. -/
def noLosses : Slice books.basket.Loss := Slice.from [] (by simp)
/-- July's one purchase, as the purchase check reads it. -/
def oneBought : Slice Usize := Slice.from [1#usize] (by simp; scalar_tac)
/-- Nothing is barred. -/
def noBarred : Slice Usize := Slice.from [] (by simp)

/-- A security occurs nowhere before the start. -/
theorem occurs_start (xs : Slice Usize) (x : Usize) : books.basket.occurs xs x 0#usize = .ok false := by
  unfold books.basket.occurs books.basket.occurs_loop
  rw [loop]
  simp [books.basket.occurs_loop.body]

/-- With no recent loss, none is within the window. -/
theorem lost_none (x : Usize) (t w : U64) : books.basket.lost_within noLosses x t w = .ok false := by
  unfold books.basket.lost_within books.basket.lost_within_loop
  rw [loop]
  simp [books.basket.lost_within_loop.body, noLosses]

/-- July's loss check accepts: there is no sale. -/
theorem july_losses_checked :
    books.basket.check_losses noSales noLots oneBuy noRelated 0#u64 31#u64 = .ok (0#u8, 0#usize) := by
  unfold books.basket.check_losses books.basket.check_losses_loop
  rw [loop]
  simp [books.basket.check_losses_loop.body, noSales]

/-- July's purchase check accepts its one purchase. -/
theorem july_buys_checked :
    books.basket.check_buys oneBought noBarred noLosses 0#u64 30#u64 = .ok (0#u8, 0#usize) := by
  have hb : noBarred.len = 0#usize := by simp [noBarred]; rfl
  unfold books.basket.check_buys books.basket.check_buys_loop
  rw [loop]
  simp [books.basket.check_buys_loop.body, oneBought, Slice.index_usize, hb, occurs_start, lost_none]
  obtain ⟨z, hz, hv⟩ := spec_ok_val (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  rw [hz, bind_ok, loop]
  simp [hv]

/-- **July's gate, from the two checks**: the RRSP is sheltered by both countries' laws, and the rule's
loss and purchase checks accept July's inputs, which state its one purchase; the RRSP's sale leaves no
loss, as both countries shelter it, and the household waits on nothing. -/
theorem july_gate : GateIn spec.taxable (StepExamples.law july.taxYear) identical (house 300_00 0) julyAction
    (julyOut.quote julyAction.date) julyOut.counted julyAction.charges where
  sheltered j acc h := by
    have e : acc = 1 := by revert acc; decide
    subst e
    show (StepExamples.law july.taxYear j).shelters ((openBooks 300_00 0).holdings.wrapper 1) = true
    rw [(open_fields 300_00 0).1]
    cases j <;> simp only [StepExamples.law, show july.taxYear ≠ 2026 by decide, ↓reduceDIte] <;> decide
  checked := by
    refine ⟨⟨noSales, noLots, oneBuy, noRelated, noLosses, oneBought, noBarred, 0#u64, 31#u64, 30#u64⟩, id,
      0#usize, 0#usize, by simp [oneBought, oneBuy], fun j => ?_, july_losses_checked, july_buys_checked,
      fun sold ops ok => ?_⟩
    · cases j <;> simp only [StepExamples.law, show july.taxYear ≠ 2026 by decide, ↓reduceDIte] <;> decide
    obtain ⟨-, loss⟩ := trade_sells_losses _ _ _ _ _ _ _ _ _ _ ok
    refine ⟨fun j l mem tx => ?_, fun j x hx => ?_, fun bu hbu => ?_, fun j l hl => ?_, fun j x y hid => ?_⟩
    · obtain ⟨⟨x, hx, hxa, -⟩, -⟩ := loss j l mem
      simp only [julyAction, List.mem_singleton] at hx
      subst hx
      rw [tx] at hxa
      exact absurd hxa (by decide)
    · simp [house, Books.Register.empty] at hx
    · simp only [julyAction, List.mem_singleton] at hbu
      subst hbu
      exact ⟨⟨1#usize, 0#usize⟩, by simp [oneBuy], rfl⟩
    · simp [house, Books.Register.empty] at hl
    · cases hid

theorem july_allowed : TieOrder.ShelterAllowed spec (house 300_00 0) julyOut.permissions where
  sellable _ _ _ := rfl
  buyable _ _ _ := rfl
  not_forbidden _ _ _ := rfl

theorem july_s1_cash (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) {ex : books.ledger.Executed} {s1 : MState spec Unit}
    (h : executePhase I julyState julyOA.taxable julyOA.month julyOA.quote julyOrder = Result.ok (.Ok ex, s1)) :
    ex = julyEx ∧ s1 = julyS1 I hj := by
  have e : executePhase I julyState 0#usize 0#usize julyQuote julyOrder = Result.ok (.Ok julyEx, julyS1 I hj) :=
    (july_execute I hj).choose_spec.1
  have := h.symm.trans e
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at this
  exact this

/-- **July's basket is the order's.** -/
theorem july_order_in (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) (ex : books.ledger.Executed) (s1 : MState spec Unit)
    (h : executePhase I julyState julyOA.taxable julyOA.month julyOA.quote julyOrder = Result.ok (.Ok ex, s1)) :
    TieExecute.OrderIn spec (spec.lend julyState.lots julyState.g.tallies) julyQuote julyOrder (house 300_00 0) StepExamples.plans
      julyOut.permissions
      julyOut.quote julyOut.counted julyDate july julyAction (StepExamples.law july.taxYear)
      (TieOrder.shelterBuys spec julyOrder julyState.g.cash.accounts s1.g.cash.accounts) := by
  obtain ⟨-, rfl⟩ := july_s1_cash I hj h
  have hA : (julyS1 I hj).g.cash.accounts = julyTraded := by
    have e : (julyS1 I hj).g.cash = ⟨julyTraded, julyState.g.cash.bill, julyState.g.cash.overdue⟩ :=
      (july_execute I hj).choose_spec.2.1.1
    rw [e]
  rw [hA]
  exact
    { on_date := rfl
      dated := by decide
      sellable := fun _ => rfl
      buyable := fun _ => rfl
      not_forbidden := fun _ => rfl
      no_transfers := rfl
      fee_from := rfl
      fee := rfl
      buys := rfl
      quoted := fun s _ _ => by fin_cases s <;> rfl
      counted := fun s bu hbu => by
        fin_cases s <;> simp [TieExecute.buyOf, julyOrder] at hbu
      priced := fun s => ⟨s.isLt, fun p hp => by
        fin_cases s <;> simp [julyOrder, alloc.vec.Vec.deref, Slice.from_val] at hp⟩ }

theorem julyS1_accounts (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) : (julyS1 I hj).g.cash.accounts = julyTraded := by
  have e : (julyS1 I hj).g.cash = ⟨julyTraded, julyState.g.cash.bill, julyState.g.cash.overdue⟩ :=
    (july_execute I hj).choose_spec.2.1.1
  rw [e]

/-- **The pay and the payment in July correspond**, after the order. -/
theorem july_income (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) :
    IncomeIn I Lots.inheritingBI zeroEngine julyConv { julyS1 I hj with shell := () } 0#usize () () person
      july.taxYear zeroReadings
      (orderedOf (house 300_00 0) (StepExamples.law july.taxYear) identical july StepExamples.plans julyAction julyOut)
      (orderedDues zeroAssess (house 300_00 0) july (StepExamples.law july.taxYear)
        (StepExamples.law july.taxYear.before) identical StepExamples.plans julyAction julyOut)
      julyOut.pays [] StepExamples.plans julyAction.funding julyAction.refundTo
      ((house 300_00 0).plan.essentials july) julyAction.flexible 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx
      julyPa := by
  rw [july_dues]
  have hA := julyS1_accounts I hj
  obtain ⟨b, r, e⟩ := july_ordered
  have plan := orderedOf_isPlan (house 300_00 0) (StepExamples.law july.taxYear) identical july StepExamples.plans
    julyAction julyOut
  obtain ⟨src, rec⟩ := TieIncome.receive_into (orderedOf (house 300_00 0) (StepExamples.law july.taxYear) identical
    july StepExamples.plans julyAction julyOut) 0 julyOut.pays (by simp [julyOut])
    (fun p hp => by simp only [julyOut, List.mem_singleton] at hp; subst hp; exact ⟨rfl, rfl⟩)
  refine
    { wages := rfl
      income := fun _ _ => rfl
      args := fun _ _ _ _ => rfl
      taxable := rfl
      pre := ?_
      refund_into := rfl
      ordered := ?_
      asked := ?_
      source := src
      income_nonneg := by decide
      received := ?_
      cash_fits := ?_
      covered_fits := ?_
      listed := ?_
      plans_pretax := ?_
      no_drawn := fun _ _ _ _ => rfl
      owner0 := noOwner _ _ _
      owner1 := noOwner _ _ _
      withheld := ?_
      fits := ?_
      quiet := fun _ _ => received_zero _ _ _ }
  · show PayCash.PayCashPre spec (julyS1 I hj) julyPa
    simp [PayCash.PayCashPre, hA, julyTraded, julyPa]
  · simp only [Household.funding, plan]
    decide
  · decide
  · intro j
    rw [rec j]
    simp [julyOut, julyPay, julyPa]
    rfl
  · show PayCash.cashIn (julyS1 I hj).g.cash.accounts.val _ _ ≤ _
    rw [hA]
    have : PayCash.cashIn julyTraded.val julyPa.order.val julyPa.pretax.val = 300_00 := rfl
    rw [this]
    unfold top
    decide
  · intro _
    have o : (orderedOf (house 300_00 0) (StepExamples.law july.taxYear) identical july StepExamples.plans
        julyAction julyOut).owed = 0 := by rw [e]; rfl
    have c : cashAt (julyS1 I hj).g.cash.accounts.val julyPa.taxable.val = 300_00 := by rw [hA]; rfl
    have es : (house 300_00 0).plan.essentials july = 0 := rfl
    dsimp only
    rw [c, o, es]
    simp [julyPa, julyAction, top]
  · decide
  · simp only [plan]
    decide
  · intro k
    fin_cases k <;> simp [withheld_zero, Year.credit, Figures.wv, noFacts, Figures.rowsOf, part_zero, sumV, top]
  · rw [e]
    exact noFits _ _ _

/-- **A July that trades in the RRSP is told as `Case.For` asks.** -/
theorem july_for (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) :
    (julyCase I hj).For I reading pool zeroEngine julyConv person zeroReadings StepExamples.plans identical
      zeroAssess zeroCarry zeroAssess zeroCarry julyAction := by
  refine ⟨⟨rfl, rfl, ?_, by decide, fun k t _ _ => ?_, ?_⟩, fun s3 r s4 _ _ => Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
  · intro p hp ht
    have h1 := (List.of_mem_zip hp).1
    simp only [julyAction, List.mem_singleton] at h1
    rw [h1] at ht
    exact absurd ht (by decide)
  · show (Year.rowsOf (Array.repeat 2#usize (Array.repeat 2#usize (alloc.vec.Vec.new _))) k t).length + 1 ≤ _
    rw [TieRows.rowsOf_new, List.length_nil]
    scalar_tac
  · show TradeIn I Lots.inheritingBI zeroEngine julyConv julyState { julyS1 I hj with shell := () } 0#usize () ()
      () person july.taxYear zeroReadings StepExamples.plans identical zeroAssess july
      (StepExamples.law july.taxYear) (StepExamples.law july.taxYear.before) (house 300_00 0) julyAction julyOut
      julyOA julyOrder (fun _ => 0) (fun _ => 0) (fun _ => .us) 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx julyPa
    obtain ⟨b, r, e⟩ := july_ordered
    refine
      { year_two := by decide
        calendar := by decide
        countries := by decide
        paying := fun k => ⟨(law_paying _ (by decide) k).1, (law_paying _ (by decide) k).1⟩
        replacing := fun k => (law_paying _ (by decide) k).2
        read_withheld := ?_
        pays_year := ?_
        payouts_year := by simp [julyOut]
        dues_fit := by rw [july_dues]; decide
        bill_fits := by rw [july_dues]; decide
        on_account_fit := fun k => by rw [july_dues]; simp [house, TaxDue.onAccount]
        left_fits := fun h => absurd h (by decide)
        fits_jan := fun h => absurd h (by decide)
        no_contributions := rfl
        ordered := rfl
        no_events := rfl
        pays_early := ?_
        payouts_late := by simp [julyOut]
        draws_pre := fun d hd => by cases hd
        draws_in := fun d hd => by cases hd
        meets := fun d hd => by cases hd
        withdrawals := fun ws hws => by cases hws; rfl
        income := july_income I hj
        growth := fun _ _ _ s3 _ _ _ => grows _ _ _ _ s3 _ _
        order_in := july_order_in I hj
        allowed := july_allowed
        gate := july_gate }
    · intro k
      rw [e]
      simp [withheld_zero, house, julyOut, julyPay, Pay.withholdings, Withheld.toward]
    · simp [julyOut, julyPay]; decide
    · intro p hp
      simp only [julyOut, List.mem_singleton] at hp
      subst hp
      decide
  · beta_reduce
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩

/-- **The run from July ties**, for any number of months, from the opening in July. -/
theorem july_tied (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) (n : ℕ) :
    Tied I reading pool zeroEngine julyConv person zeroReadings StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) n july
      julyState (house 300_00 0) :=
  opening_tied I reading pool zeroEngine julyConv person zeroReadings StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) hj
    julyState (house 300_00 0) (openingOf 300_00#u64 0#u64 twice 7#u32) [] title [rrspLot] july
    (opening_opened _ _ _ _ _ (by decide) (by decide)) (opening_cash _ _ _ _ _) (opening_lots _ _ _ _)
    (opening_tax 300_00 0 july (by decide) (by decide) (by decide))
    (TieRows.RowsCorr.empty _ _ (fun _ => rfl) fun k t _ _ => TieRows.rowsOf_new k t)
    (TieGains.GainsCorr.empty _ _ (fun _ _ => rfl) (fun _ => rfl) (fun i j _ _ => TieGains.cell_new i j)
      fun k t _ _ => TieRows.rowsOf_new k t) (fun h => absurd h (by decide)) (fun _ _ => rfl) rfl (house_withheld _ _ _) zero_alive (fun _ => zero_local) (fun _ => zero_agrees) (fun _ => Follows.refl _ _ _) n

/-- **July, fed to the tie from its statement alone**: `Tied` names July's sales, the RRSP's sale and no
taxable one, so the household's action in July, told as `Case.For` asks (`july_for`), is a month the
ledger runs, to a state from which the rest of the run ties. -/
theorem july_ran (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) (n : ℕ) :
    ∃ s', Ran I reading pool zeroEngine julyConv julyState julyArgs s' ∧
      Tied I reading pool zeroEngine julyConv person zeroReadings StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) n
        (july + 1) s'
        (Merrillfront.step StepExamples.plans identical zeroAssess july (StepExamples.law july.taxYear)
          (StepExamples.law july.taxYear.before) (house 300_00 0) julyAction julyOut).1 := by
  obtain ⟨-, H⟩ := july_tied I hj (n + 1)
  obtain ⟨sells, named, R⟩ := H julyArgs _ (zero_begins (by decide)) (julyCase I hj) rfl
  obtain ⟨tx, htx, hs⟩ := named
  rw [july_taxable I tx htx, List.append_nil] at hs
  have hs' : sells = [julySell] := hs.trans july_shelter
  subst hs'
  exact R julyAction rfl (july_for I hj)

end JulyFor

/-! ## 6. A December that closes the year

December 2028, the opening month: the pay and spending as in May, no order, no life event; the month's
close closes the year, the ledger's taxes (nothing) fitting it. Canada asks its last instalment of the
year, of nothing, no year having been assessed. -/

/-- December 2028. -/
def dec : Month := (Date.mk 2028 12 1).toMonth

/-- Ada's pay in December. -/
def decPay : Pay Country Person (Fin 2) Item :=
  { person := .ada, date := Date.mk 2028 12 1, account := 0, amount := 1_000_00, item := .wages false false }

/-- What comes from outside in December. -/
def decOut : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item :=
  { quote := fun _ _ => 0, events := [], pays := [decPay] }

/-- What the household does in December: 400 dollars of flexible spending from the taxable account. -/
def decAction : Action Country (Fin 2) ℕ Unit :=
  { date := Date.mk 2028 12 15, flexible := 400_00, funding := ⟨[0], by simp⟩, refundTo := 0, feeFrom := 0,
    elections := () }

/-- The shell in December: the month closes the year. -/
def decConv : Conv spec Unit Unit Unit Unit Unit Unit Unit Unit := conv none 24347#u64 mayPa twice

/-- What December is told, on the two sides. -/
def decArgs : Args Country Person ℕ Wrapper Status Rates 2 Item Unit Unit Unit :=
  { m := 0#usize, lv := (), target := (), closing := (), sp := (), market := (), month := dec,
    law := StepExamples.law dec.taxYear, before := StepExamples.law dec.taxYear.before, o := decOut }

/-- December is quiet on the ledger's side. -/
def decCase (I : books.postings.Lots Lots.Inheriting) :
    Case I reading pool decConv mayState (house 300_00 0) decArgs :=
  .quiet 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx mayPa rfl

/-- **What falls due in December**: Canada's last instalment of the year, of nothing, as no year has been
assessed. -/
theorem dec_dues : ((freshDues zeroAssess dec (StepExamples.law dec.taxYear) (StepExamples.law dec.taxYear.before)
    (house 300_00 0) decAction decOut).map (·.amount)) = [0] := by
  decide +kernel

theorem dec_dues_sum : ((freshDues zeroAssess dec (StepExamples.law dec.taxYear)
    (StepExamples.law dec.taxYear.before) (house 300_00 0) decAction decOut).map (·.amount)).sum = 0 := by
  rw [dec_dues]; rfl

/-- **The pay and the payment in December correspond.** -/
theorem dec_income (I : books.postings.Lots Lots.Inheriting) :
    IncomeIn I Lots.inheritingBI zeroEngine decConv { mayState with shell := () } 0#usize () () person
      dec.taxYear zeroReadings (house 300_00 0)
      (freshDues zeroAssess dec (StepExamples.law dec.taxYear) (StepExamples.law dec.taxYear.before)
        (house 300_00 0) decAction decOut)
      decOut.pays [] StepExamples.plans decAction.funding decAction.refundTo ((house 300_00 0).plan.essentials dec)
      decAction.flexible 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx mayPa := by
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
      owner0 := noOwner _ _ _
      owner1 := noOwner _ _ _
      withheld := ?_
      fits := noFits _ _ _
      quiet := fun _ _ => received_zero _ _ _ }
  · simp [PayCash.PayCashPre, mayState, state, ghost, mayPa]
  · decide
  · decide
  · decide
  · intro j; fin_cases j <;> decide
  · simp [PayCash.cashIn, PayCash.payOrder, mayState, state, ghost, mayPa, cashAt, account, top]
  · intro _
    rw [dec_dues_sum]
    simp [cashAt, mayState, state, ghost, mayPa, account, house, decAction, top]
  · decide
  · decide
  · intro k
    fin_cases k <;> simp [withheld_zero, Year.credit, Figures.wv, noFacts, Figures.rowsOf, part_zero, sumV, top]

/-- The month's trade and settlement leave the sale rows and the price level of a state that trades nothing. -/
theorem quiet_kept (I : books.postings.Lots Lots.Inheriting) {C : Conv spec Unit Unit Unit Unit Unit Unit Unit Unit}
    {s s3 s4 : MState spec Unit} {r : core.result.Result Unit Unit}
    (no : tradePhase I C s 0#usize () () () =
      Result.ok (core.result.Result.Ok (), { s with shell := () }))
    (ht : tradePhase I C s 0#usize () () () =
      Result.ok (core.result.Result.Ok (), s3))
    (hs : monthly.scheduled.settlement.settle (modelBook I Lots.inheritingBI zeroEngine C) s3 0#usize () () () =
      Result.ok (r, s4)) :
    s4.g.tallies.rows = s.g.tallies.rows ∧ s4.g.tallies.level = s.g.tallies.level := by
  obtain rfl : s3 = { s with shell := () } := ((Prod.mk.inj (Result.ok_injective (ht.symm.trans no))).2)
  have k := TieRows.settle_rows I Lots.inheritingBI zeroEngine C _ s4 0#usize () () () r hs
  exact ⟨congrArg (·.1) k, congrArg (·.2.2.2.1) k⟩

/-- **A quiet December that closes the year is told as `Case.For` asks.** -/
theorem dec_for (I : books.postings.Lots Lots.Inheriting) :
    (decCase I).For I reading pool zeroEngine decConv person zeroReadings StepExamples.plans identical
      zeroAssess zeroCarry zeroAssess zeroCarry decAction := by
  refine ⟨?_, fun s3 r s4 ht hs => Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
  · show MonthIn I Lots.inheritingBI zeroEngine decConv { mayState with shell := () } 0#usize () () ()
      person dec.taxYear zeroReadings StepExamples.plans zeroAssess dec (StepExamples.law dec.taxYear)
      (StepExamples.law dec.taxYear.before) (house 300_00 0) decAction decOut 0#u64 0#u64 0#u64 0#u64 noFacts
      noFacts fx mayPa
    refine
      { no_events := rfl
        year_two := by decide
        calendar := by decide
        countries := by decide
        paying := fun k => ⟨(law_paying _ (by decide) k).1, (law_paying _ (by decide) k).1⟩
        replacing := fun k => (law_paying _ (by decide) k).2
        read_withheld := ?_
        pays_year := ?_
        payouts_year := by simp [decOut]
        dues_fit := by rw [dec_dues_sum]; decide
        bill_fits := by rw [dec_dues_sum]; decide
        on_account_fit := fun k => by fin_cases k <;> decide +kernel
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
        payouts_late := by simp [decOut]
        income := dec_income I
        growth := fun _ _ _ s3 _ _ _ => grows _ _ _ _ s3 _ _ }
    · intro k; simp [withheld_zero, house, decOut, decPay, Pay.withholdings, Withheld.toward]
    · simp [decOut, decPay]; decide
    · intro p hp
      simp only [decOut, List.mem_singleton] at hp
      subst hp
      decide
  · beta_reduce
    obtain ⟨kr, kl⟩ := quiet_kept I (s := mayState) rfl ht hs
    refine ⟨fun _ => zero_assesses kr kl, fun _ k => ?_, fun _ => ?_,
      fun _ => rfl, fun _ => trivial, fun _ => trivial⟩
    · show Withheld.toward ([] ++ _) _ _ ≤ top
      simp [decAction, Household.withdraw, Household.receive, decArgs, decOut, decPay, Withheld.toward]
      fin_cases k <;> decide +kernel
    · show (0#usize).val < Usize.max
      scalar_tac

/-- The estimate made of no tax at the opening is what the opening has: nothing toward each country. -/
theorem zero_estimate : ∃ t, books.ledger.estimate_open zeroTax (CloseOk.stateOf mayState.g)
    = Result.ok (.Ok (t, mayState.g.estimate)) := by
  obtain ⟨r, hr, g⟩ := Journal.ok_of_spec (AccountReturn.estimate_open_spec zeroTax (CloseOk.stateOf mayState.g)
    0#i64 0#i64 rfl)
  have v : AccountReturn.estimateV (0#i64 : I64).val (0#i64 : I64).val
      (Figures.rowsOf (CloseOk.stateOf mayState.g).annual.withheld)
      (AccountReturn.demandedOf (CloseOk.stateOf mayState.g)) (CloseOk.stateOf mayState.g).tallies.level.val = some (0, 0, 0) := by
    decide +kernel
  rw [v] at g
  obtain ⟨⟨t, e⟩, rfl, he⟩ := got_some g
  obtain ⟨a, b, hab⟩ := Figures.arr2v e
  simp only [hab, Prod.mk.injEq, List.getElem!_cons_zero, List.getElem!_cons_succ] at he
  obtain rfl : a = 0#u64 := UScalar.eq_of_val_eq he.2.1
  obtain rfl : b = 0#u64 := UScalar.eq_of_val_eq he.2.2
  have same : e = mayState.g.estimate := by
    apply Aeneas.Std.Array.ext
    exact hab.trans rfl
  exact ⟨t, by rw [hr, same]⟩

/-- **December begins with its estimate**: Canada's last instalment falls in it, and the ledger's engine finds no
tax on the open year, so the estimate is nothing toward each country, as the state has it already. -/
theorem dec_begins {C : Conv spec Unit Unit Unit Unit Unit Unit Unit Unit}
    (cal : (BeginMonth.monthOf C.dates 0#usize).val = 12) (rate : C.rate mayState = fx) {h : Household Country Person (Fin 2) ℕ Wrapper Status Item Unit} :
    Begins reading pool zeroEngine C zeroReadings zeroCarry mayState mayState decArgs h := by
  refine ⟨?_, fun _ _ => ⟨trivial, trivial⟩⟩
  obtain ⟨t, he⟩ := zero_estimate
  have hb : books.ledger.begin_month zeroEngine (CloseOk.stateOf mayState.g) (C.tables 0#usize) C.dates
      0#usize (C.rate mayState) = Result.ok (.Ok (), CloseOk.stateOf mayState.g) := by
    rw [BeginMonth.begin_month_estimate, cal, ite_eq_left (by decide), rate,
      show books.ledger.assess_year zeroEngine (C.tables 0#usize) C.dates (CloseOk.stateOf mayState.g) 0#usize false
        (CloseOk.stateOf mayState.g).tallies.gains fx = _ from zero_year rfl rfl]
    simp only [bind_ok]
    erw [he]
    simp only [bind_ok]
    rfl
  show beginPhase zeroEngine C mayState 0#usize = _
  unfold beginPhase Ghost.begin
  erw [hb]
  simp [keep]
  rfl

/-- **The run from December ties**, for any number of months, from the opening in December. -/
theorem dec_tied (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) (n : ℕ) :
    Tied I reading pool zeroEngine decConv person zeroReadings StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) n dec
      mayState (house 300_00 0) :=
  opening_tied I reading pool zeroEngine decConv person zeroReadings StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) hj
    mayState (house 300_00 0) (openingOf 300_00#u64 0#u64 twice 12#u32) [] title [rrspLot] dec
    (opening_opened _ _ _ _ _ (by decide) (by decide)) (opening_cash _ _ _ _ _) (opening_lots _ _ _ _)
    (opening_tax 300_00 0 dec (by decide) (by decide) (by decide))
    (TieRows.RowsCorr.empty _ _ (fun _ => rfl) fun k t _ _ => TieRows.rowsOf_new k t)
    (TieGains.GainsCorr.empty _ _ (fun _ _ => rfl) (fun _ => rfl) (fun i j _ _ => TieGains.cell_new i j)
      fun k t _ _ => TieRows.rowsOf_new k t) (fun h => absurd h (by decide)) (fun _ _ => rfl) rfl (house_withheld _ _ _) zero_alive (fun _ => zero_local) (fun _ => zero_agrees) (fun _ => Follows.refl _ _ _) n

/-- **December, fed to the tie from its statement alone**: a quiet month whose close closes the year, to a
state from which the rest of the run, January on, ties. -/
theorem dec_ran (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) (n : ℕ) :
    ∃ s', Ran I reading pool zeroEngine decConv mayState decArgs s' ∧
      Tied I reading pool zeroEngine decConv person zeroReadings StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) n
        (dec + 1) s'
        (Merrillfront.step StepExamples.plans identical zeroAssess dec (StepExamples.law dec.taxYear)
          (StepExamples.law dec.taxYear.before) (house 300_00 0) decAction decOut).1 := by
  obtain ⟨-, H⟩ := dec_tied I hj (n + 1)
  obtain ⟨sells, named, R⟩ := H decArgs _ (dec_begins rfl rfl) (decCase I) rfl
  have none : sells = [] := named
  subst none
  exact R decAction rfl (dec_for I)

/-! ## 7. A February that assesses the year before

February 2029, from a state built to stand for the household with 2028 closed: the ledger's close of 2028
left Canada 300 dollars of tax to pay, nothing withheld, and the tax engine assesses 2028 so. The pay and
spending as in May, no order, no life event. The month is fed to `TieAny.month` from that state, not
reached from an opening. -/

/-- February 2029. -/
def feb : Month := (Date.mk 2029 2 1).toMonth

/-- Ada's pay in February. -/
def febPay : Pay Country Person (Fin 2) Item :=
  { person := .ada, date := Date.mk 2029 2 1, account := 0, amount := 1_000_00, item := .wages false false }

/-- What comes from outside in February. -/
def febOut : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item :=
  { quote := fun _ _ => 0, events := [], pays := [febPay] }

/-- What the household does in February: 400 dollars of flexible spending from the taxable account. -/
def febAction : Action Country (Fin 2) ℕ Unit :=
  { date := Date.mk 2029 2 15, flexible := 400_00, funding := ⟨[0], by simp⟩, refundTo := 0, feeFrom := 0,
    elections := () }

/-- **The tax engine in this example**: of 2028 it assesses Canada's tax at 300 dollars, nothing due to
the US and no base for the next year's instalments; of any other year, nothing. -/
def febAssess : Assess Country Person (Fin 2) ℕ Wrapper Status Item Unit Unit Rates :=
  fun y _ _ _ => ⟨fun j => if y = feb.taxYear.before ∧ j = .canada then ⟨300_00, 0, 0⟩ else ⟨0, 0, 0⟩, ()⟩

/-- What February's run reads besides the household: as the other examples, but no close of it is
told anything, since it closes no year. -/
def febReads : TieMonth.Reads Unit Unit Person (Household Country Person (Fin 2) ℕ Wrapper Status Item Unit) :=
  { zeroCarry with told := fun _ _ _ => False }

/-- **February's pair agrees**, at every close and on every estimate, none being told. -/
theorem feb_agrees {c : books.ledger.Calendar} : Agrees reading zeroEngine person zeroReadings febAssess febReads c :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t _ _ _ _ => t.elim⟩

/-- The close of 2028 the ledger carries into February 2029: Canada's tax left to pay, 300 dollars, nothing
withheld, nothing to base the next year's instalments on. -/
def febClose : books.ledger.Closing :=
  ⟨Array.make 2#usize [0#i64, 300_00#i64], Array.repeat 2#usize 0#u64, Array.repeat 2#usize 0#u64⟩

/-- The ledger's tax owing at the start of February 2029: 2028 closed (`febClose`) and not yet assessed,
nothing demanded of either year. -/
def febOwing : books.ledger.Owing :=
  ⟨{ base := Array.repeat 2#usize 0#u64, demanded := Array.repeat 2#usize 0#u64, closed := some febClose,
      assessed := false, settled := Array.repeat 2#usize false }, books.ledger.EMPTY_DUES⟩

/-- **The ledger's state at the start of February 2029**, built, not reached: May's opening state but for
its tax owing, which carries 2028's close. -/
noncomputable def febState : MState spec Unit :=
  { g := { mayState.g with owing := febOwing }, lots := mayState.lots, inv := mayState.inv, rep := mayState.rep,
    shell := () }

/-- The shell in February. -/
def febConv : Conv spec Unit Unit Unit Unit Unit Unit Unit Unit := conv none 24349#u64 mayPa twice

/-- What February is told, on the two sides. -/
def febArgs : Args Country Person ℕ Wrapper Status Rates 2 Item Unit Unit Unit :=
  { m := 0#usize, lv := (), target := (), closing := (), sp := (), market := (), month := feb,
    law := StepExamples.law feb.taxYear, before := StepExamples.law feb.taxYear.before, o := febOut }

/-- February is quiet on the ledger's side. -/
def febCase (I : books.postings.Lots Lots.Inheriting) :
    Case I reading pool febConv febState (house 300_00 0) febArgs :=
  .quiet 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx mayPa rfl

/-- The ledger's tax for 2028 the close was made from: Canada's 300 dollars. -/
def febTax : books.ledger.Tax := ⟨0#i64, Array.make 2#usize [0#i64, 300_00#i64], Array.repeat 2#usize 0#u64,
    Array.repeat 2#usize 0#u64, Array.repeat 2#usize (Array.repeat 3#usize 0#u64)⟩

/-- The close was made from that tax, at the price level of one (the ledger's `rate`), where indexing
leaves an amount as it is. -/
theorem feb_closed_from : IndexedLaw.ClosedFrom febClose febTax rate := by
  intro k
  fin_cases k
  · refine ⟨0, 0, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨300_00, 0, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The tax owing stands for the household's tax in February**: 2028 closed, its withholding the
household's (nothing), not yet assessed; nothing demanded or assessed of either year. -/
theorem feb_dues : TieDues.DuesCorr zeroReadings.country feb (house 300_00 0) febOwing where
  before := ⟨fun k => by fin_cases k <;> decide +kernel, fun k => by fin_cases k <;> decide +kernel,
    fun k => by fin_cases k <;> decide +kernel, fun h => absurd h (by decide +kernel)⟩
  this := ⟨fun k => by fin_cases k <;> decide +kernel, fun k => by fin_cases k <;> decide +kernel,
    fun k => by fin_cases k <;> decide +kernel, fun h => absurd h (by decide +kernel)⟩
  settled k := by fin_cases k <;> decide +kernel
  unsettled k := by fin_cases k <;> decide +kernel
  assessable _ := by decide +kernel
  assessed_late h := absurd h (by decide)
  closed_before := by decide +kernel
  closed_withheld k cl h := by
    have e : cl = febClose := (Option.some.inj h).symm
    subst e
    fin_cases k <;> decide +kernel
  closed_left _ _ _ _ h := by
    have : feb.taxYear.before.year = 2028 := by decide
    simp [house, this] at h
  closed_from cl h := by
    have e : cl = febClose := (Option.some.inj h).symm
    subst e
    exact ⟨febTax, rate, feb_closed_from⟩
  this_open := by decide +kernel
  later _ Y hY := by
    have : feb.taxYear.year = 2029 := by decide
    simp [house, TaxDue.onAccount]; omega

/-- **The year's assessment is the close's tax, indexed**: of any tax the close of 2028 was made
from, at any level, Canada's tax is 300 dollars and the US's nothing, as `febAssess` assesses under any
law of the year. -/
theorem feb_indexed (tax : books.ledger.Tax) (level : ℕ) (hc : IndexedLaw.ClosedFrom febClose tax level)
    (law : Laws Country Person Wrapper Status Rates feb.taxYear.before) (el : Unit) :
    IndexedLaw.TodaysLawIndexed zeroReadings.country
      (febAssess feb.taxYear.before law (house 300_00 0) el).tax tax level := by
  intro k
  obtain ⟨due, base, hd, hb, hl, hn⟩ := hc k
  unfold IndexedLaw.indexedAssessment
  rw [hd, hb]
  simp only
  have w : ∀ k : Fin 2, ((febClose.withheld.val[k.val]!).val : ℕ) = 0 := by decide +kernel
  rw [w, Year.dueP, clampV] at hl
  have n0 : base.toNat = 0 := by rw [← hn]; fin_cases k <;> decide +kernel
  rw [n0]
  fin_cases k
  · have l0 : ((febClose.left.val[0]!).val : ℤ) = 0 := by decide +kernel
    have : due = 0 := by rw [l0] at hl; simp [lo, hi] at hl; omega
    subst this
    rfl
  · have l1 : ((febClose.left.val[1]!).val : ℤ) = 300_00 := by decide +kernel
    have : due = 300_00 := by rw [l1] at hl; simp [lo, hi] at hl; omega
    subst this
    rfl

/-- **The built state stands for the household at the start of February** (`Inv`): the opening's cash and
lots, the tax owing as `feb_dues` says. -/
theorem feb_inv : Inv reading pool person zeroReadings identical febAssess febReads feb febState (house 300_00 0) := by
  obtain ⟨⟨⟨cc, fc, pc, -⟩, lc⟩, cov⟩ := (TieOpen.opening_corrAll reading pool feb.taxYear mayState (house 300_00 0)
    (openingOf 300_00#u64 0#u64 twice 5#u32) [] title [rrspLot] (opening_opened _ _ _ _ _ (by decide) (by decide))
    (opening_cash _ _ _ _ _) (opening_lots _ _ _ _)).1
  refine ⟨⟨⟨cc, fc, pc, rfl⟩, lc⟩, feb_dues, cov.clear identical, by simp [TieDues.Dated, house],
    TieRows.RowsCorr.empty _ _ (fun _ => rfl) fun k t _ _ => TieRows.rowsOf_new k t,
    TieGains.GainsCorr.empty _ _ (fun _ _ => rfl) (fun _ => rfl) (fun i j _ _ => TieGains.cell_new i j)
      fun k t _ _ => TieRows.rowsOf_new k t, fun _ cl hcl => ?_, fun _ _ => rfl, rfl, house_withheld _ _ _, zero_alive (lvl := 1)⟩
  have c2 : TieDues.calendar feb = 2 := by decide
  rw [c2] at hcl
  simp only [TieDues.turned] at hcl
  have e : cl = febClose := (Option.some.inj hcl).symm
  subst e
  exact ⟨febTax, rate, feb_closed_from, feb_indexed febTax rate feb_closed_from⟩

/-- Nothing falls due in February: no instalment's day is in it, and 2028's balance falls due later, in April. -/
theorem feb_fresh : freshDues febAssess feb (StepExamples.law feb.taxYear) (StepExamples.law feb.taxYear.before)
    (house 300_00 0) febAction febOut = [] := by
  decide +kernel

/-- **The pay and the payment in February correspond.** -/
theorem feb_income (I : books.postings.Lots Lots.Inheriting) :
    IncomeIn I Lots.inheritingBI zeroEngine febConv { febState with shell := () } 0#usize () () person
      feb.taxYear zeroReadings (house 300_00 0)
      (freshDues febAssess feb (StepExamples.law feb.taxYear) (StepExamples.law feb.taxYear.before)
        (house 300_00 0) febAction febOut)
      febOut.pays [] StepExamples.plans febAction.funding febAction.refundTo ((house 300_00 0).plan.essentials feb)
      febAction.flexible 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx mayPa := by
  rw [feb_fresh]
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
      owner0 := noOwner _ _ _
      owner1 := noOwner _ _ _
      withheld := ?_
      fits := noFits _ _ _
      quiet := fun _ _ => received_zero _ _ _ }
  · simp [PayCash.PayCashPre, febState, mayState, state, ghost, mayPa]
  · decide
  · decide
  · decide
  · intro j; fin_cases j <;> decide
  · simp [PayCash.cashIn, PayCash.payOrder, febState, mayState, state, ghost, mayPa, cashAt, account, top]
  · intro _; simp [cashAt, febState, mayState, state, ghost, mayPa, account, house, febAction, top]
  · decide
  · decide
  · intro k
    fin_cases k <;> simp [withheld_zero, Year.credit, Figures.wv, noFacts, Figures.rowsOf, part_zero, sumV, top]

/-- **A quiet February that assesses the year before is told as `Case.For` asks.** -/
theorem feb_for (I : books.postings.Lots Lots.Inheriting) :
    (febCase I).For I reading pool zeroEngine febConv person zeroReadings StepExamples.plans identical
      febAssess febReads febAssess febReads febAction := by
  refine ⟨?_, fun s3 r s4 _ _ => Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
  · show MonthIn I Lots.inheritingBI zeroEngine febConv { febState with shell := () } 0#usize () () ()
      person feb.taxYear zeroReadings StepExamples.plans febAssess feb (StepExamples.law feb.taxYear)
      (StepExamples.law feb.taxYear.before) (house 300_00 0) febAction febOut 0#u64 0#u64 0#u64 0#u64 noFacts
      noFacts fx mayPa
    refine
      { no_events := rfl
        year_two := by decide
        calendar := by decide
        countries := by decide
        paying := fun k => ⟨(law_paying _ (by decide) k).1, (law_paying _ (by decide) k).1⟩
        replacing := fun k => (law_paying _ (by decide) k).2
        read_withheld := ?_
        pays_year := ?_
        payouts_year := by simp [febOut]
        dues_fit := by rw [feb_fresh]; decide
        bill_fits := by rw [feb_fresh]; decide
        on_account_fit := fun k => by rw [feb_fresh]; simp [house, TaxDue.onAccount]
        left_fits := fun _ k => by fin_cases k <;> decide +kernel
        fits_jan := fun h => absurd h (by decide)
        no_sells := rfl
        no_buys := rfl
        no_transfers := rfl
        no_fee := rfl
        no_contributions := rfl
        no_withdrawals := rfl
        ordered := rfl
        pays_early := ?_
        payouts_late := by simp [febOut]
        income := feb_income I
        growth := fun _ _ _ s3 _ _ _ => grows _ _ _ _ s3 _ _ }
    · intro k; simp [withheld_zero, house, febOut, febPay, Pay.withholdings, Withheld.toward]
    · simp [febOut, febPay]; decide
    · intro p hp
      simp only [febOut, List.mem_singleton] at hp
      subst hp
      decide
  · beta_reduce
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩

/-- February begins with the state as it is: no instalment falls in it. -/
theorem feb_begins : Begins reading pool zeroEngine febConv zeroReadings febReads febState febState febArgs
    (house 300_00 0) :=
  ⟨beginPhase_idle febState (by rw [BeginMonth.monthOf_val]; decide), fun k hf =>
    absurd (TieFallDue.falls_late (law_paying feb.taxYear (by decide) k).1 hf) (by decide)⟩

/-- **February, from a state that stands for the household with 2028 closed**: a month the ledger runs, to
a state that stands for the household after it, 2028 assessed. -/
theorem feb_ran (I : books.postings.Lots Lots.Inheriting) {U : Lots.Inheriting → ℕ → ℕ}
    (hj : Execute.ListedJournal I U spec) :
    ∃ s', Ran I reading pool zeroEngine febConv febState febArgs s' ∧
      Inv reading pool person zeroReadings identical febAssess febReads (feb + 1) s'
        (Merrillfront.step StepExamples.plans identical febAssess feb (StepExamples.law feb.taxYear)
          (StepExamples.law feb.taxYear.before) (house 300_00 0) febAction febOut).1 := by
  obtain ⟨sells, named, R⟩ := TieAny.month I reading pool zeroEngine febConv person zeroReadings
    StepExamples.plans identical febAssess febReads hj (fun _ _ _ _ _ _ => rfl) feb_agrees feb_agrees febState febState (house 300_00 0)
    febArgs (Follows.refl _ _ _) feb_inv feb_begins
    (febCase I)
  have none : sells = [] := named
  subst none
  exact R febAction rfl (feb_for I)
