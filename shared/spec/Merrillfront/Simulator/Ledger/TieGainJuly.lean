module

public import Merrillfront.Simulator.Ledger.TieGainExamples
public import Merrillfront.Simulator.Run.Tickets
public import Merrillfront.Simulator.Ledger.LotsListed
public import Merrillfront.Simulator.Ledger.SaleTerms

/-!
# A July that sells part of the taxable lot

July 2027, from the opening of `TieGainExamples`: $300 in the taxable account, nothing in the Roth
IRA, and the taxable lot of 100,000 units of the stock sleeve's security, bought for $80 in each
country. On July 15 the household sells half the lot, the ledger's order picking it at a tenth of a
cent a unit, $50 less a charge of a dollar; it buys 20,000 units of the bond sleeve's security,
bearing a charge of two dollars, and pays a fee of three dollars, all in the taxable account; and
Ada's pay of $400 meets $400 of flexible spending. The sale is a gain in each country, so the gate is
told of no loss sale. The ledger's side is the real lots (`inheritingListed`), whose order returns
(`g_returns`, through `real_order_returns`); the household's month is told as `Case.For` asks
(`g_for`), so the month runs and the rest of the run from it ties (`g_ran`), for any of the sale's
terms that read a long holding.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieExamples

open Merrillfront Merrillfront.Law Merrillfront.Cast Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Tie Merrillfront.Simulator.Ledger.TieState
  Merrillfront.Simulator.Ledger.TieMonth Merrillfront.Simulator.Ledger.TieAny
  Merrillfront.Simulator.Ledger.Lots Merrillfront.HouseholdExamples Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
  Merrillfront.Simulator.Ledger.Lots.SaleLift

/-- The opened sleeve, with the books it stands for: no block anywhere, no ticket, one pool. -/
theorem fresh_books : ∃ b : RustSpecBooks 2 Acct, LotsInv index shards (fun _ => b) ∧
    (∀ a, b.holdings.lots a = []) ∧ index.pools.val.length = 1 ∧ index.lots.val = [] ∧
    index.received.val = 0 ∧ ∀ o, o < 2 → (index.totals.val[o]!).1.val = 0 ∧ (index.totals.val[o]!).2.val = 0 := by
  obtain ⟨o, ho, post⟩ := Journal.ok_of_spec (open_spec 1#usize 0#usize units)
  rw [open_eq] at ho
  obtain rfl := Result.ok_injective ho
  obtain ⟨b, -, empty, -, -, len, -, lots, rec, -, tot, -, -, linv⟩ := post raw count index rfl
  exact ⟨b, linv shards (by simp [shards]), empty, by simpa using len, lots, rec, tot⟩

/-- **What the receipt of the opening lot leaves in the stock sleeve**: books that stand for its
shards, with the one block, of the lot's 100,000 units of pool 0, in the purchase holding of the first
shard and no other block; the bond sleeve, the rate and the day as opened. -/
theorem gain_receipt (day : U64) : ∃ (bs : ℕ → RustSpecBooks 2 Acct) (blk : Block ℕ ℕ),
    LotsInv ((gainLots day).sleeves 0).index ((gainLots day).sleeves 0).shards bs ∧
    (∀ i, i ≠ 0 → ∀ a, (bs i).holdings.lots a = []) ∧
    (∀ a, (bs 0).holdings.lots a = if a = Acct.of 2#usize then [some blk] else []) ∧
    blk.security = 0 ∧ blk.shares = 100_000 ∧
    ((gainLots day).sleeves 0).index.pools.val.length = 1 ∧
    (gainLots day).sleeves 1 = (lotsAt day).sleeves 1 ∧ (gainLots day).fx = (lotsAt day).fx ∧
    (gainLots day).day = day := by
  obtain ⟨b, inv, empty, len, -, rec, tot⟩ := fresh_books
  have inv' : LotsInv ((lotsAt day).sleeves 0).index ((lotsAt day).sleeves 0).shards (fun _ => b) := inv
  obtain ⟨out, hout, post⟩ := spec_ok_val (receive_spec inv' gainLot.holding gainLot.pool gainLot.acquired gainLot.day
    gainLot.q gainLot.cost gainLot.basis (by decide) (by simp [lotsAt, gainLot, len]) (by simp [gainLot, gainDate]))
  rcases post with ⟨r, -⟩ | ⟨-, ok, rcv⟩
  · exfalso
    have t0 := tot 0 (by decide); have t1 := tot 1 (by decide)
    change Refuses index gainLot.q gainLot.basis at r
    have m : Usize.max ≥ 2 ^ 32 - 1 := by rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
    simp only [Refuses, gainLot, gainUnits, gainBasis, rec, t0.1, t0.2, t1.1, t1.2] at r
    simp [U64.max, U64.numBits, Array.make] at r
    omega
  obtain ⟨r, i', s'⟩ := out
  simp only at ok rcv
  subst ok
  have e : gainLots day = (lotsAt day).withSleeve 0 i' s' := by
    have h2 : (lotsAt day).openLots [gainLot] = Result.ok (.Ok (), (lotsAt day).withSleeve 0 i' s') := by
      rw [Inheriting.openLots, Inheriting.receiveLot, show gainLot.sleeve = 0 from rfl, hout]
      simp [Inheriting.openLots]
    exact (Prod.mk.inj (Result.ok_injective ((gainLots_eq day).symm.trans h2))).2
  obtain ⟨closing, changes, blk, acq, -, at0, sec, total, -, linv, -⟩ := rcv
  obtain ⟨pos, paidFor, drawn, hh, -, -⟩ := TieShelter.acquire_facts acq
  obtain ⟨-, hpf⟩ := Holdings.withdraw_accepted _ _ _ _ drawn
  have hlots : ∀ a, closing.holdings.lots a = if a = Acct.of 2#usize then
      [some (b.holdings.block (Acct.of gainLot.holding) gainLot.pool.val gainLot.acquired gainLot.q.val pos)]
      else [] := by
    intro a
    rw [hh, hpf]
    by_cases ha : a = Acct.of 2#usize
    · subst ha; simp [Holdings.addBlock, empty, gainLot]
    · simp [Holdings.addBlock, ha, empty, gainLot]
  have hb : blk = b.holdings.block (Acct.of gainLot.holding) gainLot.pool.val gainLot.acquired gainLot.q.val pos := by
    rw [hlots, empty] at at0
    simpa [gainLot] using at0.symm
  have hfr := receive_frame _ _ _ _ _ _ _ _ _ _ _ _ _ hout
  refine ⟨Function.update (fun _ => b) (gainLot.pool.val / 8) closing, blk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; simpa [Inheriting.withSleeve] using linv
  · intro i hi a
    have : i ≠ gainLot.pool.val / 8 := by simpa [gainLot] using hi
    rw [Function.update_of_ne this]
    exact empty a
  · intro a
    have : gainLot.pool.val / 8 = 0 := by simp [gainLot]
    rw [this, Function.update_self, hlots, hb]
  · rw [sec]; rfl
  · rw [Block.shares, total]; rfl
  · rw [e]; simp [Inheriting.withSleeve, hfr.2, lotsAt, len]
  · rw [e]; simp [Inheriting.withSleeve]
  · rw [e]; rfl
  · rw [e]; rfl

/-- A list pairwise related by a relation none of its elements bear to one another has at most one
element. -/
theorem length_le_one {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    (∀ x ∈ l, ∀ y ∈ l, ¬ R x y) → l.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: _, p, h => absurd (List.rel_of_pairwise_cons p (by simp)) (h a (by simp) b (by simp))

/-- **The stock sleeve's one ticket after the opening**: the lot of pool 0 in slot 0 of the purchase
holding, whose records read its 100,000 units. -/
theorem gain_ticket (day : U64) : ∃ t, ((gainLots day).sleeves 0).index.lots.val = [t] ∧ t.pool.val = 0 ∧
    t.holding.val = 2 ∧ t.slot.val = 0 ∧ indexedVolume ((gainLots day).sleeves 0).shards t = 100_000 := by
  obtain ⟨bs, blk, inv, other, h0, sec, shares, plen, -⟩ := gain_receipt day
  have r0 : 0 / 8 < ((gainLots day).sleeves 0).shards.length := inv.routed 0 (by rw [plen]; decide)
  obtain ⟨raw, hraw⟩ : ∃ raw, ((gainLots day).sleeves 0).shards.val[0]? = some raw :=
    ⟨_, List.getElem?_eq_getElem (by simpa using r0)⟩
  have key : ∀ u ∈ ((gainLots day).sleeves 0).index.lots.val, u.pool.val / 8 = 0 ∧ u.holding.val = 2 ∧
      u.slot.val = 0 ∧ u.pool.val = 0 := by
    intro u mem
    obtain ⟨blk', here, bsec, -⟩ := inv.live u mem
    by_cases hp : u.pool.val / 8 = 0
    · rw [hp, h0] at here
      by_cases ha : Acct.of u.holding = Acct.of 2#usize
      · simp only [ha, ↓reduceIte] at here
        have hs : u.slot.val = 0 := by
          rcases hsl : u.slot.val with _ | n
          · rfl
          · rw [hsl] at here; simp at here
        rw [hs] at here
        simp only [List.getElem?_cons_zero, Option.some.injEq] at here
        have hv : u.holding.val = 2 := by
          have := congrArg Fin.val ha
          simpa [Acct.of] using this
        refine ⟨hp, hv, hs, ?_⟩
        rw [← bsec, ← here, sec]
      · simp [ha] at here
    · rw [other _ hp] at here
      simp at here
  obtain ⟨t, mem, -, -, -⟩ := inv.complete 0 raw hraw (Acct.of 2#usize) 0 blk (by simp [Acct.of]) (by rw [h0]; simp)
  have len := length_le_one inv.distinct (fun x hx y hy => by
    obtain ⟨a1, a2, a3, -⟩ := key x hx
    obtain ⟨b1, b2, b3, -⟩ := key y hy
    omega)
  have one : ((gainLots day).sleeves 0).index.lots.val = [t] := by
    match hl : ((gainLots day).sleeves 0).index.lots.val, len, mem with
    | [x], _, m => simp at m; rw [m]
  obtain ⟨k1, k2, k3, k4⟩ := key t mem
  refine ⟨t, one, k4, k2, k3, ?_⟩
  have atShard : ((gainLots day).sleeves 0).shards.val[t.pool.val / 8]? = some raw := by rw [k1]; exact hraw
  have shard := inv.shard _ _ atShard
  rw [indexed_volume_at atShard shard.represents (by rw [shard.opened, k2]; decide), k1, k3, h0]
  have ha : Acct.of t.holding = Acct.of 2#usize := Fin.ext (by simp [Acct.of, k2])
  simp [ha, shares]

/-- The quote of each sleeve in the gain July: a tenth of a cent a unit. -/
def gQuote : Array U64 2#usize := Array.make 2#usize [1_000_000_000_000_000#u64, 1_000_000_000_000_000#u64]

/-- The stock sleeve's one pick: 50,000 units of the lot at place 0, the order of 50,000 units bearing
a charge of one dollar. -/
def gPick : books.lots.Pick := ⟨0#usize, 50_000#u64, 1_00#u64, 50_000#u64⟩

/-- **The ledger's order in the gain July**: no plan for the sheltered accounts; the stock sleeve sells
the pick, the bond sleeve nothing; a fee of three dollars; 20,000 units of the bond sleeve bought,
bearing a charge of two dollars. -/
def gOrder : books.ledger.Order :=
  ⟨alloc.vec.Vec.new _, Array.make 2#usize [alloc.vec.Vec.from [gPick] (by simp; scalar_tac), alloc.vec.Vec.new _],
    3_00#u64, Array.make 2#usize [0#u64, 20_000#u64], Array.make 2#usize [0#u64, 2_00#u64]⟩

/-- What the stock sleeve's one pick plans to pay, of a sleeve with one ticket. -/
theorem g_plannedPaid (t : books.lots.Ticket books.lots.Scheduling) (q : ℕ) :
    plannedPaid [t] q [] [gPick] = orderPaid q 1_00 50_000 0 50_000 := by
  simp [plannedPaid, picksBefore, gPick]

/-- The pick's 50,000 units at a tenth of a cent are worth $50. -/
theorem g_part : partPaid 1_000_000_000_000_000 0 50_000 = 50_00 := by
  simp only [partPaid, partWorthV, nearest, perCent, top, U128.max, U128.numBits]
  norm_num

/-- 50,000 units at a tenth of a cent are worth $50. -/
theorem g_worth : worthV 50_000 1_000_000_000_000_000 = some 50_00 := by
  unfold worthV ratioV perCent top nearest
  decide +kernel

/-- No unit is worth nothing. -/
theorem g_worth0 : worthV 0 1_000_000_000_000_000 = some 0 := by
  unfold worthV ratioV perCent top nearest
  decide +kernel

/-- The pick sells 50,000 units from none sold. -/
theorem g_through : soldThrough 0 50_000 = 50_000 := by
  unfold soldThrough
  simp [U64.max, U64.numBits]

/-- The pick bears all of its dollar's charge. -/
theorem g_charge : chargePartV 1_000_000_000_000_000 1_00 50_000 0 50_000 = 1_00 := by
  rw [chargePartV, g_through, g_worth, g_worth0]
  simp [top]

/-- **The sale pays $49**: $50 less the dollar's charge. -/
theorem g_paid : orderPaid 1_000_000_000_000_000 1_00 50_000 0 50_000 = 49_00 := by
  rw [orderPaid, g_part, g_charge]

/-- The gain July's day: July 15, 2027. -/
def gDate : Date := Date.mk 2027 7 15

/-- The lots' day in the gain July: the order's day. -/
def gDay : U64 := UScalar.ofNat gDate.days

/-- **The ledger's state at the opening in the gain July**: 300 dollars in the taxable account, nothing
in the Roth IRA, the lots dated the order's day. -/
noncomputable def gStart : MState spec Unit := stateG 300_00#u64 0#u64 1#u64 gDay

/-- The lots the shell lends the opening tallies are the opening lots. -/
theorem g_lent : spec.lend gStart.lots gStart.g.tallies = gStart.lots := by
  obtain ⟨g, r⟩ := openLots_tallies _ _ _ _ (gainLots_eq gDay)
  have e1 : gStart.g.tallies.gains = (gainLots gDay).gains := by rw [g]; rfl
  have e2 : gStart.g.tallies.rows = (gainLots gDay).rows := by rw [r]; rfl
  show ({ gainLots gDay with gains := gStart.g.tallies.gains, rows := gStart.g.tallies.rows } : Inheriting) =
    gainLots gDay
  rw [e1, e2]

/-- The order's picks and quotes, entry by entry. -/
theorem g_sales0 : (alloc.vec.Vec.deref gOrder.sales.val[0]!).val = [gPick] := rfl
theorem g_sales1 : (alloc.vec.Vec.deref gOrder.sales.val[1]!).val = [] := rfl
theorem g_quote0 : (gQuote.val[0]!).val = 1_000_000_000_000_000 := rfl
theorem g_quote1 : (gQuote.val[1]!).val = 1_000_000_000_000_000 := rfl

/-- The stock sleeve's sale is one its lots can meet. -/
theorem g_plan0 (day : U64) : ListedPlan ((gainLots day).sleeves 0).index ((gainLots day).sleeves 0).shards
    [gPick] 1_000_000_000_000_000 := by
  obtain ⟨t, one, -, -, -, vol⟩ := gain_ticket day
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro k hk
    simp only [List.mem_singleton] at hk
    subst hk
    rw [one]
    simp [gPick]
  · intro k hk t' ht'
    simp only [List.mem_singleton] at hk
    subst hk
    rw [one] at ht'
    simp [gPick] at ht'
    subst ht'
    rw [vol]
    simp [gPick]
  · rw [one, g_plannedPaid, g_paid]
    simp [U64.max, U64.numBits]

/-- The bond sleeve sells nothing. -/
theorem g_plan1 (index : books.lots.Index) (shards : Slice books.Books) (q : ℕ) : ListedPlan index shards [] q :=
  ⟨by simp, by simp, by simp, by simp [plannedPaid]⟩

/-- 20,000 units at a tenth of a cent are worth $20. -/
theorem g_worth_buy : worthV 20_000 1_000_000_000_000_000 = some 20_00 := by
  unfold worthV ratioV perCent top nearest
  decide +kernel

/-- $22 at the lots' rate. -/
theorem g_convert : convertV 22_00 1_000_000 = some 2_200_000_000 := by
  unfold convertV ratioV rate top nearest
  decide +kernel

/-- **The bond sleeve takes the purchase**: 20,000 units bearing two dollars cost $22, converted at the
lots' rate, and the sleeve, as opened, refuses none. -/
theorem g_buy1 (day : U64) : RealBuy (gainLots day) 1 20_000#u64 1_000_000_000_000_000#u64 2_00#u64 := by
  obtain ⟨-, -, -, -, -, -, -, -, s1, fx, -⟩ := gain_receipt day
  refine .inr ⟨22_00#u64, 2_200_000_000#u64, ?_, ?_, ?_⟩
  · show (worthV 20_000 1_000_000_000_000_000).map (· + 2_00) = some 22_00
    rw [g_worth_buy]; rfl
  · rw [fx]
    exact g_convert
  · rw [s1]
    intro r
    obtain ⟨-, -, -, -, -, rec, tot⟩ := fresh_books
    have t0 := tot 0 (by decide); have t1 := tot 1 (by decide)
    change Refuses index 20_000#u64 (Std.Array.make 2#usize [22_00#u64, 2_200_000_000#u64]) at r
    have m : Usize.max ≥ 2 ^ 32 - 1 := by
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
    simp only [Refuses, rec, t0.1, t0.2, t1.1, t1.2] at r
    simp [U64.max, U64.numBits, Array.make] at r
    omega

/-- The order's purchases and charges, entry by entry. -/
theorem g_buys0 : (gOrder.buys.val[0]!).val = 0 := by simp [gOrder]

theorem g_buys1 : gOrder.buys.val[1]! = 20_000#u64 := by simp [gOrder]
theorem g_charges1 : gOrder.charges.val[1]! = 2_00#u64 := by simp [gOrder]
theorem g_quote1_u64 : gQuote.val[1]! = 1_000_000_000_000_000#u64 := by simp [gQuote]

/-- The bonds cost $22 with their charge. -/
theorem g_cost1 : Execute.costV 20_000 1_000_000_000_000_000 2_00 = some 22_00 := by
  simp only [Execute.costV, g_worth_buy]
  decide

/-- The two accounts at the opening: $300 in the taxable one, nothing in the Roth IRA. -/
theorem g_accounts : gStart.g.cash.accounts.val = [account 300_00#u64, account 0#u64] := rfl

/-- The order fits the accounts: it has no plan. -/
theorem g_fits : Execute.OrderFits 0#usize gStart.g.cash.accounts gOrder :=
  ⟨by simp [gOrder], fun h => absurd h (by simp [gOrder])⟩

/-- With no plan, the trades leave the taxable account's cash. -/
theorem g_trade : ∃ A1, books.postings.trade gStart.g.cash.accounts gQuote gOrder.plan = Result.ok (.Ok (), A1) ∧
    cashAt A1.val 0 = 300_00 := by
  obtain ⟨⟨r, A1⟩, htr, hr, hT⟩ := spec_ok_val (trade_returns gStart.g.cash.accounts gQuote gOrder.plan
    (by simp [gOrder]) (fun j hj => absurd hj (by simp [gOrder])))
  simp only at hr hT
  subst hr
  obtain ⟨paid, spent, -, same, -⟩ := hT
  refine ⟨A1, htr, ?_⟩
  rw [(same 0 (by simp [gOrder]) (by rw [g_accounts]; decide)).1, g_accounts]
  rfl

/-- The stock sleeve's sale, as the order lists it. -/
theorem g_stock (day : U64) : ListedPlan ((gainLots day).sleeves 0).index ((gainLots day).sleeves 0).shards
    (alloc.vec.Vec.deref gOrder.sales.val[0]!).val (gQuote.val[0]!).val := by
  rw [g_sales0, g_quote0]; exact g_plan0 _

/-- The bond sleeve's sale of nothing, as the order lists it. -/
theorem g_bond (lots : Inheriting) : ListedPlan (lots.sleeves 1).index (lots.sleeves 1).shards
    (alloc.vec.Vec.deref gOrder.sales.val[1]!).val (gQuote.val[1]!).val := by
  rw [g_sales1]; exact g_plan1 _ _ _

/-- The bond sleeve takes the purchase as the order lists it. -/
theorem g_buy (day : U64) : RealBuy (gainLots day) 1 gOrder.buys.val[1]! gQuote.val[1]! gOrder.charges.val[1]! := by
  rw [g_buys1, g_charges1, g_quote1_u64]; exact g_buy1 _

/-- The bonds' cost as the order lists it. -/
theorem g_cost : Execute.costV gOrder.buys.val[1]!.val gQuote.val[1]!.val gOrder.charges.val[1]!.val = some 22_00 := by
  rw [g_buys1, g_charges1, g_quote1_u64]; exact g_cost1

/-- The stock sleeve buys nothing. -/
theorem g_cost0 : Execute.costV gOrder.buys.val[0]!.val gQuote.val[0]!.val gOrder.charges.val[0]!.val = some 0 := by
  rw [g_buys0]; rfl

/-- The pieces of `g_returns`, at the opening's lots. -/
theorem g_inv : spec.LInv gStart.lots := gStart.inv
theorem g_stock_at : ListedPlan (gStart.lots.sleeves 0).index (gStart.lots.sleeves 0).shards
    (alloc.vec.Vec.deref gOrder.sales.val[0]!).val (gQuote.val[0]!).val := g_stock gDay
theorem g_buy_at : RealBuy gStart.lots 1 gOrder.buys.val[1]! gQuote.val[1]! gOrder.charges.val[1]! := g_buy gDay
theorem g_buy0_at : RealBuy gStart.lots 0 gOrder.buys.val[0]! gQuote.val[0]! gOrder.charges.val[0]! := .inl g_buys0
theorem g_one : ∃ t : books.lots.Ticket books.lots.Scheduling, (gStart.lots.sleeves 0).index.lots.val = [t] := by
  obtain ⟨t, one, -⟩ := gain_ticket gDay
  exact ⟨t, one⟩

/-- The taxable account's cash with the sale's pay fits 64 bits. -/
theorem g_room (A1 : alloc.vec.Vec books.postings.Account) (c1 : cashAt A1.val 0 = 300_00) :
    cashAt A1.val (0#usize : Usize).val +
      plannedPaid (gStart.lots.sleeves 0).index.lots.val gQuote.val[0]!.val [] (alloc.vec.Vec.deref gOrder.sales.val[0]!).val +
      plannedPaid (gStart.lots.sleeves 1).index.lots.val gQuote.val[1]!.val [] (alloc.vec.Vec.deref gOrder.sales.val[1]!).val ≤
        top := by
  obtain ⟨t, hl⟩ := g_one
  have u0 : (0#usize : Usize).val = 0 := by simp
  rw [u0, c1, g_sales0, g_sales1, g_quote0, g_quote1, hl, g_plannedPaid, g_paid]
  simp [plannedPaid, top]

/-- The taxable account's cash with the sale's pay covers the fee and the bonds. -/
theorem g_cover (A1 : alloc.vec.Vec books.postings.Account) (c1 : cashAt A1.val 0 = 300_00) :
    gOrder.fee.val + 22_00 + 0 ≤ cashAt A1.val (0#usize : Usize).val +
      plannedPaid (gStart.lots.sleeves 0).index.lots.val gQuote.val[0]!.val [] (alloc.vec.Vec.deref gOrder.sales.val[0]!).val +
      plannedPaid (gStart.lots.sleeves 1).index.lots.val gQuote.val[1]!.val [] (alloc.vec.Vec.deref gOrder.sales.val[1]!).val := by
  obtain ⟨t, hl⟩ := g_one
  have u0 : (0#usize : Usize).val = 0 := by simp
  rw [u0, c1, g_sales0, g_sales1, g_quote0, g_quote1, hl, g_plannedPaid, g_paid]
  simp [plannedPaid, gOrder]

/-- **The gain July's order fits in every part**, of the real lots: no plan, the stock sleeve's sale
met paying $49, the bond sleeve's of nothing, and the taxable account's $300 with it covering the fee
and the bonds' $22. -/
theorem g_returns {T : Type} {TI : books.lots.Terms T} {terms : U64 → T}
    (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b) :
    Execute.OrderReturns (inheritingLots (inheritingListed TI terms)) (spec.lend gStart.lots gStart.g.tallies)
      gStart.g.cash.accounts 0#usize gQuote gOrder := by
  rw [g_lent]
  obtain ⟨A1, htr, c1⟩ := g_trade
  exact real_order_returns hlong reading pool gStart.lots gStart.g.cash.accounts 0#usize gQuote gOrder g_inv
    g_fits A1 htr g_stock_at (g_bond _) g_buy0_at g_buy_at 0 22_00 g_cost0 g_cost (g_room A1 c1) (g_cover A1 c1)

/-- The gain July: July 2027. -/
def gMonth : Month := (Date.mk 2027 7 1).toMonth

/-- The charges of the gain July: a dollar on the taxable account's sale of the stock sleeve's
security, nothing elsewhere. -/
def gCharges : Fin 2 → ℕ → ℕ := fun a s => if a = 0 ∧ s = 0 then 1_00 else 0

/-- What a dollar fetches in each country: a dollar in the US, and in Canada what the lots' rate makes
of it. -/
def gExchange : Date → (j : Country) → Quote (Currency := Option Country) none (some j) :=
  fun _ j => if j = .canada then ⟨1_000_000_000_000, 1_000_000, by decide, by decide⟩ else ⟨1, 1, by decide, by decide⟩

/-- Ada's pay in the gain July: $400 of wages into the taxable account. -/
def gPay : Pay Country Person (Fin 2) Item :=
  { person := .ada, date := Date.mk 2027 7 1, account := 0, amount := 400_00, item := .wages false false }

/-- What comes from outside in the gain July: every security quoted at a tenth of a cent a unit. -/
def gOut : Outside Country Person (Fin 2) ℕ Wrapper Status Rates Item :=
  { quote := fun _ _ => 1_000_000_000_000_000, exchange := gExchange, events := [], pays := [gPay] }

/-- The taxable sale: 50,000 units of the opening lot, in slot 0. -/
def gSell : Sell (Fin 2) := ⟨0, 0, 50_000⟩

/-- The taxable purchase: 20,000 units of the bond sleeve's security, bearing two dollars. -/
def gBuy : Buy (Fin 2) ℕ := ⟨0, 1, 20_000, 2_00⟩

/-- **What the household does in the gain July**: on the order's day it sells half of the opening lot
and buys the bond sleeve's security in the taxable account, paying a fee of three dollars from it, and
spends $400 from it. -/
def gAction : Action Country (Fin 2) ℕ Unit :=
  { date := gDate, sells := [gSell], buys := [gBuy], fee := 3_00, feeFrom := 0, charges := gCharges,
    flexible := 400_00, funding := ⟨[0], by simp⟩, refundTo := 0, elections := () }

/-- What the gain July is told, on the two sides. -/
def gArgs : Args Country Person ℕ Wrapper Status Rates 2 Item Unit Unit Unit :=
  { m := 0#usize, lv := (), target := (), closing := (), sp := (), market := (), month := gMonth,
    law := StepExamples.law gMonth.taxYear, before := StepExamples.law gMonth.taxYear.before, o := gOut }

/-- The arguments of the gain July's order: the taxable account, the order at the quote, no withdrawal. -/
noncomputable def gOA : OrderArgs := ⟨0#usize, 0#usize, gQuote, some gOrder, [], gStart.lots.fx, gStart.lots.day⟩

/-- The payment's arguments in the gain July: the pay's $400, the $400 of flexible spending asked, the
taxable account. -/
def gPa : PayCashArgs :=
  ⟨0#usize, 0#usize, 400_00#i64, Array.make 3#usize [0#u64, 400_00#u64, 0#u64],
    alloc.vec.Vec.from [0#usize] (by simp; scalar_tac), alloc.vec.Vec.from [false] (by simp; scalar_tac)⟩

/-- The shell in the gain July. -/
noncomputable def gConv : Conv spec Unit Unit Unit Unit Unit Unit Unit Unit := conv (some gOA) 7#u32 gPa false 1#u64

section Real

variable {T : Type} {TI : books.lots.Terms T} {terms : U64 → T}

/-- The real lots, with their sale's terms. -/
abbrev realLots (TI : books.lots.Terms T) (terms : U64 → T) :
    books.postings.Lots Inheriting := inheritingLots (inheritingListed TI terms)

/-- The real lots keep the journal as the ledger's order reads it. -/
theorem g_journal (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b)
    (hterm : Lots.SaleLift.LongAgrees TI terms) :
    Execute.ListedJournal (realLots TI terms) inheritingUnits spec :=
  inheritingListedJournal hlong hterm reading pool

/-- The gain July's order is carried out. -/
theorem g_execute (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b)
    (hterm : Lots.SaleLift.LongAgrees TI terms) :
    ∃ ex s1, executePhase (realLots TI terms) gStart 0#usize 0#usize gQuote gOrder =
      Result.ok (.Ok ex, s1) :=
  Execute.executePhase_of_returns (g_journal hlong hterm) gStart 0#usize 0#usize gQuote gOrder rfl
    (by rw [g_accounts]; decide) (by rw [g_accounts]; decide) (g_returns hlong)

/-- The state after the gain July's order. -/
noncomputable def gS1 (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b)
    (hterm : Lots.SaleLift.LongAgrees TI terms) : MState spec Unit :=
  (g_execute hlong hterm).choose_spec.choose

/-- What the gain July's order returns. -/
noncomputable def gEx (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b)
    (hterm : Lots.SaleLift.LongAgrees TI terms) : books.ledger.Executed :=
  (g_execute hlong hterm).choose

/-- The gain July's order, carried out to `gS1`. -/
theorem g_executed (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b)
    (hterm : Lots.SaleLift.LongAgrees TI terms) :
    executePhase (realLots TI terms) gStart 0#usize 0#usize gQuote gOrder =
      Result.ok (.Ok (gEx hlong hterm), gS1 hlong hterm) :=
  (g_execute hlong hterm).choose_spec.choose_spec

/-- The order keeps the two accounts. -/
theorem g_s1_len (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b)
    (hterm : Lots.SaleLift.LongAgrees TI terms) :
    (gS1 hlong hterm).g.cash.accounts.val.length = 2 := by
  obtain ⟨r, s', run, -, len⟩ := Execute.executePhase_returns (g_journal hlong hterm) gStart 0#usize
    0#usize gQuote gOrder rfl (by rw [g_accounts]; decide) (by rw [g_accounts]; decide)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective ((g_executed hlong hterm).symm.trans run))
  rw [len, g_accounts]
  rfl

/-- **The shell takes the gain July's order**: it accepts what the order carried out, and the order
withdraws nothing. -/
theorem g_accepts (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b)
    (hterm : Lots.SaleLift.LongAgrees TI terms) :
    ∀ ex s1, executePhase (realLots TI terms) gStart gOA.taxable gOA.month gOA.quote gOrder =
      Result.ok (.Ok ex, s1) →
      ∃ sh s2, gConv.executed gStart s1 ex = .Ok sh ∧
        drawAll gConv { s1 with shell := sh } gOA.draws = Result.ok (core.result.Result.Ok (), s2) ∧
        { gS1 hlong hterm with shell := () } = { s2 with shell := gConv.afterOrder s2 } := by
  intro ex s1 hx
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective ((g_executed hlong hterm).symm.trans hx))
  exact ⟨(), _, rfl, rfl, rfl⟩

/-- The lots are dated the order's day. -/
theorem g_day : gDate.days = spec.day (spec.lend gStart.lots gStart.g.tallies) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, d⟩ := gain_receipt gDay
  show gDate.days = (gainLots gDay).day.val
  rw [d]
  simp [gDay, UScalar.ofNat, UScalar.ofNatCore_val_eq]

/-- **What the Roth IRA is told at the order.** -/
theorem g_given : TieTradeMonth.ShelterGiven spec gQuote (houseG 300_00 0) gOut.quote gDate gCharges where
  two := by decide
  quoted j s _ := by fin_cases s <;> rfl
  small s := by
    have : (1_000_000_000_000_000 : ℕ) < perCent := by unfold perCent; decide +kernel
    fin_cases s <;> exact this
  free j s hj := by
    have : j = 1 := by revert j; decide
    subst this
    simp [gCharges]
  unpooled c j hj := by
    have : j = 1 := by revert j; decide
    subst this
    show (gainBooks 300_00 0).pools c ((gainBooks 300_00 0).holdings.wrapper 1) = false
    rw [(gain_fields _ _).2.2.2.1, (gain_fields _ _).1]
    cases c <;> decide

/-- The gain July trades, on the ledger's side. -/
noncomputable def gCase (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b)
    (hterm : Lots.SaleLift.LongAgrees TI terms) :
    Case (realLots TI terms) reading pool zeroAssessor gConv gStart (houseG 300_00 0) gArgs :=
  .trading gOA gOrder (fun _ => 0) (fun _ => 0) (fun _ => .us) 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx
    gPa { gS1 hlong hterm with shell := () } rfl rfl rfl (g_returns hlong) (g_accepts hlong hterm) gDate g_day
    gCharges g_given

/-- A one-element list, split by a key that is 0 on its element, over `L > 0` keys, is the list. -/
theorem flat_one {α : Type} (x : α) (f : α → ℕ) (hx : f x = 0) (L : ℕ) (hL : 0 < L) :
    ((List.range L).flatMap fun i => [x].filter fun z => decide (f z = i)) = [x] := by
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [List.range_succ_eq_map]
  simp [hx]

/-- **The gain July's taxable sale**: the stock sleeve's pick sells 50,000 units out of the taxable
account's one slot, the bond sleeve's sells nothing. -/
theorem g_taxable (I : books.postings.Lots Inheriting) (tx : List (Sell (Fin 2)))
    (h : TieOrder.TaxableSales spec I (houseG 300_00 0).books (spec.lend gStart.lots gStart.g.tallies) gQuote gOrder tx) :
    tx = [gSell] := by
  rw [g_lent] at h
  obtain ⟨ps0, ps1, b0, b1, k, o1, lots1, fr, p0, -, -, p1, rfl⟩ := h
  have e1 := List.map_eq_nil_iff.mp (picked_nil p1 g_sales1)
  subst e1
  obtain ⟨hs, bs, slotOf, st, ag, tickets, ht, hsl⟩ := p0
  obtain ⟨t, one, tp, th, tsl, -⟩ := gain_ticket gDay
  have l0 : (gStart.lots.sleeves ⟨0, hs⟩).index.lots.val = [t] := one
  rw [g_sales0, l0] at ht
  rcases tickets with _ | ⟨⟨y1, y2⟩, _ | ⟨z, w⟩⟩ <;> simp [gPick] at ht
  obtain ⟨rfl, rfl⟩ := ht
  obtain ⟨-, -, -, -, -, blk, hb, -⟩ := gain_fields 300_00 0
  have inv := st 0
  obtain ⟨blk', here, -, -⟩ := inv.live y1 (by rw [show ((gStart.lots.sleeves 0).index.lots.val) = [y1] from one]; simp)
  have r0 : 0 / 8 < (gStart.lots.sleeves 0).shards.length := inv.routed 0 (by
    obtain ⟨-, -, -, -, -, -, -, plen, -⟩ := gain_receipt gDay
    rw [show (gStart.lots.sleeves 0).index.pools.val.length = 1 from plen]; decide)
  have tp8 : y1.pool.val / 8 = 0 := by rw [tp]
  have r0' : 0 < (gStart.lots.sleeves ⟨0, hs⟩).shards.length := r0
  rw [flat_one (y1, 50_000) (fun x => x.1.pool.val / 8) tp8 _ r0'] at hsl
  rw [tp8, tsl] at here
  have lt := ag.slot_lt ⟨0, hs⟩ 0 (Acct.of y1.holding) 0 r0 (by
    rcases hl : (bs 0 0).holdings.lots (Acct.of y1.holding) with _ | ⟨u, us⟩
    · rw [hl] at here; simp at here
    · simp [hl])
  have tx0 : reading.taxable = spec.taxable := rfl
  rw [tx0, fr.1, show (houseG 300_00 0).books.holdings.lots spec.taxable = [some blk] from hb] at lt
  simp only [List.length_singleton, Nat.lt_one_iff] at lt
  simp only [List.map_cons, List.map_nil, tp8, tsl, lt] at hsl
  rcases ps0 with _ | ⟨p, _ | ⟨q, r⟩⟩ <;> simp at hsl
  obtain ⟨h1, h2⟩ := hsl
  obtain ⟨ps, ph, pp⟩ := p
  simp only at h1 h2
  subst h1 h2
  rfl

/-- With no plan, no sheltered account sells. -/
theorem g_shelter (A : alloc.vec.Vec books.postings.Account) :
    TieOrder.shelterOf spec (houseG 300_00 0).books A gQuote gOrder = [] := by
  unfold TieOrder.shelterOf
  have g : TieOrder.shelterGroups spec gOrder = [] := by
    simp [TieOrder.shelterGroups, TieOrder.mem_shelteredIn, gOrder]
  rw [g]
  rfl

/-- With no plan, no sheltered account buys. -/
theorem g_shelter_buys (A A' : alloc.vec.Vec books.postings.Account) :
    TieOrder.shelterBuys spec gOrder A A' = [] := by
  simp [TieOrder.shelterBuys, TieOrder.shelteredIn, gOrder]

section GainFor

open Merrillfront.Simulator.Ledger.TieTradeMonth

/-- **The household the gain July's order leaves** is the opening household with other books and
register. -/
theorem g_ordered : ∃ b r, orderedOf (houseG 300_00 0) (StepExamples.law gMonth.taxYear) identical gMonth
    StepExamples.plans gAction gOut = { houseG 300_00 0 with books := b, register := r } := by
  obtain ⟨b, r, e⟩ := basketOf_shape (houseG 300_00 0) (StepExamples.law gMonth.taxYear) identical gMonth
    StepExamples.plans gAction gOut
  refine ⟨b, r, ?_⟩
  simp only [orderedOf, TieDrawMonth.kept, e]
  rfl

/-- Nothing falls due in the gain July. -/
theorem g_fresh : freshDues zeroAssess gMonth (StepExamples.law gMonth.taxYear)
    (StepExamples.law gMonth.taxYear.before) (houseG 300_00 0) gAction gOut = [] := by
  decide +kernel

/-- Nothing falls due in the gain July, after its order. -/
theorem g_dues : orderedDues zeroAssess (houseG 300_00 0) gMonth (StepExamples.law gMonth.taxYear)
    (StepExamples.law gMonth.taxYear.before) identical StepExamples.plans gAction gOut = [] := by
  obtain ⟨b, r, e⟩ := g_ordered
  rw [← g_fresh]
  simp only [orderedDues, e, freshDues]

/-- **The sale leaves no loss**: half the opening lot, bought for $80 in each country, fetches $49
after its charge, a gain in the US, and in Canada, which counts the proceeds at the lots' rate, a
larger one. -/
theorem g_no_losses : (({ houseG 300_00 0 with register := Books.Register.empty } :
    Household Country Person (Fin 2) ℕ Wrapper Status Item Unit).trade (StepExamples.law gMonth.taxYear)
      identical gAction.date (gOut.quote gAction.date) gOut.counted gAction.sells gAction.charges []).map
      (fun x => ((x.1.register.losses .us).length, (x.1.register.losses .canada).length)) = some (0, 0) := by
  decide +kernel

/-- **The gain July's gate, from the two checks**: the Roth IRA is sheltered by both countries' laws;
the rule's loss and purchase checks accept the gain July's inputs, which state its one purchase and no
sale, as the taxable sale leaves no loss, and the household waits on nothing. -/
theorem g_gate : GateIn spec.taxable (StepExamples.law gMonth.taxYear) identical (houseG 300_00 0) gAction
    (gOut.quote gAction.date) gOut.counted gAction.charges where
  sheltered j acc h := by
    have e : acc = 1 := by revert acc; decide
    subst e
    show (StepExamples.law gMonth.taxYear j).shelters ((gainBooks 300_00 0).holdings.wrapper 1) = true
    rw [(gain_fields 300_00 0).1]
    cases j <;> simp only [StepExamples.law, show gMonth.taxYear ≠ 2026 by decide, ↓reduceDIte] <;> decide
  checked := by
    refine ⟨⟨noSales, noLots, oneBuy, noRelated, noLosses, oneBought, noBarred, 0#u64, 31#u64, 30#u64⟩, id,
      0#usize, 0#usize, by simp [oneBought, oneBuy], fun j => ?_, july_losses_checked, july_buys_checked,
      fun sold ops ok => ?_⟩
    · cases j <;> simp only [StepExamples.law, show gMonth.taxYear ≠ 2026 by decide, ↓reduceDIte] <;> decide
    have n := g_no_losses
    rw [ok] at n
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.length_eq_zero_iff] at n
    refine ⟨fun j l mem _ => ?_, fun j x hx => ?_, fun bu hbu => ?_, fun j l hl => ?_, fun j x y hid => ?_⟩
    · cases j
      · rw [n.1] at mem; cases mem
      · rw [n.2] at mem; cases mem
    · simp [houseG, house, Books.Register.empty] at hx
    · simp only [gAction, List.mem_singleton] at hbu
      subst hbu
      exact ⟨⟨1#usize, 0#usize⟩, by simp [oneBuy], rfl⟩
    · simp [houseG, house, Books.Register.empty] at hl
    · cases hid

/-- The policy allows every trade. -/
theorem g_allowed : TieOrder.ShelterAllowed spec (houseG 300_00 0) gOut.permissions where
  sellable _ _ _ := rfl
  buyable _ _ _ := rfl
  not_forbidden _ _ _ := rfl

/-- The taxable purchase of the bond sleeve, as the order lists it. -/
theorem g_buyOf1 : TieExecute.buyOf spec gOrder 1 = [gBuy] := by
  have e : TieExecute.buyOf spec gOrder 1 = if (gOrder.buys.val[1]!).val = 0 then [] else
      [⟨spec.taxable, spec.sleeve 1, (gOrder.buys.val[1]!).val, (gOrder.charges.val[1]!).val⟩] := rfl
  rw [e, g_buys1, g_charges1]
  simp
  rfl

/-- The order buys none of the stock sleeve. -/
theorem g_buyOf0 : TieExecute.buyOf spec gOrder 0 = [] := by
  have e : TieExecute.buyOf spec gOrder 0 = if (gOrder.buys.val[0]!).val = 0 then [] else
      [⟨spec.taxable, spec.sleeve 0, (gOrder.buys.val[0]!).val, (gOrder.charges.val[0]!).val⟩] := rfl
  rw [e, g_buys0]
  simp

/-- 20,000 units at a tenth of a cent are worth $20, as the household values them. -/
theorem g_value : Share.value 20_000 1_000_000_000_000_000 = 20_00 := by
  unfold Share.value Share.cents Share.unit nearest
  norm_num

/-- **The gain July's basket is the order's.** -/
theorem g_order_in (s1 : MState spec Unit) :
    TieExecute.OrderIn spec (spec.lend gStart.lots gStart.g.tallies) gQuote gOrder (houseG 300_00 0) StepExamples.plans
      gOut.permissions
      gOut.quote gOut.counted gDate gMonth gAction (StepExamples.law gMonth.taxYear)
      (TieOrder.shelterBuys spec gOrder gStart.g.cash.accounts s1.g.cash.accounts) := by
  rw [g_lent]
  rw [g_shelter_buys]
  obtain ⟨t, one, tp, -, -, -⟩ := gain_ticket gDay
  exact
    { on_date := rfl
      dated := by decide
      sellable := fun _ => rfl
      buyable := fun _ => rfl
      not_forbidden := fun _ => rfl
      no_transfers := rfl
      fee_from := rfl
      fee := rfl
      buys := by rw [g_buyOf1, g_buyOf0]; rfl
      quoted := fun s _ _ => by fin_cases s <;> rfl
      counted := fun s bu hbu j => by
        fin_cases s
        · change bu ∈ TieExecute.buyOf spec gOrder 0 at hbu
          rw [g_buyOf0] at hbu; cases hbu
        · change bu ∈ TieExecute.buyOf spec gOrder 1 at hbu
          rw [g_buyOf1, List.mem_singleton] at hbu
          subst hbu
          have fx : gStart.lots.fx.val = 1_000_000 := by
            obtain ⟨-, -, -, -, -, -, -, -, -, f, -⟩ := gain_receipt gDay
            show (gainLots gDay).fx.val = _
            rw [f]
            rfl
          have v : Share.value gBuy.shares (gOut.quote gDate gBuy.security) + gBuy.charge = 22_00 := by
            show Share.value 20_000 1_000_000_000_000_000 + 2_00 = _
            rw [g_value]
          rw [v]
          refine counted_of_rate reading pool gOut gDate gStart.lots (fun j hj => ?_) rfl (by rw [fx]; rfl) _
            (by rw [fx, g_convert]; rfl) j
          cases j
          · rfl
          · exact absurd rfl hj
      priced := fun s => by
        fin_cases s
        · refine ⟨by decide, fun p hp t' ht' => ?_⟩
          rw [g_sales0, List.mem_singleton] at hp
          subst hp
          have l0 : (gStart.lots.sleeves ⟨0, by decide⟩).index.lots.val = [t] := one
          rw [l0] at ht'
          simp [gPick] at ht'
          subst ht'
          refine ⟨?_, ?_, ?_⟩
          · rw [tp]; rfl
          · rw [g_sales0, l0]; simp [gPick]
          · simp only [quoteAt, g_quote0, perCent, top, gPick]
            norm_num
        · exact ⟨by decide, fun p hp => by rw [g_sales1] at hp; cases hp⟩ }

/-- The taxable account's cash after the order, as the payment reads it. -/
theorem g_cashIn (A : List books.postings.Account) : PayCash.cashIn A gPa.order.val gPa.pretax.val = cashAt A 0 := by
  simp [PayCash.cashIn, gPa, PayCash.payOrder]

/-- **The pay and the payment in the gain July correspond**, after the order. -/
theorem g_income (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b)
    (hterm : Lots.SaleLift.LongAgrees TI terms) :
    IncomeIn (realLots TI terms) Lots.inheritingBI zeroAssessor gConv
      { gS1 hlong hterm with shell := () } 0#usize () () person gMonth.taxYear zeroReadings
      (orderedOf (houseG 300_00 0) (StepExamples.law gMonth.taxYear) identical gMonth StepExamples.plans gAction gOut)
      (orderedDues zeroAssess (houseG 300_00 0) gMonth (StepExamples.law gMonth.taxYear)
        (StepExamples.law gMonth.taxYear.before) identical StepExamples.plans gAction gOut)
      gOut.pays [] StepExamples.plans gAction.funding gAction.refundTo
      ((houseG 300_00 0).plan.essentials gMonth) gAction.flexible 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx
      gPa := by
  rw [g_dues]
  have len := g_s1_len hlong hterm
  obtain ⟨b, r, e⟩ := g_ordered
  have plan := orderedOf_isPlan (houseG 300_00 0) (StepExamples.law gMonth.taxYear) identical gMonth
    StepExamples.plans gAction gOut
  obtain ⟨src, rec⟩ := TieIncome.receive_into (orderedOf (houseG 300_00 0) (StepExamples.law gMonth.taxYear)
    identical gMonth StepExamples.plans gAction gOut) 0 gOut.pays (by simp [gOut])
    (fun p hp => by simp only [gOut, List.mem_singleton] at hp; subst hp; exact ⟨rfl, rfl⟩)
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
  · show PayCash.PayCashPre spec (gS1 hlong hterm) gPa
    simp [PayCash.PayCashPre, len, gPa]
  · simp only [Household.funding, plan]
    decide
  · decide
  · intro j
    rw [rec j]
    simp [gOut, gPay, gPa]
    rfl
  · show PayCash.cashIn (gS1 hlong hterm).g.cash.accounts.val _ _ ≤ _
    rw [g_cashIn]
    exact TiePayCash.cashAt_le _ _
  · intro _
    have o : (orderedOf (houseG 300_00 0) (StepExamples.law gMonth.taxYear) identical gMonth StepExamples.plans
        gAction gOut).owed = 0 := by rw [e]; rfl
    have es : (houseG 300_00 0).plan.essentials gMonth = 0 := rfl
    have c := TiePayCash.cashAt_le (gS1 hlong hterm).g.cash.accounts.val gPa.taxable.val
    dsimp only
    rw [o, es]
    have hi : (gPa.income.val : ℤ) = 400_00 := rfl
    have hf : gAction.flexible = 400_00 := rfl
    have ht : gPa.taxable.val = 0 := rfl
    simp only [List.map_nil, List.sum_nil, hi, hf, ht] at c ⊢
    omega
  · decide
  · simp only [plan]
    decide
  · intro k
    fin_cases k <;> simp [withheld_zero, Year.credit, Figures.wv, noFacts, Figures.rowsOf, part_zero, sumV, top]
  · rw [e]
    exact noFits _ _ _

/-- The countries' 2026 laws pay and replace as the ledger's dues read them. -/
theorem law_paying_2026 (k : Fin 2) :
    TieFallDue.PaysAs (DuesFall.payingOf k.val) (StepExamples.law 2026 (zeroReadings.country k)).paying ∧
      (StepExamples.law 2026 (zeroReadings.country k)).replacing = TieFallDue.replacingOf k := by
  fin_cases k
  · simp only [zeroReadings, StepExamples.law, ↓reduceDIte]
    exact ⟨TieFallDue.us_pays, rfl⟩
  · simp only [zeroReadings, StepExamples.law, ↓reduceDIte]
    exact ⟨TieFallDue.canada_pays, rfl⟩

/-- **A gain July that sells part of the taxable lot is told as `Case.For` asks.** -/
theorem g_for (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b)
    (hterm : Lots.SaleLift.LongAgrees TI terms) :
    (gCase hlong hterm).For (realLots TI terms) reading pool zeroAssessor gConv person
      zeroReadings StepExamples.plans identical zeroAssess zeroCarry zeroAssess zeroCarry gAction := by
  have hfx : gOA.fx.val = 1_000_000 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, f, -⟩ := gain_receipt gDay
    show (gainLots gDay).fx.val = _
    rw [f]
    rfl
  refine ⟨⟨rfl, rfl, ?_, by rw [hfx]; decide, fun k t _ _ => ?_, ?_⟩,
    fun _ _ _ _ _ _ _ _ => ⟨⟨(), fx, fun _ he => (Option.some.inj he).symm⟩, trivial⟩, fun s3 r s4 _ _ => Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
  · intro p hp _ j y hy
    have hz : (houseG 300_00 0).proceeds (gOut.quote gAction.date) gAction.charges gAction.sells []
        gAction.sells = [49_00] := by
      decide +kernel
    change p ∈ gAction.sells.zip ((houseG 300_00 0).proceeds (gOut.quote gAction.date) gAction.charges
      gAction.sells [] gAction.sells) at hp
    rw [hz] at hp
    simp only [gAction, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    have conv : (convertV 49_00 1_000_000).isSome := by
      unfold convertV ratioV rate top nearest
      decide +kernel
    rw [hfx]
    refine rowsEx_of_rate reading gOut gAction.date _ (fun j hj => ?_) rfl rfl y (convert_isSome_of_le hy conv) j
    cases j
    · rfl
    · exact absurd rfl hj
  · show (Year.rowsOf (Array.repeat 2#usize (Array.repeat 2#usize (alloc.vec.Vec.new _))) k t).length + 1 ≤ _
    rw [TieRows.rowsOf_new, List.length_nil]
    scalar_tac
  · show TradeIn (realLots TI terms) Lots.inheritingBI zeroAssessor gConv gStart
      { gS1 hlong hterm with shell := () } 0#usize () () () person gMonth.taxYear zeroReadings
      StepExamples.plans identical zeroAssess gMonth (StepExamples.law gMonth.taxYear)
      (StepExamples.law gMonth.taxYear.before) (houseG 300_00 0) gAction gOut gOA gOrder (fun _ => 0) (fun _ => 0)
      (fun _ => .us) 0#u64 0#u64 0#u64 0#u64 noFacts noFacts fx gPa
    obtain ⟨b, r, e⟩ := g_ordered
    refine
      { year_two := by decide
        calendar := fun _ _ _ _ => rfl
        countries := by decide
        paying := fun k => ⟨(law_paying _ (by decide) k).1, (law_paying_2026 k).1⟩
        replacing := fun k => (law_paying_2026 k).2
        read_withheld := ?_
        pays_year := ?_
        payouts_year := by simp [gOut]
        dues_fit := by rw [g_dues]; decide
        bill_fits := by rw [g_dues]; decide
        on_account_fit := fun k => by rw [g_dues]; simp [houseG, house, TaxDue.onAccount]
        left_fits := fun h => absurd h (by decide)
        fits_jan := fun h => absurd h (by decide)
        no_contributions := rfl
        ordered := rfl
        no_events := rfl
        pays_early := ?_
        payouts_late := by simp [gOut]
        draws_pre := fun d hd => by cases hd
        draws_in := fun d hd => by cases hd
        meets := fun d hd => by cases hd
        withdrawals := fun ws hws => by cases hws; rfl
        income := g_income hlong hterm
        growth := fun _ _ _ s3 _ _ _ => grows _ _ _ _ _ s3 _ _
        order_in := fun _ s1 _ => g_order_in s1
        allowed := g_allowed
        gate := g_gate }
    · intro k
      rw [e]
      simp [withheld_zero, houseG, house, gOut, gPay, Pay.withholdings, Withheld.toward]
    · simp [gOut, gPay]; decide
    · intro p hp
      simp only [gOut, List.mem_singleton] at hp
      subst hp
      decide
  · beta_reduce
    exact ⟨by simp only [gConv, conv]; decide, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩

/-- **The run from the gain July ties**, for any number of months. -/
theorem g_tied (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b)
    (hterm : Lots.SaleLift.LongAgrees TI terms) (n : ℕ) :
    Tied (realLots TI terms) reading pool zeroAssessor gConv person zeroReadings StepExamples.plans identical
      (fun _ => zeroAssess) (fun _ => zeroCarry) n gMonth gStart (houseG 300_00 0) :=
  gain_tied _ (g_journal hlong hterm) gConv 300_00#u64 0#u64 1#u64 gDay gMonth (by decide) (by decide) n

/-- **The gain July, fed to the tie from its statement alone**: `Tied` names its sales, the taxable
sale of half the opening lot and no sheltered one, so the household's action, told as `Case.For` asks
(`g_for`), is a month the ledger runs, to a state from which the rest of the run ties. -/
theorem g_ran (hlong : ∀ d day, ∃ b, TI.long (terms d) day = Result.ok b)
    (hterm : Lots.SaleLift.LongAgrees TI terms) (n : ℕ) :
    ∃ s', Ran (realLots TI terms) reading pool zeroAssessor gConv gStart gArgs s' ∧
      Tied (realLots TI terms) reading pool zeroAssessor gConv person zeroReadings StepExamples.plans
        identical (fun _ => zeroAssess) (fun _ => zeroCarry) n (gMonth + 1) s'
        (Merrillfront.step StepExamples.plans identical zeroAssess gMonth (StepExamples.law gMonth.taxYear)
          (StepExamples.law gMonth.taxYear.before) (houseG 300_00 0) gAction gOut).1 := by
  obtain ⟨-, H⟩ := g_tied hlong hterm (n + 1)
  obtain ⟨sells, named, R⟩ := H gArgs (gCase hlong hterm) rfl
  obtain ⟨tx, htx, hs⟩ := named
  rw [g_taxable _ tx htx] at hs
  have hs' : sells = [gSell] := by rw [hs]; exact congrArg (· ++ [gSell]) (g_shelter _)
  subst hs'
  exact R gAction rfl (g_for hlong hterm)

/-- **The gain July with the books' own terms of a sale** (`Lots.SaleTerms.saleTerms`), which are the
law's holding period: the run ties with no fact assumed of the terms. -/
theorem g_ran_books (n : ℕ) :
    ∃ s', Ran (realLots Lots.SaleTerms.saleTerms id) reading pool zeroAssessor gConv gStart gArgs s' ∧
      Tied (realLots Lots.SaleTerms.saleTerms id) reading pool zeroAssessor gConv person zeroReadings
        StepExamples.plans identical (fun _ => zeroAssess) (fun _ => zeroCarry) n (gMonth + 1) s'
        (Merrillfront.step StepExamples.plans identical zeroAssess gMonth (StepExamples.law gMonth.taxYear)
          (StepExamples.law gMonth.taxYear.before) (houseG 300_00 0) gAction gOut).1 :=
  g_ran Lots.SaleTerms.saleDay_long Lots.SaleTerms.saleDay_longAgrees n

end GainFor

end Real

end Merrillfront.Simulator.Ledger.TieExamples
