module

public import Merrillfront.Simulator.Register.HoldingPeriod
public import Merrillfront.Law.US
public import Merrillfront.Law.Canada

/-!
# Replacement lots at settlement

The matching register identifies each taxpayer's share of a replacement.
Each match cuts a new US tax lot from that taxpayer's available shares. A
non-denied match takes its share of the purchase cost, the deferred loss and
the sold lot's holding duration. A denied match uses shares with no change
to cost or holding period. Canada posts to the book's existing pool key.

The partitions below describe the US entries that refine the books' aggregate
entries. The physical custody block and each Canadian pool retain their own
keys. Separate US owners can have different partitions of a joint block.
-/

@[expose] public section

namespace Merrillfront.Books

open Law.US

/-- The US record for a homogeneous portion of an acquisition. The sale
index identifies the loss that used these shares, including a denial with
zero deferred basis. -/
structure ReplacementLot where
  lot : Lot
  holding : HoldingPeriod
  sale : Option ℕ

deriving DecidableEq, Repr

/-- Sell a selected US tax lot at the proceeds attributed to its owner.
The realization carries the lot's adjusted holding period. Any remaining
shares keep that period and their remaining cents of basis. -/
def ReplacementLot.sell {Account : Type} (part : ReplacementLot) (account : Account) (on : Date)
    (shares proceeds : ℕ) : Option (CapitalRealization Account × Option ReplacementLot) :=
  if valid : 0 < shares ∧ shares ≤ part.lot.shares ∧ part.holding.acquired ≤ on then
    some (⟨⟨on, account, (proceeds : ℤ) - part.lot.basisOf shares⟩, part.holding, valid.2.2⟩,
      (part.lot.less shares).map fun lot => { part with lot })
  else none

theorem ReplacementLot.sell_spec {Account : Type} (part : ReplacementLot) (account : Account) (on : Date)
    (shares proceeds : ℕ) (sale : CapitalRealization Account) (left : Option ReplacementLot)
    (sold : part.sell account on shares proceeds = some (sale, left)) :
    sale.realized.date = on ∧ sale.realized.account = account ∧ sale.holding = part.holding ∧
      sharesIn (left.map (·.lot)) + shares = part.lot.shares ∧
      sale.realized.gain + part.lot.basis = (proceeds : ℤ) + basisIn (left.map (·.lot)) := by
  unfold sell at sold
  split at sold
  · rename_i valid
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj sold)
    have sharesLeft := part.lot.shares_less shares valid.2.1
    have basisLeft := part.lot.basis_less shares valid.2.1
    have kept : (part.lot.less shares).map (fun lot => lot) = part.lot.less shares := by
      cases part.lot.less shares <;> rfl
    simp only [Option.map_map, Function.comp_def, kept, true_and]
    exact ⟨sharesLeft, by omega⟩
  · cases sold

/-- Cut a taxpayer's as-yet unmatched lot in the order the matcher used it.
The remaining lot receives all residual cents, as `Record.take` does. -/
def partitionReplacement {Holder : Type} (original : Option Lot) (holding : HoldingPeriod)
    (sold : ℕ → Option (Date × HoldingPeriod)) : List (Match Holder) → Option (List ReplacementLot)
  | [] => some (original.toList.map fun lot => ⟨lot, holding, none⟩)
  | m :: rest => original.bind fun lot =>
    if valid : 0 < m.shares ∧ m.shares ≤ lot.shares then
      let period := if m.denied then some holding else
        (sold m.sale).bind fun (date, old) => old.replacement date holding.acquired
      period.bind fun p =>
        (partitionReplacement (lot.less m.shares) holding sold rest).map fun tail =>
          let cost := lot.basisOf m.shares + (if m.denied then 0 else m.amount)
          ⟨⟨m.shares, cost, valid.1⟩, p, some m.sale⟩ :: tail
    else none

/-- Partitioning preserves every share and adds precisely the deferred
cents. Repeated matches apportion all purchase cents, including remainders. -/
theorem partitionReplacement_totals {Holder : Type} (original : Option Lot) (holding : HoldingPeriod)
    (sold : ℕ → Option (Date × HoldingPeriod)) (selected : List (Match Holder)) (lots : List ReplacementLot)
    (formed : partitionReplacement original holding sold selected = some lots) :
    (lots.map (·.lot.shares)).sum = sharesIn original ∧
      (lots.map (·.lot.basis)).sum = basisIn original + (selected.map fun m => if m.denied then 0 else m.amount).sum := by
  induction selected generalizing original lots with
  | nil =>
    cases original <;> simp [partitionReplacement] at formed <;> subst lots <;> simp [sharesIn, basisIn]
  | cons m rest ih =>
    cases original with
    | none => simp [partitionReplacement] at formed
    | some lot =>
      simp only [partitionReplacement, Option.bind_some] at formed
      split at formed
      · rename_i valid
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at formed
        obtain ⟨period, _, tail, formed, rfl⟩ := formed
        obtain ⟨shares, basis⟩ := ih _ _ formed
        have used := lot.shares_less m.shares valid.2
        have cost := lot.basis_less m.shares valid.2
        simp only [List.map_cons, List.sum_cons, sharesIn, basisIn, Option.elim_some]
        omega
      · cases formed

variable {Jurisdiction Person Account Security Wrapper : Type} [DecidableEq Jurisdiction]
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account]

/-- The US partitions belonging to one acquisition entry in the register,
with the sold holdings supplied in loss order. `earlier` supplies the parts
already matched in previous settlements. Their shares and basis are removed
from the aggregate entry before cutting the unadjusted remainder. -/
def replacementLots (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security) (us : Jurisdiction) (now : Date)
    (holding sold : ℕ → Option HoldingPeriod) (earlier : ℕ → List ReplacementLot) :
    Option (List (ℕ × List ReplacementLot)) :=
  let selected := (b.matched r told us now).1
  let source := fun i => do
    let loss ← (r.losses us)[i]?
    let period ← sold i
    if period.acquired ≤ loss.date then some (loss.date, period) else none
  ((r.acquisitions us).zipIdx.filter fun (_, i) => selected.any (·.bought == i)).mapM fun (a, i) => do
    let p ← holding i
    let original ← (b.records us a.member).get (.lot a.account a.slot)
    let reserved := (earlier i).filter (·.sale.isSome)
    let usedShares := (reserved.map (·.lot.shares)).sum
    let usedBasis := (reserved.map (·.lot.basis)).sum
    if valid : p.acquired = a.acquired ∧ b.pools us (b.holdings.wrapper a.account) = false ∧
        usedShares = a.used ∧ usedShares < original.shares ∧ usedBasis ≤ original.basis then
      let fresh : Lot := ⟨original.shares - usedShares, original.basis - usedBasis, Nat.sub_pos_of_lt valid.2.2.2.1⟩
      let parts ← partitionReplacement (some fresh) p source (selected.filter (·.bought == i))
      some (i, reserved ++ parts)
    else none

/-- Run all countries' register settlement on a closing date, and give the
US lot partitions for the acquisitions that changed. The same match list
accounts for each country's reversals and the US partitions. -/
def settleWithReplacementLots (b : Books Jurisdiction Person Account Security Wrapper)
    (r : Register Jurisdiction Person Account Security Wrapper)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security)
    (us : Jurisdiction) (countries : List Jurisdiction) (now : Date)
    (holding sold : ℕ → Option HoldingPeriod) (earlier : ℕ → List ReplacementLot) :=
  (b.replacementLots r told us now holding sold earlier).bind fun parts =>
    (settleAll told now (us :: countries.filter (· != us)) b r).map fun settled => (settled, parts)

/-- The classified lots leave the underlying books and register settlement
intact. Its ordinary accounting theorem still applies to every reversal. -/
theorem settleWithReplacementLots_recorded (b after : Books Jurisdiction Person Account Security Wrapper)
    (r next : Register Jurisdiction Person Account Security Wrapper)
    (told : Jurisdiction → Matching (Holder Person Account Security) Security)
    (us : Jurisdiction) (countries : List Jurisdiction) (now : Date)
    (holding sold : ℕ → Option HoldingPeriod) (earlier : ℕ → List ReplacementLot)
    (ops : List (Op Jurisdiction Person Account Security))
    (parts : List (ℕ × List ReplacementLot))
    (settled : b.settleWithReplacementLots r told us countries now holding sold earlier = some ((after, next, ops), parts)) :
    Recorded b after r next ops := by
  simp only [settleWithReplacementLots, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at settled
  obtain ⟨_, _, _, _, _, ran, ⟨rfl, rfl, rfl⟩, rfl⟩ := settled
  exact (settleAll_recorded told now _ b _ r _ _ ran).1

/-! ## An invented monthly comparison with joint custody -/

namespace ReplacementExamples

set_option maxRecDepth 4000

open Law

private abbrev Book := Books Bool Bool Unit Unit Law.Wrapper
private abbrev RegisterState := Register Bool Bool Unit Unit Law.Wrapper

private def RatesOf : Bool → Type
  | false => US.Rates
  | true => Canada.Rates

private def treatment : Laws Bool Bool Law.Wrapper Status RatesOf 2026
  | false => US.y2026
  | true => Canada.y2026

private def opening : Book :=
  .opening (fun _ => .ordinary) (fun _ => .inCommon (.alike [false, true] (by decide) (by decide)))
    (fun _ => 200_00) (fun j => (treatment j).pools)

private def told : Bool → Matching (Holder Bool Unit Unit) Unit :=
  fun _ => Matching.ofSpouses (fun _ _ => true) (fun _ => none)

private def sale := Date.mk 2026 6 1
private def buyback := Date.mk 2026 7 1
private def first := Date.mk 2025 10 1
private def second := Date.mk 2026 1 1
private def purchase (n cost : ℕ) : Trade Bool Unit Unit := .acquire () () n cost (fun _ => cost)

/-- The June turn sells two joint lots, US bases $40 and $60, at $20
apiece. The July turn buys back twelve shares for $60. Each owner has two
losses and receives two tacked lots and one unadjusted lot. -/
private def july : Option ((Book × RegisterState × List (Op Bool Bool Unit Unit)) × List (ℕ × List ReplacementLot)) := do
  let (b, r, _) ← opening.make .empty treatment (Date.mk 2024 1 1) (purchase 4 80_00)
  let (b, r, _) ← b.make r treatment first (purchase 4 40_00)
  let (b, r, _) ← b.make r treatment second (purchase 4 60_00)
  let (b, r, _) ← b.make r treatment sale (.sell () 1 4 20_00 (fun _ => 20_00))
  let (b, r, _) ← b.make r treatment sale (.sell () 2 4 20_00 (fun _ => 20_00))
  let (b, r, _) ← b.make r treatment buyback (purchase 12 60_00)
  b.settleWithReplacementLots r told false [true] buyback
    (fun i => if i = 6 ∨ i = 7 then some (.purchased buyback) else none)
    (fun i => if i < 2 then some (.purchased first) else some (.purchased second))
    (fun _ => [])

example : (july.map fun (_, parts) => parts.map fun (_, lots) =>
    lots.map fun part => (part.lot.shares, part.lot.basis, part.holding.start)) =
  some (List.replicate 2 [(2, 20_00, Date.mk 2025 10 31), (2, 30_00, Date.mk 2026 1 31), (2, 10_00, buyback)]) := by
  decide

/-- The next sale of each owner's three parts realizes their own basis and
uses the tacked starts. An owner receives $40 for each two-share part. -/
example : (july.bind fun (_, parts) => parts.mapM fun (_, lots) => lots.mapM fun part =>
    (part.sell () (Date.mk 2027 1 21) 2 40_00).map fun (realized, _) =>
      (realized.realized.gain, realized.character)) =
  some (List.replicate 2 [(20_00, .longTerm), (10_00, .shortTerm), (30_00, .shortTerm)]) := by
  decide

/-- The Canadian pool had $180 for twelve shares before the losses, so each
loss was $40. On July 1 the window is still open. On August 1 both deferrals
join the twelve buyback shares and four older shares in the same pool. -/
private def canadaPool (b : Book) (owner : Bool) : Option (ℕ × ℕ) :=
  ((b.records true owner).get (.pool ())).map fun lot => (lot.shares, lot.basis)

example : (july.map fun ((b, _, _), _) => canadaPool b false) = some (some (8, 60_00)) := by decide

example : (july.bind fun ((b, r, _), _) =>
    (settleAll told (Date.mk 2026 8 1) [false, true] b r).map fun (after, next, _) =>
      ([canadaPool after false, canadaPool after true], [false, true].map (next.realized true))) =
  some ([some (8, 100_00), some (8, 100_00)],
    List.replicate 2 [⟨sale, (), -20_00⟩, ⟨sale, (), -20_00⟩, ⟨sale, (), 20_00⟩, ⟨sale, (), 20_00⟩]) := by
  decide


/-! ### One owner's loss in a joint purchase -/

-- The jurisdictions use false for the US and true for Canada, as above.
private abbrev ada : Bool := false
private abbrev ben : Bool := true
private abbrev ordinary : Bool := false
private abbrev joint : Bool := true

private abbrev JointBook := Books Bool Bool Bool Unit Law.Wrapper
private abbrev JointRegister := Register Bool Bool Bool Unit Law.Wrapper

private def jointOpening : JointBook :=
  .opening (fun _ => .ordinary)
    (fun account => .inCommon (if account = joint then .alike [ada, ben] (by decide) (by decide) else .sole ada))
    (fun _ => 1_000_00) (fun j => (treatment j).pools)

private def jointTold : Bool → Matching (Holder Bool Bool Unit) Unit :=
  fun _ => Matching.ofSpouses (fun _ _ => true) (fun _ => none)

private def jointJuly : Option ((JointBook × JointRegister × List (Op Bool Bool Bool Unit)) ×
    List (ℕ × List ReplacementLot)) := do
  let opened := Date.mk 2024 1 1
  let first := Date.mk 2025 6 1
  let buy := fun account shares cost => Trade.acquire account () shares cost (fun _ : Bool => cost)
  let (b, r, _) ← jointOpening.make .empty treatment opened (buy ordinary 2 40_00)
  let (b, r, _) ← b.make r treatment first (buy ordinary 2 30_00)
  let (b, r, _) ← b.make r treatment sale (.sell ordinary 1 2 10_00 (fun _ => 10_00))
  let (b, r, _) ← b.make r treatment buyback (buy joint 8 40_00)
  b.settleWithReplacementLots r jointTold false [true] buyback
    (fun _ => some (.purchased buyback)) (fun _ => some (.purchased first)) (fun _ => [])

private def august : Option JointBook :=
  jointJuly.bind fun ((b, r, _), _) =>
    (settleAll jointTold (Date.mk 2026 8 1) [true] b r).map (·.1)

/-- Only Ada's interest in the replacement is partitioned. -/
example : (jointJuly.map fun (_, portions) =>
    portions.map fun (i, parts) => (i, parts.map fun p => (p.lot.shares, p.lot.basis, p.holding.start))) =
  some [(2, [(2, 30_00, Date.mk 2025 7 1), (2, 10_00, buyback)])] := by decide

/-- Ben retains his original US and Canadian basis. Canada's August
settlement posts the loss to Ada's pool with the older holding. -/
example : (august.map fun after =>
    [((after.records false ben).get (.lot joint 0)).map (·.basis),
      ((after.records true ada).get (.pool ())).map (·.basis),
      ((after.records true ben).get (.pool ())).map (·.basis)]) =
  some [some 20_00, some 80_00, some 20_00] := by decide

private def jointSales : Option (CapitalRealization Bool × CapitalRealization Bool) := do
  let ((b, _, _), portions) ← jointJuly
  let (_, parts) ← portions.head?
  let first ← parts.head?
  let benLot ← (b.records false ben).get (.lot joint 0)
  let on := Date.mk 2026 8 2
  let (loss, _) ← first.sell joint on 2 20_00
  let (gain, _) ← (ReplacementLot.mk benLot (.purchased buyback) none).sell joint on 2 20_00
  pure (loss, gain)

/-- The selected shares realize Ada's loss on the tacked lot and Ben's gain
on his original lot. -/
example : (jointSales.map fun (loss, gain) =>
    [(loss.realized.gain, loss.character), (gain.realized.gain, gain.character)]) =
  some [(-10_00, .longTerm), (10_00, .shortTerm)] := by decide

/-- A later purchase tacks Ada's adjusted period again, retaining the
original holding duration through both matches. -/
example : (jointSales.bind fun (loss, _) =>
    (partitionReplacement (some ⟨2, 30_00, by decide⟩) (.purchased (Date.mk 2026 8 10))
      (fun _ => some (loss.realized.date, loss.holding))
      [⟨0, 0, (), 0, 2, (-loss.realized.gain).toNat, false⟩]).map
      (List.map fun p => (p.lot.basis, p.holding.start))) =
  some [(40_00, Date.mk 2025 7 9)] := by decide

end ReplacementExamples

end Merrillfront.Books
