module

public import Merrillfront.Core.Books.Spec
public import Merrillfront.Core.Cast

/-!
# Worked examples of the books

An invented household, Ada and Ben, with a joint account Ada furnished a
quarter of and Ben three quarters, and an account of Ada's own, kept by two
invented countries: one keyed by lot, as the US keeps basis, and one that
pools identical properties in every account, as Canada keeps adjusted cost
base under ITA s. 47. No country's law is applied here; which key a country
uses is all the books are told. Each `example` is a claim Lean checks when
the file builds. Amounts are in cents, with the cents after the last `_`.
-/

@[expose] public section

namespace Merrillfront.BooksExamples

open Merrillfront Merrillfront.Cast

inductive Acct where
  | joint
  | adaOwn
deriving DecidableEq, Repr

instance : Fintype Acct where
  elems := {.joint, .adaOwn}
  complete account := by cases account <;> decide

/-- Two invented countries: one keyed by lot, one that pools. -/
inductive Country where
  | byLot
  | pooled
deriving DecidableEq, Repr

inductive Fund where
  | index
deriving DecidableEq, Repr

/-- The joint account is held jointly, a quarter and three quarters by what
each furnished; the other is Ada's alone. -/
def holding : Acct → Holding Person
  | .joint => .joint ⟨[(.ada, 1), (.ben, 3)], by decide, by decide⟩ (by decide)
  | .adaOwn => .inCommon (.sole .ada)

/-- One country pools in every account, the other in none. Every account here
has the same wrapper. -/
def pools : Country → Unit → Bool
  | .byLot, _ => false
  | .pooled, _ => true

/-- $3,000.00 in the joint account and $2,000.00 in Ada's; no shares. -/
def opening : Books Country Person Acct Fund Unit :=
  .opening (fun _ => ()) holding (fun | .joint => 3_000_00 | .adaOwn => 2_000_00) pools

/-- The same cost in both countries. -/
def both (cost : ℕ) : Country → ℕ := fun _ => cost

/-- The joint account buys 20 shares for $2,000.00 on March 2, 2026; Ada's
account buys 10 for $1,300.00 on April 1. -/
def bought : List (Books.Op Country Person Acct Fund) :=
  [.acquire .joint .index (Date.mk 2026 3 2) 20 2_000_00 (both 2_000_00),
   .acquire .adaOwn .index (Date.mk 2026 4 1) 10 1_300_00 (both 1_300_00)]

def run (history : List (Books.Op Country Person Acct Fund)) :
    Option (Books Country Person Acct Fund Unit × (Country → Person → Change)) :=
  opening.run history

/-! ## Each owner's part of a block enters their records -/

/-- The joint block's 20 shares are Ada's 5 and Ben's 15, by what each
furnished. -/
example : (run bought).map (fun (b, _) => (b.holdings.lots .joint).map (·.map (·.owners.owners)))
    = some [some [(.ada, 5), (.ben, 15)]] := by decide

/-- Keyed by lot, each owner's part of the cost enters their record under the
lot: Ada's $500.00 for 5, Ben's $1,500.00 for 15, and Ada's own lot at its
$1,300.00. -/
example : (run bought).map (fun (b, _) => ((b.records .byLot .ada).get (.lot .joint 0),
      (b.records .byLot .ben).get (.lot .joint 0), (b.records .byLot .ada).get (.lot .adaOwn 0)))
    = some (some ⟨5, 500_00, by decide⟩, some ⟨15, 1_500_00, by decide⟩, some ⟨10, 1_300_00, by decide⟩) := by
  decide

/-- Pooled, Ada's shares in both accounts are one pool, 15 for $1,800.00, $120
each (s. 47(1)); Ben's 15 are a pool of his own. -/
example : (run bought).map (fun (b, _) => ((b.records .pooled .ada).get (.pool .index),
      (b.records .pooled .ben).get (.pool .index)))
    = some (some ⟨15, 1_800_00, by decide⟩, some ⟨15, 1_500_00, by decide⟩) := by decide

/-- Claiming one pool holds both spouses' shares fails. -/
example : (run bought).map (fun (b, _) => (b.records .pooled .ada).get (.pool .index))
    ≠ some (some ⟨30, 3_300_00, by decide⟩) := by decide

/-! ## Under a pool, which block a sale takes does not change the gain

Ada can sell 5 shares at $110.00 two ways: all of them out of her own
account, or her part of a sale of the whole joint block. -/

/-- Her own 5 shares, for $550.00. -/
def sellOwn : Books.Op Country Person Acct Fund := .sell .adaOwn 0 5 550_00 fun _ => 550_00

/-- The joint block's 20, for $2,200.00: Ada's 5 and Ben's 15, and her part of
the proceeds $550.00. -/
def sellJoint : Books.Op Country Person Acct Fund := .sell .joint 0 20 2_200_00 fun _ => 2_200_00

def gain (sale : Books.Op Country Person Acct Fund) (j : Country) (member : Person) : Option ℤ :=
  (run (bought ++ [sale])).map fun (_, changes) => (changes j member).gain

/-- Pooled, either way she gives up 5 of her pool's 15 shares, $600.00 of its
$1,800.00, and realizes a $50.00 loss (`sell_pooled`). Keyed by lot, the same
sale realizes a $100.00 loss out of her own lot and a $50.00 gain out of the
joint one. -/
example : gain sellOwn .pooled .ada = some (-50_00) ∧ gain sellJoint .pooled .ada = some (-50_00) ∧
    gain sellOwn .byLot .ada = some (-100_00) ∧ gain sellJoint .byLot .ada = some 50_00 := by decide

/-- Claiming the pooled country's gain depends on the lot fails. -/
example : gain sellOwn .pooled .ada ≠ gain sellOwn .byLot .ada := by decide

/-- Ben's part of the joint sale is his own: $1,650.00 less his $1,500.00. -/
example : gain sellJoint .pooled .ben = some 150_00 ∧ gain sellJoint .byLot .ben = some 150_00 := by decide

/-! ## A split leaves a pool as it was -/

/-- 8 of the joint block's shares split off into a block of their own, Ada's 2
and Ben's 6. Keyed by lot, each record moves their cost with them: Ada's
$200.00 of her $500.00. Pooled, nothing a record holds changes
(`split_pooled`). -/
example : (run (bought ++ [.split .joint 0 8])).map (fun (b, _) =>
      ((b.records .byLot .ada).get (.lot .joint 0), (b.records .byLot .ada).get (.lot .joint 1),
        (b.records .pooled .ada).get (.pool .index)))
    = some (some ⟨3, 300_00, by decide⟩, some ⟨2, 200_00, by decide⟩, some ⟨15, 1_800_00, by decide⟩) := by
  decide

/-! ## A death

Ada dies, and her shares pass to Ben. In the country keyed by lot her shares
are given their value, $120.00 a share, as they pass, a step-up; in the
pooling country they pass at their cost, as a spousal rollover. Either way
Ben's record takes them in. -/

/-- Ben, alone. -/
def ben : Ownership Person := .sole .ben

/-- `shares` given their value `value`, stepped up (`realized` false) or
realized, in the country keyed by lot only. -/
def byLotOnly (shares value : ℕ) (realized : Bool) (some : 0 < shares) : Country → Option Valued
  | .byLot => Option.some ⟨shares, value, realized, some⟩
  | .pooled => none

def adaDies : List (Books.Op Country Person Acct Fund) :=
  [.pass .joint 0 .ada ben (byLotOnly 5 600_00 false (by decide)),
   .pass .adaOwn 0 .ada ben (byLotOnly 10 1_200_00 false (by decide))]

/-- Ben holds every share, and Ada none. -/
example : (run (bought ++ adaDies)).map (fun (b, _) => (b.holdings.lots .joint).map (·.map (·.owners.owners)))
      = some [some [(.ben, 20)]] ∧
    (run (bought ++ adaDies)).map (fun (b, _) => (b.holdings.lots .adaOwn).map (·.map (·.owners.owners)))
      = some [some [(.ben, 10)]] := by decide

/-- Keyed by lot, Ben's joint lot is his $1,500.00 and Ada's 5 shares at their
$600.00 value; Ada's own lot is his at its $1,200.00 value. Stepped up:
$100.00 and −$100.00. -/
example : (run (bought ++ adaDies)).map (fun (b, changes) =>
      ((b.records .byLot .ben).get (.lot .joint 0), (b.records .byLot .ben).get (.lot .adaOwn 0),
        (changes .byLot .ada).stepped))
    = some (some ⟨20, 2_100_00, by decide⟩, some ⟨10, 1_200_00, by decide⟩, 100_00 - 100_00) := by decide

/-- Pooled, Ada's pool rolls into Ben's at its cost: his 15 for $1,500.00 and
her 15 for $1,800.00 make 30 for $3,300.00. Her record is empty. -/
example : (run (bought ++ adaDies)).map (fun (b, _) =>
      ((b.records .pooled .ben).get (.pool .index), (b.records .pooled .ada).get (.pool .index)))
    = some (some ⟨30, 3_300_00, by decide⟩, none) := by decide

/-- Claiming the pooling country steps her shares up fails. -/
example : (run (bought ++ adaDies)).map (fun (b, _) => (b.records .pooled .ben).get (.pool .index))
    ≠ some (some ⟨30, 3_300_00 + 300_00, by decide⟩) := by decide

/-! ### A pool reached in part

Were her own account to pass to Cy, and the pooling country deem its 10
shares sold at their value, $1,500.00, while the joint account still rolled
over to Ben: Ada's pool is 15 shares for $1,800.00, $120.00 each. Her 5 in
the joint account leave it at $600.00 and go to Ben at that cost; her 10 in
her own leave it at $1,200.00 and go to Cy at their value, $1,500.00, and
she realizes $300.00. Giving her pool's 10 their value first, and then
passing its shares at its average, would give Ben $700.00 and Cy $1,400.00. -/

def poolInPart : List (Books.Op Country Person Acct Fund) :=
  [.pass .joint 0 .ada ben fun _ => none,
   .pass .adaOwn 0 .ada (.sole .cy) fun
     | .pooled => some ⟨10, 1_500_00, true, by decide⟩
     | .byLot => none]

example : (run (bought ++ poolInPart)).map (fun (b, changes) =>
      ((b.records .pooled .ben).get (.pool .index), (b.records .pooled .cy).get (.pool .index),
        (changes .pooled .ada).gain))
    = some (some ⟨20, 2_100_00, by decide⟩, some ⟨10, 1_500_00, by decide⟩, 300_00) := by decide

example : (run (bought ++ poolInPart)).map (fun (b, _) =>
      ((b.records .pooled .ben).get (.pool .index), (b.records .pooled .cy).get (.pool .index)))
    ≠ some (some ⟨20, 2_200_00, by decide⟩, some ⟨10, 1_400_00, by decide⟩) := by decide

/-! ## What is refused -/

/-- A sale of more shares than the block holds, a purchase beyond the cash, and
a step-up of shares Ada does not hold are refused. -/
example : (run (bought ++ [.sell .joint 0 21 0 fun _ => 0])).isNone ∧
    (run [.acquire .adaOwn .index (Date.mk 2026 3 2) 1 2_000_01 (both 2_000_01)]).isNone ∧
    (run (bought ++ [.stepUp .byLot .ada (.lot .joint 0) 6 0])).isNone := by decide

end Merrillfront.BooksExamples
