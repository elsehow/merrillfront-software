module

public import Merrillfront.Simulator.Register.HoldingPeriod
public import Merrillfront.Law.US
public import Merrillfront.Law.Canada
public import Merrillfront.Core.Cast

/-!
# Wash sales and superficial losses on the books

The official examples of wash sales, run on the household's books with each
country's register beside them: every numeric example of Treas. Reg.
§1.1091-1(h) and §1.1091-2(a), Pub. 550 (2025), "Wash Sales", and Rev. Rul.
2008-5, each citing its source and paragraph, with the official numbers.
Where an example leaves out a number the books need, the number is invented
and says so; where it needs something not modelled, what is left out is said.
Then Canada's rules on invented trades, checked against the statute text and
T4037's words, each taxpayer's loss matched on its own; and what each country
taxes of the gains each member's record keeps. Each `example` is a claim Lean
checks when the file builds.

Amounts are in cents, with the cents after the last `_`. Each trade is dated;
before each trade the books settle on its date, and at the end on a closing
date. One country keeps the books in each run.
-/

@[expose] public section

namespace Merrillfront.RegisterExamples

open Merrillfront Merrillfront.Law Merrillfront.Books Merrillfront.Cast

/-! ## One taxpayer, for the official examples -/

inductive Acct where
  | taxable
  | ira
deriving DecidableEq, Repr

instance : Fintype Acct where
  elems := {.taxable, .ira}
  complete account := by cases account <;> decide

inductive Stock where
  | m
  | x
  | y
deriving DecidableEq, Repr

def wrapperOf : Acct → Wrapper
  | .taxable => .ordinary
  | .ira => .ira

/-- No stock is substantially identical to another; the taxpayer's own
acquisitions count, in either account (Rev. Rul. 2008-5). -/
def one : Unit → Matching (Holder Unit Acct Stock) Stock := fun _ => .ofSpouses (fun _ _ => false) (fun _ => none)

/-- A treatment's rules, assumed as the law of any tax year. -/
def rules {Person R : Type} (t : TaxTreatment 2026 Person Wrapper Status R) (year : TaxYear) :
    TaxTreatment year Person Wrapper Status R :=
  t.assume year "the statute as supplied"

/-- The books before the first trade, kept by the US: $100,000 in each
account, held by the one taxpayer. -/
def opening : Books Unit Unit Acct Stock Wrapper :=
  .opening wrapperOf (fun _ => .inCommon (.sole ())) (fun _ => 100_000_00) (fun _ => US.pools)

/-- A purchase: paid for, at its cost. -/
def buy (account : Acct) (stock : Stock) (shares cost : ℕ) : Trade Unit Acct Stock :=
  .acquire account stock shares cost fun _ => cost

/-- One invented position purchased on leap day and sold at a $25 loss. -/
def leapDaySale (date : Date) (period : Option US.HoldingPeriod) :
    Option (List US.GainCharacter × ℤ × ℤ) :=
  let acquired := Date.mk 2024 2 29
  (opening.make .empty (fun _ => rules US.y2026 acquired.taxYear) acquired (buy .taxable .x 10 100_00)).bind
    fun (b, r, _) =>
      (b.makeWithHolding r (fun _ => rules US.y2026 date.taxYear) date (.sell .taxable 0 10 75_00 (fun _ => 75_00)) () () period).map
        fun (_, gains) => (gains.map (·.character), US.CapitalRealization.net .shortTerm gains,
          US.CapitalRealization.net .longTerm gains)

example :
    let ordinary := some (US.HoldingPeriod.purchased (Date.mk 2024 2 29))
    leapDaySale (Date.mk 2025 2 28) ordinary = some ([.shortTerm], -25_00, 0) ∧
    leapDaySale (Date.mk 2025 3 1) ordinary = some ([.longTerm], 0, -25_00) ∧
    leapDaySale (Date.mk 2025 3 1) none = none ∧
    leapDaySale (Date.mk 2025 3 1) (some (.purchased (Date.mk 2024 2 28))) = none := by decide

example :
    let inherited := (US.HoldingPeriod.purchased (Date.mk 2024 2 29)).inherit (Date.mk 2024 3 1)
    let tacked := (US.HoldingPeriod.purchased (Date.mk 2024 1 1)).replacement (Date.mk 2024 1 27) (Date.mk 2024 2 29)
    leapDaySale (Date.mk 2024 3 2) inherited = some ([.longTerm], 0, -25_00) ∧
    leapDaySale (Date.mk 2025 2 4) tacked = some ([.longTerm], 0, -25_00) := by decide

/-- Run dated trades under the US's rules, then settle on `close`. Gives the
books, the register and every operation run. -/
def us (trades : List (Date × Trade Unit Acct Stock)) (close : Date) :=
  (runTrades (fun _ => US.y2026) one trades opening .empty).bind fun (b, r, ops) =>
    (settleAll one close [()] b r).map fun (b', r', more) => (b', r', ops ++ more)

/-- What the taxpayer's record reports over the run: the gain realized, with
every matched loss realized back, and the loss denied. -/
def report (ran : Option (Books Unit Unit Acct Stock Wrapper × Register Unit Unit Acct Stock Wrapper ×
    List (Books.Op Unit Unit Acct Stock))) : Option (ℤ × ℕ) :=
  ran.bind fun (_, _, ops) => (opening.run ops).map fun (_, changes) => ((changes () ()).gain, (changes () ()).denied)

/-- The taxpayer's cost of each lot of an account, in slot order. -/
def lots (ran : Option (Books Unit Unit Acct Stock Wrapper × Register Unit Unit Acct Stock Wrapper ×
    List (Books.Op Unit Unit Acct Stock))) (account : Acct) : Option (List (Option Lot)) :=
  ran.map fun (b, _, _) => (List.range (b.holdings.lots account).length).map fun slot =>
    (b.records () ()).get (.lot account slot)

/-- What each match deferred, and into which lot, or denied. -/
def deferredIn (ran : Option (Books Unit Unit Acct Stock Wrapper × Register Unit Unit Acct Stock Wrapper ×
    List (Books.Op Unit Unit Acct Stock))) : Option (List (Option (Key Acct Stock) × ℕ)) :=
  ran.map fun (_, _, ops) => ops.filterMap fun
    | .defer _ _ _ key amount => some (some key, amount)
    | .deny _ _ amount => some (none, amount)
    | _ => none

/-! ## Treas. Reg. §1.1091-1(h) -/

/-- Example 1: 100 shares of M bought on December 1, 1954 for $10,000, 100 more
on December 15 for $9,000, and the first 100 sold on January 3, 1955 for
$9,000. -/
def reg1 : List (Date × Trade Unit Acct Stock) :=
  [(Date.mk 1954 12 1, buy .taxable .m 100 10_000_00), (Date.mk 1954 12 15, buy .taxable .m 100 9_000_00),
   (Date.mk 1955 1 3, .sell .taxable 0 100 9_000_00 (fun _ => 9_000_00))]

/-- "no loss from the sale is allowable as a deduction": the $1,000 loss goes
into the shares of December 15, $9,000 + $1,000 (§1091(d)), and nothing is
realized. -/
example : deferredIn (us reg1 (Date.mk 1955 1 4)) = some [(some (.lot .taxable 1), 1_000_00)] ∧
    report (us reg1 (Date.mk 1955 1 4)) = some (0, 0) ∧
    lots (us reg1 (Date.mk 1955 1 4)) .taxable = some [none, some ⟨100, 10_000_00, by decide⟩] := by
  decide

/-- Example 2: 100 shares bought on September 21, 1954 for $5,000; 50 on
December 21 for $2,750 and 25 on December 27 for $1,125; the first 100 sold on
January 3, 1955 for $4,000. -/
def reg2 : List (Date × Trade Unit Acct Stock) :=
  [(Date.mk 1954 9 21, buy .taxable .m 100 5_000_00), (Date.mk 1954 12 21, buy .taxable .m 50 2_750_00),
   (Date.mk 1954 12 27, buy .taxable .m 25 1_125_00), (Date.mk 1955 1 3, .sell .taxable 0 100 4_000_00 (fun _ => 4_000_00))]

/-- "the loss on the sale of 75 of the shares ($3,750−$3,000, or $750) is not
allowable", $500 to the 50 shares and $250 to the 25 (§1.1091-1(c)); "The loss
on the sale of the remaining 25 shares ... $250 is deductible". The bases are
"$2,500 ... + $750 ..., or $3,250" and "$1,250 + $125, or $1,375". -/
example : deferredIn (us reg2 (Date.mk 1955 1 4)) = some [(some (.lot .taxable 1), 500_00), (some (.lot .taxable 2), 250_00)] ∧
    report (us reg2 (Date.mk 1955 1 4)) = some (-250_00, 0) ∧
    lots (us reg2 (Date.mk 1955 1 4)) .taxable
      = some [none, some ⟨50, 3_250_00, by decide⟩, some ⟨25, 1_375_00, by decide⟩] := by
  decide

/-- Claiming the whole $1,000 is disallowed fails. -/
example : report (us reg2 (Date.mk 1955 1 4)) ≠ some (0, 0) := by decide

/-- Example 3: 100 shares bought on September 15, 1954 for $5,000 and sold on
February 1, 1956 for $4,000; 50 bought on each of February 15 to 18, 1956, for
$2,000. -/
def reg3 : List (Date × Trade Unit Acct Stock) :=
  [(Date.mk 1954 9 15, buy .taxable .m 100 5_000_00), (Date.mk 1956 2 1, .sell .taxable 0 100 4_000_00 (fun _ => 4_000_00)),
   (Date.mk 1956 2 15, buy .taxable .m 50 2_000_00), (Date.mk 1956 2 16, buy .taxable .m 50 2_000_00),
   (Date.mk 1956 2 17, buy .taxable .m 50 2_000_00), (Date.mk 1956 2 18, buy .taxable .m 50 2_000_00)]

/-- "the 50 shares purchased on February 15, 1956, and the 50 shares purchased on
February 16, 1956" replace them (§1.1091-1(d)): $500 each, and the shares of
February 17 and 18 keep their cost. -/
example : report (us reg3 (Date.mk 1956 2 19)) = some (0, 0) ∧
    lots (us reg3 (Date.mk 1956 2 19)) .taxable
      = some [none, some ⟨50, 2_500_00, by decide⟩, some ⟨50, 2_500_00, by decide⟩,
          some ⟨50, 2_000_00, by decide⟩, some ⟨50, 2_000_00, by decide⟩] := by
  decide

/-- §1223(3): on February 15, 1956 the shares bought that day have been held the
504 days of the shares sold. -/
example : US.heldDays (Date.mk 1954 9 15) (Date.mk 1956 2 1) (Date.mk 1956 2 15) (Date.mk 1956 2 15) = 504 := by
  decide

/-! ## Treas. Reg. §1.1091-2(a)

A share bought "in 1935" for $100 (July 1 taken), sold on January 15, 1955 for
$80, and a new share bought on February 1, 1955. -/

def reg2a (stock : Stock) (price : ℕ) : List (Date × Trade Unit Acct Stock) :=
  [(Date.mk 1935 7 1, buy .taxable stock 1 100_00), (Date.mk 1955 1 15, .sell .taxable 0 1 80_00 (fun _ => 80_00)),
   (Date.mk 1955 2 1, buy .taxable stock 1 price)]

/-- Example 1: bought again for $90, "The basis of the new share is $110".
Example 2: bought again for $70, "The basis of the new share is $90". -/
example : lots (us (reg2a .x 90_00) (Date.mk 1955 2 2)) .taxable = some [none, some ⟨1, 110_00, by decide⟩] ∧
    lots (us (reg2a .y 70_00) (Date.mk 1955 2 2)) .taxable = some [none, some ⟨1, 90_00, by decide⟩] ∧
    report (us (reg2a .x 90_00) (Date.mk 1955 2 2)) = some (0, 0) := by
  decide

/-! ## Pub. 550 (2025), "Wash Sales" -/

/-- Example 1: 100 shares of X bought for $1,000 (January 2, 2025, taken), sold
for $750 (March 3) and 100 bought again for $800 (March 24): "you cannot deduct
your loss of $250 ... your basis in the new stock ... is $1,050." -/
example : lots (us [(Date.mk 2025 1 2, buy .taxable .x 100 1_000_00), (Date.mk 2025 3 3, .sell .taxable 0 100 750_00 (fun _ => 750_00)),
      (Date.mk 2025 3 24, buy .taxable .x 100 800_00)] (Date.mk 2025 3 25)) .taxable
    = some [none, some ⟨100, 1_050_00, by decide⟩] := by
  decide

/-- Example 2: shares received as a bonus award, their value included in pay,
sold at a loss, and another award within 30 days: "you cannot deduct your loss
on the sale". Invented numbers: an award worth $1,000, sold for $800, and one
worth $800 two weeks later, each received, not paid for. -/
example : report (us [(Date.mk 2025 1 2, .acquire .taxable .x 10 0 fun _ => 1_000_00),
      (Date.mk 2025 3 3, .sell .taxable 0 10 800_00 (fun _ => 800_00)), (Date.mk 2025 3 17, .acquire .taxable .x 10 0 fun _ => 800_00)]
      (Date.mk 2025 3 18)) = some (0, 0) := by
  decide

/-- "More or less stock bought than sold", Example 1, the regulation's
Example 2 in 2024 and 2025: $750 of the loss on 75 shares disallowed, $250
deductible, the new bases $3,250 and $1,375. -/
example : report (us [(Date.mk 2024 9 20, buy .taxable .m 100 5_000_00), (Date.mk 2024 12 13, buy .taxable .m 50 2_750_00),
      (Date.mk 2024 12 20, buy .taxable .m 25 1_125_00), (Date.mk 2025 1 3, .sell .taxable 0 100 4_000_00 (fun _ => 4_000_00))]
      (Date.mk 2025 1 4)) = some (-250_00, 0) := by
  decide

/-- Example 2: 100 shares sold on January 29, 2025 at a $1,000 loss (bought for
$5,000, sold for $4,000, taken) and 50 bought on each of February 3 to 6 ($2,000
each, taken): half the loss to the shares of February 3, half to those of
February 4. -/
example : deferredIn (us [(Date.mk 2024 9 16, buy .taxable .m 100 5_000_00), (Date.mk 2025 1 29, .sell .taxable 0 100 4_000_00 (fun _ => 4_000_00)),
      (Date.mk 2025 2 3, buy .taxable .m 50 2_000_00), (Date.mk 2025 2 4, buy .taxable .m 50 2_000_00),
      (Date.mk 2025 2 5, buy .taxable .m 50 2_000_00), (Date.mk 2025 2 6, buy .taxable .m 50 2_000_00)]
      (Date.mk 2025 2 7)) = some [(some (.lot .taxable 1), 500_00), (some (.lot .taxable 2), 500_00)] := by
  decide

/-- "Loss and gain on same day": three blocks of 100 shares of X bought in 2019 at
$158, $100 and $95 a share (March 1, June 3, September 3, taken), all 300 sold
on December 27, 2024 at $125, and 250 identical shares bought on January 10,
2025 ($125 a share, taken). The $3,300 loss on the first block is disallowed,
and the gains of $2,500 and $3,000 on the others are realized. The loss goes
to the whole new lot of 250, not to 100 of its shares (`Simulator/README.md`). -/
example : report (us [(Date.mk 2019 3 1, buy .taxable .x 100 15_800_00), (Date.mk 2019 6 3, buy .taxable .x 100 10_000_00),
      (Date.mk 2019 9 3, buy .taxable .x 100 9_500_00), (Date.mk 2024 12 27, .sell .taxable 0 100 12_500_00 (fun _ => 12_500_00)),
      (Date.mk 2024 12 27, .sell .taxable 1 100 12_500_00 (fun _ => 12_500_00)), (Date.mk 2024 12 27, .sell .taxable 2 100 12_500_00 (fun _ => 12_500_00)),
      (Date.mk 2025 1 10, buy .taxable .x 250 31_250_00)] (Date.mk 2025 1 11)) = some (2_500_00 + 3_000_00, 0) := by
  decide

/-- "Short sales": 100 shares bought on June 4 for $1,000, sold short on October
15 for $750, deemed the date of the sale (§1.1091-1(g)), and 100 bought on
October 16 for $750: "You cannot deduct the $250 loss". The year, 2025, is
taken; the short sale itself is not modelled. -/
example : report (us [(Date.mk 2025 6 4, buy .taxable .x 100 1_000_00), (Date.mk 2025 10 15, .sell .taxable 0 100 750_00 (fun _ => 750_00)),
      (Date.mk 2025 10 16, buy .taxable .x 100 750_00)] (Date.mk 2025 10 17)) = some (0, 0) := by
  decide

/-! ## Rev. Rul. 2008-5 -/

/-- A holds 100 shares of X at a basis of $1,000 (bought January 2, 2007,
taken), sells them on December 20, 2007 for $600, and A's IRA buys 100 on
December 21 (for $600, taken). -/
def revRul (account : Acct) : List (Date × Trade Unit Acct Stock) :=
  [(Date.mk 2007 1 2, buy .taxable .x 100 1_000_00), (Date.mk 2007 12 20, .sell .taxable 0 100 600_00 (fun _ => 600_00)),
   (Date.mk 2007 12 21, buy account .x 100 600_00)]

/-- "The loss ... is disallowed under § 1091. A's basis in the individual
retirement account ... is not increased": the $400 is denied. Bought in the
taxable account instead, it is deferred, and the new shares' basis is
$1,000. -/
example : report (us (revRul .ira) (Date.mk 2007 12 22)) = some (0, 400_00) ∧
    lots (us (revRul .ira) (Date.mk 2007 12 22)) .ira = some [some ⟨100, 600_00, by decide⟩] ∧
    lots (us (revRul .taxable) (Date.mk 2007 12 22)) .taxable = some [none, some ⟨100, 1_000_00, by decide⟩] := by
  decide

/-- Claiming the IRA's basis takes the $400 fails. -/
example : lots (us (revRul .ira) (Date.mk 2007 12 22)) .ira ≠ some [some ⟨100, 1_000_00, by decide⟩] := by decide

/-- The record: the $400 loss realized on December 20 in the taxable account,
and, denied, realized back there on the same date, so the US taxes nothing of
it for 2007; with no replacement it takes $400 off. -/
example : (us (revRul .ira) (Date.mk 2007 12 22)).map (fun (_, r, _) => r.realized () ())
      = some [⟨Date.mk 2007 12 20, .taxable, -400_00⟩, ⟨Date.mk 2007 12 20, .taxable, 400_00⟩] ∧
    (us (revRul .ira) (Date.mk 2007 12 22)).map (fun (_, r, _) => (rules (US.y2026 (Person := Unit)) 2007).taxed wrapperOf (r.realized () ()))
      = some 0 ∧
    (us ((revRul .ira).take 2) (Date.mk 2007 12 22)).map
        (fun (_, r, _) => (rules (US.y2026 (Person := Unit)) 2007).taxed wrapperOf (r.realized () ())) = some (-400_00) := by
  decide

/-! ## The order of matching, and what is refused -/

/-- Two losses, of March 2 and March 9, 2026, and one purchase of 10 shares on
March 16: the earlier loss takes all of it (§1.1091-1(b), (e)), and the later
is deducted. -/
example : report (us [(Date.mk 2026 1 5, buy .taxable .m 10 1_000_00), (Date.mk 2026 1 6, buy .taxable .m 10 1_000_00),
      (Date.mk 2026 3 2, .sell .taxable 0 10 800_00 (fun _ => 800_00)), (Date.mk 2026 3 9, .sell .taxable 1 10 700_00 (fun _ => 700_00)),
      (Date.mk 2026 3 16, buy .taxable .m 10 700_00)] (Date.mk 2026 3 17)) = some (-300_00, 0) := by
  decide

/-- The rest of the sold shares' own purchase replaces them: 4 of 10 sold at a
loss, and the other 6 still held replace all 4. -/
example : deferredIn (us [(Date.mk 2026 3 2, buy .taxable .m 10 1_000_00), (Date.mk 2026 3 9, .sell .taxable 0 4 300_00 (fun _ => 300_00))]
    (Date.mk 2026 3 10)) = some [(some (.lot .taxable 0), 100_00)] := by
  decide

/-- A loss inside an account the US shelters is none the rules disallow; 31 days
after the sale is outside the period. -/
example : deferredIn (us [(Date.mk 2026 1 5, buy .ira .x 100 1_000_00), (Date.mk 2026 3 2, .sell .ira 0 100 600_00 (fun _ => 600_00)),
      (Date.mk 2026 3 3, buy .taxable .x 100 600_00)] (Date.mk 2026 3 4)) = some [] ∧
    deferredIn (us [(Date.mk 2026 1 5, buy .taxable .m 10 1_000_00), (Date.mk 2026 3 2, .sell .taxable 0 10 800_00 (fun _ => 800_00)),
      (Date.mk 2026 4 2, buy .taxable .m 10 800_00)] (Date.mk 2026 4 3)) = some [] := by
  decide

/-- A sale out of an empty slot, or of more shares than it holds, is refused. -/
example : (runTrades (fun _ => US.y2026) one [(Date.mk 2026 3 2, .sell .taxable 0 1 1 (fun _ => 1))] opening .empty).isNone ∧
    (runTrades (fun _ => US.y2026) one [(Date.mk 2026 1 5, buy .taxable .m 10 1_000_00),
      (Date.mk 2026 3 2, .sell .taxable 0 11 1 (fun _ => 1))] opening .empty).isNone := by
  decide

/-- A loss is decided under the law of its sale's tax year: were 2027's law to
match nothing, a loss of December 21, 2026 replaced on January 4, 2027 is
still matched under 2026's rules, which it carries. -/
def matchesNothing : TaxTreatment 2027 Unit Wrapper Status US.Rates := { rules US.y2026 2027 with replacing := ⟨0, false⟩ }

example : ((runTrades (fun _ => US.y2026) one [(Date.mk 2026 1 5, buy .taxable .m 10 1_000_00),
      (Date.mk 2026 12 21, .sell .taxable 0 10 800_00 (fun _ => 800_00))] opening .empty).bind fun (b, r, _) =>
      (runTrades (fun _ => matchesNothing) one [(Date.mk 2027 1 4, buy .taxable .m 10 800_00)] b r).bind
        fun (b, r, _) => (settleAll one (Date.mk 2027 1 5) [()] b r).map fun (b, _, _) => (b.records () ()).get (.lot .taxable 1))
    = some (some ⟨10, 1_000_00, by decide⟩) := by
  decide

/-! ## A household, each taxpayer's loss their own

Invented, of the cast (`Core/Cast.lean`): Ada and Ben, spouses, and their
adult child Cy, each with an ordinary account of their own, and Ada with a
TFSA. Ada and Ben are affiliated, as each other's spouse (s. 251.1(1)(a);
Pub. 550, a spouse); Cy is affiliated with neither. Each country is run on its own books, with its own pools. -/

inductive Account where
  | ada
  | ben
  | cy
  | adaTfsa
deriving DecidableEq, Repr

instance : Fintype Account where
  elems := {.ada, .ben, .cy, .adaTfsa}
  complete account := by cases account <;> decide

def ownerOf : Account → Person
  | .ada | .adaTfsa => .ada
  | .ben => .ben
  | .cy => .cy

def wrapper : Account → Wrapper
  | .adaTfsa => .tfsa
  | _ => .ordinary

def household : Unit → Matching (Holder Person Account Stock) Stock :=
  fun _ => .ofSpouses (fun _ _ => false) Cast.spouse

def start {R : Type} (t : TaxTreatment 2026 Person Wrapper Status R) : Books Unit Person Account Stock Wrapper :=
  .opening wrapper (fun account => .inCommon (.sole (ownerOf account))) (fun _ => 10_000_00) (fun _ => t.pools)

def under {R : Type} (t : TaxTreatment 2026 Person Wrapper Status R) (trades : List (Date × Trade Unit Account Stock)) (close : Date) :=
  (runTrades (fun _ => t) household trades (start t) .empty).bind fun (b, r, ops) =>
    (settleAll household close [()] b r).map fun (b', r', more) => (b', r', ops ++ more)

/-- Ada buys 20 shares of M on January 5, 2026 for $1,300 and sells them on
March 2 for $800, a loss of $500; then `account` buys 20 on March 16 for
$800. -/
def replacedIn (account : Account) : List (Date × Trade Unit Account Stock) :=
  [(Date.mk 2026 1 5, .acquire .ada .m 20 1_300_00 fun _ => 1_300_00), (Date.mk 2026 3 2, .sell .ada 0 20 800_00 (fun _ => 800_00)),
   (Date.mk 2026 3 16, .acquire account .m 20 800_00 fun _ => 800_00)]

/-- What `member`'s record in the run holds under `key`. -/
def held {R : Type} (t : TaxTreatment 2026 Person Wrapper Status R) (trades : List (Date × Trade Unit Account Stock)) (close : Date)
    (member : Person) (key : Key Account Stock) : Option (Option Lot) :=
  (under t trades close).map fun (b, _, _) => (b.records () member).get key

/-- s. 54(a), (b), 40(2)(g)(i), 53(1)(f): Ada buys back and still owns the
shares when the period ends; on April 2 the loss is superficial, nil, and
added to her pool's cost: $800 + $500. Settled on April 1, the period's last
day, nothing is decided yet. -/
example : held Canada.y2026 (replacedIn .ada) (Date.mk 2026 4 2) .ada (.pool .m) = some (some ⟨20, 1_300_00, by decide⟩) ∧
    held Canada.y2026 (replacedIn .ada) (Date.mk 2026 4 1) .ada (.pool .m) = some (some ⟨20, 800_00, by decide⟩) := by
  decide

/-- s. 54(b): sold again on April 1, the shares are not owned at the end of the
period, and the loss is not superficial; the US has already deferred it. -/
def resold : List (Date × Trade Unit Account Stock) := replacedIn .ada ++ [(Date.mk 2026 4 1, .sell .ada 1 20 900_00 (fun _ => 900_00))]

example : (under Canada.y2026 resold (Date.mk 2026 4 2)).map (fun (_, r, _) => r.realized () .ada)
      = some [⟨Date.mk 2026 3 2, .ada, -500_00⟩, ⟨Date.mk 2026 4 1, .ada, 100_00⟩] ∧
    (under US.y2026 resold (Date.mk 2026 4 2)).map (fun (_, r, _) => r.realized () .ada)
      = some [⟨Date.mk 2026 3 2, .ada, -500_00⟩, ⟨Date.mk 2026 3 2, .ada, 500_00⟩, ⟨Date.mk 2026 4 1, .ada, -400_00⟩] := by
  decide

/-- s. 53(1)(f), "a superficial loss of any taxpayer": Ben, Ada's spouse, buys
back, and his pool takes her loss; T4037: "if you are the person who acquires
the substituted property". Ada's record realizes it back. -/
example : held Canada.y2026 (replacedIn .ben) (Date.mk 2026 4 2) .ben (.pool .m) = some (some ⟨20, 1_300_00, by decide⟩) ∧
    (under Canada.y2026 (replacedIn .ben) (Date.mk 2026 4 2)).map (fun (_, r, _) => r.realized () .ada)
      = some [⟨Date.mk 2026 3 2, .ada, -500_00⟩, ⟨Date.mk 2026 3 2, .ada, 500_00⟩] := by
  decide

/-- Cy, their child, buys instead: not affiliated, so the loss is Ada's to
deduct, in Canada and in the US. -/
example : held Canada.y2026 (replacedIn .cy) (Date.mk 2026 4 2) .cy (.pool .m) = some (some ⟨20, 800_00, by decide⟩) ∧
    held US.y2026 (replacedIn .cy) (Date.mk 2026 4 2) .cy (.lot .cy 0) = some (some ⟨20, 800_00, by decide⟩) := by
  decide

/-- Ada's TFSA buys back: Canada shelters it, so the loss is denied
(40(2)(g)(i)); the US does not, and defers it into the TFSA's shares. -/
example : (under Canada.y2026 (replacedIn .adaTfsa) (Date.mk 2026 4 2)).bind
      (fun (_, _, ops) => ((start Canada.y2026).run ops).map fun (_, c) => ((c () .ada).gain, (c () .ada).denied))
      = some (0, 500_00) ∧
    held US.y2026 (replacedIn .adaTfsa) (Date.mk 2026 4 2) .ada (.lot .adaTfsa 0) = some (some ⟨20, 1_300_00, by decide⟩) := by
  decide

/-- A loss inside Ada's TFSA is none Canada allows or disallows: bought back in
her own account, her pool keeps its cost; the US defers it. -/
def outOfTfsa : List (Date × Trade Unit Account Stock) :=
  [(Date.mk 2026 1 5, .acquire .adaTfsa .m 20 1_300_00 fun _ => 1_300_00), (Date.mk 2026 3 2, .sell .adaTfsa 0 20 800_00 (fun _ => 800_00)),
   (Date.mk 2026 3 16, .acquire .ada .m 20 800_00 fun _ => 800_00)]

example : held Canada.y2026 outOfTfsa (Date.mk 2026 4 2) .ada (.pool .m) = some (some ⟨20, 800_00, by decide⟩) ∧
    held US.y2026 outOfTfsa (Date.mk 2026 4 2) .ada (.lot .ada 0) = some (some ⟨20, 1_300_00, by decide⟩) := by
  decide

/-- Fewer bought than sold: 5 of the 20. Both countries match 5 shares, $125 of
the $500. -/
def fewer : List (Date × Trade Unit Account Stock) :=
  [(Date.mk 2026 1 5, .acquire .ada .m 20 1_300_00 fun _ => 1_300_00), (Date.mk 2026 3 2, .sell .ada 0 20 800_00 (fun _ => 800_00)),
   (Date.mk 2026 3 16, .acquire .ada .m 5 200_00 fun _ => 200_00)]

example : held Canada.y2026 fewer (Date.mk 2026 4 2) .ada (.pool .m) = some (some ⟨5, 325_00, by decide⟩) ∧
    held US.y2026 fewer (Date.mk 2026 4 2) .ada (.lot .ada 1) = some (some ⟨5, 325_00, by decide⟩) := by
  decide

/-! ## What each country taxes as it arises

Invented: one taxpayer, a US citizen resident in Canada, with an ordinary
account, an RRSP, a TFSA and a 529 plan. Each country taxes, for a year, the
gains the taxpayer's record keeps on dates in that year in the accounts it
does not shelter (`TaxTreatment.taxed`). -/

namespace Taxed

inductive Acct where
  | taxable
  | rrsp
  | tfsa
  | plan529
deriving DecidableEq, Repr

instance : Fintype Acct where
  elems := {.taxable, .rrsp, .tfsa, .plan529}
  complete account := by cases account <;> decide

def wrapperOf : Acct → Wrapper
  | .taxable => .ordinary
  | .rrsp => .rrsp
  | .tfsa => .tfsa
  | .plan529 => .plan529

def one : Unit → Matching (Holder Unit Acct Stock) Stock := fun _ => .ofSpouses (fun _ _ => false) (fun _ => none)

def start {R : Type} (t : TaxTreatment 2026 Unit Wrapper Status R) : Books Unit Unit Acct Stock Wrapper :=
  .opening wrapperOf (fun _ => .inCommon (.sole ())) (fun _ => 10_000_00) (fun _ => t.pools)

/-- The gains the taxpayer's record keeps, run under a country's rules and
settled on `close`. -/
def record {R : Type} (t : TaxTreatment 2026 Unit Wrapper Status R) (trades : List (Date × Trade Unit Acct Stock)) (close : Date) :
    Option (List (Realized Acct)) :=
  (runTrades (fun _ => t) one trades (start t) .empty).bind fun (b, r, _) =>
    (settleAll one close [()] b r).map fun (_, r, _) => r.realized () ()

def taxedIn {R : Type} (t : TaxTreatment 2026 Unit Wrapper Status R) (year : TaxYear) (trades : List (Date × Trade Unit Acct Stock)) :
    Option ℤ :=
  (record t trades (Date.mk 2027 2 1)).map ((rules t year).taxed wrapperOf)

/-- 10 shares of M bought in `account` on January 5, 2026 for $1,000 and sold
on `sold` for $1,400: a $400 gain. -/
def sale (account : Acct) (sold : Date) : List (Date × Trade Unit Acct Stock) :=
  [(Date.mk 2026 1 5, .acquire account .m 10 1_000_00 fun _ => 1_000_00), (sold, .sell account 0 10 1_400_00 (fun _ => 1_400_00))]

/-- A TFSA: the US taxes the gain, Canada does not. An RRSP: neither. A 529
plan: Canada only. An ordinary account: both. -/
example : taxedIn US.y2026 2026 (sale .tfsa (Date.mk 2026 6 1)) = some 400_00 ∧
    taxedIn Canada.y2026 2026 (sale .tfsa (Date.mk 2026 6 1)) = some 0 ∧
    taxedIn US.y2026 2026 (sale .rrsp (Date.mk 2026 6 1)) = some 0 ∧
    taxedIn Canada.y2026 2026 (sale .rrsp (Date.mk 2026 6 1)) = some 0 ∧
    taxedIn US.y2026 2026 (sale .plan529 (Date.mk 2026 6 1)) = some 0 ∧
    taxedIn Canada.y2026 2026 (sale .plan529 (Date.mk 2026 6 1)) = some 400_00 ∧
    taxedIn US.y2026 2026 (sale .taxable (Date.mk 2026 6 1)) = some 400_00 ∧
    taxedIn Canada.y2026 2026 (sale .taxable (Date.mk 2026 6 1)) = some 400_00 := by
  decide

/-- Sold on December 31, 2026, the gain counts in 2026; on January 1, 2027, in
2027. -/
example : taxedIn US.y2026 2026 (sale .taxable (Date.mk 2026 12 31)) = some 400_00 ∧
    taxedIn US.y2026 2027 (sale .taxable (Date.mk 2026 12 31)) = some 0 ∧
    taxedIn Canada.y2026 2026 (sale .taxable (Date.mk 2027 1 1)) = some 0 ∧
    taxedIn Canada.y2026 2027 (sale .taxable (Date.mk 2027 1 1)) = some 400_00 := by
  decide

/-- A $500 loss of December 21, 2026 in the ordinary account, replaced in the
TFSA on January 4, 2027, is realized back on December 21 in the ordinary
account once matched, so 2026's gain is nil in both countries; the TFSA's
sale on June 1, 2027 for $1,000 realizes a $300 loss the US takes and a $200
gain Canada does not tax. -/
def tfsaSold : List (Date × Trade Unit Acct Stock) :=
  [(Date.mk 2026 1 5, .acquire .taxable .m 10 1_300_00 fun _ => 1_300_00), (Date.mk 2026 12 21, .sell .taxable 0 10 800_00 (fun _ => 800_00)),
   (Date.mk 2027 1 4, .acquire .tfsa .m 10 800_00 fun _ => 800_00), (Date.mk 2027 6 1, .sell .tfsa 0 10 1_000_00 (fun _ => 1_000_00))]

example : taxedIn US.y2026 2026 tfsaSold = some 0 ∧ taxedIn Canada.y2026 2026 tfsaSold = some 0 ∧
    taxedIn US.y2026 2027 tfsaSold = some (-300_00) ∧ taxedIn Canada.y2026 2027 tfsaSold = some 0 ∧
    record Canada.y2026 tfsaSold (Date.mk 2027 6 2)
      = some [⟨Date.mk 2026 12 21, .taxable, -500_00⟩, ⟨Date.mk 2026 12 21, .taxable, 500_00⟩,
          ⟨Date.mk 2027 6 1, .tfsa, 200_00⟩] := by
  decide

/-- Claiming the loss realized back counts in 2027, when it was matched, fails. -/
example : taxedIn US.y2026 2027 (tfsaSold.take 3) ≠ some 500_00 := by decide

/-- What each country taxes of a person it does not tax: nothing. Of the
ordinary account's $400 gain, a US citizen resident in the US is taxed by the
US alone, and a Canadian resident who is not a US citizen by Canada alone
(`TaxTreatment.taxedOf`). -/
def taxedOfIn {R : Type} (t : TaxTreatment 2026 Unit Wrapper Status R) (status : Status) : Option ℤ :=
  (record t (sale .taxable (Date.mk 2026 6 1)) (Date.mk 2027 2 1)).map ((rules t 2026).taxedOf wrapperOf ⟨true, none, status⟩)

example : taxedOfIn US.y2026 usCitizenInUS = some 400_00 ∧ taxedOfIn Canada.y2026 usCitizenInUS = some 0 ∧
    taxedOfIn US.y2026 nonCitizenInCanada = some 0 ∧ taxedOfIn Canada.y2026 nonCitizenInCanada = some 400_00 ∧
    taxedOfIn US.y2026 usCitizenInCanada = some 400_00 ∧ taxedOfIn Canada.y2026 usCitizenInCanada = some 400_00 := by
  decide

end Taxed

end Merrillfront.RegisterExamples
