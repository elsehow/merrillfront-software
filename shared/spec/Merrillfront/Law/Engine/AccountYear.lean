module

public import Merrillfront.Law.Engine.Spec
public import Merrillfront.Law.Canada.AtRate

/-!
# The ledger's year, as the engine is given it

The forecast assesses each year of the ledger on the year's totals of two
owners in real cents, every payment and gain dated the year's last day
(`AccountYear`). This file says which input of the engine that is
(`AccountYear.toInput`). It is not law: it is the forecast's reading of the
year, the unit of account and the pseudo-accounts its totals are paid into.

* **Who files.** An owner files for the year if they were alive at its start.
  A filer is a member at the year's end unless they died in it, or the year is
  an estate's quote (`terminal`), which every filer who has not died is taken
  to die on. The two filers are each other's spouse unless one of them died
  in an earlier year.
* **The unit.** US amounts are US cents. Each owner's Canadian wages and
  payouts, and the Canadian gain and carried loss, are Canadian cents, read
  at `fx` over `per` US cents a Canadian cent: the income and the gain to the
  nearest cent, a half to the even one (`Canada.atRate`); the carried loss a
  half up (`halfUp`). Canada's figures are its table's at the rate
  (`Canada.Rates.at`).
* **Accounts.** Each filer has one account of each wrapper of `accounts`. What
  both countries read of an income goes to the ordinary account; what only the
  US reads, to the TFSA, which Canada shelters; what only Canada reads, to the
  HSA, which the US shelters.
* **Carried in.** Nothing but the capital losses and the Canadian net tax
  owing of the year before.
-/

@[expose] public section

namespace Merrillfront.Law.Engine

/-- One owner's year, in real cents. Pairs are US cents, then Canadian cents. -/
structure AccountOwner where
  born : Date
  died : Option Date
  wages : ℕ × ℕ
  interest : ℕ × ℕ
  dividends : ℕ × ℕ
  parentalEi : ℕ
  topUp : ℕ
  socialSecurity : ℕ
  cpp : ℕ
  oas : ℕ
  governmental : ℕ
  /-- The US short-term and long-term nets, US cents; Canada's net gain,
  Canadian cents. -/
  usShort : ℤ
  usLong : ℤ
  canadaGain : ℤ
  /-- Capital losses carried in: the US's, US cents; Canada's, Canadian cents. -/
  shortLoss : ℕ
  longLoss : ℕ
  canadaLoss : ℕ
  withheld : ℕ
  owing : ℕ
  sales : List StockSales.Disposition

/-- The ledger's year: its owners in household order, the day of an estate's
quote, the rate, and Canada's table in Canadian cents. -/
structure AccountYear where
  year : ℕ
  owners : List AccountOwner
  terminal : Option Date
  fx : ℕ
  per : ℕ
  canada : Canada.Rates

/-- Each person's accounts, in order. -/
def accounts : List Wrapper := [.ordinary, .rrsp, .tfsa, .ira, .elective, .governmental, .hsa]

/-- What the US shelters: its own plans, an RRSP under Rev. Proc. 2014-55, a
529 plan and an HSA; not a TFSA. Of Roth IRAs the engine has the one kind both
countries shelter. -/
def usShelters : Wrapper → Bool
  | .ordinary | .tfsa => false
  | .rothIra deferred contributed qualified => deferred && !contributed && qualified
  | _ => true

/-- What Canada shelters: its own plans, and a US plan under the treaty's
Art. XVIII(7); not a 529 plan or an HSA. -/
def canadaShelters : Wrapper → Bool
  | .ordinary | .plan529 | .hsa => false
  | .rothIra deferred contributed qualified => deferred && !contributed && qualified
  | _ => true

/-- `cents` at `num` over `den`, to the nearest cent, a half up. -/
def halfUp (num den cents : ℕ) : ℕ := (2 * cents * num + den) / (2 * den)

theorem daysIn_dec (year : ℕ) : daysIn year 12 = 31 := by simp [daysIn]

namespace AccountYear

variable (y : AccountYear)

/-- The year's last day, the date of every payment and gain. -/
def yearEnd : Date := ⟨y.year, 12, 31, by decide, by rw [daysIn_dec]; decide⟩

/-- Whether an owner files: alive at the year's start. -/
def files (o : AccountOwner) : Bool := o.died.all (y.year ≤ ·.year)

/-- The owners who file, in household order. -/
def filers : List AccountOwner := y.owners.filter y.files

/-- The day a filer is taken to die: their own, or the estate's quote. -/
def diedOn (o : AccountOwner) : Option Date := o.died.or y.terminal

/-- Whether a death came in an earlier year. -/
def before (d : Option Date) : Bool := d.any (·.year < y.year)

/-- A net gain at the rate, a loss as its size is. -/
def gainAt (g : ℤ) : ℤ :=
  if g < 0 then -(Canada.atRate y.fx y.per (-g).toNat : ℤ) else Canada.atRate y.fx y.per g.toNat

/-- A net gain of the `p`th filer in their ordinary account: nothing if none. -/
def record (g : ℤ) (p : ℕ) : List (Realized ℕ) := if g = 0 then [] else [⟨y.yearEnd, p * 7, g⟩]

variable {n : ℕ}

/-- A payment to filer `p` into their account `place`: nothing if nothing. -/
def pay (p : Fin n) (amount place : ℕ) (flow : Flow ℕ Item) : List (Payment (Fin n) ℕ Item) :=
  if amount = 0 then [] else [⟨p, y.yearEnd, p.val * 7 + place, amount, flow⟩]

/-- An income both countries read: `us` cents to the US and `ca` to Canada. -/
def income (p : Fin n) (item : Item) (us ca : ℕ) : List (Payment (Fin n) ℕ Item) :=
  y.pay p (min us ca) 0 (.income item none) ++ y.pay p (us - min us ca) 2 (.earned item) ++
    y.pay p (ca - min us ca) 6 (.earned item)

/-- The payments of filer `p`, owner `o`. -/
def payments (p : Fin n) (o : AccountOwner) : List (Payment (Fin n) ℕ Item) :=
  y.income p (.interest false) o.interest.1 (Canada.atRate y.fx y.per o.interest.2) ++
    y.income p (.dividends true false true) o.dividends.1 (Canada.atRate y.fx y.per o.dividends.2) ++
    y.income p (.wages false false) o.wages.1 (Canada.atRate y.fx y.per o.wages.2) ++
    y.pay p o.parentalEi 0 (.income .parentalEi none) ++
    y.pay p o.topUp 0 (.income .qualifyingTopUp none) ++
    y.pay p o.socialSecurity 0 (.income (.benefits .socialSecurity) none) ++
    y.pay p o.cpp 0 (.income (.benefits .cpp) none) ++
    y.pay p o.oas 0 (.income (.benefits .oas) none) ++
    y.pay p o.governmental 5 (.withdrawn o.governmental)

/-- The spouse of filer `p` of two, owner `o`, whose spouse is owner `other`. -/
def spouse (p : Fin n) (o other : AccountOwner) : Option (Fin n) :=
  if h : n = 2 ∧ !y.before (y.diedOn other) ∧ !y.before (y.diedOn o) then some ⟨1 - p.val, by omega⟩
  else none

/-- What a filer carries in. -/
def carried (o : AccountOwner) : Carry ℕ :=
  { (Carry.none : Carry ℕ) with
    owing := o.owing, usLosses := ⟨o.shortLoss, o.longLoss⟩, canadaLosses := halfUp y.fx y.per o.canadaLoss }

/-- **The engine's input for the ledger's year**, with the US's figures. -/
def toInput (us : US.Figures) : Input :=
  let fs := y.filers
  let o (p : Fin fs.length) := fs[p]
  let other (p : Fin fs.length) := fs[fs.length - 1 - p.val]'(by omega)
  let spouse (p : Fin fs.length) := y.spouse p (o p) (other p)
  { year := ⟨y.year⟩
    people := fs.length
    facts p := ⟨(y.diedOn (o p)).all (y.year < ·.year), spouse p,
      { usCitizen := true, residentInCanada := true, electsOutOfRollover := false }⟩
    born p := (o p).born
    wrapper a := ((List.replicate fs.length accounts).flatten).getD a .ordinary
    joint := fs.length = 2
    jointBefore := fs.length = 2 || y.owners.any (·.died.any (·.year + 1 = y.year))
    claims _ := {}
    usView p := ⟨true, spouse p⟩
    canadaView p := ⟨true, spouse p⟩
    usShelters := usShelters
    canadaShelters := canadaShelters
    usFigures := us
    canadaRates := y.canada.at y.fx y.per
    paid := (List.finRange fs.length).flatMap fun p => y.payments p (o p)
    usGains p := y.record (o p).usLong p
    usCurrencyLoss _ := 0
    usCurrencyGain _ := 0
    usShortGain p := (o p).usShort.toNat
    usShortLoss p := (-(o p).usShort).toNat
    canadaGains p := y.record (y.gainAt (o p).canadaGain) p
    sales p := (o p).sales
    carried p := y.carried (o p)
    withheld p := (o p).withheld }

end AccountYear

end Merrillfront.Law.Engine
