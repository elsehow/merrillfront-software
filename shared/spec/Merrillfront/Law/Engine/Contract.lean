module

public import Merrillfront.Law.Engine.Spec
public import Aeneas

/-!
# What it means to implement the tax engine

`TaxImpl` is the request we make of whoever writes the tax engine
(`Spec.lean`) in Rust, as `BooksImpl` is for the books: they choose how Rust
holds the year's inputs and its result, say what each means here, field for
field (`input`, `output`), and prove that, for inputs a caller can check are
small enough, the Rust finishes without panicking and its result means
exactly what the specification says.

**Small enough** (`Input.Small`): every amount the input gives, added up, is
at most 2⁵⁰ cents (over eleven trillion dollars), each of the year's figures
and each investment in a contract at most that, each fraction in Canada's
figures at most 2²⁰ over 2²⁰, the people, the payments, the year and every
date fewer than 2³², and each person's dispositions fewer than 2³¹. Rust's
integers are bounded and the specification's are not; the bound leaves every
product the engine forms well inside 128 bits.

`f x ⦃ r => P r ⦄` reads "running `f x` finishes without panicking and returns
an `r` for which `P r` holds".
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.Engine

namespace Input

variable (e : Input)

/-! ## Small enough for Rust -/

/-- The bound on amounts: 2⁵⁰ cents. -/
def bound : ℕ := 2 ^ 50

/-- The amounts a payment gives: what it pays, what its account was worth
before a withdrawal, and what it defers. -/
def paymentSize (x : Payment (Fin e.people) ℕ Item) : ℕ :=
  x.amount + match x.flow with
    | .withdrawn worth => worth
    | .income _ (some d) => d.amount
    | .given (.securities gain) => gain.natAbs
    | _ => 0

/-- The amounts a person carries in, but for their investment in each
contract. -/
def carrySize (c : Carry ℕ) : ℕ :=
  total US.groupings (fun b => (c.foreign b.1 b.2).left.sum + (c.foreign b.1 b.2).room) + c.minimum.left.sum +
    c.rrspRoom + c.sponsorWages + c.owing + c.usLosses.total + c.canadaLosses + c.gifts.left.sum

/-- The amounts a disposition gives: its gain in each book, its long-term
part, and any payment observed on it. -/
def saleSize (d : StockSales.Disposition) : ℕ :=
  d.us.natAbs + d.canada.natAbs + d.long.natAbs + d.paidUS.getD 0

/-- **Every amount the input gives, added up**: payments, gains and losses
each counted whole, each disposition's amounts, what each person carries in
but for their investments, and what was withheld. -/
def size : ℕ :=
  total e.paid e.paymentSize +
    total (List.finRange e.people) fun p =>
      total (e.usGains p) (·.gain.natAbs) + total (e.canadaGains p) (·.gain.natAbs) + carrySize (e.carried p) +
        e.withheld p + e.usCurrencyLoss p + e.usCurrencyGain p + e.usShortGain p + e.usShortLoss p +
        total (e.sales p) saleSize

/-- A schedule's widths are each at most the bound. -/
def scheduleSmall (s : Schedule) : Prop := ∀ b ∈ s.bands, b.width ≤ bound

/-- Each of the US's figures is at most the bound. -/
def usSmall (y : US.Figures) : Prop :=
  ∀ f, scheduleSmall (y.ordinary f) ∧ scheduleSmall (y.capitalGains f) ∧ scheduleSmall (y.minimum f) ∧
    y.basicDeduction f ≤ bound ∧ y.agedDeduction f ≤ bound ∧ (y.exemption f).amount ≤ bound ∧
    (y.exemption f).phaseOutFrom ≤ bound ∧ y.senior ≤ bound ∧ y.limits.deferral ≤ bound ∧ y.limits.catchUp ≤ bound ∧
    y.limits.catchUpAt60 ≤ bound ∧ y.limits.rothCatchUp ≤ bound ∧ y.limits.ira ≤ bound ∧ y.limits.iraCatchUp ≤ bound

/-- A fraction is at most 2²⁰ over 2²⁰. -/
def fractionSmall (f : Canada.Fraction) : Prop := f.num ≤ 2 ^ 20 ∧ f.den ≤ 2 ^ 20

/-- Each of a part's figures is at most the bound. -/
def partSmall (p : Canada.Part) : Prop :=
  scheduleSmall p.schedule ∧ p.basic ≤ bound ∧ p.basicCut ≤ bound ∧ p.basicFrom ≤ bound ∧ p.basicWidth ≤ bound ∧
    p.age.amount ≤ bound ∧ p.age.start ≤ bound ∧ p.pension ≤ bound ∧ p.employment ≤ bound ∧
    p.reduction.amount ≤ bound ∧ p.reduction.start ≤ bound ∧ fractionSmall p.otherCredit ∧
    fractionSmall p.eligibleCredit

/-- Each of Canada's figures is at most the bound. -/
def canadaSmall (r : Canada.Rates) : Prop :=
  r.rrspLimit ≤ bound ∧ partSmall r.federal ∧ partSmall r.province ∧ r.payroll.exemption ≤ bound ∧
    r.payroll.contributory ≤ bound ∧ r.payroll.additional ≤ bound ∧ r.payroll.insurable ≤ bound ∧
    r.oasThreshold ≤ bound ∧ r.minimumExemption ≤ bound

/-- **Small enough for Rust**: every amount given, added up, at most the
bound; each figure and each investment in a contract at most it; and the
people, the payments, the year and every date fewer than 2³², and each
person's dispositions fewer than 2³¹. -/
structure Small : Prop where
  size : e.size ≤ bound
  us : usSmall e.usFigures
  canada : canadaSmall e.canadaRates
  investment : ∀ p a, (e.carried p).investment a ≤ bound
  people : e.people < 2 ^ 32
  payments : e.paid.length < 2 ^ 32
  sales : ∀ p, (e.sales p).length < 2 ^ 31
  year : e.year.year < 2 ^ 32
  born : ∀ p, (e.born p).year < 2 ^ 32
  dates : ∀ x ∈ e.paid, x.date.year < 2 ^ 32

end Input

/-! ## The contract -/

/-- **An implementation of the tax engine.** `run` is the Rust. `input` says
what a Rust input means, and is `none` for one that means nothing, such as a
date that is no day or a rate over 100%; `output` says what a Rust result
means, and is `none` for one the specification cannot write down. For an input
that means something small enough, and every household and law of the year it
describes, the Rust finishes without panicking, and its result means exactly
the year the specification assesses. Both are read field for field, so the
Rust's own fields are the specification's numbers. -/
structure TaxImpl (RustInput RustOutput : Type) where
  run : RustInput → Result RustOutput
  input : RustInput → Option Input
  output : (e : Input) → RustOutput → Option (Assessed (Fin e.people))
  meets : ∀ x e, input x = some e → e.Small →
    ∀ g us ca, e.Describes g us ca → run x ⦃ out => output e out = some (e.assess g us ca) ⦄

end Merrillfront.Law.Engine
