module

public import Merrillfront.Law.US.Carryover

/-!
# Capital losses: the limit and the carryover

IRC §§1211(b) and 1212(b), for a taxpayer other than a corporation, encoded
from the statute text.

**The limit** (§1211(b)): "losses from sales or exchanges of capital assets
shall be allowed only to the extent of the gains from such sales or
exchanges, plus (if such losses exceed such gains) the lower of (1) $3,000
($1,500 in the case of a married individual filing a separate return), or
(2) the excess of such losses over such gains" (`Capital.allowed`).

**The carryover** (§1212(b)(1)): of a year's net capital loss, "(A) the
excess of the net short-term capital loss over the net long-term capital gain
for such year shall be a short-term capital loss in the succeeding taxable
year, and (B) the excess of the net long-term capital loss over the net
short-term capital gain for such year shall be a long-term capital loss in the
succeeding taxable year" (`Capital.carriedOut`). In figuring both, "there
shall be treated as a short-term capital gain in the taxable year an amount
equal to the lesser of (i) the amount allowed for the taxable year under
paragraph (1) or (2) of section 1211(b), or (ii) the adjusted taxable income
for such taxable year" ((2)(A); the return figures it, `US.deemed`). A loss
carried keeps its character and is carried on, year after year, until it is
used: no year ends it.

* `Losses`: what a taxpayer carries into a year, short-term and long-term.
* `Capital`: a return's capital gains and losses for the year: gains and
  losses by term, including losses brought forward. Net each term first,
  then offset opposite signs (§1222(5)–(11)).
* `netGain`, `excess`, `allowed`: §1222(11)'s net capital gain, the losses'
  excess over the gains, and what §1211(b) allows of it against other income.
* `carriedOut`: §1212(b)(1), given what (2)(A) treats as a short-term gain.
* `Losses.split`: two spouses' parts of what a joint return carries out, each
  character's by their own losses of it (`limitShares`). Treas. Reg.
  §1.1212-1(c), which allocates a joint return's carryover to the spouses,
  was not supplied: by whose losses is **our reading**.

What is proved:

1. **The year's deduction never exceeds its limit** (`allowed_le`): at most
   $3,000, $1,500 on a separate return, and at most the losses' excess over
   the gains.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- **Capital losses a taxpayer carries into a year** (§1212(b)(1)):
short-term and long-term. -/
structure Losses where
  short : ℕ
  long : ℕ
deriving DecidableEq, Repr

/-- Nothing carried. -/
def Losses.none : Losses := ⟨0, 0⟩

/-- All of it. -/
def Losses.total (c : Losses) : ℕ := c.short + c.long

/-- **A return's capital gains and losses for a year.** The losses
`short` and `long` include what the members carried into the year. -/
structure Capital where
  longGain : ℕ
  shortGain : ℕ
  short : ℕ
  long : ℕ
deriving DecidableEq, Repr

/-- Two returns' capital gains and losses, together. -/
def Capital.add (a b : Capital) : Capital :=
  ⟨a.longGain + b.longGain, a.shortGain + b.shortGain, a.short + b.short, a.long + b.long⟩

theorem Capital.add_assoc (a b c : Capital) : (a.add b).add c = a.add (b.add c) := by
  simp only [Capital.add, Nat.add_assoc]

theorem Capital.zero_add (a : Capital) : Capital.add ⟨0, 0, 0, 0⟩ a = a := by
  simp [Capital.add]

/-- **§1211(b)(1)**: $3,000, or $1,500 on a married individual's separate
return. -/
def lossLimit : Filing → ℕ
  | .separate => 150000
  | _ => 300000

namespace Capital

variable (c : Capital)

/-- **§1222(11)'s net capital gain**: the net long-term capital gain over the
net short-term capital loss. -/
def netGain : ℕ := c.longGain - c.long - (c.short - c.shortGain)

/-- The short-term gain remaining at ordinary rates after netting. -/
def ordinaryGain : ℕ := c.shortGain - c.short - (c.long - c.longGain)

/-- Both terms before offsetting any losses. -/
def gains : ℕ := c.longGain + c.shortGain

/-- The losses' excess over the gains (§1211(b)(2)). -/
def excess : ℕ := c.short + c.long - c.gains

/-- What the losses absorb of the gains. -/
def absorbed : ℕ := min c.gains (c.short + c.long)

/-- **§1211(b)**: of the losses' excess over the gains, what is allowed
against other income: the lower of $3,000 ($1,500 separately) and the
excess. -/
def allowed (filing : Filing) : ℕ := min (lossLimit filing) c.excess

/-- **§1212(b)(1)**: what the year carries to the next, when (2)(A) treats
`deemed` as a short-term capital gain: (A) the net short-term capital loss
over the net long-term capital gain, short-term; (B) the net long-term
capital loss over the net short-term capital gain, long-term. -/
def carriedOut (deemed : ℕ) : Losses :=
  ⟨c.short - c.shortGain - deemed - (c.longGain - c.long),
    c.long - c.longGain - (c.shortGain + deemed - c.short)⟩

/-- **The year's deduction never exceeds its limit.** -/
theorem allowed_le (filing : Filing) : c.allowed filing ≤ lossLimit filing ∧ c.allowed filing ≤ c.excess :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

end Capital

/-- **Two spouses' parts of what a joint return carries out**, `a` and `b`
their capital gains and losses: each character's in proportion to each
spouse's losses of it (**our reading**; Treas. Reg. §1.1212-1(c) was not
supplied). -/
def Losses.split (out : Losses) (a b : Capital) : Losses × Losses :=
  (⟨(limitShares out.short a.short b.short).1, (limitShares out.long a.long b.long).1⟩,
    ⟨(limitShares out.short a.short b.short).2, (limitShares out.long a.long b.long).2⟩)

/-! ## Examples, on invented figures -/

/-- A $10,000 long-term loss and no gains: $3,000 is allowed, $1,500
separately; with $3,000 of adjusted taxable income, $7,000 is carried,
long-term. With none, it is all carried: §1212(b)(2) treats as a gain only
what the year's income absorbs. -/
example :
    let c : Capital := ⟨0, 0, 0, 1000000⟩
    c.allowed .joint = 300000 ∧ c.allowed .separate = 150000 ∧
      c.carriedOut 300000 = ⟨0, 700000⟩ ∧ c.carriedOut 0 = ⟨0, 1000000⟩ := by
  decide

/-- A $2,000 short-term loss and a $5,000 long-term loss carried into a year
of $1,000 of gains: $3,000 is allowed against other income, and of the $3,000
treated as a short-term gain, $2,000 takes the short-term loss and $1,000 the
long-term: $3,000 is carried, long-term. -/
example :
    let c : Capital := ⟨100000, 0, 200000, 500000⟩
    c.excess = 600000 ∧ c.allowed .other = 300000 ∧ c.carriedOut 300000 = ⟨0, 300000⟩ ∧ c.netGain = 0 := by
  decide

/-- A $4,000 short-term loss carried into a year of a $10,000 gain: the gain
absorbs it, $6,000 is net capital gain and nothing is carried. -/
example :
    let c : Capital := ⟨1000000, 0, 400000, 0⟩
    c.netGain = 600000 ∧ c.allowed .joint = 0 ∧ c.carriedOut 0 = ⟨0, 0⟩ := by
  decide

end Merrillfront.Law.US
