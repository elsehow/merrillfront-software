module

public import Merrillfront.Law.Canada.Rates
public import Merrillfront.Law.Carryover

/-!
# The minimum tax, net capital losses and gifts carried forward, per person

ITA s. 120.2, encoded from the statute text. A year's additional tax, the
minimum amount over the regular tax before the foreign tax credit and
two-thirds of the special foreign tax credit's excess (s. 120.2(3),
`Return.additionalTax`), may be deducted in any of the next 7 years, "the
portion ... for the 7 taxation years immediately preceding the particular year
that was not deducted ... for a taxation year preceding the particular year"
((1)(a)), up to the year's room: its tax before the foreign tax credit over
its minimum amount ((1)(b), `Return.carryRoom`). BC deducts its share of what
is deducted (BC ITA s. 4.68). It is a person's: Canada taxes each on a return
of their own, and nothing in s. 120.2 passes it to a spouse.

It is carried as any amount carried forward is (`Forward`, seven years,
`Law/Carryover.lean`): the year's room deducts what was carried, the earliest
year's first, what is left of the year 7 years before expires, and the year's
additional tax is carried on. A year adds to it or has room to deduct it, not
both (`additional_or_room`), so none of a year's own is deducted in it.

What is proved:

1. **Carried tax is never deducted twice** (`Forward.year_conserves`): what a
   person carries into a year, with the year's additional tax, is what the
   year deducts, lets expire and carries on.
2. **The return deducts what the carryover's year does**
   (`Return.carryover_used`): a return told the total carried deducts the
   lesser of it and its room, which is what the year uses.

**Net capital losses** (s. 111(1)(b), (8)): a year's allowable capital
losses over its taxable capital gains are its net capital loss, deducted in
computing the taxable income of later years (`Return.lossDeduction`). A
person carries one total: no year ends a net capital loss, so the year of
each need not be kept. Each person's own, as Canada taxes each on a return of
their own.

3. **A net capital loss is never deducted twice, and the year's deduction
   never exceeds its limit** (`Return.losses_conserve`): what a person
   carries in, with the year's net capital loss, is what the year deducts and
   what it carries out; it deducts at most what was carried and the year's
   taxable capital gains net of its allowable capital losses.

**Gifts** (s. 118.1(1), "total charitable gifts", (c)(i)(A); (2.1), (3)):
the eligible amounts of a year's gifts, "made by the individual, or the
individual's spouse or common-law partner", are claimed in it and the 5
following years, the earliest year's first, and none is claimed twice ("to
the extent it is not otherwise included in determining an amount that is
deducted under this section in computing any individual's tax"). What is
left of a year 5 years back expires (`Forward`, `Law/Carryover.lean`). Each
person's gifts, carried and given, are claimed on one return of the year:
their own, or, as the household chooses (`GiftClaim`), their spouse's, if
each is the other's for Canada and both are members of the household Canada
taxes (`Returns.claimant`). A return claims what it names of the gifts it
may claim, all of them by default, and its total gifts are those, up to 75%
of income (`Return.totalGifts`). They use its own person's gifts and its
spouse's together, the earliest year first and, within a year, its own
person's first (`Forward.both`).

4. **A gift is never claimed twice** (`Return.gifts_claimed`, with
   `Forward.both_conserves`): what each person carries in and gives in the
   year is what the year claims, lets expire and carries on, and a return
   uses of the gifts it claims exactly its total gifts.

**Open.** Which spouse's gifts of a year a return claims first is not in the
text: its own person's is **our reading**. What a return claims is read as an
amount of its gifts, the credit figured on it (**our reading** of "such
amount as the individual claims", s. 118.1(3), as the CRA's Schedule 9
reads it); a part of one spouse's gifts claimed on each return in a year is
not stated. s. 111(1)(b) also deducts the net capital losses of the three
years after: a loss carried back, which would reassess a year already paid,
is not stated. s. 111(1.1), which limits the deduction to the taxable capital
gains and adjusts it to the inclusion rate of the loss year, was not
supplied; both years' rates are one half here. Which year's portion a
minimum tax deduction uses is not in the text: s. 120.2(1)(a)
reads the total of the 7 years', so the earliest first is **our reading**, the
order in which none expires that need not. s. 120.2(4) denies the deduction on
the separate returns of s. 70(2), 104(23)(d), 128(2)(f) and 150(4), which the
spec does not file.
-/

@[expose] public section

namespace Merrillfront.Law.Canada

/-- **The return deducts what the carryover's year uses**: told the total
carried, a return deducts what its room uses of it (`Forward.year`, seven
years). The year's own additional tax is carried with it but never deducted in
the year: a year adds to it or has room, not both (`additional_or_room`). -/
theorem Return.carryover_used (c : Forward 7) (r : Rates) (x : Return) (told : x.carried = c.left.sum) :
    (c.year (x.carryRoom r) (x.additionalTax r)).2.used = x.carryover r := by
  rw [Forward.used_eq]
  rcases x.additional_or_room r with h | h <;> simp only [Return.carryover, told, h] <;> omega

/-! ## Net capital losses -/

/-- **A person's net capital losses carried out of a year** (s. 111(1)(b)):
what they carried in less what the year deducted, and the year's net capital
loss (s. 111(8)). -/
def Return.lossesOut (x : Return) : ℕ := x.netCapitalLosses - x.lossDeduction + x.netCapitalLoss

/-- **A net capital loss is never deducted twice, and the year's deduction
never exceeds its limit.** -/
theorem Return.losses_conserve (x : Return) :
    x.netCapitalLosses + x.netCapitalLoss = x.lossDeduction + x.lossesOut ∧
      x.lossDeduction ≤ x.netCapitalLosses ∧ x.lossDeduction ≤ x.income.capital := by
  simp only [Return.lossesOut, Return.lossDeduction]
  omega

/-- **A year has taxable capital gains or a net capital loss, not both.** -/
theorem Return.capital_or_loss (x : Return) : x.income.capital = 0 ∨ x.netCapitalLoss = 0 := by
  simp only [Income.capital, Return.netCapitalLoss]
  omega

/-! ## Gifts -/

/-- **What the household chooses of a person's gifts for a year** (s.
118.1(1), "total charitable gifts", (A); (3)): the spouse or common-law
partner whose return claims them, carried and given in the year, `none` for
their own; and the most of the gifts it may claim that the person's own
return claims, `none` for all of them. The default claims each person's own,
all of them. -/
structure GiftClaim (Person : Type) where
  claimedBy : Option Person := none
  upTo : Option ℕ := none
deriving DecidableEq, Repr

/-- What a return claims of the gifts `may` it may claim (s. 118.1(3), "such
amount as the individual claims"): all of them, or what it names, up to
them. -/
def claimedOf (upTo : Option ℕ) (may : ℕ) : ℕ := upTo.elim may (min · may)

theorem claimedOf_le (upTo : Option ℕ) (may : ℕ) : claimedOf upTo may ≤ may := by
  cases upTo <;> simp [claimedOf]

/-- **A return uses of the gifts it claims exactly its total gifts**: told
gifts at most those of its person, `a`, and of their spouse, `b`, carried and
given, the year uses of the two, its person's first, exactly its total
gifts. -/
theorem Return.gifts_claimed (a b : Forward 5) (r : Rates) (x : Return) (addedA addedB : ℕ)
    (told : x.gifts ≤ a.left.sum + addedA + (b.left.sum + addedB)) :
    (a.both b (x.totalGifts r) addedA addedB).1.2.used + (a.both b (x.totalGifts r) addedA addedB).2.2.used =
      x.totalGifts r := by
  have := (Forward.both_conserves a b (x.totalGifts r) addedA addedB).2.2
  have := (x.totalGifts_le r).1
  omega

/-! ## Examples, on invented 2026 returns -/

/-- A deemed gain of $600,000 and no other income: the minimum tax binds
(`Canada/Rates.lean`), and the year adds $13,866.78, the minimum amount over the
regular tax, with no foreign tax; it has no room to deduct. -/
example :
    let gain : Return := { income := { gains := 60000000 } }
    gain.additionalTax rates2026 = 8476677 - 7089999 ∧ gain.carryRoom rates2026 = 0 := by
  decide

/-- The $13,866.78 carried into a later year of $200,000 of pension, whose room
is $37,246.26: all of it is deducted, the federal tax falls from $39,786.78 to
$25,920 and BC's by 40% of it, $5,546.71, and the federal tax stays above the
minimum tax, $2,540.52. Carried in the first of 7 years and deducted in the
last, nothing expires; carried one year longer, it expires whole. -/
example :
    let later : Return := { income := { pension := 20000000 }, carried := 1386678 }
    let without : Return := { later with carried := 0 }
    later.carryRoom rates2026 = 3724626 ∧ later.carryover rates2026 = 1386678 ∧
      later.federal rates2026 = 2592000 ∧ without.federal rates2026 = 2592000 + 1386678 ∧
      without.provincial rates2026 - later.provincial rates2026 = 554671 ∧ later.minimumTax rates2026 = 254052 ∧
      (Forward.year (n := 7) ⟨[1386678, 0, 0, 0, 0, 0, 0], rfl⟩ 3724626 0).2 = ⟨1386678, 0, 0⟩ ∧
      (Forward.year (n := 7) ⟨[1386678, 0, 0, 0, 0, 0, 0], rfl⟩ 0 0).2 = ⟨0, 1386678, 0⟩ := by
  decide

/-- **Net capital losses**: $30,000 of losses with $10,000 of gains is a net
capital loss of $10,000, half the $20,000 excess; carried into a year of a
$8,000 gain and $50,000 of interest, it deducts the $4,000 taxable capital
gain, and $6,000 is carried on. The return's taxable income is the
interest. -/
example :
    let loss : Return := { income := { gains := 1000000, losses := 3000000 } }
    let later : Return := { income := { interest := 5000000, gains := 800000 }, netCapitalLosses := 1000000 }
    loss.netCapitalLoss = 1000000 ∧ loss.lossesOut = 1000000 ∧ later.lossDeduction = 400000 ∧
      later.lossesOut = 600000 ∧ later.taxable rates2026 = 5000000 := by
  decide

/-- **Gifts**, on an invented 2026 return of $100,000 of pension: $1,000 given
is claimed whole, the first $200 at 14% and the rest at 29% federally, a
credit of $260 (in millionths of a cent), and at 5.6% and 16.8% in BC,
$145.60. $90,000 given claims 75% of income,
$75,000, and carries $15,000 to the next year. -/
example :
    let x : Return := { income := { pension := 10000000 }, gifts := 100000 }
    let big : Return := { x with gifts := 9000000 }
    x.totalGifts rates2026 = 100000 ∧ x.giftCredit rates2026 rates2026.federal = 26000000000 ∧
      x.giftCredit rates2026 rates2026.province = 14560000000 ∧
      big.totalGifts rates2026 = 7500000 ∧
      ((Forward.none 5).year (big.totalGifts rates2026) 9000000).1.left.sum = 1500000 := by
  decide

/-- **A spouse's gifts**: Ada carries $300 given four years ago and gives
$100; Ben gives $1,000, which her return claims with hers. A return whose
total gifts are $500 uses Ada's $300 of four years ago, then her $100 and
$100 of Ben's, and carries $900 of his; the year uses $500 of the two. -/
example :
    let both := (Forward.both (n := 5) ⟨[0, 30000, 0, 0, 0], rfl⟩ (.none 5) 50000 10000 100000)
    both.1.2 = ⟨40000, 0, 10000⟩ ∧ both.2.2 = ⟨10000, 0, 100000⟩ ∧ both.2.1.left = [0, 0, 0, 0, 90000] := by
  decide

end Merrillfront.Law.Canada
