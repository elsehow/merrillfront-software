module

public import Merrillfront.Law.US.ForeignTaxCredit
public import Merrillfront.Law.Carryover

/-!
# Carrying unused foreign tax, per member

IRC §904(c), with Treas. Reg. §1.904-2 and, for spouses, §1.904-3, encoded
from the text.
§904(c): the foreign tax of a year for which the taxpayer chooses the credit
that exceeds the year's limit is "deemed taxes paid or accrued ... in the first
preceding taxable year and in any of the first 10 succeeding taxable years, in
that order and to the extent not deemed taxes paid or accrued in a prior
taxable year", up to each such year's excess limitation: its limit less its
own taxes and those of earlier years deemed paid in it. What is deemed paid
"may be availed of only as a tax credit and not as a deduction", and only in a
year that takes the credit (Treas. Reg. §1.904-2(a)). It applies to each
separate limitation (§1.904-2(c)(1); §1.904-3(a)). A year's unused foreign tax
is its tax over its limit, and its excess limitation its limit over its tax
and the carried tax it absorbs (§1.904-2(c)(1), (3)(i)): a year has one or the
other. In a year that deducts its taxes none is unused, but carried tax is
still absorbed by the limit figured as if it took the credit (§1.904-2(c)(3)(ii);
Pub. 514 (2025), "Unused taxes carried to deduction year").

Carryovers belong to members, so a return holds no state. A joint return's
unused tax and excess limitation are figured as one individual's (§1.904-3(b)),
and §1.904-3(e)(1) allocates "the spouse's share" of them; (f) gives each
spouse their part: of the limit, in proportion to their foreign-source taxable
income in the category ((f)(1)); of the unused foreign tax, what they paid
over their part of the limit ((f)(2)); of the excess limitation, their part of
the limit over what they paid ((f)(3)). An excess limitation on a joint return
absorbs each spouse's carried tax, their own first and then the other's
((f)(4), (5)); one on a separate return only its own; and on a joint return
that deducts the year's taxes, each spouse's only their own (Pub. 514, "Joint
Return Filed in a Deduction Year").

* `absorbPair`, `absorbBoth` (`Law/Carryover.lean`): one year's carried tax
  of two spouses absorbed by their excess limitations, by their own first;
  and every year's of two spouses, the earliest year first, as `absorb` does
  one taxpayer's.
* `Carried`, `Carried.year`: a taxpayer's carried tax in one separate
  limitation, and a year on a return of their own.
* `limitShares`, `Carried.couple`: two spouses' parts of a joint return's
  limit, and a year of both spouses' carried tax, filed jointly or not.

What is proved:

1. **Carried tax is never used twice** (`Carried.year_conserves`,
   `Carried.couple_conserves`): each cent a taxpayer carries into a year, and
   each cent of the year's unused tax, is absorbed in the year, carried back,
   expires or is carried on, and only one of these.
2. **On a joint return, the spouses' carried tax is the joint return's**
   (`Carried.couple_joint`): a joint year after a joint year, on both spouses'
   carried tax, leaves for each year of origin the sum of what one taxpayer
   with the joint return's figures and both spouses' carried tax would, and
   absorbs, carries back and lets expire as much. So the members' carried tax
   adds up to the joint return's (§1.904-3(b), (c)), and a change of filing
   status moves none of it: each member keeps their own. The spouses' parts of
   the limit add up to it (`limitShares_sum`).

**Within one joint year**, a spouse's tax over their part of the limit is set
against the other spouse's excess limitation of the same year first, as the
joint return credits it. §904(c) carries only "any amount by which all taxes
paid ... exceed the limitation", the joint return's (§1.904-3(b)), and a year
has unused tax or excess limitation, not both (§1.904-2(c)); (e)(1) allocates
shares of those. Read alone, (f)(2) and (3) would carry the first spouse's
whole excess, tax the joint return credited, and leave the other's room to
absorb more. Pub. 514 says as much of a joint year that deducts: there "You
cannot reduce either spouse's excess limit ... by the other's unused foreign
taxes in that year", as one can in a year that credits.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-! ## A taxpayer's carried tax -/

/-- **A taxpayer's unused foreign tax in one separate limitation, as it is
carried** (§904(c)): what is left of each of the last ten years', the
earliest first, and what is left of last year's excess limitation, for this
year's tax carried back. A member holds one for each separate limitation. -/
structure Carried where
  left : List ℕ
  ten : left.length = 10
  room : ℕ

/-- Nothing carried. -/
def Carried.none : Carried := ⟨List.replicate 10 0, by simp, 0⟩

/-- A taxpayer's year in one separate limitation: the limit, the foreign tax
paid, and whether the return takes the credit. -/
structure Year where
  limit : ℕ
  paid : ℕ
  relief : Relief

/-- The year's unused foreign tax (§904(c)): what was paid over the limit, in a
year that takes the credit, and none in one that deducts. -/
def Year.unused (y : Year) : ℕ := if y.relief = .credit then y.paid - y.limit else 0

/-- The year's excess limitation: the limit over what was paid, figured as if
the year took the credit (§1.904-2(c)(3)(ii); Pub. 514, "Unused taxes carried
to deduction year"). -/
def Year.excess (y : Year) : ℕ := y.limit - y.paid

/-- What a year does with a taxpayer's carried tax. -/
structure Moved where
  /-- The year's unused tax. -/
  unused : ℕ
  /-- Carried tax deemed paid in the year: a credit if the year takes it. -/
  absorbed : ℕ
  /-- The year's unused tax deemed paid in the year before: a credit for that
  year if it took it. -/
  back : ℕ
  /-- What is left of the tax of the year ten years before, which can be
  carried no further. -/
  expired : ℕ

/-- **A year of a taxpayer's carried tax on a return of their own** (§904(c)):
the year's excess limitation absorbs the carried tax, the earliest first; the
year's unused tax is carried back to what is left of last year's excess
limitation; what is left of the tax of ten years before expires; and the rest
of the year's unused tax is carried on. -/
def Carried.year (c : Carried) (y : Year) : Carried × Moved :=
  (⟨(absorb y.excess c.left).1.tail ++ [y.unused - c.room], by simp [absorb_length, c.ten],
      (absorb y.excess c.left).2⟩,
    ⟨y.unused, y.excess - (absorb y.excess c.left).2, min y.unused c.room, (absorb y.excess c.left).1.headD 0⟩)

/-- **Carried tax is never used twice**: what a taxpayer carries into a year,
with the year's unused tax, is what the year absorbs, carries back, lets
expire and carries on. -/
theorem Carried.year_conserves (c : Carried) (y : Year) :
    c.left.sum + (c.year y).2.unused =
      (c.year y).2.absorbed + (c.year y).2.back + (c.year y).2.expired + (c.year y).1.left.sum := by
  have := absorb_sum y.excess c.left
  have := absorb_room_le y.excess c.left
  have := sum_headD_tail (absorb y.excess c.left).1
  simp only [Carried.year, List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-! ## Spouses -/

/-- **Treas. Reg. §1.904-3(f)(1)**: two spouses' parts of a joint return's
limit in a separate category, in proportion to each one's foreign-source
taxable income in it, `first` and `second`. The first's part is rounded down
to a cent and the second's is the rest, so the parts add up to the limit. -/
def limitShares (limit first second : ℕ) : ℕ × ℕ :=
  (share limit first (first + second), limit - share limit first (first + second))

theorem limitShares_sum (limit first second : ℕ) :
    (limitShares limit first second).1 + (limitShares limit first second).2 = limit := by
  have := share_le limit first (first + second)
  simp only [limitShares]
  omega

/-- **A year of two spouses' carried tax** in one separate limitation, from
§904(c) and Treas. Reg. §1.904-3. `ya` and `yb` are each spouse's year: on a
joint return, their part of the limit (`limitShares`) and the tax each paid;
on separate returns, each one's own. `shared` says the year's return is joint
and takes the credit, so each spouse's excess limitation absorbs the other's
tax once their own is absorbed ((f)(4), (5)); `sharedBack` says the same of
last year's. On a shared year each spouse's tax over their part of the limit
is first set against the other's excess limitation of the year (§904(c);
§1.904-2(c); §1.904-3(b), (e)(1): the module's doc). -/
def Carried.couple (a b : Carried) (ya yb : Year) (shared sharedBack : Bool) :
    (Carried × Carried) × (Moved × Moved) :=
  let net := absorbPair shared ya.unused yb.unused ya.excess yb.excess
  let carried := absorbBoth shared net.2 a.left b.left
  let back := absorbPair sharedBack net.1.1 net.1.2 a.room b.room
  ((⟨carried.1.1.tail ++ [back.1.1], by simp [carried, absorbBoth_length shared _ _ _ (a.ten.trans b.ten.symm), a.ten],
      carried.2.1⟩,
    ⟨carried.1.2.tail ++ [back.1.2], by simp [carried, absorbBoth_length shared _ _ _ (a.ten.trans b.ten.symm), b.ten],
      carried.2.2⟩),
   (⟨net.1.1, a.left.sum - carried.1.1.sum, net.1.1 - back.1.1, carried.1.1.headD 0⟩,
    ⟨net.1.2, b.left.sum - carried.1.2.sum, net.1.2 - back.1.2, carried.1.2.headD 0⟩))

/-- **Carried tax is never used twice**, for each spouse: what each carries
into a year, with their unused tax of the year, is what the year absorbs of
theirs, carries back, lets expire and carries on. -/
theorem Carried.couple_conserves (a b : Carried) (ya yb : Year) (shared sharedBack : Bool) :
    let r := Carried.couple a b ya yb shared sharedBack
    a.left.sum + r.2.1.unused = r.2.1.absorbed + r.2.1.back + r.2.1.expired + r.1.1.left.sum ∧
      b.left.sum + r.2.2.unused = r.2.2.absorbed + r.2.2.back + r.2.2.expired + r.1.2.left.sum := by
  have both := absorbBoth_conserves shared (absorbPair shared ya.unused yb.unused ya.excess yb.excess).2
    a.left b.left (a.ten.trans b.ten.symm)
  have back := absorbPair_conserves sharedBack (absorbPair shared ya.unused yb.unused ya.excess yb.excess).1.1
    (absorbPair shared ya.unused yb.unused ya.excess yb.excess).1.2 a.room b.room
  have := sum_headD_tail (absorbBoth shared (absorbPair shared ya.unused yb.unused ya.excess yb.excess).2
    a.left b.left).1.1
  have := sum_headD_tail (absorbBoth shared (absorbPair shared ya.unused yb.unused ya.excess yb.excess).2
    a.left b.left).1.2
  simp only [Carried.couple, List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- Two spouses' carried tax as one taxpayer's: each year's, and what is left
of last year's excess limitation, added. -/
def Carried.add (a b : Carried) : Carried :=
  ⟨List.zipWith (· + ·) a.left b.left, by simp [a.ten, b.ten], a.room + b.room⟩

/-- A joint return's year as one taxpayer's: the spouses' parts of the limit,
and their taxes, added. -/
def Year.add (ya yb : Year) : Year := ⟨ya.limit + yb.limit, ya.paid + yb.paid, .credit⟩

theorem zipWith_tail_append : ∀ (l m : List ℕ) (x y : ℕ), l.length = m.length →
    List.zipWith (· + ·) (l.tail ++ [x]) (m.tail ++ [y]) = (List.zipWith (· + ·) l m).tail ++ [x + y]
  | [], [], _, _, _ => rfl
  | _ :: l, _ :: m, x, y, same => by
    simp only [List.tail_cons, List.zipWith_cons_cons]
    exact List.zipWith_append (by simpa using same)
  | [], _ :: _, _, _, same | _ :: _, [], _, _, same => by simp at same

theorem zipWith_headD (l m : List ℕ) (same : l.length = m.length) :
    (List.zipWith (· + ·) l m).headD 0 = l.headD 0 + m.headD 0 := by
  cases l <;> cases m <;> simp_all

theorem sum_zipWith : ∀ (l m : List ℕ), l.length = m.length →
    (List.zipWith (· + ·) l m).sum = l.sum + m.sum
  | [], [], _ => rfl
  | a :: l, b :: m, same => by
    have := sum_zipWith l m (by simpa using same)
    simp only [List.zipWith_cons_cons, List.sum_cons]
    omega
  | [], _ :: _, same | _ :: _, [], same => by simp at same

/-- **On a joint return, the spouses' carried tax is the joint return's.** A
joint year that takes the credit, after a joint year that took it, leaves the
spouses' carried tax adding up, year by year of origin, to what one taxpayer
with the joint return's figures and both spouses' carried tax would carry,
with as much left of the excess limitation; and the spouses' tax absorbed,
carried back, expired and unused adds up to that taxpayer's. -/
theorem Carried.couple_joint (a b : Carried) (ya yb : Year) (ca : ya.relief = .credit) (cb : yb.relief = .credit) :
    let r := Carried.couple a b ya yb true true
    let j := (a.add b).year (ya.add yb)
    r.1.1.add r.1.2 = j.1 ∧ r.2.1.unused + r.2.2.unused = j.2.unused ∧
      r.2.1.absorbed + r.2.2.absorbed = j.2.absorbed ∧ r.2.1.back + r.2.2.back = j.2.back ∧
      r.2.1.expired + r.2.2.expired = j.2.expired := by
  intro r j
  -- The year's own taxes, set against each other: the joint return's unused tax and excess limitation.
  have unusedJ : (ya.add yb).unused = ya.unused + yb.unused - (ya.excess + yb.excess) := by
    simp only [Year.unused, Year.add, Year.excess, ca, cb, ↓reduceIte]
    omega
  have excessJ : (ya.add yb).excess = ya.excess + yb.excess - (ya.unused + yb.unused) := by
    simp only [Year.unused, Year.add, Year.excess, ca, cb, ↓reduceIte]
    omega
  generalize netDef : absorbPair true ya.unused yb.unused ya.excess yb.excess = net
  have netSum := absorbPair_shared ya.unused yb.unused ya.excess yb.excess
  rw [netDef, ← unusedJ, ← excessJ] at netSum
  -- The carried tax, absorbed by what is left of the year's excess limitation.
  have same := a.ten.trans b.ten.symm
  generalize carriedDef : absorbBoth true net.2 a.left b.left = carried
  have both := absorbBoth_shared net.2 a.left b.left
  have cons := absorbBoth_conserves true net.2 a.left b.left same
  have lengths := absorbBoth_length true net.2 a.left b.left same
  rw [carriedDef, netSum.2] at both
  rw [carriedDef] at cons lengths
  have carriedSame : carried.1.1.length = carried.1.2.length := lengths.1.trans (same.trans lengths.2.symm)
  -- The year's unused tax, carried back.
  generalize backDef : absorbPair true net.1.1 net.1.2 a.room b.room = back
  have backSum := absorbPair_shared net.1.1 net.1.2 a.room b.room
  have backLe := absorbPair_conserves true net.1.1 net.1.2 a.room b.room
  rw [backDef, netSum.1] at backSum
  rw [backDef] at backLe
  have joint := absorb_sum (ya.add yb).excess (List.zipWith (· + ·) a.left b.left)
  have jointLe := absorb_room_le (ya.add yb).excess (List.zipWith (· + ·) a.left b.left)
  have sums := sum_zipWith a.left b.left same
  have carriedSums := sum_zipWith carried.1.1 carried.1.2 carriedSame
  rw [both.1] at carriedSums
  simp only [r, j, Carried.couple, Carried.year, Carried.add, netDef, carriedDef, backDef]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Carried.mk.injEq, zipWith_tail_append _ _ _ _ carriedSame, both.1, backSum.1]
    exact ⟨rfl, both.2⟩
  · exact netSum.1
  · omega
  · omega
  · rw [← both.1, zipWith_headD _ _ carriedSame]

/-! ## Examples, from official guidance -/

/-- Pub. 514 (2025), "Carryback and Carryover", Example 1: general category
income, a $200 limit and $100 paid in 2024, a $300 limit and $500 paid in
2025. The $200 unused in 2025 is deemed paid first in 2024, "up to the excess
limit in that year of $100", and the other $100 is carried forward. -/
example :
    let y2024 := Carried.none.year ⟨20000, 10000, .credit⟩
    let y2025 := y2024.1.year ⟨30000, 50000, .credit⟩
    y2024.1.room = 10000 ∧ y2025.2.unused = 20000 ∧ y2025.2.back = 10000 ∧
      y2025.1.left = [0, 0, 0, 0, 0, 0, 0, 0, 0, 10000] := by
  decide

/-- Pub. 514, "Carryback and Carryover", Example 2: $200, $100 and $200 unused
in 2021, 2022 and 2023, nothing to carry back to 2020; excess limits of $150 in
2024 and $100 in 2025; $50 unused in 2026. The $200 from 2021 is absorbed, $150
in 2024 and "the remaining ... $50" in 2025, "fully absorbed"; the 2022 and
2023 tax is carried on. The rest of 2025's room absorbs $50 of 2022's, and
2026's $50 finds none left to carry back to. -/
example :
    let y2021 := Carried.none.year ⟨60000, 80000, .credit⟩
    let y2022 := y2021.1.year ⟨60000, 70000, .credit⟩
    let y2023 := y2022.1.year ⟨50000, 70000, .credit⟩
    let y2024 := y2023.1.year ⟨55000, 40000, .credit⟩
    let y2025 := y2024.1.year ⟨80000, 70000, .credit⟩
    let y2026 := y2025.1.year ⟨50000, 55000, .credit⟩
    y2024.2.absorbed = 15000 ∧ y2025.2.absorbed = 10000 ∧ y2026.2.back = 0 ∧
      y2026.1.left = [0, 0, 0, 0, 0, 5000, 20000, 0, 0, 5000] := by
  decide

/-- Pub. 514, "Unused taxes carried to deduction year", Example: $600 paid in
2025 against a $700 limit, with $200 carried over from 2024. Taking the credit,
"a credit of $700, consisting of $600 paid in 2025 and $100 of the $200 carried
over", and $100 carried to 2026. Deducting instead, a deduction of $600, no
credit, but "you must treat $100 of the credit carryover as used in 2025", and
$100 is carried to 2026 all the same. -/
example :
    let carried : Carried := ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 20000], by decide, 0⟩
    let credit := carried.year ⟨70000, 60000, .credit⟩
    let deduct := carried.year ⟨70000, 60000, .deduction⟩
    min 60000 70000 + Relief.credit.credited credit.2.absorbed = 70000 ∧
      credit.1.left = [0, 0, 0, 0, 0, 0, 0, 0, 20000 - 10000, 0] ∧
      Relief.deduction.deducted 60000 = 60000 ∧ Relief.deduction.credited deduct.2.absorbed = 0 ∧
      deduct.2.absorbed = 10000 ∧ deduct.1.left = credit.1.left := by
  decide

/-- Pub. 514, "Allocations Between Spouses", Example and Table 5: H and W file
jointly for 2021, 2023 and 2024 and separately for 2022 and 2025; general
category income. Each spouse's part of the unused tax or excess limit, from the
table: 2021, $50 and $30; 2022, $25 and ($20); 2023, ($65) and ($20); 2024,
$104 and $69; 2025, ($50) and ($10). W's 2021 tax is absorbed, $20 by her 2022
limit and $10 by her part of 2023's; H's by his part of 2023's; H's 2022 tax,
$15 by what is left of his part of 2023's and $10 by what is left of W's. Of
the 2024 tax, W carries $59 and H $54 to 2026 once their 2025 limits absorb $10
and $50. Each year is given as the limit and the tax that leave the table's
figure; nothing was unused or in excess before 2021. -/
example :
    let y2021 := Carried.couple .none .none ⟨0, 5000, .credit⟩ ⟨0, 3000, .credit⟩ true false
    let y2022 := Carried.couple y2021.1.1 y2021.1.2 ⟨0, 2500, .credit⟩ ⟨2000, 0, .credit⟩ false true
    let y2023 := Carried.couple y2022.1.1 y2022.1.2 ⟨6500, 0, .credit⟩ ⟨2000, 0, .credit⟩ true false
    let y2024 := Carried.couple y2023.1.1 y2023.1.2 ⟨0, 10400, .credit⟩ ⟨0, 6900, .credit⟩ true true
    let y2025 := Carried.couple y2024.1.1 y2024.1.2 ⟨5000, 0, .credit⟩ ⟨1000, 0, .credit⟩ false true
    y2022.2.2.absorbed = 2000 ∧ y2023.2.2.absorbed = 1000 ∧ y2023.2.1.absorbed = 7500 ∧
      y2023.1.1.left = List.replicate 10 0 ∧ y2023.1.2.left = List.replicate 10 0 ∧
      y2023.1.1.room = 0 ∧ y2023.1.2.room = 0 ∧
      y2025.2.1.absorbed = 5000 ∧ y2025.2.2.absorbed = 1000 ∧
      y2025.1.1.left = [0, 0, 0, 0, 0, 0, 0, 0, 5400, 0] ∧ y2025.1.2.left = [0, 0, 0, 0, 0, 0, 0, 0, 5900, 0] := by
  decide

/-- **One spouse over their part of a joint limit, the other under it**, on
invented figures: a joint return's $100 limit split $30 and $70 between the
spouses (§1.904-3(f)(1)), one paying $80 and the other $40. The joint return
credits $100 and is $20 over its limit, which is all §904(c) carries ((b)).
(f)(2) and (3) read alone would give the first spouse $50 of unused tax and
the other $30 of excess limitation; the spec carries the joint return's $20,
all of it the first spouse's, and leaves no excess limitation. -/
example :
    let shares := limitShares 10000 3000 7000
    let r := Carried.couple .none .none ⟨shares.1, 8000, .credit⟩ ⟨shares.2, 4000, .credit⟩ true false
    shares = (3000, 7000) ∧ (Year.unused ⟨shares.1, 8000, .credit⟩) = 5000 ∧
      (Year.excess ⟨shares.2, 4000, .credit⟩) = 3000 ∧
      r.2.1.unused = 2000 ∧ r.2.2.unused = 0 ∧ r.1.2.room = 0 ∧ 12000 - 10000 = 2000 := by
  decide

end Merrillfront.Law.US
