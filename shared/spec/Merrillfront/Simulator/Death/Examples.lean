module

public import Merrillfront.Simulator.Life.Spec
public import Merrillfront.Law.Residence
public import Merrillfront.Household.Examples

/-!
# Worked examples of a death

The invented household of `Household/Examples.lean`, under the US's and
Canada's treatments for 2026, whose rules at a death are encoded from IRC
§1014 and §2040 and ITA s. 70(5) and 70(6), run on its books. Each death is
built from the household, whose facts say who survives and who inherits.
Each `example` is a small claim that Lean checks when the file builds.
-/

@[expose] public section

namespace Merrillfront.DeathExamples

open Merrillfront Merrillfront.Law Merrillfront.HouseholdExamples Merrillfront.Cast

/-- Ada dies, and Ben, whom she married, survives her. -/
def adaDies : Death Person := house.death .ada

example : adaDies.spouse = some .ben ∧ adaDies.heirs = children := by decide

/-- The household once Ada has died, on March 1, 2026: she is no longer a
member. It holds no shares, so her death runs nothing on its books. -/
def widowed : House :=
  (house.live law2026 (fun _ _ => 0) (fun _ _ c => c) ⟨.ada, Date.mk 2026 3 1, .died, by decide⟩).1

/-- Then Ben dies. He married Ada, but she is no longer a member, so no spouse
survives him, and his children inherit. -/
def benDies : Death Person := widowed.death .ben

example : (widowed.facts .ben).spouse = some .ada ∧ benDies.spouse = none ∧ benDies.heirs = children := by
  decide

/-- Who owns each account after Ada's death. Ada's heirs are her children,
but Ben survives her, so her share passes to him. -/
def afterAda (account : Acct) : Ownership Person := adaDies.pass (owned account)

/-- Ben then holds every account alone: each holding passes, and a joint
account left with one owner is held alone. -/
def heldAfterAda (account : Acct) : Holding Person := .inCommon (afterAda account)

example : ∀ account, adaDies.passHolding (held account) = heldAfterAda account := by decide

/-! ## Ownership -/

/-- Ada's share of every account passes to Ben, who now owns each outright. -/
example : (afterAda .checking).owners = [(.ben, 2)] := by decide
example : (afterAda .brokerage).owners = [(.ben, 4)] := by decide
example : (afterAda .rrsp).owners = [(.ben, 1)] := by decide
example : (afterAda .tfsa).owners = [(.ben, 1)] := by decide

/-- Before, Ada's part of $90.00 of the brokerage's income was $22.50. After,
it is all Ben's, and none is hers. -/
example : (owned .brokerage).divide 9000 = [(.ada, 2250), (.ben, 6750)] := by decide
example : (afterAda .brokerage).divide 9000 = [(.ben, 9000)] := by decide
example : (afterAda .brokerage).partOf 9000 .ada = 0 := by decide

/-- At Ben's death the children inherit everything, half each. A share is a
fraction, which only the kernel works out (`decide +kernel`). -/
example : (benDies.pass (afterAda .brokerage)).owners = [(.cy, 4), (.di, 4)] := by decide
example : (benDies.pass (afterAda .brokerage)).share .cy = 1 / 2 := by decide +kernel

/-- If Ada and Ben were not married, and held the brokerage in common, Ada's
quarter of it would pass to her children, an eighth each, and Ben would keep
his three quarters. Every weight is multiplied by the children's total, 2, so
nothing is rounded. -/
def unmarried : House := household inCanada held (fun _ => 0) false

def adaDiesUnmarried : Death Person := unmarried.death .ada

example : (adaDiesUnmarried.pass (owned .brokerage)).owners = [(.ben, 6), (.cy, 1), (.di, 1)] := by
  decide

example : (adaDiesUnmarried.pass (owned .brokerage)).share .ben = 3 / 4 ∧
    (adaDiesUnmarried.pass (owned .brokerage)).share .cy = 1 / 8 := by decide +kernel

example : (adaDiesUnmarried.pass (owned .brokerage)).divide 8000
    = [(.ben, 6000), (.cy, 1000), (.di, 1000)] := by decide

/-- Giving all of her quarter to the first heir fails. -/
example : (adaDiesUnmarried.pass (owned .brokerage)).share .cy ≠ 1 / 4 := by decide +kernel

/-- A death of someone with no share of an account leaves it as it was, and a
joint holding stays joint. Cy's heirs are his sisters, Di and Eve; Eve is not
yet born, so Di takes it all. -/
def cyDies : Death Person := house.death .cy

example : cyDies.heirs = .sole .di := by decide

example : cyDies.pass (owned .brokerage) = owned .brokerage := by decide
example : cyDies.passHolding (held .brokerage) = held .brokerage := by decide

/-! ## An heir outside the household -/

/-- Di is outside this household. The terms of Ada's bequest name Cy for
one quarter and Di for three quarters. The brokerage is Ada's alone, with
eight shares that cost $80.00 and are worth $160.00 at death. -/
def outsideHeirTransfer : Option House :=
  let opening := household inCanada
    (fun account => if account = .brokerage then .inCommon (.sole .ada) else held account) (fun _ => 0) false
  let before : House := { opening with
    facts := fun p => { opening.facts p with member := p != Person.di && p != Person.eve } }
  let recipients : Ownership Person := ⟨[(.cy, 1), (.di, 3)], by decide, by decide⟩
  let death := Death.toRecipients .ada recipients (by decide)
  let day := Date.mk 2026 3 1
  (before.books.acquire .brokerage .index (Date.mk 2026 1 5) (8 * Share.unit) 0 (fun _ => 80_00)).bind fun (b, _) =>
    let invested : House := { before with books := b }
    let passed : Option (House × List (Books.Op Country Person Acct Fund)) :=
      invested.dieWith law2026 (fun _ => 20_00 * Share.unit) (fun _ c => c) day death
    passed.map Prod.fst

/-- Di receives six shares and their $120.00 value in each country's basis
record. Canada records the $80.00 deemed gain for Ada, on the day of death.
US basis changes through inheritance without a sale. -/
example : outsideHeirTransfer.map (fun h =>
      ((h.books.holdings.holding .brokerage).ownership.divide (8 * Share.unit), (h.facts .di).member,
        ((h.books.records .us .di).get (.lot .brokerage 0), (h.books.records .canada .di).get (.pool .index)))) =
    some ([(.cy, 2 * Share.unit), (.di, 6 * Share.unit)], false, (some ⟨6 * Share.unit, 120_00, by decide⟩, some ⟨6 * Share.unit, 120_00, by decide⟩)) ∧
    outsideHeirTransfer.map (fun h => (h.register.realized .canada .ada, h.register.realized .us .ada)) =
      some ([⟨Date.mk 2026 3 1, .brokerage, 80_00⟩], []) := by decide

/-! ## Survivorship

A share held jointly with right of survivorship passes to the surviving joint
owners, by the nature of joint tenancy, whoever the will or a beneficiary
designation names. A share held alone or in common passes to the successors:
the surviving spouse, else the heirs. -/

/-- Joint spouses. Ada's share of the brokerage passes by survivorship to Ben,
the other joint owner, who then holds it alone. -/
example : adaDies.passHolding (held .brokerage) = .inCommon ⟨[(.ben, 4)], by decide, by decide⟩ := by
  decide

/-- Joint, not spouses, with child heirs. Were Ada and Ben unmarried, Ada's
share of the brokerage they hold jointly would still pass to Ben by
survivorship. Her heirs, the children, take none of it. -/
example : adaDiesUnmarried.passHolding (held .brokerage)
    = .inCommon ⟨[(.ben, 4)], by decide, by decide⟩ := by decide

example : (adaDiesUnmarried.passHolding (held .brokerage)).ownership.share .cy = 0 := by
  decide +kernel

/-- In common. Held in common instead, her quarter passes to the heirs, an
eighth each, and Ben keeps his three quarters. -/
example : adaDiesUnmarried.passHolding (.inCommon (owned .brokerage))
    = .inCommon ⟨[(.ben, 6), (.cy, 1), (.di, 1)], by decide, by decide⟩ := by decide

/-- Claiming her heirs take a share of the joint account fails. -/
example : adaDiesUnmarried.passHolding (held .brokerage)
    ≠ .inCommon ⟨[(.ben, 6), (.cy, 1), (.di, 1)], by decide, by decide⟩ := by decide

/-- Ada, Ben and Cy hold an account jointly, Cy having furnished half. At
Ada's death her quarter passes to Ben and Cy alike, by survivorship, though
Ben is her spouse: an eighth each. They go on holding it jointly. -/
def threeJoint : Holding Person :=
  .joint ⟨[(.ada, 1), (.ben, 1), (.cy, 2)], by decide, by decide⟩ (by decide)

example : adaDies.passHolding threeJoint = .joint ⟨[(.ben, 3), (.cy, 5)], by decide, by decide⟩
    (by decide) := by decide

example : (adaDies.passHolding threeJoint).ownership.share .ben = 3 / 8 := by decide +kernel

/-- Claiming it all passes to Ben, her spouse, fails. -/
example : adaDies.passHolding threeJoint ≠ .inCommon ⟨[(.ben, 1)], by decide, by decide⟩ := by
  decide

/-- So it does not pass to the spouse alone, and Canada deems Ada's share of it
sold; her share of the brokerage passes to Ben alone, and rolls over. -/
example : Canada.y2026.passing house.facts .ada (fun _ => adaDies.successorsOf threeJoint) Acct.brokerage
      = .deemSale ∧
    Canada.y2026.passing house.facts .ada (fun account => adaDies.successorsOf (held account)) .brokerage
      = .carryOver := by decide

/-- A child as the other joint owner. Were the brokerage held jointly by Ada
and Cy, half each, her half would pass to Cy by survivorship, though Ben
survives her and Di is her heir too. -/
def heldWithCy : Acct → Holding Person
  | .brokerage => .joint ⟨[(.ada, 1), (.cy, 1)], by decide, by decide⟩ (by decide)
  | account => held account

example : adaDies.passHolding (heldWithCy .brokerage) = .inCommon ⟨[(.cy, 2)], by decide, by decide⟩ := by decide

/-! ## Life events

A person's facts change only by a life event. Eve is born on May 1, 2026, and
from then on is a member: Cy's share would pass to Di and her alike. Were Ada
and Ben unmarried, and married on June 1, 2026, from then on Ben would survive
Ada as her spouse. Neither event runs anything on the books. -/

/-- The household once Eve is born. -/
def eveBorn := house.live law2026 (fun _ _ => 0) (fun _ _ c => c) ⟨.eve, Date.mk 2026 5 1, .born, by decide⟩

example : (eveBorn.1.facts .eve).member = true ∧ eveBorn.2 = [] ∧
    (eveBorn.1.death .cy).heirs = ⟨[(.di, 1), (.eve, 1)], by decide, by decide⟩ := by decide

/-- Ada and Ben marry. -/
def wed := unmarried.live law2026 (fun _ _ => 0) (fun _ _ c => c) ⟨.ada, Date.mk 2026 6 1, .married .ben, by decide⟩

example : adaDiesUnmarried.spouse = none ∧ (wed.1.death .ada).spouse = some .ben ∧
    (wed.1.facts .ben).spouse = some .ada ∧ wed.2 = [] := by decide

/-- Ada ceases to be resident in Canada. Her citizenship still brings her
into the US view, and Ben remains resident in Canada. This event only
updates the facts. The departure disposition is separate. -/
def moved := house.live law2026 (fun _ _ => 0) (fun _ _ c => c) (statusChange .ada (Date.mk 2026 7 1) usCitizenInUS)

example : (Canada.view (house.facts .ada)).taxes = true ∧
    (Canada.view (moved.1.facts .ada)).taxes = false ∧
    (US.view (moved.1.facts .ada)).taxes = true ∧
    (Canada.view (moved.1.facts .ben)).taxes = true ∧ moved.2 = [] := by decide

/-- Claiming Eve takes a share before she is born fails. -/
example : cyDies.heirs ≠ ⟨[(.di, 1), (.eve, 1)], by decide, by decide⟩ := by decide

/-! ## What cannot be written down -/

/-- A death whose spouse, or one of whose heirs, is the person who died. -/
example : ¬ ∃ d : Death Person, d.died = .ada ∧ d.spouse = some .ada := by
  rintro ⟨⟨died, spouse, heirs, alive, _⟩, rfl, rfl⟩
  exact alive rfl

example : ¬ ∃ d : Death Person, d.died = .cy ∧ d.heirs = children := by
  rintro ⟨⟨died, spouse, heirs, _, alive⟩, rfl, rfl⟩
  exact alive (by decide)

/-! ## How each country counts a block

At Ada's death, with Ben surviving her, the US counts the brokerage's blocks
as half each: it is a qualified joint interest of spouses, so §2040(b)(1)
includes one-half, whatever each furnished. Canada counts what is Ada's own
(70(5)(a)). Shown here on the brokerage's weights, a quarter and three
quarters. -/

example : (US.y2026.counts (held .brokerage) (owned .brokerage) .ada (some (.ben, usCitizenInCanada))).owners
    = [(.ada, 1), (.ben, 1)] := by decide

example : Canada.y2026.counts (held .brokerage) (owned .brokerage) .ada (some (.ben, usCitizenInCanada))
    = owned .brokerage := by decide

/-- Each country reads the facts at its own legal moment of the death: Canada
as they stood immediately before it, Ada still a member; the US as the death
leaves them, Ada no longer one. Either way Ben, whom she married, survives
her for its purposes. -/
example : (house.factsAt .ada Canada.moment .ada).member = true ∧ (house.factsAt .ada US.moment .ada).member = false ∧
    Canada.y2026.survivor (house.factsAt .ada Canada.moment) .ada = some .ben ∧
    US.y2026.survivor (house.factsAt .ada US.moment) .ada = some .ben := by decide

/-- A surviving spouse who is not a US citizen: §2040(b) does not apply
(§2056(d)), so §2040(a) counts what each furnished. Held in common, or with no
spouse surviving, it is no qualified joint interest either. Claiming the US
counts half for a spouse who is not a US citizen fails. -/
example : US.y2026.counts (held .brokerage) (owned .brokerage) .ada (some (.ben, nonCitizenInCanada)) = owned .brokerage ∧
    US.y2026.counts (.inCommon (owned .brokerage)) (owned .brokerage) .ada (some (.ben, usCitizenInCanada))
      = owned .brokerage ∧
    US.y2026.counts (held .brokerage) (owned .brokerage) .ada none = owned .brokerage := by decide

example : (US.y2026.counts (held .brokerage) (owned .brokerage) .ada (some (.ben, nonCitizenInCanada))).owners
    ≠ [(.ada, 1), (.ben, 1)] := by decide

/-! ## The books

The household's shares, acquired before the plan: two blocks in the
brokerage, 10 shares of an index fund and 20 of a bond fund, worth $90.00 and
$75.00 a share at the death; 5 shares of a dividend fund in the RRSP, worth
$80.00; and 8 of a growth fund in the TFSA, worth $62.50. The brokerage's
blocks are divided by what each furnished, a quarter Ada's: of the 10 shares,
Ada holds 2.5 (a quarter, the rest Ben's) and Ben 7.5; of the 20,
Ada 5 and Ben 15. The US's basis and Canada's cost are each divided by the
shares. The same value serves both countries here: fair market value at the
death for §1014(a)(1), and immediately before it for 70(5)(a). -/

/-- A block's basis in the US and cost in Canada. -/
def cost (us canada : ℕ) : Country → ℕ
  | .us => us
  | .canada => canada

/-- The household `h` with its shares. -/
def stocked (h : House) : House :=
  { h with books := ((h.books.run [.acquire .brokerage .index (Date.mk 2020 1 2) (10 * Share.unit) 0 (cost 600_00 800_00),
      .acquire .brokerage .bond (Date.mk 2020 1 2) (20 * Share.unit) 0 (cost 1_000_00 1_300_00),
      .acquire .rrsp .dividend (Date.mk 2020 1 2) (5 * Share.unit) 0 (cost 200_00 250_00),
      .acquire .tfsa .growth (Date.mk 2020 1 2) (8 * Share.unit) 0 (cost 300_00 300_00)]).map (·.1)).getD h.books }

/-- Each fund's price a share at the deaths. -/
def price : Fund → ℕ
  | .index => 90_00 * Share.unit
  | .bond => 75_00 * Share.unit
  | .dividend => 80_00 * Share.unit
  | .growth => 62_50 * Share.unit

/-- `died`'s death on `date` in `h`, survived by the spouse its facts name, if
they are a member. -/
abbrev dies (h : House) (date : Date) (died : Person) :=
  h.die law2026 price (fun _ c => c) date died

/-- What a death reports in country `j`, over every member: the cost stepped
up, and the gain realized. -/
def reported (h : House) (died : Person) (j : Country) :
    Option (ℤ × ℤ) :=
  (dies h (Date.mk 2026 3 1) died).bind fun (_, ops) => (h.books.run ops).map fun (_, c) =>
    (((FinEnum.toList Person).map fun m => (c j m).stepped).sum, ((FinEnum.toList Person).map fun m => (c j m).gain).sum)

/-- `member`'s record in country `j` under `key` after the death. -/
def after (h : House) (died : Person) (j : Country) (member : Person)
    (key : Key Acct Fund) : Option (Option Lot) :=
  (dies h (Date.mk 2026 3 1) died).map fun (h', _) => (h'.books.records j member).get key

/-! ### Two US citizens resident in Canada

Ada dies and Ben survives her. The US counts half of each brokerage block as
hers, so half its shares pass at their value (§1014(a)(1), (b)(9);
§2040(b)): of the 10, her 2.5 and 2.5 of Ben's. Canada rolls her shares over to
Ben at their cost (70(6)). -/

/-- The US steps up half of each brokerage block's gain, $150.00 and $250.00,
and realizes nothing; Canada does nothing. -/
example : reported (stocked house) .ada .us = some (150_00 + 250_00, 0) ∧
    reported (stocked house) .ada .canada = some (0, 0) := by decide

/-- Ben then holds every share. His US basis of the first block is his $300.00
of the $600.00, plus her $450.00 of the $900.00; of the second, $500.00 plus
$750.00. His pools in Canada hold her cost too: $800.00 and $1,300.00. -/
example : after (stocked house) .ada .us .ben (.lot .brokerage 0) = some (some ⟨10 * Share.unit, 300_00 + 450_00, by decide⟩) ∧
    after (stocked house) .ada .us .ben (.lot .brokerage 1) = some (some ⟨20 * Share.unit, 500_00 + 750_00, by decide⟩) ∧
    after (stocked house) .ada .canada .ben (.pool .index) = some (some ⟨10 * Share.unit, 800_00, by decide⟩) ∧
    after (stocked house) .ada .canada .ben (.pool .bond) = some (some ⟨20 * Share.unit, 1_300_00, by decide⟩) := by
  decide

/-- Stepping up the whole block, as if Ada had owned all of it, fails. -/
example : after (stocked house) .ada .us .ben (.lot .brokerage 0) ≠ some (some ⟨10 * Share.unit, 900_00, by decide⟩) := by
  decide

/-- **A lot of an odd number of units.** The brokerage holds 3 of the smallest units of the index fund, bought
for $1.00 and worth $9.00 at Ada's death. The US counts one-half of the interest (§2040(b)(1)), a unit and a
half, so Ben holds the lot at half its cost plus half its value, $5.00. Counting one unit of the three, or
two, would give $3.67 or $6.33. -/
example : ((house.books.run [.acquire .brokerage .index (Date.mk 2020 1 2) 3 0 (cost 1_00 1_00)]).bind fun (b, _) =>
      (({ house with books := b } : House).die law2026 (fun _ => 3_00 * Share.unit * Share.unit) (fun _ c => c)
        (Date.mk 2026 3 1) .ada).map fun (h', _) => (h'.books.records .us .ben).get (.lot .brokerage 0))
    = some (some ⟨3, 50 + 4_50, by decide⟩) := by decide

/-- The RRSP is Ada's alone, and both countries shelter it. It passes to Ben,
and keeps its basis in the US. Under a treatment like the US's that shelters
nothing, its 5 shares would be stepped up too, by $200.00. -/
example : after (stocked house) .ada .us .ben (.lot .rrsp 0) = some (some ⟨5 * Share.unit, 200_00, by decide⟩) := by
  decide

def sheltersNothing : Laws Country Person Wrapper Status Rates 2026
  | .us => { US.y2026 with shelters := fun _ => false }
  | .canada => Canada.y2026

example : ((stocked house).die sheltersNothing
      price (fun _ c => c) (Date.mk 2026 3 1) .ada).bind (fun (_, ops) => ((stocked house).books.run ops).map fun (_, c) =>
      ((FinEnum.toList Person).map fun m => (c .us m).stepped).sum)
    = some (150_00 + 250_00 + 200_00) := by decide

/-- After the death Ben holds every account alone. -/
example : (dies (stocked house) (Date.mk 2026 3 1) .ada).map
      (fun (h', _) => (FinEnum.toList Acct).map h'.books.holdings.holding)
    = some ((FinEnum.toList Acct).map heldAfterAda) := by decide

/-! ### A surviving spouse who is not a US citizen

Were Ben not a US citizen, §2040(b) would not apply (§2056(d)): the US would
step up only the shares Ada furnished (§2040(a)), 2.5 of the 10 and 5 of the 20,
$75.00 and $125.00. Canada would still roll them over: 70(6) asks where the
spouse lives, not their citizenship. -/

def benNotCitizen := stocked (household (fun | .ben => nonCitizenInCanada | _ => usCitizenInCanada) held fun _ => 0)

example : reported benNotCitizen .ada .us = some (75_00 + 125_00, 0) ∧
    reported benNotCitizen .ada .canada = some (0, 0) := by decide

/-! ### A spouse not resident in Canada

Were Ben resident in the US, Ada's shares would not roll over to him
(70(6)(a)). Canada would deem them sold (70(5)(a)): her 2.5 shares of the index
fund for $225.00 against their $200.00 cost, and her 5 of the bond fund for
$375.00 against $325.00. So would it were Ada resident in the US, or had her
legal representative elected out (70(6.2)). -/

def benInUS := stocked (household (fun | .ben => usCitizenInUS | _ => usCitizenInCanada) held fun _ => 0)
def adaInUS := stocked (household (fun | .ada => usCitizenInUS | _ => usCitizenInCanada) held fun _ => 0)
def adaElectsOut := stocked (household
  (fun | .ada => { usCitizenInCanada with electsOutOfRollover := true } | _ => usCitizenInCanada) held fun _ => 0)

example : reported benInUS .ada .canada = some (0, 25_00 + 50_00) ∧
    reported adaInUS .ada .canada = some (0, 25_00 + 50_00) ∧
    reported adaElectsOut .ada .canada = some (0, 25_00 + 50_00) := by decide

/-- Claiming it still rolls over fails. The US does as before. -/
example : reported benInUS .ada .canada ≠ some (0, 0) ∧
    reported benInUS .ada .us = some (150_00 + 250_00, 0) := by decide

/-! #### The same death at a rate off par

Canada counts a cent of the household's cash as 1.25 of its cents (a rate of 0.8) and the US counts it
as one. The US figures are the ones above. Canada deems the 2.5 shares of the index fund sold for
$225.00, counted as $281.25, against their $200.00 cost, and the 5 of the bond fund for $375.00, counted
as $468.75, against $325.00: gains of $81.25 and $143.75. -/

/-- Cents of the household's cash, as each country counts them: the US as they are, Canada at 1.25. -/
def offPar : Country → ℕ → ℕ
  | .us => id
  | .canada => fun cents => nearest (cents * 5) 4

/-- What a death at `exchange` reports in country `j`: the cost stepped up and the gain realized. -/
def reportedAt (exchange : Country → ℕ → ℕ) (h : House) (died : Person) (j : Country) : Option (ℤ × ℤ) :=
  (h.die law2026 price exchange (Date.mk 2026 3 1) died).bind fun (_, ops) => (h.books.run ops).map fun (_, c) =>
    (((FinEnum.toList Person).map fun m => (c j m).stepped).sum, ((FinEnum.toList Person).map fun m => (c j m).gain).sum)

example : reportedAt offPar benInUS .ada .canada = some (0, 81_25 + 143_75) ∧
    reportedAt offPar benInUS .ada .us = some (150_00 + 250_00, 0) := by decide

/-- The per-country count is the only change: at par it is the figures above. -/
example : reportedAt (fun _ => id) benInUS .ada .canada = reported benInUS .ada .canada := by decide

/-! ### A joint owner who is not the spouse

Were the brokerage held jointly by Ada and Cy, half each, her half would pass
to Cy by survivorship, not to Ben, so Canada would not roll it over (70(6)
reaches only property transferred to the spouse) and deems it sold
(70(5)(a)): 5 shares of the index fund for $450.00 against $400.00, and 10 of
the bond fund for $750.00 against $650.00. -/

def withCy := stocked (household inCanada heldWithCy fun _ => 0)

example : reported withCy .ada .canada = some (0, 50_00 + 100_00) := by decide

example : reported withCy .ada .canada ≠ some (0, 0) := by decide

/-! ### A pool reached in part

Were checking held jointly by Ada and Cy, half each, with 10 shares of the
index fund at a Canadian cost of $1,080.00, beside the brokerage's 10 at
$800.00, Ada's pool would be her 2.5 of the brokerage's, at $200.00, and her 5
of checking's, at $540.00: 7.5 shares for $740.00, $98.67 each (s. 47(1)). At
her death the brokerage passes to Ben alone and rolls over (70(6)); checking
passes to Cy by survivorship, and Canada deems her 5 shares there sold at
$450.00 (70(5)(a)), a $43.33 loss on their $493.33 of her pool's cost. Cy
takes them at their value, $450.00, beside his own 5 at $540.00 (70(5)(b)).
Ben takes her 2.5 at their cost to her immediately before the death, $246.66
(her pool's average, rounded down; so the loss is $43.34, a cent more), not the brokerage's $200.00, beside his own 7.5 at $600.00
(70(6)(d)(ii)). Her 2.5 shares that roll over leave her pool before the deemed
sale, so the sale's value is not blended into them, as it would be by giving
her pool's 5 their value first and then passing: $464.44 to Cy and $232.22 to
Ben. -/

def cyInChecking : House :=
  let h := household inCanada (fun
    | .checking => .joint ⟨[(.ada, 1), (.cy, 1)], by decide, by decide⟩ (by decide)
    | account => held account) fun _ => 0
  { h with books := ((h.books.run [.acquire .checking .index (Date.mk 2020 1 2) (10 * Share.unit) 0 (cost 900_00 1_080_00),
      .acquire .brokerage .index (Date.mk 2020 1 2) (10 * Share.unit) 0 (cost 600_00 800_00)]).map (·.1)).getD h.books }

example : reported cyInChecking .ada .canada = some (0, -43_34) ∧
    after cyInChecking .ada .canada .cy (.pool .index) = some (some ⟨10 * Share.unit, 990_00, by decide⟩) ∧
    after cyInChecking .ada .canada .ben (.pool .index) = some (some ⟨10 * Share.unit, 846_66, by decide⟩) := by decide

/-- The two shares that roll over leave her pool before the deemed sale, so the sale's value is not
blended into them. -/
example : after cyInChecking .ada .canada .cy (.pool .index) ≠ some (some ⟨10 * Share.unit, 1_004_44, by decide⟩) ∧
    after cyInChecking .ada .canada .ben (.pool .index) ≠ some (some ⟨10 * Share.unit, 832_22, by decide⟩) := by decide

/-! ### A death with no spouse, and a TFSA

At Ben's death, after Ada's, no spouse survives him, and all of it passes to
the children. The US steps up every block it does not shelter, the TFSA's
among them (§1014(b)(1)); Canada deems every block sold that it does not
shelter, which leaves the TFSA alone (70(5)). Neither touches the RRSP. -/

/-- The household after Ada's death on March 1, 2026: her shares have passed,
and she is no longer a member. -/
def afterAdaDied := ((stocked house).live law2026 (fun _ => price) (fun _ _ c => c) ⟨.ada, Date.mk 2026 3 1, .died, by decide⟩).1

/-- Ben's death on September 1, 2026. -/
def benDied := dies afterAdaDied (Date.mk 2026 9 1) .ben

/-- Canada deems the brokerage's blocks sold, realizing $100.00 and $200.00 on
Ben's pools, and leaves the TFSA alone; the US steps the brokerage up to its
value and the TFSA's 8 shares to $500.00, realizing nothing. Each child takes
4 of the TFSA's shares, at $250.00 in the US and their $150.00 cost in
Canada, which keys a TFSA's shares by lot: it pools only where it does not
shelter. -/
example : reported afterAdaDied .ben .canada = some (0, 100_00 + 200_00) ∧
    reported afterAdaDied .ben .us = some (150_00 + 250_00 + 200_00, 0) := by decide

example : after afterAdaDied .ben .us .cy (.lot .tfsa 0) = some (some ⟨4 * Share.unit, 250_00, by decide⟩) ∧
    after afterAdaDied .ben .canada .cy (.lot .tfsa 0) = some (some ⟨4 * Share.unit, 150_00, by decide⟩) := by decide

/-- The gains join Ben's record in Canada on the day he died, in the brokerage.
A step-up realizes nothing, so the US records nothing. Claiming the deemed
sales are left out of the record fails. -/
example : benDied.map (fun (h', _) => (h'.register.realized .canada .ben, h'.register.realized .us .ben))
    = some ([⟨Date.mk 2026 9 1, .brokerage, 100_00⟩, ⟨Date.mk 2026 9 1, .brokerage, 200_00⟩], []) := by decide

example : benDied.map (fun (h', _) => h'.register.realized .canada .ben) ≠ some [] := by decide

/-! ### Two blocks of one fund

Ben, unmarried, holds the brokerage alone, with two blocks of the index fund, 10 shares
each, at a Canadian cost of $800.00 and $1,200.00: one pool of 20 shares at
$2,000.00 (s. 47(1)). At his death Canada deems the pool sold for $1,800.00, a
$200.00 loss: each block's shares leave the pool at its average, $1,000.00,
which taking them does not change, and go at their value. Each child takes
10 shares at $900.00. Giving each block its value within the pool in turn
would mix the first block's value into the pool's cost before the second's
is taken, and report a $150.00 loss. -/

def twoBlocks : House :=
  let h := household inCanada (fun | .brokerage => .inCommon (.sole .ben) | account => held account) (fun _ => 0) false
  { h with books := ((h.books.run [.acquire .brokerage .index (Date.mk 2020 1 2) (10 * Share.unit) 0 (cost 800_00 800_00),
      .acquire .brokerage .index (Date.mk 2021 1 4) (10 * Share.unit) 0 (cost 1_200_00 1_200_00)]).map (·.1)).getD h.books }

example : reported twoBlocks .ben .canada = some (0, -200_00) ∧
    after twoBlocks .ben .canada .cy (.pool .index) = some (some ⟨10 * Share.unit, 900_00, by decide⟩) := by decide

example : reported twoBlocks .ben .canada ≠ some (0, -150_00) := by decide

/-- **The 2026 laws satisfy the condition on the order of a death's script**: only Canada deems shares sold,
the US steps them up (`US.atDeath`). -/
example : Household.SoleDeemer law2026 .canada := by
  intro j hj died spouse
  cases j with
  | us => simp [law2026, US.y2026, US.atDeath]
  | canada => exact absurd rfl hj

end Merrillfront.DeathExamples
