module

public import Merrillfront.Core.Books.Spec
public import Mathlib.Data.FinEnum
public import Merrillfront.Law.WashSale
public import Merrillfront.Law.Life
public import Merrillfront.Law.Schedule

/-!
# A tax treatment

A country's tax rules for one tax year, as far as the spec's theorems use
them, are one `TaxTreatment`: which wrappers it shelters, in which it pools
identical properties, how it counts the dead person's share of a block at a
death, what a death does to the shares that pass, and how it matches a loss
to the shares that replace it. Each country keeps its own records of each
member and applies its own treatment to them. The spec takes the treatment as a parameter, so every
theorem about a death or a loss holds for every treatment. The US and Canada
are in `Law/US.lean` and `Law/Canada.lean`.

What wrappers there are, what the law reads of a person besides their
membership and marriage (`Status`), and the shape of a country's rates, are
whatever the treatments need; the spec looks inside none of them. A household
gives each account a wrapper and a holding, and each person their facts, as a
receipt's basis is given. Each treatment reads a person's facts its own way
(`view`): whether it taxes them, and their spouse for its purposes.

Which year's law a treatment is, is in its type: `TaxTreatment year Person
Wrapper Status Rates`. A later year's law, enacted or assumed, is another
treatment of the same family (`assume`), and every theorem here holds for
every year.

When a year's tax is paid is the treatment's too (`Paying`): instalments on
account during the year, each a share of a base the year before's returns
make, and the balance on a due day, each a day of the year or of the next
(`Payday`), so a later year's law assumed from an earlier one pays on the
same days of its own year; and whether tax withheld at source counts toward
the instalments. Each instalment is the shares scheduled to its day less what
was paid on account by then (`Paying.owing`).

What a country does at a death, on the books, is to give the shares it
counts as the dead owner's (`Passing.counted`), in the accounts it does not
shelter, their value, as a step-up or a deemed sale, or nothing for a
carryover. The dead owner's own are given it as each block passes
(`valued`), so whoever acquires them takes those the rule reaches at their
value and the others at their cost, and a survivor's counted shares, which
stay, key by key before (`atDeathOn`). A step-up takes the fraction of a
lot's value the law counts, one-half of spouses' joint interest, not a
number of whole shares (`Passing.countedParts`). It is never refused
(`atDeathOn_setsCost`): no owner is counted more shares than they hold. The
whole of a death is in `Simulator/Death/Spec.lean`.
-/

@[expose] public section

namespace Merrillfront

/-- Which year's law: a tax year. -/
structure TaxYear where
  year : ℕ
deriving DecidableEq, Repr

/-- A tax year written as its number: `2026`. -/
instance (year : ℕ) : OfNat TaxYear year := ⟨⟨year⟩⟩

/-- The tax year before. -/
def TaxYear.before (y : TaxYear) : TaxYear := ⟨y.year - 1⟩

/-- What a country does at a death to the share of a lot that passes. A share
can keep its basis or be given its value as its basis, and only one given its
value can realize a gain, so a carryover that realizes something cannot be
written down. -/
inductive Passing where
  /-- Its basis becomes its value, and nothing is realized. -/
  | stepUp
  /-- It is treated as sold at its value: the gain is realized, and the value
  is its basis. -/
  | deemSale
  /-- It keeps its basis, and nothing is realized. -/
  | carryOver
deriving DecidableEq, Repr

/-- Whether a treatment is a year's law or an assumption about it. Law for a
year that has not been enacted, such as every year after the current one, is
assumed, and says what is assumed. -/
inductive Standing where
  /-- Enacted law for its year. Its modules cite the sections they encode. -/
  | enacted
  /-- Not enacted for its year: what the treatment assumes its law will be. -/
  | assumed (assumption : String)
deriving DecidableEq, Repr

/-- What a country's law reads of a person, from their facts
(`TaxTreatment.view`). -/
structure Legal (Person : Type) where
  /-- Whether the country taxes the person. It taxes nothing of the record of
  someone it does not (`TaxTreatment.taxedOf`). -/
  taxes : Bool
  /-- The person's spouse for the country's purposes: who survives them at
  their death, and whose acquisitions count against their loss. -/
  spouse : Option Person

/-- When a country's rule at a death applies, relative to the death:
immediately before it, reading the facts as they stood then (ITA s. 70(5)(a),
"immediately before the taxpayer's death"), or at it, reading them as the
death leaves them (IRC §1014(a)(1), "at the date of the decedent's death"). -/
inductive Moment where
  | immediatelyBefore
  | atDeath
deriving DecidableEq, Repr

/-- Every year has the days of each month that year 1, not a leap year, has. -/
theorem daysIn_one_le (year month : ℕ) : daysIn 1 month ≤ daysIn year month := by
  have : leap 1 = false := by decide
  unfold daysIn
  rw [this]
  split_ifs <;> simp_all

/-- **A day a year's tax is paid on**, told relative to the year: a month and
a day of it, in the tax year itself or in the next (`next`). The day is one
every year has, so it names a date in every year (`on`), and a day that does
not exist cannot be written down. -/
structure Payday where
  next : Bool
  month : ℕ
  day : ℕ
  month_valid : 1 ≤ month ∧ month ≤ 12 := by decide
  day_valid : 1 ≤ day ∧ day ≤ daysIn 1 month := by decide
deriving DecidableEq, Repr

/-- The date a payday is in tax year `year`'s payments. -/
def Payday.on (p : Payday) (year : TaxYear) : Date :=
  ⟨year.year + if p.next then 1 else 0, p.month, p.day, p.month_valid,
    ⟨p.day_valid.1, p.day_valid.2.trans (daysIn_one_le _ _)⟩⟩

/-- **When a country's tax for a year is paid**: instalments on account, each
on its day and a share of the year's base, what the year before's returns
make it (`Assessment.base`), never more than the household's estimate of the
year's tax by then; and the balance, what the year's tax less its refund
leaves after what was paid on account of it, on its due day, or when the
year is assessed if that is later. Tax withheld at source toward the year is
paid on account of it; whether it also counts toward the instalments, as
paid on the day it is withheld, is the law's (`countsWithheld`), and so
whether the estimate is of the tax or of the tax less what was withheld. -/
structure Paying where
  instalments : List (Payday × Rate)
  due : Payday
  countsWithheld : Bool

/-- **The instalments due**, of `base`, in tax year `year`, as each day comes:
the shares of the base the instalments up to and including its day make
(`before`, those before them), or the household's estimate `cap` of the
year's tax by the day if that is less, less what is `credited` as paid on
account of the year by the day, never below nothing. So a shortfall is made
up at the next instalment, a payment that runs ahead, or tax withheld that
counts, lowers the next, and an estimate that grows is caught up with up to
the shares. -/
def Paying.owing (year : TaxYear) (base : ℕ) (cap credited : Date → ℕ) :
    List (Payday × Rate) → (before : ℕ) → List (Date × ℕ)
  | [], _ => []
  | (day, share) :: rest, before =>
    (day.on year, min (before + share.of base) (cap (day.on year)) - credited (day.on year)) ::
      Paying.owing year base cap credited rest (before + share.of base)

/-- **Whether an instalment toward `year` falls in `month`**: the day of one of
the instalments, in the year or the next, is in the month. -/
def Paying.fallsIn (p : Paying) (year : TaxYear) (month : Month) : Bool :=
  p.instalments.any fun i => decide ((i.1.on year).toMonth = month)

/-- One country's tax rules for the tax year `year`, as far as the theorems use
them. `Person` is everyone a run can involve, `Wrapper` whatever kinds of
account there are, `Status` whatever the law reads of a person besides their
membership and marriage, and `Rates` the shape of the country's rates; all
but `Person` are the treatments' business. The same treatment applies to every
household, whoever its members are. -/
structure TaxTreatment (year : TaxYear) (Person Wrapper Status Rates : Type) where
  /-- Whether these rules are the year's enacted law or an assumption. -/
  standing : Standing
  /-- The year's rates, such as a bracket schedule for each filing. -/
  rates : Rates
  /-- What the country reads of a person from their facts: whether it taxes
  them, and their spouse for its purposes. -/
  view : Facts Person Status → Legal Person
  /-- When its rule at a death applies, relative to the death. -/
  moment : Moment
  /-- Whether the country shelters an account with this wrapper. A lot in an
  account it shelters keeps its basis at a death, and a loss whose replacement
  is bought in one is denied. -/
  shelters : Wrapper → Bool
  /-- Whether the country pools identical properties in an account with this
  wrapper: keeps one cost for each taxpayer's shares of a security in every
  such account, rather than one for each lot (`Key.of`). -/
  pools : Wrapper → Bool
  /-- How the country counts a block of an account at a death, told how the
  account is held, each owner's shares of the block, who died, and the spouse
  who survives them with the facts about them, if one does. Only the dead
  person's part of the block in the count is used: the shares the death
  changes. -/
  counts : Holding Person → Ownership Person → Person → Option (Person × Status) → Ownership Person
  /-- What a death does to the share of a lot that passes, given the facts
  about the person who died and about the spouse who survives them, if the
  share passes to one. -/
  atDeath : Status → Option Status → Passing
  /-- How the country matches a loss to the shares that replace it: a wash
  sale (IRC §1091) or a superficial loss (ITA s. 54). -/
  replacing : Replacing
  /-- When the year's tax is paid: instalments during the year, and the
  balance on its due day. -/
  paying : Paying
  /-- **What of the year's rates a later year keeps** when its law is assumed
  from this year's (`assume`): a provision the law enacts only through some
  year, such as §151(d)(5)(C)'s deduction for seniors, applies in no year
  after its own end. By default every rate is kept: rates that enact no
  provision with an end. -/
  lapse : TaxYear → Rates → Rates := fun _ rates => rates

namespace TaxTreatment

variable {year : TaxYear} {Person Wrapper Status Rates Account : Type}

/-- Assume that the rules of `t` are the law for a later year: the same rules,
marked as assumed, saying so in `assumption`, with the rates the later year
keeps (`lapse`): each provision enacted only through an earlier year has
ended. A simulation that runs past the current year uses treatments like this
one, so its results show which years' law they assume. -/
def assume (t : TaxTreatment year Person Wrapper Status Rates) (later : TaxYear) (assumption : String) :
    TaxTreatment later Person Wrapper Status Rates :=
  { t with standing := .assumed assumption, rates := t.lapse later t.rates }

/-- An assumed treatment is marked as assumed, with its assumption, keeps
every rule of the treatment it assumes, and has the rates the later year
keeps of its rates. -/
theorem assume_rules (t : TaxTreatment year Person Wrapper Status Rates) (later : TaxYear) (assumption : String) :
    (t.assume later assumption).standing = .assumed assumption ∧
      (t.assume later assumption).shelters = t.shelters ∧
      (t.assume later assumption).pools = t.pools ∧
      (t.assume later assumption).atDeath = t.atDeath ∧
      (t.assume later assumption).replacing = t.replacing ∧
      (t.assume later assumption).rates = t.lapse later t.rates ∧
      (t.assume later assumption).view = t.view ∧ (t.assume later assumption).moment = t.moment ∧
      (t.assume later assumption).paying = t.paying ∧ (t.assume later assumption).lapse = t.lapse :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end TaxTreatment

/-- The law of tax year `year` for a household whose books `Jurisdiction` keeps:
each one's treatment for that year, with rates of its own shape (`Rates j`). -/
abbrev Laws (Jurisdiction Person Wrapper Status : Type) (Rates : Jurisdiction → Type) (year : TaxYear) :=
  (j : Jurisdiction) → TaxTreatment year Person Wrapper Status (Rates j)

/-! ## At a death, on the books -/

namespace Passing

variable {Person : Type} [DecidableEq Person]

/-- The owners of a block other than `died`, with their shares, if they hold
any. -/
def others (shares : Ownership Person) (died : Person) : Option (Ownership Person) :=
  if pos : 0 < shares.total - shares.weightOf died then
    some { owners := shares.owners.filter fun entry => entry.1 ≠ died
           once := Ownership.nodup_filter _ _ shares.once
           someWeight := by
             have := Ownership.sum_filter_ne died shares.owners
             simp only [Ownership.total, Ownership.weightOf] at pos
             omega }
  else none

/-- The shares of `member` that a country, counting a block as `count`, treats
as `died`'s at the death, where the owners hold `shares`. The dead owner's
part of the block in the count is first their own shares; if the count makes
more of it theirs than they hold, as §2040(b) counts one-half of a spouse's
joint interest whatever each furnished, the rest comes from the other owners,
in proportion to what each holds. -/
def counted (shares count : Ownership Person) (died member : Person) : ℕ :=
  if member = died then min (count.partOf shares.total died) (shares.weightOf died)
  else (others shares died).elim 0 (·.partOf (count.partOf shares.total died - shares.weightOf died) member)

/-- **No owner is counted more shares than they hold.** -/
theorem counted_le [Fintype Person] (shares count : Ownership Person) (died member : Person) :
    counted shares count died member ≤ shares.weightOf member := by
  unfold counted
  split
  · rename_i same; subst same; exact Nat.min_le_right _ _
  · rename_i other
    unfold others
    split
    · rename_i pos
      have whole : count.partOf shares.total died ≤ shares.total :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ died)).trans
          (count.sum_partOf shares.total).le
      have total := Ownership.sum_filter_ne died shares.owners
      refine (Ownership.partOf_le _ _ ?_ member).trans (le_of_eq ?_)
      · simp only [Ownership.total, Ownership.weightOf] at total pos whole ⊢
        omega
      · exact Ownership.amountOf_filter_ne died member other shares.owners
    · exact Nat.zero_le _

/-- **`member`'s part of a block that a country, counting it as `count`, steps up at `died`'s death**, in
parts of a share, `parts` of them to each. The law counts a fraction of the block's value as the dead
owner's, `count`'s weight of them over all its weights, as §2040(b)(1) counts one-half of spouses' joint
interest: a fraction, not a number of whole shares, so half of a block of three shares is a share and a
half. `parts` is a number the weights' total divides (`TaxTreatment.parts`), so nothing is rounded. As in
`counted`, it is first the dead owner's own, and the rest comes from the other owners, in proportion to
what each holds. -/
def countedParts (shares count : Ownership Person) (parts : ℕ) (died member : Person) : ℕ :=
  let theirs := shares.total * (count.weightOf died * (parts / count.total))
  if member = died then min theirs (shares.weightOf died * parts)
  else (others shares died).elim 0 (·.partOf (theirs - shares.weightOf died * parts) member)

/-- **An owner with no shares is counted no part.** -/
theorem countedParts_none (shares count : Ownership Person) (parts : ℕ) (died member : Person)
    (none : shares.weightOf member = 0) : countedParts shares count parts died member = 0 := by
  unfold countedParts
  simp only
  split
  · rename_i same; subst same; simp [none]
  · rename_i other
    unfold others
    split
    · refine Ownership.partOf_eq_zero _ _ _ ?_
      exact (Ownership.amountOf_filter_ne died member other shares.owners).trans none
    · rfl

/-- **The parts counted are the law's fraction of the block, exactly**: over every member they add up to
the block's shares times the dead owner's weight in the count over all its weights. -/
theorem sum_countedParts [Fintype Person] (shares count : Ownership Person) {parts : ℕ} (died : Person)
    (divides : count.total ∣ parts) :
    (∑ member, countedParts shares count parts died member) * count.total =
      count.weightOf died * (shares.total * parts) := by
  obtain ⟨k, rfl⟩ := divides
  have weighed : 0 < count.total := count.someWeight
  have le : count.weightOf died ≤ count.total := Ownership.amountOf_le_sum died count.owners
  have quot : count.total * k / count.total = k := Nat.mul_div_cancel_left k weighed
  suffices h : ∑ member, countedParts shares count (count.total * k) died member =
      shares.total * (count.weightOf died * k) by rw [h]; ac_rfl
  have most : shares.total * (count.weightOf died * k) ≤ shares.total * (count.total * k) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ died)]
  have own : countedParts shares count (count.total * k) died died =
      min (shares.total * (count.weightOf died * k)) (shares.weightOf died * (count.total * k)) := by
    simp [countedParts, quot]
  rw [own]
  have total := Ownership.sum_filter_ne died shares.owners
  by_cases pos : 0 < shares.total - shares.weightOf died
  · have rest : ∑ member ∈ Finset.univ.erase died, countedParts shares count (count.total * k) died member =
        shares.total * (count.weightOf died * k) - shares.weightOf died * (count.total * k) := by
      obtain ⟨o, ho, hw⟩ : ∃ o, others shares died = some o ∧ o.weightOf died = 0 := by
        refine ⟨_, dite_eq_left pos, ?_⟩
        simp only [Ownership.weightOf]
        exact Ownership.amountOf_eq_zero _ _ (by simp)
      have each := o.sum_partOf (shares.total * (count.weightOf died * k) - shares.weightOf died * (count.total * k))
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ died), o.partOf_eq_zero _ died hw, Nat.zero_add] at each
      rw [← each]
      refine Finset.sum_congr rfl fun member mem => ?_
      simp [countedParts, Finset.ne_of_mem_erase mem, ho, quot]
    rw [rest]; omega
  · have rest : ∑ member ∈ Finset.univ.erase died, countedParts shares count (count.total * k) died member = 0 := by
      refine Finset.sum_eq_zero fun member mem => ?_
      have no : others shares died = none := dite_eq_right pos
      simp [countedParts, Finset.ne_of_mem_erase mem, no]
    have all : shares.weightOf died = shares.total := by
      simp only [Ownership.total, Ownership.weightOf] at pos total ⊢
      omega
    rw [rest, all, Nat.add_zero, Nat.min_eq_left most]

/-- **The law's step of a lot's cost toward its value**, one rounding for the step: a lot of `whole`
shares, or parts of them, `counted` of them the dead owner's by the country's count, costing `basis` in all and worth
`value` in all, costs after the death the cost moved toward the value by the counted fraction,
`basis + counted/whole × (value - basis)` rounded to the nearest cent, or less the same if the value is
below the cost; the value itself when the whole lot is counted (IRC §1014(a), (b)(9); §2040(b)). -/
def stepped (basis value counted whole : ℕ) : ℕ :=
  if whole ≤ counted then value
  else if basis ≤ value then basis + nearest ((value - basis) * counted) whole
  else basis - nearest ((basis - value) * counted) whole

/-- **A lot counted whole is stepped to its value.** -/
theorem stepped_whole (basis value whole : ℕ) : stepped basis value whole whole = value := by
  simp [stepped]

/-- **A lot of which none is counted keeps its cost.** -/
theorem stepped_none (basis value whole : ℕ) (pos : 0 < whole) : stepped basis value 0 whole = basis := by
  have : nearest 0 whole = 0 := by simp [nearest]
  by_cases le : basis ≤ value <;> simp [stepped, Nat.pos_iff_ne_zero.mp pos, le, this]

omit [DecidableEq Person] in
/-- Those of `w`'s weights that are not nothing, as the owners of an amount to divide, if there are any. -/
def weighing [FinEnum Person] (w : Person → ℕ) : Option (Ownership Person) :=
  if positive : 0 < ((FinEnum.toList Person).map w).sum then
    some ⟨((FinEnum.toList Person).filter fun p => decide (0 < w p)).map fun p => (p, w p),
      by
        have same : (((FinEnum.toList Person).filter fun p => decide (0 < w p)).map fun p => (p, w p)).map (·.1)
            = (FinEnum.toList Person).filter fun p => decide (0 < w p) := by
          simp [List.map_map, Function.comp_def]
        rw [same]
        exact FinEnum.nodup_toList.filter _,
      by
        have key : ∀ l : List Person, ((l.filter fun p => decide (0 < w p)).map w).sum = (l.map w).sum := by
          intro l
          induction l with
          | nil => rfl
          | cons x rest ih =>
            by_cases pos : 0 < w x
            · simp [pos, ih]
            · have zero : w x = 0 := by omega
              simp [zero, ih]
        have e : (((FinEnum.toList Person).filter fun p => decide (0 < w p)).map fun p => (p, w p)).map (·.2)
            = ((FinEnum.toList Person).filter fun p => decide (0 < w p)).map w := by
          simp [List.map_map, Function.comp_def]
        have this : ((((FinEnum.toList Person).filter fun p => decide (0 < w p)).map fun p => (p, w p)).map (·.2)).sum
            = ((FinEnum.toList Person).map w).sum := by rw [e, key]
        rw [this]; exact positive⟩
  else none

variable {Jurisdiction Account Security : Type}

/-- The operation that gives `shares` of `member`'s under `key`, in country
`j`, the value `value` under this rule: a step-up or a deemed sale. A
carryover has none. -/
def op (passing : Passing) (j : Jurisdiction) (member : Person) (key : Key Account Security) (shares value : ℕ) :
    Option (Books.Op Jurisdiction Person Account Security) :=
  match passing with
  | .stepUp => some (.stepUp j member key shares value)
  | .deemSale => some (.deemSale j member key shares value)
  | .carryOver => none

/-- What this rule gives `shares` of the dead owner's shares of a block, worth
`value`, as they pass (`Books.pass`): their value, stepped up or realized. A
carryover gives none, nor does a rule that reaches no shares. -/
def valued (passing : Passing) (shares value : ℕ) : Option Valued :=
  if some : 0 < shares then
    match passing with
    | .stepUp => Option.some ⟨shares, value, false, some⟩
    | .deemSale => Option.some ⟨shares, value, true, some⟩
    | .carryOver => none
  else none

end Passing

/-! ### A country's rule on the books -/

namespace TaxTreatment

variable {year : TaxYear} {Wrapper Status Rates Jurisdiction Person Account Security : Type} [DecidableEq Person]
  [DecidableEq Account] [DecidableEq Security] [Fintype Account]

/-- The spouse who survives `died`, for `t`'s purposes, as `facts` stand: the
spouse `t` reads them to have, if a member. -/
def survivor (t : TaxTreatment year Person Wrapper Status Rates) (facts : Person → Facts Person Status) (died : Person) :
    Option Person :=
  (t.view (facts died)).spouse.filter fun spouse => (facts spouse).member

/-- What `t` does at `died`'s death to the share of `account` that passes to
`successors`: its rule, told the status of the person who died and of their
surviving spouse, if the share passes to that spouse alone. -/
def passing (t : TaxTreatment year Person Wrapper Status Rates) (facts : Person → Facts Person Status) (died : Person)
    (successors : Account → Ownership Person) (account : Account) : Passing :=
  t.atDeath (facts died).status
    (((t.survivor facts died).filter fun spouse => (successors account).members = [spouse]).map
      fun spouse => (facts spouse).status)

/-- `member`'s shares of the block `block`, in slot `slot` of `account`, that
`t`, country `j`'s law, reaches by `rule` at `died`'s death, each weighed by
`weigh` of the block's security: their counted shares (`Passing.counted`, by
`counts`, told the surviving spouse), if `t` does not shelter the account,
its rule there is `rule`, and the block falls under `key`; none otherwise. -/
def reached (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person) (successors : Account → Ownership Person)
    (rule : Passing) (member : Person) (key : Key Account Security)
    (weigh : Security → ℕ) (account : Account) (slot : ℕ) (block : Block Person Security) : ℕ :=
  if t.shelters (b.holdings.wrapper account) = false ∧ t.passing facts died successors account = rule ∧
      b.keyOf account slot block.security j = key then
    Passing.counted block.owners (t.counts (b.holdings.holding account) block.owners died
      ((t.survivor facts died).map fun spouse => (spouse, (facts spouse).status))) died member * weigh block.security
  else 0

variable [FinEnum Person] [FinEnum Account]

/-- How `t` counts the shares of a block of `account`, held as `shares`, at `died`'s death (`counts`, told the
surviving spouse). -/
def counting (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (facts : Person → Facts Person Status) (died : Person) (account : Account) (shares : Ownership Person) :
    Ownership Person :=
  t.counts (b.holdings.holding account) shares died
    ((t.survivor facts died).map fun spouse => (spouse, (facts spouse).status))

/-- **The parts a share is counted in at `died`'s death**: the weights `t` counts each block's owners by, all
multiplied together, so that the fraction it counts of every block is a whole number of parts of its shares. -/
def parts (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (facts : Person → Facts Person Status) (died : Person) : ℕ :=
  ((FinEnum.toList Account).flatMap fun account => (b.holdings.lots account).filterMap fun slot =>
    slot.map fun block => (t.counting b facts died account block.owners).total).prod

omit [FinEnum Person] in
/-- There is at least one part to a share. -/
theorem parts_pos (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (facts : Person → Facts Person Status) (died : Person) : 0 < t.parts b facts died := by
  have product : ∀ l : List ℕ, (∀ n ∈ l, 0 < n) → 0 < l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons n rest ih =>
      intro each
      rw [List.prod_cons]
      exact Nat.mul_pos (each n (by simp)) (ih fun m mem => each m (by simp [mem]))
  refine product _ fun n mem => ?_
  simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at mem
  obtain ⟨_, -, _, -, _, -, rfl⟩ := mem
  exact Ownership.someWeight _

omit [FinEnum Person] in
/-- **Each block's weights divide the parts**, so its fraction is counted without rounding. -/
theorem total_dvd_parts (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (facts : Person → Facts Person Status) (died : Person) {account : Account} {slot : ℕ} {block : Block Person Security}
    (found : (b.holdings.lots account)[slot]? = some (some block)) :
    (t.counting b facts died account block.owners).total ∣ t.parts b facts died := by
  refine List.dvd_prod ?_
  simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨account, FinEnum.mem_toList _, _, List.mem_of_getElem? found, block, rfl, rfl⟩

/-- `member`'s part of the block `block`, in slot `slot` of `account`, that `t`, country `j`'s law, steps up at
`died`'s death, in `parts` of a share (`Passing.countedParts`), if `t` does not shelter the account, its rule
there is a step-up, and the block falls under `key`; none otherwise. -/
def steppedParts (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person) (successors : Account → Ownership Person)
    (member : Person) (key : Key Account Security) (account : Account) (slot : ℕ) (block : Block Person Security) : ℕ :=
  if t.shelters (b.holdings.wrapper account) = false ∧ t.passing facts died successors account = .stepUp ∧
      b.keyOf account slot block.security j = key then
    Passing.countedParts block.owners (t.counting b facts died account block.owners) (t.parts b facts died) died member
  else 0

/-- What `member` acquires by the death of the lot under `key` that the country counts, in `parts` of a share:
their own shares it counts as the dead owner's, and their part of the dead owner's counted shares of each
block, as the block's account passes them (`successors`). -/
def acquired (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person)
    (successors : Account → Ownership Person) (key : Key Account Security) (member : Person) : ℕ :=
  b.holdings.sum fun account slot block =>
    (if member = died then 0 else t.steppedParts b j facts died successors member key account slot block) +
      (successors account).partOf (t.steppedParts b j facts died successors died key account slot block) member

/-- **Whether `t`, country `j`'s law, steps up the block in slot `slot` of `account` whole at `died`'s
death**: it counts every part of the block as the dead owner's under its step-up (`steppedParts`), so the
block takes its value as its cost (`Passing.stepped_whole`). A block of which it counts only part, as
§2040(b) counts one-half of spouses' joint interest, it steps up in part. -/
def stepsWhole (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person)
    (successors : Account → Ownership Person) (account : Account) (slot : ℕ) (block : Block Person Security) : Bool :=
  decide (0 < block.shares ∧ block.shares * t.parts b facts died ≤ ((FinEnum.toList Person).map fun member =>
    t.steppedParts b j facts died successors member (b.keyOf account slot block.security j) account slot block).sum)

/-- **The cost `member`'s whole record under `key` has after the step-up at `died`'s death** in country `j`,
whose law is `t`, the shares having passed (`mid` the books after they did; `b` the books before). The lot's (or
pool's) cost after is the law's one formula on the whole of it (`Passing.stepped`): the cost of every
member's record under the key in `mid`, the value of all its shares at `price` a share counted in `j`'s
currency by `count` (rounded once), and the fraction of it the country counts as the dead owner's, the law's
own (IRC §2040(b)(1), one-half) and not one rounded to whole shares (`Passing.sum_countedParts`).
The step, a rise or a fall, is divided among those who acquire counted shares, in proportion to the shares
they acquire (`acquired`, `Ownership.partOf`, which adds up to the whole step), and each takes their own cost
less or plus their part: so the records after add up to the formula exactly, and a member who acquires no
counted share keeps their cost. -/
def stepCost (t : TaxTreatment year Person Wrapper Status Rates) (b mid : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person)
    (successors : Account → Ownership Person) (price : Security → ℕ) (count : ℕ → ℕ) (member : Person)
    (key : Key Account Security) : ℕ :=
  let counted := fun p => b.holdings.sum (t.steppedParts b j facts died successors p key)
  let whole := b.holdings.sum fun account slot block =>
    if b.keyOf account slot block.security j = key then block.shares else 0
  let value := count (Share.cents (b.holdings.sum fun account slot block =>
    if b.keyOf account slot block.security j = key then block.shares * price block.security else 0))
  let cost := fun p => ((mid.records j p).get key).elim 0 (·.basis)
  let before := ((FinEnum.toList Person).map cost).sum
  let after := Passing.stepped before value (((FinEnum.toList Person).map counted).sum)
    (whole * t.parts b facts died)
  let part := fun amount => ((Passing.weighing (t.acquired b j facts died successors key)).elim 0 (·.partOf amount member))
  if before ≤ after then cost member + part (after - before) else cost member - part (before - after)

/-- **What `t`, country `j`'s law, does on the books at `died`'s death to the shares it deems sold**, reading
`facts` as they stand at its legal moment (`moment`): for each member in `staying` and each key of their
record, the shares of theirs it counts as the dead owner's and deems sold (`reached`) are given their
value, once for the key (under a pool every block of the security at once, so the gain is the shares' value
less their cost as s. 47(1) averages it), paired with the account it is realized in: the first that holds
some of them. Whoever acquires them takes that value as their cost (ITA s. 70(5)(b)). The value is counted
in country `j`'s currency (`count`). A rule that steps up or carries over does nothing here. -/
def atDeathOn (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person)
    (successors : Account → Ownership Person) (price : Security → ℕ) (count : ℕ → ℕ) (staying : List Person) :
    List (Books.Op Jurisdiction Person Account Security × Account) :=
  staying.flatMap fun member =>
    ((b.records j member).entries.map (·.1)).flatMap fun key =>
      [Passing.deemSale].filterMap fun rule =>
        let part := t.reached b j facts died successors rule member key
        ((FinEnum.toList Account).find? fun account =>
            0 < Holdings.slotsSum (part (fun _ => 1) account) 0 (b.holdings.lots account)).bind fun account =>
          (rule.op j member key (b.holdings.sum (part fun _ => 1))
            (count (Share.cents (b.holdings.sum (part price))))).map (·, account)

/-- **What `t`, country `j`'s law, does on the books after `died`'s shares have passed (`mid`) to the shares
it steps up**: the whole record of each member who acquires counted shares, under each key it holds, is
given the cost `stepCost` says. -/
def steppedOn (t : TaxTreatment year Person Wrapper Status Rates) (b mid : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person)
    (successors : Account → Ownership Person) (price : Security → ℕ) (count : ℕ → ℕ) :
    List (Books.Op Jurisdiction Person Account Security × Account) :=
  (FinEnum.toList Person).flatMap fun member =>
    ((mid.records j member).entries.map (·.1)).flatMap fun key =>
      if 0 < t.acquired b j facts died successors key member ∧ 0 < (mid.records j member).sharesAt key then
        match (FinEnum.toList Account).find? fun account =>
            0 < Holdings.slotsSum (fun slot block => if b.keyOf account slot block.security j = key then block.shares else 0)
              0 (b.holdings.lots account) with
        | some account => [(Books.Op.stepUp j member key ((mid.records j member).sharesAt key)
            (t.stepCost b mid j facts died successors price count member key), account)]
        | none => []
      else []

/-- **The step-ups are never refused**: each gives a member's whole record under a key it holds the cost
`stepCost` says. -/
theorem steppedOn_setsCost (t : TaxTreatment year Person Wrapper Status Rates) (b mid : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person)
    (successors : Account → Ownership Person) (price : Security → ℕ) (count : ℕ → ℕ) :
    ∀ x ∈ t.steppedOn b mid j facts died successors price count,
      x.1.SetsCost fun j member => (mid.records j member).sharesAt := by
  intro x mem
  simp only [steppedOn, List.mem_flatMap] at mem
  obtain ⟨member, -, key, -, mem⟩ := mem
  split at mem
  · rename_i ok
    split at mem
    · simp only [List.mem_singleton] at mem
      subst mem
      exact ⟨ok.2, le_rfl⟩
    · simp at mem
  · simp at mem

/-- **A country's rule at a death is never refused.** Each of its step-ups and
deemed sales gives some shares their value, and never more than the member
holds under the key: no owner is counted more shares of a block than they
hold (`Passing.counted_le`), and a record holds under a key each of its
member's shares of every block under it. -/
theorem atDeathOn_setsCost (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person)
    (successors : Account → Ownership Person) (price : Security → ℕ) (count : ℕ → ℕ) (staying : List Person) :
    ∀ x ∈ t.atDeathOn b j facts died successors price count staying,
      x.1.SetsCost fun j member => (b.records j member).sharesAt := by
  intro x mem
  simp only [atDeathOn, List.mem_flatMap, List.mem_filterMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at mem
  obtain ⟨member, -, key, -, rule, -, account, found, op, is_op, rfl⟩ := mem
  set part := t.reached b j facts died successors rule member key
  have some : 0 < b.holdings.sum (part fun _ => 1) := by
    have := List.find?_some found
    simp only [decide_eq_true_eq] at this
    exact this.trans_le (b.holdings.slots_le_sum _ account)
  have le : b.holdings.sum (part fun _ => 1) ≤ (b.records j member).sharesAt key := by
    rw [b.agrees]
    refine b.holdings.sum_mono _ _ fun account slot block => ?_
    simp only [part, reached, Holdings.under_eq]
    split
    · rename_i reach
      have at_key : Key.of (b.pools j) b.holdings.wrapper account slot block.security = key := by
        simpa [Books.keyOf] using reach.2.2
      simp only [at_key, ↓reduceIte, Nat.mul_one]
      exact Passing.counted_le _ _ _ _
    · exact Nat.zero_le _
  cases rule <;> simp only [Passing.op, Option.some.injEq, reduceCtorEq] at is_op <;> subst is_op <;> exact ⟨some, le⟩

end TaxTreatment
end Merrillfront
