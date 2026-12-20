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
stay, key by key before (`atDeathOn`). It is never refused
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
make it (`Assessment.base`); and the balance, what the year's tax less its
refund leaves after what was paid on account of it, on its due day, or when
the year is assessed if that is later. Tax withheld at source toward the year
is paid on account of it; whether it also counts toward the instalments, as
paid on the day it is withheld, is the law's (`countsWithheld`). -/
structure Paying where
  instalments : List (Payday × Rate)
  due : Payday
  countsWithheld : Bool

/-- **The instalments due**, of `base`, in tax year `year`, as each day comes:
the shares of the base the instalments up to and including its day make
(`before`, those before them), less what is `credited` as paid on account
of the year by the day, never below nothing. So a shortfall is made up at the
next instalment, and a payment that runs ahead, or tax withheld that counts,
lowers the next. -/
def Paying.owing (year : TaxYear) (base : ℕ) (credited : Date → ℕ) :
    List (Payday × Rate) → (before : ℕ) → List (Date × ℕ)
  | [], _ => []
  | (day, share) :: rest, before =>
    (day.on year, before + share.of base - credited (day.on year)) :: Paying.owing year base credited rest (before + share.of base)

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

/-- **What `t`, country `j`'s law, gives `died`'s shares of the block in slot
`slot` of `account` as they pass to `successors`**, reading `facts` as they
stand at its legal moment (`moment`): the shares of theirs it reaches
(`reached`) go at their value at `price` a share, stepped up or deemed sold,
and the rest at their cost (`Books.pass`). Taken out of a pool, shares take
its average cost, which taking them does not change (s. 47(1)); so where a
rule reaches a pool only in part, whoever acquires the shares it reaches
takes them at their value (ITA s. 70(5)(b); IRC §1014(a)), and whoever
acquires the others takes them at the cost they had to the dead owner, the
pool's average before the death (s. 70(6)(d)(ii): "its adjusted cost base
to the taxpayer immediately before the death").

The shares' value is counted in country `j`'s currency: `count` is how `j` counts cents of the
household's cash on the day (the way it counts a trade's proceeds), applied to the value rounded to
cents. -/
def valued (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person)
    (successors : Account → Ownership Person) (price : Security → ℕ) (count : ℕ → ℕ) (account : Account) (slot : ℕ) :
    Option Valued :=
  ((b.holdings.lots account)[slot]?).join.bind fun block =>
    let rule := t.passing facts died successors account
    let part := fun weigh =>
      t.reached b j facts died successors rule died (b.keyOf account slot block.security j) weigh account slot block
    rule.valued (part fun _ => 1) (count (Share.cents (part price)))

omit [FinEnum Person] [FinEnum Account] in
/-- **At par `valued` is the valuation at one price**: counting the value as it is, in cents. -/
theorem valued_id (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person)
    (successors : Account → Ownership Person) (price : Security → ℕ) (account : Account) (slot : ℕ) :
    t.valued b j facts died successors price id account slot =
      ((b.holdings.lots account)[slot]?).join.bind fun block =>
        let rule := t.passing facts died successors account
        let part := fun weigh =>
          t.reached b j facts died successors rule died (b.keyOf account slot block.security j) weigh account slot block
        rule.valued (part fun _ => 1) (Share.cents (part price)) := rfl

/-- **What `t`, country `j`'s law, does on the books at `died`'s death to the
shares that stay**, reading `facts` as they stand at its legal moment
(`moment`): those of each member in `staying` that it counts as the dead
owner's. At a death these are a survivor's, as §2040(b) counts one-half of
spouses' joint interest whatever each furnished, the dead owner's own being
given their value as they pass (`valued`); at a departure, the departing
person's own, which stay theirs (s. 128.1(4)(c)). For each such member, each
key of their record, and each rule that gives shares their value, the shares
it reaches (`reached`) are given their value at `price` a share, in one
step-up or deemed sale, paired with the account it is realized in: the first
that holds some of them. A carryover does nothing. Under a pool every block
of the security is given its value at once, so the gain is the shares' value
less their cost as s. 47(1) averages it; rebasing block by block would mix one
block's value into the cost of the next. The value is counted in country `j`'s currency (`count`, as
in `valued`). -/
def atDeathOn (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person)
    (successors : Account → Ownership Person) (price : Security → ℕ) (count : ℕ → ℕ) (staying : List Person) :
    List (Books.Op Jurisdiction Person Account Security × Account) :=
  staying.flatMap fun member =>
    ((b.records j member).entries.map (·.1)).flatMap fun key =>
      [Passing.stepUp, .deemSale].filterMap fun rule =>
        let part := t.reached b j facts died successors rule member key
        ((FinEnum.toList Account).find? fun account =>
            0 < Holdings.slotsSum (part (fun _ => 1) account) 0 (b.holdings.lots account)).bind fun account =>
          (rule.op j member key (b.holdings.sum (part fun _ => 1)) (count (Share.cents (b.holdings.sum (part price))))).map (·, account)

omit [FinEnum Person] in
/-- **At par `atDeathOn` is the rule at one price**: the value counted as it is, in cents. -/
theorem atDeathOn_id (t : TaxTreatment year Person Wrapper Status Rates) (b : Books Jurisdiction Person Account Security Wrapper)
    (j : Jurisdiction) (facts : Person → Facts Person Status) (died : Person)
    (successors : Account → Ownership Person) (price : Security → ℕ) (staying : List Person) :
    t.atDeathOn b j facts died successors price id staying =
      staying.flatMap fun member =>
        ((b.records j member).entries.map (·.1)).flatMap fun key =>
          [Passing.stepUp, .deemSale].filterMap fun rule =>
            let part := t.reached b j facts died successors rule member key
            ((FinEnum.toList Account).find? fun account =>
                0 < Holdings.slotsSum (part (fun _ => 1) account) 0 (b.holdings.lots account)).bind fun account =>
              (rule.op j member key (b.holdings.sum (part fun _ => 1)) (Share.cents (b.holdings.sum (part price)))).map (·, account) :=
  rfl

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
