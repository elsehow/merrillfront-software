module

public import Merrillfront.Simulator.Register.Spec
public import Merrillfront.Household.Spec

/-!
# What a death does

A death (`Death`) names who died, the spouse who survives them if one does,
and the heirs, which are the household's (`Household.death`). It runs on the
household's books, as one history, and is never refused
(`Household.die`):

1. **Each country's rule on the shares that stay**, under its treatment
   (`TaxTreatment.atDeathOn`): in every account the country does not
   shelter, a survivor's shares it counts as the dead person's
   (`TaxTreatment.counts`), as §2040(b) counts one-half of spouses' joint
   interest, are given their value, key by key, by a step-up or a deemed
   sale, unless its rule carries the share over (`TaxTreatment.atDeath`). The
   rule reads the facts at the country's legal moment of the death
   (`factsAt`): the status of the person who died, and of the spouse who
   survives them for its purposes, if the share passes to that spouse alone
   (`TaxTreatment.passing`).
2. **The shares pass.** The dead person's shares of each block pass to
   whoever takes their share of its account (`Books.pass`, by
   `Death.successorsOf`): the surviving joint owners alike, by survivorship,
   if it was held jointly, and otherwise the surviving spouse, or else the
   heirs in their shares. In each country they leave the dead person's record
   at their cost, and go at the value its rule gives those it counts as the
   dead person's (`TaxTreatment.valued`) and at that cost for the rest. So
   where a rule reaches a pool only in part, whoever acquires the shares it
   reaches takes them at their value (ITA s. 70(5)(b)) and whoever acquires
   the others takes them at their cost to the dead person, the pool's average
   (s. 70(6)(d)(ii)). A deemed sale's gain is recorded on the day of the
   death, in the block's account.
3. **The holdings pass.** Each account comes to be held as `Death.passHolding`
   says: the ownership passes as `Ownership.passTo` passes it, and a joint
   holding stays joint while two owners or more are left.

What is proved, for every ownership, every death, every treatment and every
household:

1. **After a death the dead person owns nothing.** They are no owner of any
   account, so no part of any income is divided to them
   (`Death.passHolding_died`).
2. **Their share passes as the account is held.** Everyone else's share of
   an account is what it was, plus their part of the dead person's share
   (`Death.passHolding_share`).
3. **A death is never refused** (`Household.die_isSome`): no country counts
   an owner more shares than they hold (`Household.rules_setsCost`), and
   passing realizes nothing for anyone but the dead person
   (`Household.run_passing`).
4. **A death runs on the books as one history, recorded** (`Household.die_spec`):
   it deposits, withdraws and receives nothing, so each country's books
   balance by what it stepped up and realized (`Books.run_balances`); each
   member's record grows by exactly the gains it reports them realizing; the
   holdings pass; and the facts, the heirs and every wrapper stay as they
   were.
-/

@[expose] public section

namespace Merrillfront

variable {Person : Type} [DecidableEq Person]

/-! ## A death -/

/-- A member's death: who died, the spouse who survives them if one does, and
the heirs, with their shares, who inherit if no spouse does. Neither the
spouse nor an heir is the member who died. A household's death takes the
heirs from the household (`Household.death`). What each country needs to know
about the people, such as citizenship or residence, is the household's
facts. -/
structure Death (Person : Type) where
  died : Person
  spouse : Option Person
  heirs : Ownership Person
  spouse_alive : spouse ≠ some died := by decide
  heirs_alive : died ∉ heirs.members := by decide

namespace Ownership

/-- A joint holding has two owners or more, so one of them survives any death. -/
theorem survivor_left (owners : Ownership Person) (died : Person)
    (several : 2 ≤ owners.members.length) : owners.members.filter (· ≠ died) ≠ [] := by
  intro none_left
  have all : owners.members = List.replicate owners.members.length died :=
    List.eq_replicate_iff.mpr ⟨rfl, fun member found => by
      simpa using List.filter_eq_nil_iff.mp none_left member found⟩
  have once : (List.replicate owners.members.length died).Nodup := all ▸ owners.once
  have := List.nodup_replicate.mp once
  omega

/-- The joint owners who survive `died`, each counted alike. By the nature of
joint tenancy, the right of survivorship, a dead joint owner's interest passes
to the surviving joint owners, who hold equal undivided interests, so each
takes an equal part of it. Whom a will or a beneficiary designation names
does not matter. -/
def survivors (owners : Ownership Person) (died : Person) (several : 2 ≤ owners.members.length) :
    Ownership Person :=
  alike (owners.members.filter (· ≠ died)) (owners.once.filter _) (survivor_left owners died several)

end Ownership

namespace Death

open Ownership

omit [DecidableEq Person] in
/-- Use the named recipients for property held alone or in common when
succession has already been resolved. Joint holdings still use survivorship.
Recipients may be outside the household. Country rules read family and
residence facts independently of the resolved ownership. -/
def toRecipients (died : Person) (recipients : Ownership Person)
    (other : died ∉ recipients.members) : Death Person :=
  ⟨died, none, recipients, by simp, other⟩

/-- Who the dead person's share of an account held alone or in common passes
to: all of it to the surviving spouse, or, if there is none, to the heirs in
their shares. -/
def successors (d : Death Person) : Ownership Person :=
  match d.spouse with
  | some spouse => .sole spouse
  | none => d.heirs

/-- The ownership of an account held alone or in common after `d`: the dead
person's share passes to their successors (`Ownership.passTo`). -/
def pass (d : Death Person) (o : Ownership Person) : Ownership Person :=
  o.passTo d.died d.successors

omit [DecidableEq Person] in
theorem died_not_successor (d : Death Person) : d.died ∉ d.successors.members := by
  obtain ⟨died, spouse, heirs, spouse_alive, heirs_alive⟩ := d
  cases spouse with
  | none => exact heirs_alive
  | some spouse =>
    simp only [successors, Ownership.sole, Ownership.members_alike, List.mem_singleton]
    exact fun same => spouse_alive (same ▸ rfl)

/-! ## What a death does to ownership -/

/-- **The dead person's share passes to their successors.** Every other
member's share of an account is what it was, plus their share of the
succession times the dead person's share of the account: all of it to a
surviving spouse, or each heir's part of it. -/
theorem pass_share (d : Death Person) (o : Ownership Person) (member : Person)
    (alive : member ≠ d.died) :
    (d.pass o).share member = o.share member + o.share d.died * d.successors.share member :=
  o.passTo_share d.died d.successors member alive

/-- **After a death the dead person owns nothing.** They are no owner of any
account, so no part of any income is divided to them. -/
theorem pass_died (d : Death Person) (o : Ownership Person) :
    d.died ∉ (d.pass o).members ∧ ∀ income, (d.pass o).partOf income d.died = 0 :=
  o.passTo_died d.died d.successors d.died_not_successor

/-- Who takes the dead person's share of an account, by how it is held. Held
jointly with right of survivorship, the surviving joint owners take it, by
survivorship (`survivors`). Held alone or in common, it passes to the
successors: the surviving spouse, or else the heirs. -/
def successorsOf (d : Death Person) : Holding Person → Ownership Person
  | .inCommon _ => d.successors
  | .joint owners several => survivors owners d.died several

theorem died_not_successorOf (d : Death Person) (holding : Holding Person) :
    d.died ∉ (d.successorsOf holding).members := by
  cases holding with
  | inCommon owners => exact d.died_not_successor
  | joint owners several => simp [successorsOf, survivors]

/-- How an account is held after `d`. Held alone or in common, the dead
person's share passes to the successors (`pass`). Held jointly, it passes to
the surviving joint owners by survivorship, and the holding stays joint while
two owners or more are left; with one left, it is held alone. -/
def passHolding (d : Death Person) : Holding Person → Holding Person
  | .inCommon owners => .inCommon (d.pass owners)
  | .joint owners several =>
    let after := owners.passTo d.died (survivors owners d.died several)
    if two : 2 ≤ after.members.length then .joint after two else .inCommon after

/-- Whatever the form, the ownership after a death is the dead person's share
passed to whoever the holding says takes it. -/
theorem ownership_passHolding (d : Death Person) (holding : Holding Person) :
    (d.passHolding holding).ownership = holding.ownership.passTo d.died (d.successorsOf holding) := by
  cases holding with
  | inCommon owners => rfl
  | joint owners several =>
    simp only [passHolding]
    split <;> rfl

/-- **After a death the dead person holds nothing**, however the account was
held. -/
theorem passHolding_died (d : Death Person) (holding : Holding Person) :
    d.died ∉ (d.passHolding holding).ownership.members ∧
      ∀ income, (d.passHolding holding).ownership.partOf income d.died = 0 := by
  rw [ownership_passHolding]
  exact passTo_died _ _ _ (d.died_not_successorOf holding)

/-- **Their share passes as the holding says.** Every other member's share of
an account is what it was, plus their share of whoever takes it times the
dead person's share: the surviving joint owners alike, by survivorship, of a
joint account; the successors of one held alone or in common. -/
theorem passHolding_share (d : Death Person) (holding : Holding Person) (member : Person)
    (alive : member ≠ d.died) :
    (d.passHolding holding).ownership.share member
      = holding.ownership.share member
        + holding.ownership.share d.died * (d.successorsOf holding).share member := by
  rw [ownership_passHolding]
  exact passTo_share _ _ _ member alive

end Death

namespace Household

variable {Jurisdiction Person Account Security Wrapper Status Item Carry : Type} {Rates : Jurisdiction → Type} [DecidableEq Person] [DecidableEq Account]
  [DecidableEq Security] [Fintype Account] {year : TaxYear}

/-- The spouse who survives `died`, as the household's facts say: the person
they married, if that person is a member. -/
def survivor (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (died : Person) : Option Person :=
  (h.facts died).spouse.filter fun spouse => (h.facts spouse).member

/-- Those of `died`'s heirs who are members, in their shares; if none is, the
heirs as named. -/
def heirsOf (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (died : Person) : Ownership Person :=
  ((h.heirs died).restrict fun heir => (h.facts heir).member).getD (h.heirs died)

theorem died_not_heir (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (died : Person) :
    died ∉ (h.heirsOf died).members := by
  unfold heirsOf
  cases is : (h.heirs died).restrict fun heir => (h.facts heir).member with
  | none => exact h.heirs_alive died
  | some kept => exact fun named => h.heirs_alive died (Ownership.members_restrict is named)

/-- The death of `died` in household `h`: the spouse who survives them, and
their heirs who are members, are the household's (`survivor`, `heirsOf`). -/
def death (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (died : Person) : Death Person where
  died := died
  spouse := h.survivor died
  heirs := h.heirsOf died
  spouse_alive := fun same => h.spouse_other died (Option.eq_some_of_filter_eq_some same)
  heirs_alive := h.died_not_heir died

variable [DecidableEq Jurisdiction] [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account]

/-- Everyone's facts at the legal moment of `died`'s death: as they stand
immediately before it, or as the death leaves them. -/
def factsAt (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (died : Person) :
    Moment → Person → Facts Person Status
  | .immediatelyBefore => h.facts
  | .atDeath => Life.died.apply died h.facts

/-- Who takes the dead person's share of each account at `d`, as it is held
(`Death.successorsOf`). -/
def successorsAt (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (d : Death Person) :
    Account → Ownership Person :=
  fun account => d.successorsOf (h.books.holdings.holding account)

/-- **Each block's passing at `d`**, under each country's law, each lot of a
security valued at `price` a share, each country counting the value in its own currency (`exchange`, as a trade's proceeds are), paired with its account: the dead
person's shares of the block pass to whoever takes their share of its account,
and each country first gives those its rule reaches their value
(`TaxTreatment.valued`), reading the facts at its legal moment of the death.
A deemed sale's gain is realized in the block's account. -/
def passes (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (d : Death Person) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ) :
    List (Books.Op Jurisdiction Person Account Security × Account) :=
  (FinEnum.toList Account).flatMap fun account => (List.range (h.books.holdings.lots account).length).map fun slot =>
    (.pass account slot d.died (h.successorsAt d account) fun j =>
      (law j).valued h.books j (h.factsAt d.died (law j).moment) d.died (h.successorsAt d) price (exchange j) account slot,
     account)

/-- Every account comes to be held as its holding passes at `d`. -/
def retitling (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry) (d : Death Person) :
    Books.Op Jurisdiction Person Account Security :=
  .retitle fun account => d.passHolding (h.books.holdings.holding account)

/-- Each block's passing at `d`, then each account's. -/
def passing (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (d : Death Person) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ) :
    List (Books.Op Jurisdiction Person Account Security) :=
  (h.passes law d price exchange).map (·.1) ++ [h.retitling d]

/-- **Each country's rule at `d`**, under its law, each lot of a security
valued at `price` a share, counted by each country in its own currency (`exchange j`): what `TaxTreatment.atDeathOn` does, reading the
facts at the country's legal moment of the death, with the account each gain
is realized in. Every country applies its rule, whether or not it taxes the
person who died: whoever acquires their shares takes the cost the rule gives
(ITA s. 70(5)(b); IRC §1014(a)), and a country taxes nothing of the record of
someone it does not tax (`TaxTreatment.taxedOf`). -/
def rules (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (d : Death Person) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ) :
    List (Books.Op Jurisdiction Person Account Security × Account) :=
  (FinEnum.toList Jurisdiction).flatMap fun j =>
    (law j).atDeathOn h.books j (h.factsAt d.died (law j).moment) d.died (h.successorsAt d) price (exchange j)
      ((FinEnum.toList Person).filter (· ≠ d.died))

omit [FinEnum Jurisdiction] [FinEnum Person] in
/-- Passing the blocks is never refused, and realizes nothing for anyone but
the person who died. -/
theorem run_passes (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (d : Death Person) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ)
    (b : Books Jurisdiction Person Account Security Wrapper) :
    ∃ after changes, b.run ((h.passes law d price exchange).map (·.1)) = some (after, changes) ∧
      ∀ j member, member ≠ d.died → (changes j member).gain = 0 := by
  have each : ∀ (ops : List (Books.Op Jurisdiction Person Account Security)),
      (∀ op ∈ ops, ∃ account slot successors valued, op = .pass account slot d.died successors valued) →
      ∀ b : Books Jurisdiction Person Account Security Wrapper, ∃ after changes, b.run ops = some (after, changes) ∧
        ∀ j member, member ≠ d.died → (changes j member).gain = 0 := by
    intro ops
    induction ops with
    | nil => intro _ b; exact ⟨b, 0, rfl, fun _ _ _ => rfl⟩
    | cons op rest ih =>
      intro each b
      obtain ⟨account, slot, successors, valued, rfl⟩ := each _ List.mem_cons_self
      obtain ⟨after, later, ran, none⟩ := ih (fun op mem => each op (List.mem_cons_of_mem _ mem))
        (b.pass account slot d.died successors valued).1
      refine ⟨after, (b.pass account slot d.died successors valued).2 + later, by simp [Books.run, Books.step, ran],
        fun j member other => ?_⟩
      have : ((b.pass account slot d.died successors valued).2 j member).gain = 0 := by
        simp only [Books.pass]; split
        · simp [other, Valued.report]
        · rfl
      simp [this, none j member other]
  exact each _ (fun op mem => by
    simp only [Household.passes, List.mem_map, List.mem_flatMap] at mem
    obtain ⟨_, ⟨_, -, _, -, rfl⟩, rfl⟩ := mem
    exact ⟨_, _, _, _, rfl⟩) b

omit [FinEnum Jurisdiction] [FinEnum Person] in
/-- Passing the shares and the holdings is never refused, realizes nothing
for anyone but the person who died, and leaves each account held as its
holding passes. -/
theorem run_passing (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (d : Death Person) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ)
    (b : Books Jurisdiction Person Account Security Wrapper) :
    ∃ after changes, b.run (h.passing law d price exchange) = some (after, changes) ∧
      (∀ j member, member ≠ d.died → (changes j member).gain = 0) ∧
      after.holdings.holding = fun account => d.passHolding (h.books.holdings.holding account) := by
  obtain ⟨after, changes, ran, none⟩ := h.run_passes law d price exchange b
  exact ⟨after.retitle fun account => d.passHolding (h.books.holdings.holding account), changes + (0 + 0),
    by simp [passing, retitling, Books.run_append, ran, Books.run, Books.step],
    fun j member other => by simp [none j member other], rfl⟩

omit [DecidableEq Jurisdiction] in
/-- Each country's rule gives some shares their value, never more than the
member holds (`TaxTreatment.atDeathOn_setsCost`). -/
theorem rules_setsCost (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (d : Death Person) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ) :
    ∀ op ∈ (h.rules law d price exchange).map (·.1), op.SetsCost fun j member => (h.books.records j member).sharesAt := by
  intro op mem
  simp only [rules, List.map_flatMap, List.mem_flatMap, List.mem_map] at mem
  obtain ⟨j, -, x, found, rfl⟩ := mem
  exact TaxTreatment.atDeathOn_setsCost _ _ _ _ _ _ _ _ _ x found

/-- **A resolved death on `date`**, under each country's law for the date's
tax year, each lot of a security valued at `price` a share, counted by country `j` as `exchange j` counts cents. Each
country's rule runs on the books on the shares that stay, then each block
passes, the dead person's shares at the value each country's rule gives them
or at their cost, each deemed sale's gain recorded on `date` in the account
it is realized in (`Books.book`), then the holdings pass. -/
def dieWith (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ) (date : Date) (d : Death Person) :
    Option (Household Jurisdiction Person Account Security Wrapper Status Item Carry ×
      List (Books.Op Jurisdiction Person Account Security)) :=
  (Books.book date (h.rules law d price exchange ++ h.passes law d price exchange) h.books h.register).bind fun (passed, register) =>
    (passed.run [h.retitling d]).map fun (after, _) =>
      ({ h with books := after, register }, (h.rules law d price exchange).map (·.1) ++ h.passing law d price exchange)

/-- The default succession uses the spouse and heirs read from the
household (`survivor`, `heirsOf`). -/
def die (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ) (date : Date) (died : Person) :
    Option (Household Jurisdiction Person Account Security Wrapper Status Item Carry ×
      List (Books.Op Jurisdiction Person Account Security)) :=
  h.dieWith law price exchange date (h.death died)

/-- **What a death does.** It is never refused. Its history runs on the books
from the household before it, and the register records exactly the gains it
reports each member realizing (`Books.Recorded`), each deemed sale's on the
day of the death. It deposits, withdraws and receives nothing, so each
country's books balance by what it stepped up and realized
(`Books.run_balances`). Afterwards each account is held as its holding passes
(`Death.passHolding`), so the dead person owns no part of it and everyone
else's share is theirs plus their part of the dead person's
(`Death.passHolding_died`, `Death.passHolding_share`). The facts (which only
the life event changes, `Household.live`), the heirs, the plan and every
account's wrapper are as they were, and no loss or acquisition is added or
matched. -/
theorem dieWith_spec (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ) (date : Date) (d : Death Person) :
    ∃ after ops, h.dieWith law price exchange date d = some (after, ops) ∧
      Books.Recorded h.books after.books h.register after.register ops ∧
      (∀ op ∈ ops, op.deposited = 0 ∧ op.withdrawn = 0 ∧ (∀ j, op.received j = 0) ∧ ∀ of, op.acquires of = false) ∧
      after.books.holdings.holding
        = (fun account => d.passHolding (h.books.holdings.holding account)) ∧
      after.books.holdings.wrapper = h.books.holdings.wrapper ∧ after.facts = h.facts ∧ after.heirs = h.heirs ∧
      after.plan = h.plan ∧
      after.register.losses = h.register.losses ∧ after.register.acquisitions = h.register.acquisitions := by
  obtain ⟨ruled, c₁, ran₁, -⟩ := Books.run_setsCost _ h.books (h.rules_setsCost law d price exchange)
  obtain ⟨passed, c₂, ran₂, -⟩ := h.run_passes law d price exchange ruled
  obtain ⟨register, booked, recorded₁, losses, acquisitions⟩ := Books.book_spec date
    (h.rules law d price exchange ++ h.passes law d price exchange) h.books passed h.register (c₁ + c₂)
    (by rw [List.map_append, Books.run_append, ran₁]; simp [ran₂])
  set after := passed.retitle fun account => d.passHolding (h.books.holdings.holding account)
  have ran₃ : passed.run [h.retitling d] = some (after, 0 + 0) := by simp [after, retitling, Books.run, Books.step]
  have recorded := recorded₁.trans (Books.Recorded.of_run register ran₃ fun _ _ => rfl)
  rw [List.map_append, List.append_assoc] at recorded
  refine ⟨{ h with books := after, register }, _, by simp [dieWith, booked, ran₃, passing], recorded, ?_, rfl, ?_,
    rfl, rfl, rfl, losses, acquisitions⟩
  · intro op mem
    rcases List.mem_append.mp mem with ruling | passes
    · have := h.rules_setsCost law d price exchange op ruling
      cases op <;> first | exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩ | exact this.elim
    · simp only [Household.passes, retitling, List.map_flatMap, List.mem_append, List.mem_flatMap,
        List.mem_map, List.mem_singleton] at passes
      rcases passes with ⟨_, -, _, ⟨_, -, rfl⟩, rfl⟩ | rfl <;> exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨_, ran, -⟩ := recorded
    exact Books.wrapper_run _ _ _ _ ran

/-- The default succession has the same guarantees as a resolved one. -/
theorem die_spec (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ) (date : Date) (died : Person) :
    ∃ after ops, h.die law price exchange date died = some (after, ops) ∧
      Books.Recorded h.books after.books h.register after.register ops ∧
      (∀ op ∈ ops, op.deposited = 0 ∧ op.withdrawn = 0 ∧ (∀ j, op.received j = 0) ∧ ∀ of, op.acquires of = false) ∧
      after.books.holdings.holding
        = (fun account => (h.death died).passHolding (h.books.holdings.holding account)) ∧
      after.books.holdings.wrapper = h.books.holdings.wrapper ∧ after.facts = h.facts ∧ after.heirs = h.heirs ∧
      after.plan = h.plan ∧
      after.register.losses = h.register.losses ∧ after.register.acquisitions = h.register.acquisitions :=
  h.dieWith_spec law price exchange date (h.death died)

/-- A death's history is each country's rule, then the shares and the
holdings passing. -/
theorem die_ops (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ) (date : Date) (died : Person)
    {after : Household Jurisdiction Person Account Security Wrapper Status Item Carry}
    {ops : List (Books.Op Jurisdiction Person Account Security)} (is : h.die law price exchange date died = some (after, ops)) :
    ops = (h.rules law (h.death died) price exchange).map (·.1) ++ h.passing law (h.death died) price exchange := by
  simp only [die, dieWith, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at is
  obtain ⟨_, -, _, -, -, rfl⟩ := is
  rfl

/-- A death is never refused. -/
theorem die_isSome (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (law : Laws Jurisdiction Person Wrapper Status Rates year) (price : Security → ℕ) (exchange : Jurisdiction → ℕ → ℕ) (date : Date) (died : Person) : (h.die law price exchange date died).isSome := by
  obtain ⟨_, _, is, -⟩ := h.die_spec law price exchange date died
  simp [is]

end Household
end Merrillfront
