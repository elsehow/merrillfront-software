module

public import Merrillfront.Core.Books.Spec
public import Merrillfront.Core.Money.Spec

/-!
# Cash in each currency, and each country's records of the currencies foreign to it

What the household holds in cash, per account and per currency, each owner's
part of it (`Cash`), and beside it, for each country, a record of each member
(`Record`): the cost, in that country's own currency, of the units of every
other currency they hold. A country measures everything in one currency, its
functional currency (`functional`), so to it cash in any other currency is
property, bought and sold like a security: the US keeps a basis in US dollars
for the Canadian dollars a member holds, and Canada a cost in Canadian dollars
for their US dollars. Which currency is a country's own is the law's
(`../../Law/Currency.lean`), and so is the rate an amount is valued at; the
cash books are told both.

**A purse.** An account's cash in one currency is a purse (`Purse`): none, or
each owner's units, an `Ownership` whose weights are cents, as a block's
weights are shares. Cash deposited from outside is divided among the account's
owners by its weights (`Ownership.apportion`); cash taken out leaves each
owner's part in proportion to what each holds (`Ownership.less`), so no owner
gives more than they hold; cash moved to another account, or exchanged for
another currency, stays the same owners'. So a joint account's cash says how
much of it is each owner's, and so does every record.

**The key.** A country keeps the cost of a currency held in an account under
the account (`CashKey.held`), or, in the accounts where it pools identical
properties, under the currency's pool (`CashKey.pool`): the same choice as
for shares (`Key.of`, `pools`). So the US keeps a cost for each account's
Canadian dollars, and Canada one pool of each member's US dollars across the
accounts it does not shelter.

**The records agree with the cash, by construction** (`CashBooks.agrees`): for
each country, member and key, the record holds under the key exactly the
member's units of the currencies foreign to the country whose cost falls
under it (`Cash.unitsUnder`).

Each operation moves cash, and the records of each country to which its
currency is foreign beside it, valuing what moves in that country's currency
at the quotes it is told (`Quotes.translate`):

* `deposit`: cash from outside into an account, divided among its owners;
  each owner's part enters their record at their part of its value.
* `withdraw`: cash out of the household from an account, each owner their
  part; each part leaves their record with its cost, realizing their part of
  its value less that cost.
* `transfer`: cash from one account to another, each owner's part staying
  theirs; it leaves the one key with its cost and enters the other with it.
* `exchange` exchanges one currency for another between two purses. It
  rounds the proceeds down to whole cents and divides them in proportion
  to what each owner paid. Each country records a sale and a purchase at
  the same value. It uses the amount received when that is in its currency,
  and otherwise the amount paid, translated at the day's quote.

* `pass`: at death the successors take the deceased owner's units, with the
  cost carried over or revalued as each country directs. The change in cost
  is reported as a gain or a basis adjustment for the deceased.

What is proved, for every set of cash books and every operation:

1. **The records agree with the cash**, by construction.
2. **Each operation is accepted exactly when the cash is there**
   (`withdraw_isSome`, `transfer_isSome`, `exchange_isSome`); the records
   never refuse it.
3. **Each currency is conserved** (`step_units`): the household's units of a
   currency move only by what is deposited and withdrawn, and exchanged into
   and out of it.
4. **Each record balances** (`step_record`): its cost, plus what left it
   fetched, is its cost before, plus the cost of what entered, plus what was
   realized.
5. **Each country's books balance in its own currency** (`step_balances`,
   `run_balances`): the household's cash in the country's currency, plus every
   member's cost of the others, moves by the value of what is deposited, less
   the value of what is withdrawn, plus what the country realized. An
   exchange, and a transfer, appear in it only by what they realized.
-/

@[expose] public section

namespace Merrillfront

/-- What a record keeps a currency's cost under: the currency held in one
account, or the pool of one currency. -/
inductive CashKey (Account Currency : Type) where
  | held (account : Account) (currency : Currency)
  | pool (currency : Currency)
deriving DecidableEq, Repr

/-- The key under which a country keeps the cost of `currency` held in
`account`: the currency's pool, if the country pools identical properties in
accounts with that account's wrapper, and the account otherwise. -/
def CashKey.of {Account Currency Wrapper : Type} (pools : Wrapper → Bool) (wrapper : Account → Wrapper)
    (account : Account) (currency : Currency) : CashKey Account Currency :=
  if pools (wrapper account) then .pool currency else .held account currency

/-- An account's cash in one currency: none, or each owner's units, an
ownership whose weights are cents. -/
abbrev Purse (Person : Type) := Option (Ownership Person)

namespace Purse

variable {Person : Type} [DecidableEq Person]

/-- The units in the purse. -/
def units (p : Purse Person) : ℕ := p.elim 0 Ownership.total

/-- A member's units in the purse: none if they hold none. -/
def unitsOf (p : Purse Person) (member : Person) : ℕ := p.elim 0 (·.weightOf member)

/-- The purse with `parts` added, each owner's to what they hold. -/
def add (p : Purse Person) (parts : Ownership Person) : Ownership Person :=
  match p with
  | none => parts
  | some held =>
    { owners := Ownership.addAll parts.owners held.owners
      once := Ownership.nodup_addAll _ _ held.once
      someWeight := by rw [Ownership.sum_addAll]; have := held.someWeight; omega }

theorem weightOf_add (p : Purse Person) (parts : Ownership Person) (member : Person) :
    (p.add parts).weightOf member = p.unitsOf member + parts.weightOf member := by
  cases p with
  | none => simp [add, unitsOf]
  | some held => simp [add, unitsOf, Ownership.weightOf, Ownership.amountOf_addAll]

theorem total_add (p : Purse Person) (parts : Ownership Person) :
    (p.add parts).total = p.units + parts.total := by
  cases p with
  | none => simp [add, units]
  | some held => simp [add, units, Ownership.total, Ownership.sum_addAll]

end Purse

/-- The household's cash: each account's wrapper and how it is held, and its
purse of each currency. -/
structure Cash (Person Account Currency Wrapper : Type) where
  wrapper : Account → Wrapper
  holding : Account → Holding Person
  purse : Account → Currency → Purse Person

namespace Cash

variable {Person Account Currency Wrapper : Type} [DecidableEq Account] [DecidableEq Currency]

/-- The cash with the purse of `c` in `account` replaced. -/
def set (h : Cash Person Account Currency Wrapper) (account : Account) (c : Currency) (p : Purse Person) :
    Cash Person Account Currency Wrapper :=
  { h with purse := Function.update h.purse account (Function.update (h.purse account) c p) }

@[simp] theorem wrapper_set (h : Cash Person Account Currency Wrapper) (account c p) :
    (h.set account c p).wrapper = h.wrapper := rfl

@[simp] theorem holding_set (h : Cash Person Account Currency Wrapper) (account c p) :
    (h.set account c p).holding = h.holding := rfl

theorem purse_set (h : Cash Person Account Currency Wrapper) (account c p) (a : Account) (c' : Currency) :
    (h.set account c p).purse a c' = if a = account ∧ c' = c then p else h.purse a c' := by
  by_cases at_a : a = account
  · subst at_a; by_cases at_c : c' = c
    · subst at_c; simp [set]
    · simp [set, at_c]
  · simp [set, at_a]

/-! ## The operations -/

variable [DecidableEq Person]

/-- Put `parts`, each owner's units, into the purse of `c` in `account`,
each added to what that owner holds there. -/
def put (h : Cash Person Account Currency Wrapper) (account : Account) (c : Currency) (parts : Ownership Person) :
    Cash Person Account Currency Wrapper :=
  h.set account c (some ((h.purse account c).add parts))

/-- Add `amount` from outside the household to the purse of `c` in `account`,
each owner taking their part by the account's weights. Nothing changes if the
amount is none. -/
def deposit (h : Cash Person Account Currency Wrapper) (account : Account) (c : Currency) (amount : Money c) :
    Cash Person Account Currency Wrapper :=
  if pos : 0 < amount.cents then
    h.put account c ((h.holding account).ownership.apportion amount.cents pos)
  else h

/-- Take `amount` cents out of the purse of `c` in `account`, each owner
giving their part in proportion to what each holds. Gives the cash after and
the units taken, each owner's part of them. Refused if none are taken or the
purse holds fewer. -/
def take (h : Cash Person Account Currency Wrapper) (account : Account) (c : Currency) (amount : ℕ) :
    Option (Cash Person Account Currency Wrapper × Ownership Person) :=
  match h.purse account c with
  | some held =>
    if ok : 0 < amount ∧ amount ≤ held.total then
      some (h.set account c (held.less amount), held.apportion amount ok.1)
    else none
  | none => none

/-- Take `amount` out of the household from the purse of `c` in `account`. -/
def withdraw (h : Cash Person Account Currency Wrapper) (account : Account) (c : Currency) (amount : Money c) :
    Option (Cash Person Account Currency Wrapper × Ownership Person) :=
  h.take account c amount.cents

/-- Move `amount` of `c` from one account to another, each owner's part
staying theirs. -/
def transfer (h : Cash Person Account Currency Wrapper) (source target : Account) (c : Currency) (amount : Money c) :
    Option (Cash Person Account Currency Wrapper × Ownership Person) :=
  (h.take source c amount.cents).map fun (after, taken) => (after.put target c taken, taken)

/-- Exchange `amount` of `c` in `source` for `d` in `target` at `rate`: the amount is
taken out of the purse of `c`, each owner giving their part, and the whole-cent
proceeds enter the purse of `d`, each owner receiving for their part.
Gives the cash after, the units of `c` taken and the units of `d` received,
each owner's part of them. Refused if the two currencies are one, nothing is
received, or the purse of `c` holds less. -/
def exchange (h : Cash Person Account Currency Wrapper) (source target : Account) (c d : Currency) (amount : Money c)
    (rate : Quote c d) : Option (Cash Person Account Currency Wrapper × Ownership Person × Ownership Person) :=
  if ok : c ≠ d ∧ 0 < (rate.proceeds amount).cents then
    (h.take source c amount.cents).map fun (after, taken) =>
      let got := taken.apportion (rate.proceeds amount).cents ok.2
      (after.put target d got, taken, got)
  else none

/-- At `died`'s death, their units of the purse of `c` in `account` pass to
`successors`, each their part (`Ownership.passShares`). A purse that holds
nothing is left as it is. -/
def pass (h : Cash Person Account Currency Wrapper) (account : Account) (c : Currency) (died : Person)
    (successors : Ownership Person) : Cash Person Account Currency Wrapper :=
  match h.purse account c with
  | some held => h.set account c (some (held.passShares died successors))
  | none => h

/-! ## Each operation is accepted exactly when the cash is there -/

omit [DecidableEq Person] in
theorem take_isSome (h : Cash Person Account Currency Wrapper) (account : Account) (c : Currency) (amount : ℕ) :
    (h.take account c amount).isSome ↔ 0 < amount ∧ amount ≤ (h.purse account c).units := by
  unfold take
  cases found : h.purse account c with
  | none => simp [Purse.units]; omega
  | some held => simp only [Purse.units, Option.elim_some]; split <;> simp_all

omit [DecidableEq Person] in
theorem take_accepted (h after : Cash Person Account Currency Wrapper) (account : Account) (c : Currency)
    (amount : ℕ) (taken : Ownership Person) (accepted : h.take account c amount = some (after, taken)) :
    ∃ (held : Ownership Person) (pos : 0 < amount), h.purse account c = some held ∧ amount ≤ held.total ∧
      taken = held.apportion amount pos ∧ after = h.set account c (held.less amount) := by
  unfold take at accepted
  split at accepted
  · rename_i held found
    split at accepted
    · rename_i ok
      cases accepted
      exact ⟨held, ok.1, found, ok.2, rfl, rfl⟩
    · cases accepted
  · cases accepted

omit [DecidableEq Person] in
theorem withdraw_isSome (h : Cash Person Account Currency Wrapper) (account : Account) (c : Currency)
    (amount : Money c) :
    (h.withdraw account c amount).isSome ↔ 0 < amount.cents ∧ amount.cents ≤ (h.purse account c).units :=
  h.take_isSome account c amount.cents

theorem transfer_isSome (h : Cash Person Account Currency Wrapper) (source target : Account) (c : Currency)
    (amount : Money c) :
    (h.transfer source target c amount).isSome ↔ 0 < amount.cents ∧ amount.cents ≤ (h.purse source c).units := by
  simp [transfer, take_isSome]

theorem exchange_isSome (h : Cash Person Account Currency Wrapper) (source target : Account) (c d : Currency)
    (amount : Money c) (rate : Quote c d) :
    (h.exchange source target c d amount rate).isSome ↔
      c ≠ d ∧ 0 < (rate.proceeds amount).cents ∧ 0 < amount.cents ∧ amount.cents ≤ (h.purse source c).units := by
  unfold exchange
  split
  · rename_i ok; simp [take_isSome, ok]
  · rename_i no; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; tauto

/-! ## Sums over the purses -/

variable [Fintype Account] [Fintype Currency]

/-- `f account c purse` of every purse, added up. -/
def sum (h : Cash Person Account Currency Wrapper) (f : Account → Currency → Purse Person → ℕ) : ℕ :=
  ∑ a, ∑ c, f a c (h.purse a c)

omit [DecidableEq Person] in
/-- Replacing one purse changes a sum by the difference. -/
theorem sum_set (h : Cash Person Account Currency Wrapper) (f : Account → Currency → Purse Person → ℕ)
    (account : Account) (c : Currency) (p : Purse Person) :
    (h.set account c p).sum f + f account c (h.purse account c) = h.sum f + f account c p := by
  have inner := sum_update_one (fun c' => f account c' (h.purse account c')) c (f account c p)
  have outer := sum_update_one (fun a => ∑ c', f a c' (h.purse a c')) account
    (∑ c', f account c' (Function.update (h.purse account) c p c'))
  have rewrite : ∀ c', f account c' (Function.update (h.purse account) c p c')
      = Function.update (fun c' => f account c' (h.purse account c')) c (f account c p) c' := by
    intro c'; by_cases at_c : c' = c
    · subst at_c; simp
    · simp [at_c]
  simp only [rewrite] at outer
  have each : ∀ a, ∑ c', f a c' ((h.set account c p).purse a c')
      = Function.update (fun a => ∑ c', f a c' (h.purse a c')) account
          (∑ c', Function.update (fun c' => f account c' (h.purse account c')) c (f account c p) c') a := by
    intro a; by_cases at_a : a = account
    · subst at_a; simp only [Function.update_self]
      exact Finset.sum_congr rfl fun c' _ => by rw [← rewrite]; simp [set]
    · simp [set, at_a]
  simp only [sum, each]
  omega

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Currency] in
/-- One purse's amount is no more than the sum. -/
theorem le_sum (h : Cash Person Account Currency Wrapper) (f : Account → Currency → Purse Person → ℕ)
    (account : Account) (c : Currency) : f account c (h.purse account c) ≤ h.sum f :=
  (Finset.single_le_sum (f := fun c' => f account c' (h.purse account c')) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ c)).trans
    (Finset.single_le_sum (f := fun a => ∑ c', f a c' (h.purse a c')) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ account))

/-- The household's units of `c`. -/
def unitsIn (h : Cash Person Account Currency Wrapper) (c : Currency) : ℕ :=
  h.sum fun _ c' p => if c' = c then p.units else 0

/-- A member's units of `c` held in `account`, if `c` is not `functional` and
its cost falls under `key` in a country that pools in the wrappers `pools`
says, and none otherwise. -/
def under (functional : Currency) (pools : Wrapper → Bool) (wrapper : Account → Wrapper) (member : Person)
    (key : CashKey Account Currency) (account : Account) (c : Currency) (p : Purse Person) : ℕ :=
  if c ≠ functional ∧ CashKey.of pools wrapper account c = key then p.unitsOf member else 0

/-- A member's units under `key`, in a country whose currency is `functional`
and which pools in the wrappers `pools` says: their part of every purse of
another currency whose cost falls under it. -/
def unitsUnder (h : Cash Person Account Currency Wrapper) (functional : Currency) (pools : Wrapper → Bool)
    (member : Person) (key : CashKey Account Currency) : ℕ :=
  h.sum (under functional pools h.wrapper member key)

/-- Replacing one purse changes a member's units under each key by the
difference. -/
theorem unitsUnder_set (h : Cash Person Account Currency Wrapper) (functional : Currency) (pools : Wrapper → Bool)
    (member : Person) (key : CashKey Account Currency) (account : Account) (c : Currency) (p : Purse Person) :
    (h.set account c p).unitsUnder functional pools member key
        + under functional pools h.wrapper member key account c (h.purse account c)
      = h.unitsUnder functional pools member key + under functional pools h.wrapper member key account c p :=
  h.sum_set _ account c p

/-- A member's units of a foreign currency in one account are no more than
their units under its key. -/
theorem unitsOf_le_unitsUnder (h : Cash Person Account Currency Wrapper) (functional : Currency)
    (pools : Wrapper → Bool) (member : Person) (account : Account) (c : Currency) (foreign : c ≠ functional) :
    (h.purse account c).unitsOf member ≤ h.unitsUnder functional pools member (CashKey.of pools h.wrapper account c) := by
  have := h.le_sum (under functional pools h.wrapper member (CashKey.of pools h.wrapper account c)) account c
  simpa [unitsUnder, under, foreign] using this

omit [DecidableEq Person] in
/-- Replacing one purse changes the household's units of its currency by the
difference, and of no other. -/
theorem unitsIn_set (h : Cash Person Account Currency Wrapper) (account : Account) (c : Currency) (p : Purse Person)
    (c' : Currency) :
    (h.set account c p).unitsIn c' + (if c = c' then (h.purse account c).units else 0)
      = h.unitsIn c' + (if c = c' then p.units else 0) :=
  h.sum_set _ account c p

/-- Putting units in adds them to their currency. -/
theorem unitsIn_put (h : Cash Person Account Currency Wrapper) (account : Account) (c : Currency)
    (parts : Ownership Person) (c' : Currency) :
    (h.put account c parts).unitsIn c' = h.unitsIn c' + if c = c' then parts.total else 0 := by
  have := h.unitsIn_set account c (some ((h.purse account c).add parts)) c'
  have added := (h.purse account c).total_add parts
  simp only [Purse.units, Option.elim_some] at this added
  unfold put
  split at this
  · simp_all; omega
  · simp_all

omit [DecidableEq Person] in
/-- Taking units out removes them from their currency. -/
theorem unitsIn_take (h after : Cash Person Account Currency Wrapper) (account : Account) (c : Currency)
    (amount : ℕ) (taken : Ownership Person) (took : h.take account c amount = some (after, taken)) (c' : Currency) :
    after.unitsIn c' + (if c = c' then amount else 0) = h.unitsIn c' := by
  obtain ⟨held, pos, found, enough, rfl, rfl⟩ := h.take_accepted after account c amount taken took
  have := h.unitsIn_set account c (held.less amount) c'
  have less := held.total_less amount enough
  simp only [found, Purse.units, Option.elim_some] at this
  split at this
  · simp_all; omega
  · simp_all

omit [Fintype Account] [Fintype Currency] in
/-- A member's units in a purse units are taken from, and their part of what
was taken, add up to what they held there. -/
theorem unitsOf_take (h after : Cash Person Account Currency Wrapper) (account : Account) (c : Currency)
    (amount : ℕ) (taken : Ownership Person) (took : h.take account c amount = some (after, taken)) (member : Person) :
    (after.purse account c).unitsOf member + taken.weightOf member = (h.purse account c).unitsOf member := by
  obtain ⟨held, pos, found, enough, rfl, rfl⟩ := h.take_accepted after account c amount taken took
  have := held.weightOf_less amount enough member
  simpa [purse_set, found, Purse.unitsOf, Ownership.weightOf_apportion] using this

/-- Passing a purse at a death changes no currency's units. -/
theorem unitsIn_pass (h : Cash Person Account Currency Wrapper) (account : Account) (c : Currency) (died : Person)
    (successors : Ownership Person) (c' : Currency) : (h.pass account c died successors).unitsIn c' = h.unitsIn c' := by
  unfold pass
  cases found : h.purse account c with
  | none => rfl
  | some held =>
    have := h.unitsIn_set account c (some (held.passShares died successors)) c'
    simp only [found, Purse.units, Option.elim_some, Ownership.total_passShares] at this
    dsimp only
    omega

omit [Fintype Account] [Fintype Currency] [DecidableEq Person] in
/-- Taking units out changes no wrapper. -/
theorem wrapper_take (h after : Cash Person Account Currency Wrapper) (account : Account) (c : Currency)
    (amount : ℕ) (taken : Ownership Person) (took : h.take account c amount = some (after, taken)) :
    after.wrapper = h.wrapper := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h.take_accepted after account c amount taken took
  rfl

omit [Fintype Account] [Fintype Currency] in
/-- What an accepted transfer did: a take, then a put of what was taken. -/
theorem transfer_accepted (h after : Cash Person Account Currency Wrapper) (source target : Account)
    (c : Currency) (amount : Money c) (taken : Ownership Person)
    (accepted : h.transfer source target c amount = some (after, taken)) :
    ∃ mid, h.take source c amount.cents = some (mid, taken) ∧ after = mid.put target c taken := by
  simp only [transfer, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
  obtain ⟨mid, taken', took, rfl, rfl⟩ := accepted
  exact ⟨mid, took, rfl⟩

omit [Fintype Account] [Fintype Currency] in
/-- What an accepted exchange did: a take, then a put of the proceeds,
each owner's part by what they gave. -/
theorem exchange_accepted (h after : Cash Person Account Currency Wrapper) (source target : Account) (c d : Currency)
    (amount : Money c) (rate : Quote c d) (taken got : Ownership Person)
    (accepted : h.exchange source target c d amount rate = some (after, taken, got)) :
    ∃ (ok : c ≠ d ∧ 0 < (rate.proceeds amount).cents) (mid : Cash Person Account Currency Wrapper),
      h.take source c amount.cents = some (mid, taken) ∧ got = taken.apportion (rate.proceeds amount).cents ok.2 ∧
        after = mid.put target d got := by
  unfold exchange at accepted
  split at accepted
  · rename_i ok
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨mid, taken', took, rfl, rfl, rfl⟩ := accepted
    exact ⟨ok, mid, took, rfl, rfl⟩
  · cases accepted

end Cash

/-! ## The books of each country's currency -/

/-- The household's cash, and each country's record of each member's units of
the currencies other than its own, `functional j` being country `j`'s,
agreeing: for each country, member and key, the record holds under the key
exactly the member's units of the currencies foreign to the country whose
cost falls under it. -/
structure CashBooks {Jurisdiction Currency : Type} (functional : Jurisdiction → Currency) (Person Account Wrapper : Type)
    [DecidableEq Person] [DecidableEq Account] [DecidableEq Currency] [Fintype Account] [Fintype Currency] where
  cash : Cash Person Account Currency Wrapper
  /-- In which wrappers each country pools identical properties. -/
  pools : Jurisdiction → Wrapper → Bool
  money : Jurisdiction → Person → Record (CashKey Account Currency)
  agrees : ∀ j member key, (money j member).sharesAt key = cash.unitsUnder (functional j) (pools j) member key

namespace CashBooks

variable {Jurisdiction Currency : Type} {Person Account Wrapper : Type} [DecidableEq Person] [DecidableEq Account]
  [DecidableEq Currency] [Fintype Account] [Fintype Currency]

/-- In each country to which `c` is foreign, `count member` units of each
member leave their record under the key of `c` in `account`, with their cost.
Gives each record after and the cost each gave up. -/
def leaveAt (functional : Jurisdiction → Currency) (money : Jurisdiction → Person → Record (CashKey Account Currency))
    (pools : Jurisdiction → Wrapper → Bool) (wrapper : Account → Wrapper) (account : Account) (c : Currency)
    (count : Person → ℕ) (j : Jurisdiction) (member : Person) : Record (CashKey Account Currency) × ℕ :=
  if c ≠ functional j then Books.leave money (fun j => CashKey.of (pools j) wrapper account c) count j member
  else (money j member, 0)

/-- In each country to which `c` is foreign, `count member` units of each
member enter their record under the key of `c` in `account`, at the cost
`cost j member`. -/
def enterAt (functional : Jurisdiction → Currency) (money : Jurisdiction → Person → Record (CashKey Account Currency))
    (pools : Jurisdiction → Wrapper → Bool) (wrapper : Account → Wrapper) (account : Account) (c : Currency)
    (count : Person → ℕ) (cost : Jurisdiction → Person → ℕ) (j : Jurisdiction) (member : Person) :
    Record (CashKey Account Currency) :=
  if c ≠ functional j then Books.enter money (fun j => CashKey.of (pools j) wrapper account c) count cost j member
  else money j member

/-- Units entering their owners' records, in each country to which their
currency is foreign, keep the records agreeing with the cash they are put
into. -/
theorem agrees_put {functional : Jurisdiction → Currency}
    {money : Jurisdiction → Person → Record (CashKey Account Currency)} {h : Cash Person Account Currency Wrapper}
    {pools : Jurisdiction → Wrapper → Bool}
    (agree : ∀ j member k, (money j member).sharesAt k = h.unitsUnder (functional j) (pools j) member k)
    (account : Account) (c : Currency) (parts : Ownership Person) (cost : Jurisdiction → Person → ℕ)
    (j : Jurisdiction) (member : Person) (k : CashKey Account Currency) :
    (enterAt functional money pools h.wrapper account c parts.weightOf cost j member).sharesAt k
      = (h.put account c parts).unitsUnder (functional j) (pools j) member k := by
  have moved := h.unitsUnder_set (functional j) (pools j) member k account c (some ((h.purse account c).add parts))
  have added := (h.purse account c).weightOf_add parts member
  unfold Cash.put
  unfold enterAt
  simp only [Cash.under, Purse.unitsOf, Option.elim_some] at moved
  split
  · rename_i foreign
    rw [Books.sharesAt_enter, agree]
    simp only [foreign, ne_eq, not_false_eq_true, true_and] at moved
    split at moved <;> simp_all [Purse.unitsOf]
    omega
  · rename_i home
    rw [agree]
    simp only [home, false_and, ite_false, Nat.add_zero] at moved
    exact moved.symm

/-- Units taken out of a purse of a currency foreign to a country are held in
each owner's record there under its key. -/
theorem enough_take {functional : Jurisdiction → Currency}
    {money : Jurisdiction → Person → Record (CashKey Account Currency)} {h after : Cash Person Account Currency Wrapper}
    {pools : Jurisdiction → Wrapper → Bool}
    (agree : ∀ j member k, (money j member).sharesAt k = h.unitsUnder (functional j) (pools j) member k)
    (account : Account) (c : Currency) (amount : ℕ) (taken : Ownership Person)
    (took : h.take account c amount = some (after, taken)) (j : Jurisdiction) (member : Person)
    (foreign : c ≠ functional j) :
    taken.weightOf member ≤ (money j member).sharesAt (CashKey.of (pools j) h.wrapper account c) := by
  have each := h.unitsOf_take after account c amount taken took member
  rw [agree]
  have := h.unitsOf_le_unitsUnder (functional j) (pools j) member account c foreign
  omega

/-- Units taken out of a purse leaving their owners' records, in each country
to which their currency is foreign, keep the records agreeing with the cash
they leave. -/
theorem agrees_take {functional : Jurisdiction → Currency}
    {money : Jurisdiction → Person → Record (CashKey Account Currency)} {h after : Cash Person Account Currency Wrapper}
    {pools : Jurisdiction → Wrapper → Bool}
    (agree : ∀ j member k, (money j member).sharesAt k = h.unitsUnder (functional j) (pools j) member k)
    (account : Account) (c : Currency) (amount : ℕ) (taken : Ownership Person)
    (took : h.take account c amount = some (after, taken)) (j : Jurisdiction) (member : Person)
    (k : CashKey Account Currency) :
    (leaveAt functional money pools h.wrapper account c taken.weightOf j member).1.sharesAt k
      = after.unitsUnder (functional j) (pools j) member k := by
  have each := h.unitsOf_take after account c amount taken took member
  have enough := enough_take (functional := functional) agree account c amount taken took j member
  obtain ⟨held, pos, found, -, rfl, rfl⟩ := h.take_accepted after account c amount _ took
  have moved := h.unitsUnder_set (functional j) (pools j) member k account c (held.less amount)
  unfold leaveAt
  split
  · rename_i foreign
    have spec := (Books.leave_spec money (fun j => CashKey.of (pools j) h.wrapper account c)
      (held.apportion amount pos).weightOf j member (enough foreign)).1 k
    rw [agree] at spec
    simp only [Cash.under, foreign, ne_eq, not_false_eq_true, true_and] at moved
    simp only [Cash.purse_set, and_self, ite_true] at each
    split at moved <;> simp_all
    omega
  · rename_i home
    rw [agree]
    simp only [Cash.under, home, false_and, ite_false, Nat.add_zero] at moved
    exact moved.symm

/-! ## The operations -/

variable {functional : Jurisdiction → Currency}

/-- Books that hold no cash in any currency, with every record empty. Cash the
household holds when a plan begins is deposited into them, each currency at
each country's value of it (`deposit`). -/
def opening (wrapper : Account → Wrapper) (holding : Account → Holding Person) (pools : Jurisdiction → Wrapper → Bool) :
    CashBooks functional Person Account Wrapper where
  cash := ⟨wrapper, holding, fun _ _ => none⟩
  pools := pools
  money := fun _ _ => Record.empty
  agrees := fun _ _ _ => by
    simp [Record.sharesAt, Record.get, Record.empty, Record.find, sharesIn, Cash.unitsUnder, Cash.sum, Cash.under,
      Purse.unitsOf]

/-- `amount` of `c` in country `j`'s currency, at the day's quotes: itself,
if `c` is its currency. -/
def value (functional : Jurisdiction → Currency) (q : Quotes Currency) {c : Currency} (amount : Money c)
    (j : Jurisdiction) : ℕ :=
  (q.translate amount (functional j)).cents

omit [Fintype Currency] in
/-- An amount of a country's own currency is its own value. -/
theorem value_home (q : Quotes Currency) {c : Currency} (amount : Money c) (j : Jurisdiction)
    (home : c = functional j) : value functional q amount j = amount.cents := by
  subst home
  simp [value]

omit [DecidableEq Person] [DecidableEq Account] [Fintype Account] [Fintype Currency] in
/-- Nothing is worth nothing. -/
theorem value_zero (q : Quotes Currency) {c : Currency} (amount : Money c) (j : Jurisdiction)
    (none : amount.cents = 0) : value functional q amount j = 0 := by
  have : amount = 0 := Money.ext none
  subst this
  unfold value Quotes.translate
  split
  · rename_i same; subst same; rfl
  · simp

/-- What an exchange of `amount` of `c` for `received` of `d` is worth to
country `j`: what was received, if that is its currency, and otherwise what
was paid, at the day's quotes, which is itself if that is its currency. -/
def worth (functional : Jurisdiction → Currency) (q : Quotes Currency) {c d : Currency} (amount : Money c)
    (received : Money d) (j : Jurisdiction) : ℕ :=
  if d = functional j then received.cents else value functional q amount j

/-- What units of `c` leaving their owners' records (`out`) did, in each
country to which `c` is foreign, for `worth j` in its currency: each owner
realizes their part of it, by the units each gave (`taken`), less the cost
their record gave up. -/
def sold (functional : Jurisdiction → Currency) (c : Currency)
    (out : Jurisdiction → Person → Record (CashKey Account Currency) × ℕ) (taken : Ownership Person)
    (worth : Jurisdiction → ℕ) (j : Jurisdiction) (member : Person) : Change :=
  if c ≠ functional j then
    { gain := (taken.partOf (worth j) member : ℤ) - (out j member).2, left := taken.partOf (worth j) member }
  else 0

/-- What units of `c` entering their owners' records did, in each country to
which `c` is foreign, at `worth j` in its currency: each owner's part of it,
by the units each took (`got`), entered. -/
def bought (functional : Jurisdiction → Currency) (c : Currency) (got : Ownership Person)
    (worth : Jurisdiction → ℕ) (j : Jurisdiction) (member : Person) : Change :=
  if c ≠ functional j then { entered := got.partOf (worth j) member } else 0

theorem agrees_deposit (b : CashBooks functional Person Account Wrapper) (account : Account) (c : Currency)
    (amount : Money c) (pos : 0 < amount.cents) (cost : Jurisdiction → Person → ℕ) :
    ∀ j member k, (enterAt functional b.money b.pools b.cash.wrapper account c
        ((b.cash.holding account).ownership.apportion amount.cents pos).weightOf cost j member).sharesAt k
      = (b.cash.deposit account c amount).unitsUnder (functional j) (b.pools j) member k := by
  intro j member k
  simp only [Cash.deposit, pos, ↓reduceDIte]
  exact agrees_put b.agrees account c _ cost j member k

/-- Deposit `amount` of `c` from outside the household into `account`, each
owner taking their part by its weights (`Cash.deposit`). In each country to
which `c` is foreign, each owner's part enters their record at their part of
its value at the day's quotes, divided by the units each takes. Never
refused; a deposit of nothing changes nothing. -/
def deposit (b : CashBooks functional Person Account Wrapper) (account : Account) (c : Currency) (amount : Money c)
    (q : Quotes Currency) : CashBooks functional Person Account Wrapper × (Jurisdiction → Person → Change) :=
  if pos : 0 < amount.cents then
    let parts := (b.cash.holding account).ownership.apportion amount.cents pos
    let cost := fun j member => parts.partOf (value functional q amount j) member
    (⟨b.cash.deposit account c amount, b.pools,
        enterAt functional b.money b.pools b.cash.wrapper account c parts.weightOf cost,
        agrees_deposit b account c amount pos cost⟩,
      bought functional c parts (value functional q amount))
  else (b, 0)

/-- Withdraw `amount` of `c` from `account` out of the household, each owner
giving their part (`Cash.withdraw`). In each country to which `c` is foreign,
each owner's part leaves their record with its cost, and they realize their
part of its value at the day's quotes less that cost. Refused exactly when
the cash refuses it. -/
def withdraw (b : CashBooks functional Person Account Wrapper) (account : Account) (c : Currency) (amount : Money c)
    (q : Quotes Currency) : Option (CashBooks functional Person Account Wrapper × (Jurisdiction → Person → Change)) :=
  match took : b.cash.withdraw account c amount with
  | none => none
  | some (after, taken) =>
    let out := leaveAt functional b.money b.pools b.cash.wrapper account c taken.weightOf
    some (⟨after, b.pools, fun j member => (out j member).1, agrees_take b.agrees account c amount.cents taken took⟩,
      sold functional c out taken (value functional q amount))

theorem agrees_transfer (b : CashBooks functional Person Account Wrapper) (source target : Account) (c : Currency)
    (amount : Money c) (after : Cash Person Account Currency Wrapper) (taken : Ownership Person)
    (moved : b.cash.transfer source target c amount = some (after, taken)) :
    ∀ j member k, (enterAt functional
        (fun j member => (leaveAt functional b.money b.pools b.cash.wrapper source c taken.weightOf j member).1)
        b.pools b.cash.wrapper target c taken.weightOf
        (fun j member => (leaveAt functional b.money b.pools b.cash.wrapper source c taken.weightOf j member).2)
        j member).sharesAt k = after.unitsUnder (functional j) (b.pools j) member k := by
  obtain ⟨mid, took, rfl⟩ := b.cash.transfer_accepted after source target c amount taken moved
  intro j member k
  have := agrees_put (h := mid) (agrees_take b.agrees source c amount.cents taken took) target c taken
    (fun j member => (leaveAt functional b.money b.pools b.cash.wrapper source c taken.weightOf j member).2) j member k
  rwa [b.cash.wrapper_take mid source c amount.cents taken took] at this

/-- Move `amount` of `c` from one account to another, each owner's part
staying theirs (`Cash.transfer`). In each country to which `c` is foreign,
each owner's part leaves the source's key with its cost and enters the
target's with it; nothing is realized. Refused exactly when the cash refuses
it. -/
def transfer (b : CashBooks functional Person Account Wrapper) (source target : Account) (c : Currency)
    (amount : Money c) : Option (CashBooks functional Person Account Wrapper) :=
  match moved : b.cash.transfer source target c amount with
  | none => none
  | some (after, taken) =>
    let out := leaveAt functional b.money b.pools b.cash.wrapper source c taken.weightOf
    some ⟨after, b.pools, enterAt functional (fun j member => (out j member).1) b.pools b.cash.wrapper target c
        taken.weightOf (fun j member => (out j member).2), agrees_transfer b source target c amount after taken moved⟩

theorem agrees_exchange (b : CashBooks functional Person Account Wrapper) (source target : Account) (c d : Currency)
    (amount : Money c) (rate : Quote c d) (after : Cash Person Account Currency Wrapper) (taken got : Ownership Person)
    (swapped : b.cash.exchange source target c d amount rate = some (after, taken, got)) (cost : Jurisdiction → Person → ℕ) :
    ∀ j member k, (enterAt functional
        (fun j member => (leaveAt functional b.money b.pools b.cash.wrapper source c taken.weightOf j member).1)
        b.pools b.cash.wrapper target d got.weightOf cost j member).sharesAt k
      = after.unitsUnder (functional j) (b.pools j) member k := by
  obtain ⟨-, mid, took, -, rfl⟩ := b.cash.exchange_accepted after source target c d amount rate taken got swapped
  intro j member k
  have := agrees_put (h := mid) (agrees_take b.agrees source c amount.cents taken took) target d got cost j member k
  rwa [b.cash.wrapper_take mid source c amount.cents taken took] at this

/-- Exchange `amount` of `c` in `source` for `d` in `target` at `rate` (`Cash.exchange`).
To each country it is a sale of the one and a purchase of the other, for its
worth in the country's currency (`worth`): in each to which `c` is foreign,
each owner's part leaves their record with its cost, and they realize their
part of the worth less that cost; in each to which `d` is foreign, each
owner's part of what is received enters their record at their part of the
worth. Refused exactly when the cash refuses it. -/
def exchange (b : CashBooks functional Person Account Wrapper) (source target : Account) (c d : Currency)
    (amount : Money c) (rate : Quote c d) (q : Quotes Currency) :
    Option (CashBooks functional Person Account Wrapper × (Jurisdiction → Person → Change)) :=
  match swapped : b.cash.exchange source target c d amount rate with
  | none => none
  | some (after, taken, got) =>
    let w := worth functional q amount (rate.proceeds amount)
    let out := leaveAt functional b.money b.pools b.cash.wrapper source c taken.weightOf
    let cost := fun j member => got.partOf (w j) member
    some (⟨after, b.pools, enterAt functional (fun j member => (out j member).1) b.pools b.cash.wrapper target d
        got.weightOf cost, agrees_exchange b source target c d amount rate after taken got swapped cost⟩,
      sold functional c out taken w + bought functional d got w)

/-- A dead owner's units of a purse of a currency foreign to a country are held
in their record there under its key. -/
theorem enough_dying (b : CashBooks functional Person Account Wrapper) (account : Account) (c : Currency)
    (died : Person) (held : Ownership Person) (found : b.cash.purse account c = some held) (j : Jurisdiction)
    (member : Person) (foreign : c ≠ functional j) :
    Books.dying died (held.weightOf died) member
      ≤ (b.money j member).sharesAt (CashKey.of (b.pools j) b.cash.wrapper account c) := by
  unfold Books.dying
  split
  · rename_i same
    subst same
    rw [b.agrees]
    have := b.cash.unitsOf_le_unitsUnder (functional j) (b.pools j) member account c foreign
    simpa [found, Purse.unitsOf] using this
  · exact Nat.zero_le _

theorem agrees_pass (b : CashBooks functional Person Account Wrapper) (account : Account) (c : Currency)
    (died : Person) (successors : Ownership Person) (held : Ownership Person)
    (found : b.cash.purse account c = some held) (cost : Jurisdiction → Person → ℕ) :
    ∀ j member k, (enterAt functional
        (fun j member => (leaveAt functional b.money b.pools b.cash.wrapper account c
          (Books.dying died (held.weightOf died)) j member).1)
        b.pools b.cash.wrapper account c (successors.partOf (held.weightOf died)) cost j member).sharesAt k
      = (b.cash.pass account c died successors).unitsUnder (functional j) (b.pools j) member k := by
  intro j member k
  have moved := b.cash.unitsUnder_set (functional j) (b.pools j) member k account c
    (some (held.passShares died successors))
  have each := held.weightOf_passShares died successors member
  have agree := b.agrees j member k
  have pass : b.cash.pass account c died successors = b.cash.set account c (some (held.passShares died successors)) := by
    simp [Cash.pass, found]
  rw [pass]
  unfold enterAt
  split
  · rename_i foreign
    have enough := enough_dying b account c died held found j member foreign
    have spec := (Books.leave_spec b.money (fun j => CashKey.of (b.pools j) b.cash.wrapper account c)
      (Books.dying died (held.weightOf died)) j member enough).1 k
    rw [Books.sharesAt_enter]
    simp only [leaveAt, ite_eq_left foreign]
    simp only [Cash.under, foreign, ne_eq, not_false_eq_true, true_and, found, Purse.unitsOf, Option.elim_some]
      at moved
    rw [agree] at spec
    simp only [Books.dying] at spec ⊢
    by_cases at_key : CashKey.of (b.pools j) b.cash.wrapper account c = k <;>
      by_cases is_died : member = died <;> simp_all <;> omega
  · rename_i home
    simp only [leaveAt, home, ite_false]
    rw [agree]
    simp only [Cash.under, home, false_and, ite_false, Nat.add_zero] at moved
    exact moved.symm

/-- At `died`'s death, their units of the purse of `c` in `account` pass to
`successors`, each their part (`Cash.pass`). In each country to which `c` is
foreign they leave the dead owner's record with their cost, and each
successor's part enters theirs with its part of what they carry
(`Valued.carry`): that cost, a carryover, or, where the country's rule gives
some of them their value (`valued j`), that value for those and the cost for
the rest, the dead owner realizing or stepping up the difference
(`Valued.report`), as shares pass (`Books.pass`). A purse that holds nothing
is left as it is. Never refused. -/
def pass (b : CashBooks functional Person Account Wrapper) (account : Account) (c : Currency) (died : Person)
    (successors : Ownership Person) (valued : Jurisdiction → Option Valued) :
    CashBooks functional Person Account Wrapper × (Jurisdiction → Person → Change) :=
  match found : b.cash.purse account c with
  | some held =>
    let out := leaveAt functional b.money b.pools b.cash.wrapper account c (Books.dying died (held.weightOf died))
    let cost := Books.passCost successors (held.weightOf died) fun j =>
      Valued.carry (valued j) (held.weightOf died)
        (Books.leave b.money (fun j => CashKey.of (b.pools j) b.cash.wrapper account c)
          (Books.dying died (held.weightOf died)) j died).2
    (⟨b.cash.pass account c died successors, b.pools,
        enterAt functional (fun j member => (out j member).1) b.pools b.cash.wrapper account c
          (successors.partOf (held.weightOf died)) cost,
        agrees_pass b account c died successors held found cost⟩,
      fun j member => if c ≠ functional j then
          { Valued.report (if member = died then valued j else none) (held.weightOf died) (out j member).2 with
            entered := cost j member }
        else 0)
  | none => (b, 0)

/-! ## Histories -/

end CashBooks

/-- One of the things that can happen to the household's cash. -/
inductive CashOp (Jurisdiction Person Account Currency : Type) where
  | deposit (account : Account) (c : Currency) (amount : Money c) (quotes : Quotes Currency)
  | withdraw (account : Account) (c : Currency) (amount : Money c) (quotes : Quotes Currency)
  | transfer (source target : Account) (c : Currency) (amount : Money c)
  | exchange (source target : Account) (c d : Currency) (amount : Money c) (rate : Quote c d) (quotes : Quotes Currency)
  /-- At a death, the dead owner's units of a purse pass to the successors, at
  their cost or, where a country's rule gives some their value, at that. -/
  | pass (account : Account) (c : Currency) (died : Person) (successors : Ownership Person)
      (valued : Jurisdiction → Option Valued)

namespace CashOp

variable {Jurisdiction Person Account Currency : Type} [DecidableEq Currency]

/-- The units of `c'` an operation brings in: deposited, or received for
another currency. -/
def into (c' : Currency) : CashOp Jurisdiction Person Account Currency → ℕ
  | deposit _ c amount _ => if c = c' then amount.cents else 0
  | exchange _ _ _ d amount rate _ => if d = c' then (rate.proceeds amount).cents else 0
  | _ => 0

/-- The units of `c'` an operation sends out: withdrawn, or exchanged for
another currency. -/
def outOf (c' : Currency) : CashOp Jurisdiction Person Account Currency → ℕ
  | withdraw _ c amount _ => if c = c' then amount.cents else 0
  | exchange _ _ c _ amount _ _ => if c = c' then amount.cents else 0
  | _ => 0

/-- What an operation brings into the household, in country `j`'s currency:
a deposit's value at its quotes. -/
def deposited (functional : Jurisdiction → Currency) (j : Jurisdiction) : CashOp Jurisdiction Person Account Currency → ℕ
  | deposit _ _ amount q => (q.translate amount (functional j)).cents
  | _ => 0

/-- What an operation sends out of the household, in country `j`'s currency:
a withdrawal's value at its quotes. -/
def withdrawn (functional : Jurisdiction → Currency) (j : Jurisdiction) : CashOp Jurisdiction Person Account Currency → ℕ
  | withdraw _ _ amount q => (q.translate amount (functional j)).cents
  | _ => 0

end CashOp

namespace CashBooks

variable {Jurisdiction Currency : Type} {functional : Jurisdiction → Currency} {Person Account Wrapper : Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Currency] [Fintype Account] [Fintype Currency]

/-- Do one operation. Gives the books after and what it did to each record in
each country. Refused when the operation is. -/
def step (b : CashBooks functional Person Account Wrapper) :
    CashOp Jurisdiction Person Account Currency → Option (CashBooks functional Person Account Wrapper × (Jurisdiction → Person → Change))
  | .deposit account c amount q => some (b.deposit account c amount q)
  | .withdraw account c amount q => b.withdraw account c amount q
  | .transfer source target c amount => (b.transfer source target c amount).map (·, 0)
  | .exchange source target c d amount rate q => b.exchange source target c d amount rate q
  | .pass account c died successors valued => some (b.pass account c died successors valued)

/-- Do a history of operations in order. Gives the books at the end and what
the whole history did to each record. Refused if any operation is. -/
def run (b : CashBooks functional Person Account Wrapper) :
    List (CashOp Jurisdiction Person Account Currency) →
      Option (CashBooks functional Person Account Wrapper × (Jurisdiction → Person → Change))
  | [] => some (b, 0)
  | op :: rest => (b.step op).bind fun (next, first) =>
      (next.run rest).map fun (after, later) => (after, first + later)

/-! ## What each operation does to a record and to the cash

Each operation is built from two moves: units leaving their owners' records
(`leaveAt`, reported by `sold`) and units entering them (`enterAt`, reported
by `bought`). Each record balances under each move, and over the members
each reports the worth it moved. -/

omit [Fintype Account] [Fintype Currency] in
/-- Units entering a record add their cost to it, and report it as entered. -/
theorem record_bought (functional : Jurisdiction → Currency)
    (money : Jurisdiction → Person → Record (CashKey Account Currency)) (pools : Jurisdiction → Wrapper → Bool)
    (wrapper : Account → Wrapper) (account : Account) (c : Currency) (got : Ownership Person)
    (w : Jurisdiction → ℕ) (j : Jurisdiction) (member : Person) :
    ((enterAt functional money pools wrapper account c got.weightOf (fun j member => got.partOf (w j) member) j
        member).basis : ℤ) = (money j member).basis + (bought functional c got w j member).net ∧
      (bought functional c got w j member).left = 0 := by
  unfold enterAt bought
  split
  · rw [Books.basis_enter]
    split
    · simp [Change.net]
    · rename_i none
      rw [Ownership.partOf_eq_zero _ _ _ (by omega)]
      simp [Change.net]
  · simp

omit [Fintype Account] [Fintype Currency] in
/-- Units leaving a record that holds them take their cost out of it, and
report what they fetched as left, and it less their cost as realized. -/
theorem record_sold (functional : Jurisdiction → Currency)
    (money : Jurisdiction → Person → Record (CashKey Account Currency)) (pools : Jurisdiction → Wrapper → Bool)
    (wrapper : Account → Wrapper) (account : Account) (c : Currency) (taken : Ownership Person)
    (w : Jurisdiction → ℕ) (j : Jurisdiction) (member : Person)
    (enough : c ≠ functional j →
      taken.weightOf member ≤ (money j member).sharesAt (CashKey.of (pools j) wrapper account c)) :
    ((leaveAt functional money pools wrapper account c taken.weightOf j member).1.basis : ℤ)
        + (sold functional c (leaveAt functional money pools wrapper account c taken.weightOf) taken w j member).left
      = (money j member).basis
        + (sold functional c (leaveAt functional money pools wrapper account c taken.weightOf) taken w j member).net ∧
      (sold functional c (leaveAt functional money pools wrapper account c taken.weightOf) taken w j member).entered
        = 0 := by
  unfold sold
  split
  · rename_i foreign
    have := (Books.leave_spec money (fun j => CashKey.of (pools j) wrapper account c) taken.weightOf j member
      (enough foreign)).2.1
    simp only [leaveAt, ite_eq_left foreign, Change.net] at this ⊢
    refine ⟨?_, trivial⟩
    push_cast
    omega
  · rename_i home
    simp [leaveAt, home, Change.net]

omit [Fintype Account] [Fintype Currency] in
/-- Units that leave one key with their cost and enter another with it leave a
record's cost as it was. -/
theorem record_moved (functional : Jurisdiction → Currency)
    (money : Jurisdiction → Person → Record (CashKey Account Currency)) (pools : Jurisdiction → Wrapper → Bool)
    (wrapper : Account → Wrapper) (source target : Account) (c : Currency) (taken : Ownership Person)
    (j : Jurisdiction) (member : Person)
    (enough : c ≠ functional j →
      taken.weightOf member ≤ (money j member).sharesAt (CashKey.of (pools j) wrapper source c)) :
    (enterAt functional (fun j member => (leaveAt functional money pools wrapper source c taken.weightOf j member).1)
        pools wrapper target c taken.weightOf
        (fun j member => (leaveAt functional money pools wrapper source c taken.weightOf j member).2) j member).basis
      = (money j member).basis := by
  unfold enterAt
  split
  · rename_i foreign
    have := Books.basis_enter_leave money (fun j => CashKey.of (pools j) wrapper source c)
      (fun j => CashKey.of (pools j) wrapper target c) taken.weightOf j member (enough foreign)
    simpa [Books.enter, leaveAt, foreign] using this
  · rename_i home
    simp [leaveAt, home]

omit [DecidableEq Account] [Fintype Currency] in
/-- Over the members, what enters reports the worth, in each country to
which the currency is foreign. -/
theorem sum_bought [Fintype Person] (functional : Jurisdiction → Currency) (c : Currency) (got : Ownership Person)
    (w : Jurisdiction → ℕ) (j : Jurisdiction) :
    ∑ member, ((bought functional c got w j member).entered : ℤ)
      = if c ≠ functional j then (w j : ℤ) else 0 := by
  unfold bought
  split
  · exact_mod_cast got.sum_partOf (w j)
  · simp

omit [DecidableEq Account] [Fintype Account] [Fintype Currency] in
/-- And what leaves reports the worth as what it fetched. -/
theorem sum_sold [Fintype Person] (functional : Jurisdiction → Currency) (c : Currency)
    (out : Jurisdiction → Person → Record (CashKey Account Currency) × ℕ) (taken : Ownership Person)
    (w : Jurisdiction → ℕ) (j : Jurisdiction) :
    ∑ member, ((sold functional c out taken w j member).left : ℤ) = if c ≠ functional j then (w j : ℤ) else 0 := by
  unfold sold
  split
  · exact_mod_cast taken.sum_partOf (w j)
  · simp

omit [DecidableEq Account] [Fintype Account] [Fintype Currency] in
@[simp] theorem sold_entered (functional : Jurisdiction → Currency) (c : Currency)
    (out : Jurisdiction → Person → Record (CashKey Account Currency) × ℕ) (taken : Ownership Person)
    (w : Jurisdiction → ℕ) (j : Jurisdiction) (member : Person) :
    (sold functional c out taken w j member).entered = 0 := by
  unfold sold; split <;> rfl

omit [DecidableEq Account] [Fintype Account] [Fintype Currency] in
@[simp] theorem bought_left (functional : Jurisdiction → Currency) (c : Currency) (got : Ownership Person)
    (w : Jurisdiction → ℕ) (j : Jurisdiction) (member : Person) :
    (bought functional c got w j member).left = 0 := by
  unfold bought; split <;> rfl

/-! ## Each currency is conserved -/

/-- **Each currency is conserved**, operation by operation: the household's
units of a currency, plus what an operation sends out of it, are what they
were plus what it brings in. A transfer moves none. -/
theorem step_units (b after : CashBooks functional Person Account Wrapper) (op : CashOp Jurisdiction Person Account Currency)
    (changes : Jurisdiction → Person → Change) (accepted : b.step op = some (after, changes)) (c' : Currency) :
    after.cash.unitsIn c' + op.outOf c' = b.cash.unitsIn c' + op.into c' := by
  cases op with
  | deposit account c amount q =>
    simp only [step, Option.some.injEq] at accepted
    unfold deposit at accepted
    split at accepted
    · rename_i pos
      simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simp only [Cash.deposit, pos, ↓reduceDIte, Cash.unitsIn_put, Ownership.total_apportion, CashOp.outOf,
        CashOp.into]
      omega
    · rename_i none
      simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simp only [CashOp.outOf, CashOp.into]
      split <;> omega
  | withdraw account c amount q =>
    simp only [step] at accepted
    unfold withdraw at accepted
    split at accepted
    · cases accepted
    · rename_i after' taken took
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      have := b.cash.unitsIn_take after' account c amount.cents taken took c'
      simp only [CashOp.outOf, CashOp.into]
      omega
  | transfer source target c amount =>
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, rfl⟩ := accepted
    unfold transfer at moved
    split at moved
    · cases moved
    · rename_i after'' taken moved'
      cases moved
      obtain ⟨mid, took, rfl⟩ := b.cash.transfer_accepted _ source target c amount taken moved'
      have := b.cash.unitsIn_take mid source c amount.cents taken took c'
      obtain ⟨held, pos, -, -, rfl, -⟩ := b.cash.take_accepted mid source c amount.cents _ took
      simp only [Cash.unitsIn_put, Ownership.total_apportion, CashOp.outOf, CashOp.into]
      omega
  | exchange source target c d amount rate q =>
    simp only [step] at accepted
    unfold exchange at accepted
    split at accepted
    · cases accepted
    · rename_i after' taken got swapped
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      obtain ⟨ok, mid, took, rfl, rfl⟩ := b.cash.exchange_accepted after' source target c d amount rate taken got swapped
      have := b.cash.unitsIn_take mid source c amount.cents taken took c'
      simp only [Cash.unitsIn_put, Ownership.total_apportion, CashOp.outOf, CashOp.into]
      omega
  | pass account c died successors valued =>
    simp only [step, Option.some.injEq] at accepted
    unfold pass at accepted
    split at accepted
    · simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simp [Cash.unitsIn_pass, CashOp.outOf, CashOp.into]
    · simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simp [CashOp.outOf, CashOp.into]

/-! ## Each record balances -/

/-- **Each record balances, operation by operation.** A record's cost, plus
what its units that left fetched, is its cost before, plus the cost of the
units that entered, plus what was realized. -/
theorem step_record (b after : CashBooks functional Person Account Wrapper) (op : CashOp Jurisdiction Person Account Currency)
    (changes : Jurisdiction → Person → Change) (accepted : b.step op = some (after, changes)) (j : Jurisdiction)
    (member : Person) :
    ((after.money j member).basis : ℤ) + (changes j member).left = (b.money j member).basis + (changes j member).net := by
  cases op with
  | deposit account c amount q =>
    simp only [step, Option.some.injEq] at accepted
    unfold deposit at accepted
    split at accepted
    · simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      obtain ⟨basis, left⟩ := record_bought functional b.money b.pools b.cash.wrapper account c
        ((b.cash.holding account).ownership.apportion amount.cents ‹_›) (value functional q amount) j member
      rw [left, basis]
      simp
    · simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simp [Change.net]
  | withdraw account c amount q =>
    simp only [step] at accepted
    unfold withdraw at accepted
    split at accepted
    · cases accepted
    · rename_i after' taken took
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      exact (record_sold functional b.money b.pools b.cash.wrapper account c taken (value functional q amount) j
        member (enough_take b.agrees account c amount.cents taken took j member)).1
  | transfer source target c amount =>
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, rfl⟩ := accepted
    unfold transfer at moved
    split at moved
    · cases moved
    · rename_i after'' taken moved'
      cases moved
      obtain ⟨mid, took, -⟩ := b.cash.transfer_accepted _ source target c amount taken moved'
      have := record_moved functional b.money b.pools b.cash.wrapper source target c taken j member
        (enough_take b.agrees source c amount.cents taken took j member)
      simp only [Pi.zero_apply, Change.zero_fields, Change.net_zero, Nat.cast_zero, add_zero]
      exact congrArg Nat.cast this
  | exchange source target c d amount rate q =>
    simp only [step] at accepted
    unfold exchange at accepted
    split at accepted
    · cases accepted
    · rename_i after' taken got swapped
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      obtain ⟨-, mid, took, -, -⟩ := b.cash.exchange_accepted after' source target c d amount rate taken got swapped
      have out := (record_sold functional b.money b.pools b.cash.wrapper source c taken
        (worth functional q amount (rate.proceeds amount)) j member
        (enough_take b.agrees source c amount.cents taken took j member)).1
      obtain ⟨into, left⟩ := record_bought functional
        (fun j member => (leaveAt functional b.money b.pools b.cash.wrapper source c taken.weightOf j member).1)
        b.pools b.cash.wrapper target d got (worth functional q amount (rate.proceeds amount)) j member
      simp only [Pi.add_apply, Change.left_add, Change.net_add, left] at out into ⊢
      push_cast at out into ⊢
      omega
  | pass account c died successors valued =>
    simp only [step, Option.some.injEq] at accepted
    unfold pass at accepted
    split at accepted
    · rename_i held found
      simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      dsimp only
      unfold enterAt
      split
      · rename_i foreign
        have spec := (Books.leave_spec b.money (fun j => CashKey.of (b.pools j) b.cash.wrapper account c)
          (Books.dying died (held.weightOf died)) j member (enough_dying b account c died held found j member foreign)).2.1
        obtain ⟨left, denied, net⟩ := Valued.report_spec (if member = died then valued j else none)
          (held.weightOf died) (Books.leave b.money (fun j => CashKey.of (b.pools j) b.cash.wrapper account c)
            (Books.dying died (held.weightOf died)) j member).2
        simp only [leaveAt, ite_eq_left foreign] at net ⊢
        simp only [Books.basis_enter, ite_eq_left foreign, Change.net, left, denied] at net ⊢
        split
        · push_cast; omega
        · rename_i none
          have : Books.passCost successors (held.weightOf died) (fun j => Valued.carry (valued j)
              (held.weightOf died) (Books.leave b.money (fun j => CashKey.of (b.pools j) b.cash.wrapper account c)
                (Books.dying died (held.weightOf died)) j died).2) j member = 0 := by
            unfold Books.passCost
            split
            · exact Ownership.partOf_eq_zero _ _ _ (by rw [Ownership.weightOf_apportion]; omega)
            · rfl
          rw [this]; push_cast; omega
      · rename_i home
        simp [leaveAt, home, Change.net]
    · simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simp [Change.net]

/-! ## Each country's books balance in its own currency -/

/-- What an operation moves the household's cash in a country's currency by:
the value of what it deposits and withdraws, and what left each member's
record of the other currencies less what entered it. -/
theorem step_flows [Fintype Person] (b after : CashBooks functional Person Account Wrapper)
    (op : CashOp Jurisdiction Person Account Currency) (changes : Jurisdiction → Person → Change)
    (accepted : b.step op = some (after, changes)) (j : Jurisdiction) :
    (after.cash.unitsIn (functional j) : ℤ) + ∑ member, ((changes j member).entered : ℤ)
      = b.cash.unitsIn (functional j) + op.deposited functional j - op.withdrawn functional j
        + ∑ member, ((changes j member).left : ℤ) := by
  cases op with
  | deposit account c amount q =>
    simp only [step, Option.some.injEq] at accepted
    unfold deposit at accepted
    split at accepted
    · rename_i pos
      simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      have entered := sum_bought functional c ((b.cash.holding account).ownership.apportion amount.cents pos)
        (value functional q amount) j
      simp only [Cash.deposit, pos, ↓reduceDIte, Cash.unitsIn_put, Ownership.total_apportion, CashOp.deposited,
        CashOp.withdrawn, bought_left, Nat.cast_zero, Finset.sum_const_zero, entered]
      by_cases home : c = functional j
      · have := value_home q amount j home
        simp only [value] at this
        simp [home, this]
      · simp [home, value]
    · rename_i none
      simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      have := value_zero (functional := functional) q amount j (by omega)
      simp only [value] at this
      simp [CashOp.deposited, CashOp.withdrawn, this]
  | withdraw account c amount q =>
    simp only [step] at accepted
    unfold withdraw at accepted
    split at accepted
    · cases accepted
    · rename_i after' taken took
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      have units := b.cash.unitsIn_take after' account c amount.cents taken took (functional j)
      have left := sum_sold functional c (leaveAt functional b.money b.pools b.cash.wrapper account c taken.weightOf)
        taken (value functional q amount) j
      simp only [sold_entered, Nat.cast_zero, Finset.sum_const_zero, left, CashOp.deposited, CashOp.withdrawn]
      by_cases home : c = functional j
      · have := value_home q amount j home
        simp only [value] at this
        simp only [home, ite_true] at units
        simp [home, this]
        omega
      · simp only [home, ite_false] at units
        simp [home, value]
        omega
  | transfer source target c amount =>
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, rfl⟩ := accepted
    unfold transfer at moved
    split at moved
    · cases moved
    · rename_i after'' taken moved'
      cases moved
      obtain ⟨mid, took, rfl⟩ := b.cash.transfer_accepted _ source target c amount taken moved'
      have := b.cash.unitsIn_take mid source c amount.cents taken took (functional j)
      obtain ⟨held, pos, -, -, rfl, -⟩ := b.cash.take_accepted mid source c amount.cents _ took
      simp only [Cash.unitsIn_put, Ownership.total_apportion, CashOp.deposited, CashOp.withdrawn, Pi.zero_apply,
        Change.zero_fields, Nat.cast_zero, Finset.sum_const_zero]
      split at this <;> simp_all
  | exchange source target c d amount rate q =>
    simp only [step] at accepted
    unfold exchange at accepted
    split at accepted
    · cases accepted
    · rename_i after' taken got swapped
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      obtain ⟨ok, mid, took, rfl, rfl⟩ := b.cash.exchange_accepted after' source target c d amount rate taken got swapped
      have units := b.cash.unitsIn_take mid source c amount.cents taken took (functional j)
      have entered := sum_bought functional d (taken.apportion (rate.proceeds amount).cents ok.2)
        (worth functional q amount (rate.proceeds amount)) j
      have left := sum_sold functional c (leaveAt functional b.money b.pools b.cash.wrapper source c taken.weightOf)
        taken (worth functional q amount (rate.proceeds amount)) j
      simp only [Pi.add_apply, Change.entered_add, Change.left_add, sold_entered, bought_left, Nat.cast_add,
        Nat.cast_zero, zero_add, add_zero, entered, left, Cash.unitsIn_put, Ownership.total_apportion,
        CashOp.deposited, CashOp.withdrawn]
      by_cases at_c : c = functional j
      · have at_d : d ≠ functional j := fun same => ok.1 (at_c.trans same.symm)
        have paid := value_home q amount j at_c
        have is_c : (c = functional j) = True := eq_true at_c
        have is_d : (d = functional j) = False := eq_false at_d
        simp only [is_c, is_d, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true, worth, paid]
          at units ⊢
        push_cast
        omega
      · by_cases at_d : d = functional j
        · simp only [at_c, at_d, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true, worth] at units ⊢
          omega
        · simp only [at_c, at_d, ite_false, ne_eq, not_false_eq_true, ite_true] at units ⊢
          push_cast
          omega
  | pass account c died successors valued =>
    simp only [step, Option.some.injEq] at accepted
    unfold pass at accepted
    split at accepted
    · rename_i held found
      simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simp only [Cash.unitsIn_pass, CashOp.deposited, CashOp.withdrawn, Nat.cast_zero, add_zero, sub_zero]
      by_cases foreign : c ≠ functional j
      · have out : ∀ member, leaveAt functional b.money b.pools b.cash.wrapper account c
            (Books.dying died (held.weightOf died)) j member
            = Books.leave b.money (fun j => CashKey.of (b.pools j) b.cash.wrapper account c)
              (Books.dying died (held.weightOf died)) j member := fun member => by simp [leaveAt, foreign]
        simp only [out, ite_eq_left foreign]
        set carried := Valued.carry (valued j) (held.weightOf died)
          (Books.leave b.money (fun j => CashKey.of (b.pools j) b.cash.wrapper account c)
            (Books.dying died (held.weightOf died)) j died).2
        have others : ∀ member, member ≠ died →
            (Books.leave b.money (fun j => CashKey.of (b.pools j) b.cash.wrapper account c)
              (Books.dying died (held.weightOf died)) j member).2 = 0 :=
          fun member other => by rw [Books.leave_none]; simp [Books.dying, other]
        have left : ∑ member, ((Valued.report (if member = died then valued j else none) (held.weightOf died)
            (Books.leave b.money (fun j => CashKey.of (b.pools j) b.cash.wrapper account c)
              (Books.dying died (held.weightOf died)) j member).2).left : ℤ) = carried :=
          (Finset.sum_eq_single died (fun member _ other => by
            simp [(Valued.report_spec _ _ _).1, others member other, other, Valued.carry]) (by simp)).trans
            (by simp [(Valued.report_spec _ _ _).1, carried])
        have entered : ∑ member, (Books.passCost successors (held.weightOf died) (fun j =>
            Valued.carry (valued j) (held.weightOf died)
              (Books.leave b.money (fun j => CashKey.of (b.pools j) b.cash.wrapper account c)
                (Books.dying died (held.weightOf died)) j died).2) j member : ℤ) = carried := by
          unfold Books.passCost
          split
          · rename_i pos
            exact_mod_cast (successors.apportion (held.weightOf died) pos).sum_partOf _
          · rename_i none
            have zero : held.weightOf died = 0 := by omega
            simp only [carried, zero, Valued.carry_zero]
            rw [Books.leave_none _ _ _ _ _ (by simp [Books.dying])]
            simp
        simp only [left, entered]
      · simp [foreign]
    · simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simp [CashOp.deposited, CashOp.withdrawn]

/-- **Each country's books balance in its own currency**, operation by
operation. The household's cash in a country's currency, plus every member's
cost of the other currencies there, moves by the value of what was deposited,
less the value of what was withdrawn, plus what the country realized. An
exchange and a transfer appear in it only by what they realized: an exchange
into the country's currency realizes what it received less the cost of what
it paid, and one out of it turns cash into cost. -/
theorem step_balances [Fintype Person] [DecidableEq Jurisdiction] (b after : CashBooks functional Person Account Wrapper)
    (op : CashOp Jurisdiction Person Account Currency) (changes : Jurisdiction → Person → Change)
    (accepted : b.step op = some (after, changes)) (j : Jurisdiction) :
    (after.cash.unitsIn (functional j) : ℤ) + ∑ member, ((after.money j member).basis : ℤ)
      = b.cash.unitsIn (functional j) + ∑ member, ((b.money j member).basis : ℤ)
        + op.deposited functional j - op.withdrawn functional j + Books.realized changes j := by
  have flows := step_flows b after op changes accepted j
  have each : ∑ member, (((after.money j member).basis : ℤ) + (changes j member).left)
      = ∑ member, (((b.money j member).basis : ℤ) + (changes j member).net) :=
    Finset.sum_congr rfl fun member _ => step_record b after op changes accepted j member
  simp only [Finset.sum_add_distrib, Change.net, Finset.sum_sub_distrib, Books.realized] at each ⊢
  omega

/-! ## Over a whole history -/

/-- **Each currency is conserved over a whole history.** -/
theorem run_units (b after : CashBooks functional Person Account Wrapper) (history : List (CashOp Jurisdiction Person Account Currency))
    (changes : Jurisdiction → Person → Change) (accepted : b.run history = some (after, changes)) (c : Currency) :
    after.cash.unitsIn c + (history.map (CashOp.outOf c)).sum = b.cash.unitsIn c + (history.map (CashOp.into c)).sum := by
  induction history generalizing b changes with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    simp
  | cons op rest ih =>
    simp only [run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨next, first, stepped, after', later, ran, rfl, rfl⟩ := accepted
    have := step_units b next op first stepped c
    have := ih next later ran
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Each record balances over a whole history.** -/
theorem run_record (b after : CashBooks functional Person Account Wrapper) (history : List (CashOp Jurisdiction Person Account Currency))
    (changes : Jurisdiction → Person → Change) (accepted : b.run history = some (after, changes)) (j : Jurisdiction)
    (member : Person) :
    ((after.money j member).basis : ℤ) + (changes j member).left = (b.money j member).basis + (changes j member).net := by
  induction history generalizing b changes with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    simp
  | cons op rest ih =>
    simp only [run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨next, first, stepped, after', later, ran, rfl, rfl⟩ := accepted
    have := step_record b next op first stepped j member
    have := ih next later ran
    simp only [Pi.add_apply, Change.left_add, Change.net_add] at *
    push_cast at *
    omega

/-- **Each country's books balance in its own currency over a whole
history.** -/
theorem run_balances [Fintype Person] [DecidableEq Jurisdiction] (b after : CashBooks functional Person Account Wrapper)
    (history : List (CashOp Jurisdiction Person Account Currency)) (changes : Jurisdiction → Person → Change)
    (accepted : b.run history = some (after, changes)) (j : Jurisdiction) :
    (after.cash.unitsIn (functional j) : ℤ) + ∑ member, ((after.money j member).basis : ℤ)
      = b.cash.unitsIn (functional j) + ∑ member, ((b.money j member).basis : ℤ)
        + (history.map fun op => (op.deposited functional j : ℤ)).sum
        - (history.map fun op => (op.withdrawn functional j : ℤ)).sum + Books.realized changes j := by
  induction history generalizing b changes with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    simp [Books.realized]
  | cons op rest ih =>
    simp only [run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨next, first, stepped, after', later, ran, rfl, rfl⟩ := accepted
    have := step_balances b next op first stepped j
    have := ih next later ran
    simp only [Books.realized, Pi.add_apply, Change.stepped_add, Change.gain_add, Change.denied_add, List.map_cons,
      List.sum_cons, Finset.sum_add_distrib, Finset.sum_sub_distrib, Nat.cast_add] at *
    omega

end CashBooks

end Merrillfront
