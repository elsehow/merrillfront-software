module

public import Merrillfront.Core.Holdings.Spec
public import Merrillfront.Core.Records.Spec

/-!
# The books: the holdings, and each country's records of each taxpayer

The household's holdings, once (`Holdings`), and beside them, for each
country, a record of each member (`Record`): what that country's law keeps
about that member's shares, their cost by key. The records belong to a
member in a country, grouped by country first. Each owner's part of a block
enters that owner's records, so a joint account's block gives each owner
their part. A country keys a block's shares by the block itself, or by its
security in the accounts where it pools identical properties (`pools`,
`Key.of`): so the US keeps a cost per lot and Canada one per pool, with one
record type.

The books are well formed by construction: **each member's records agree
with the holdings** (`agrees`). For every country, member and key, the shares
the record holds under the key are that member's shares of the blocks whose
shares fall under it (`Holdings.sharesUnder`). Every operation keeps it, so
it is a field, and a set of books whose records disagree with its holdings
cannot be written down.

Each operation is one of the holdings' with its records beside it, or a rule
that sets a record's cost:

* `deposit`, `withdraw`, `transfer`: cash in and out, or from one account
  to another; no record changes.
* `acquire`: a block comes in, paid for or not; each owner's part enters their
  record in each country at that country's cost, divided among the owners by
  their shares.
* `sell`: shares leave a block, each owner giving their part; each owner's
  part leaves their record with its cost, and the cash it paid is divided
  among them by the shares each sold, each owner's part counted on its own in
  each country's currency.
* `split`: shares leave a block for a block of their own; each owner's part
  moves from the one key to the other with its cost.
* `pass`: at a death, the dead owner's shares of a block pass to the
  successors: they leave the dead owner's record with their cost and enter
  each successor's with their part of it, a carryover, or of their value
  where a country's rule gives them it (`Valued`), the dead owner realizing
  or stepping up the difference.
* `defer`, `deny`: a loss added to an entry's cost, or denied outright.
* `stepUp`, `deemSale`: some of a member's shares given their value as their
  cost, realizing the difference or not.

Each reports, for each country and member, a `Change`: the gain realized, the
cost stepped up, the loss denied, the cost of shares that entered the
record and what shares that left it fetched, and of a sale, the member's part
of the cash less what the country counts it at.

What is proved, for every set of books and every operation:

1. **The records agree with the holdings**, by construction.
2. **The holdings' operations are accepted exactly when the holdings accept
   them**: the records never refuse what the holdings accept.
3. **Each record balances.** A record's cost, plus what its shares that left
   fetched, is its cost before, plus the cost of shares that entered, plus
   what was stepped up and realized, less what was denied (`step_record`,
   `run_record`).
4. **Each country's books balance.** The household's cash plus every member's
   cost in a country moves only by what is deposited, withdrawn and received
   without paying for it or paid beyond what the country counts, and by what
   that country stepped up and realized, less what it denied (`step_balances`, `run_balances`). This is what
   replaces each country's "cash plus basis": the cash is the household's,
   and the basis each member's.
5. **Under a pool, which block a sale takes does not change the gain**
   (`sell_gain`, `sell_pooled`): a member's gain is their part of the cash,
   counted in the country, less the cost their record gives up under the
   key, and blocks under one pool share the key.
6. **A split leaves a pool as it was** (`split_pooled`): the shares leave the
   pool and enter it again with their cost, so a split a lot-keyed country
   needs changes nothing a pooling country keeps.
-/

@[expose] public section

namespace Merrillfront

/-- The key under which a country keeps the cost of the shares of `security`
in slot `slot` of `account`: the pool of the security, if the country pools
identical properties in accounts with that account's wrapper, and the lot
itself otherwise. -/
def Key.of {Account Security Wrapper : Type} (pools : Wrapper → Bool) (wrapper : Account → Wrapper)
    (account : Account) (slot : ℕ) (security : Security) : Key Account Security :=
  if pools (wrapper account) then .pool security else .lot account slot

namespace Holdings

variable {Person Account Security Wrapper : Type} [DecidableEq Person] [DecidableEq Account]
  [DecidableEq Security] [Fintype Account]

/-- A member's shares of a block, if its shares fall under `key` in a country
that pools in the wrappers `pools` says, and none otherwise. -/
def under (pools : Wrapper → Bool) (wrapper : Account → Wrapper) (member : Person) (key : Key Account Security)
    (account : Account) (slot : ℕ) (b : Block Person Security) : ℕ :=
  if Key.of pools wrapper account slot b.security = key then b.owners.weightOf member else 0

/-- A member's shares under `key`, in a country that pools in the wrappers
`pools` says: their part of every block whose shares fall under it. -/
def sharesUnder (h : Holdings Person Account Security Wrapper) (pools : Wrapper → Bool) (member : Person)
    (key : Key Account Security) : ℕ :=
  h.sum (under pools h.wrapper member key)

omit [Fintype Account] in
theorem under_eq (pools : Wrapper → Bool) (wrapper : Account → Wrapper) (member : Person)
    (key : Key Account Security) (account : Account) (slot : ℕ) (b : Block Person Security) :
    under pools wrapper member key account slot b
      = if Key.of pools wrapper account slot b.security = key then b.owners.weightOf member else 0 := rfl

/-- Holdings with the same blocks and wrappers hold the same shares under every
key. -/
theorem sharesUnder_eq {h h' : Holdings Person Account Security Wrapper} (lots : h'.lots = h.lots)
    (wrapper : h'.wrapper = h.wrapper) : h'.sharesUnder = h.sharesUnder := by
  funext pools member key
  simp only [sharesUnder, sum, lots, wrapper]

theorem sharesUnder_addBlock (h : Holdings Person Account Security Wrapper) (account : Account)
    (b : Block Person Security) (pools : Wrapper → Bool) (member : Person) (key : Key Account Security) :
    (h.addBlock account b).sharesUnder pools member key
      = h.sharesUnder pools member key + under pools h.wrapper member key account (h.lots account).length b :=
  h.sum_addBlock _ account b

/-- A member's shares of a block are no more than their shares under its key. -/
theorem weightOf_le_sharesUnder (h : Holdings Person Account Security Wrapper) (account : Account) (slot : ℕ)
    (held : Block Person Security) (found : (h.lots account)[slot]? = some (some held)) (pools : Wrapper → Bool)
    (member : Person) :
    held.owners.weightOf member ≤ h.sharesUnder pools member (Key.of pools h.wrapper account slot held.security) := by
  have := h.le_sum (under pools h.wrapper member (Key.of pools h.wrapper account slot held.security)) account slot
    held found
  simpa [sharesUnder, under] using this

/-- Shares taken out of a block leave the shares under its key. -/
theorem sharesUnder_takeOut (h after : Holdings Person Account Security Wrapper) (account : Account)
    (slot shares : ℕ) (taken : Block Person Security) (took : h.takeOut account slot shares = some (after, taken))
    (pools : Wrapper → Bool) (member : Person) (key : Key Account Security) :
    after.sharesUnder pools member key + under pools h.wrapper member key account slot taken
      = h.sharesUnder pools member key := by
  have wrapper : after.wrapper = h.wrapper := by
    obtain ⟨_, _, _, _, _, rfl⟩ := takeOut_accepted h after account slot shares taken took; rfl
  obtain ⟨held, pos, -, enough, rfl, sums⟩ := h.sum_takeOut _ (under pools h.wrapper member key) account slot shares _ took
  have each := held.weightOf_less shares pos enough member
  have less : (held.less shares).elim 0 (under pools h.wrapper member key account slot)
      = if Key.of pools h.wrapper account slot held.security = key then
          (held.less shares).elim 0 (·.owners.weightOf member) else 0 := by
    unfold Block.less under
    cases held.owners.less shares <;> simp
  rw [less, under_eq] at sums
  rw [under_eq]
  simp only [sharesUnder, wrapper, Block.taken] at sums each ⊢
  split at sums <;> simp_all
  omega

/-- Passing a block moves the dead owner's shares under its key to the
successors. -/
theorem sharesUnder_passBlock (h : Holdings Person Account Security Wrapper) (account : Account) (slot : ℕ)
    (died : Person) (successors : Ownership Person) (held : Block Person Security)
    (found : (h.lots account)[slot]? = some (some held)) (pools : Wrapper → Bool) (member : Person)
    (key : Key Account Security) :
    (h.passBlock account slot died successors).sharesUnder pools member key
        + (if Key.of pools h.wrapper account slot held.security = key ∧ member = died then
            held.owners.weightOf died else 0)
      = h.sharesUnder pools member key
        + if Key.of pools h.wrapper account slot held.security = key then
            successors.partOf (held.owners.weightOf died) member else 0 := by
  have sums := h.sum_passBlock (under pools h.wrapper member key) account slot died successors held found
  have each := held.owners.weightOf_passShares died successors member
  have wrapper : (h.passBlock account slot died successors).wrapper = h.wrapper := by
    unfold passBlock; split <;> rfl
  rw [under_eq, under_eq] at sums
  simp only [sharesUnder, wrapper, Block.pass] at sums ⊢
  by_cases at_key : Key.of pools h.wrapper account slot held.security = key <;>
    by_cases is_died : member = died <;> simp_all
  omega

/-- Holding a block from an earlier date leaves every member's shares under
every key. -/
theorem sharesUnder_holdFrom (h : Holdings Person Account Security Wrapper) (account : Account) (slot : ℕ)
    (start : Date) (pools : Wrapper → Bool) (member : Person) (key : Key Account Security) :
    (h.holdFrom account slot start).sharesUnder pools member key = h.sharesUnder pools member key := by
  unfold sharesUnder
  rw [(h.holdFrom_frame account slot start).2.1]
  exact h.sum_holdFrom _ account slot start fun _ _ _ _ => rfl

end Holdings

/-- The household's holdings, and each country's record of each member,
agreeing: for each country, member and key, the record holds under the key
exactly the member's shares of the blocks whose shares fall under it. -/
structure Books (Jurisdiction Person Account Security Wrapper : Type) [DecidableEq Person] [DecidableEq Account]
    [DecidableEq Security] [Fintype Account] where
  holdings : Holdings Person Account Security Wrapper
  /-- In which wrappers each country pools identical properties. -/
  pools : Jurisdiction → Wrapper → Bool
  records : Jurisdiction → Person → Record (Key Account Security)
  agrees : ∀ jurisdiction member key,
    (records jurisdiction member).sharesAt key = holdings.sharesUnder (pools jurisdiction) member key

/-- What an operation did to one member's record in one country: the gain it
realized, the cost it stepped up, the loss it denied, the cost of the shares
that entered the record, and what the shares that left it fetched: a sale's
proceeds, or the cost a carryover took with them; and of a sale, the member's
part of the cash it paid less what the country counts that part at. -/
@[ext] structure Change where
  gain : ℤ := 0
  stepped : ℤ := 0
  denied : ℕ := 0
  entered : ℕ := 0
  left : ℕ := 0
  translated : ℤ := 0
deriving DecidableEq, Repr

namespace Change

instance : Zero Change := ⟨{}⟩

/-- One change after another: each field adds up. -/
instance : Add Change :=
  ⟨fun a b => ⟨a.gain + b.gain, a.stepped + b.stepped, a.denied + b.denied, a.entered + b.entered, a.left + b.left,
    a.translated + b.translated⟩⟩

@[simp] theorem zero_fields : (0 : Change).gain = 0 ∧ (0 : Change).stepped = 0 ∧ (0 : Change).denied = 0 ∧
    (0 : Change).entered = 0 ∧ (0 : Change).left = 0 ∧ (0 : Change).translated = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem gain_add (a b : Change) : (a + b).gain = a.gain + b.gain := rfl
@[simp] theorem stepped_add (a b : Change) : (a + b).stepped = a.stepped + b.stepped := rfl
@[simp] theorem denied_add (a b : Change) : (a + b).denied = a.denied + b.denied := rfl
@[simp] theorem entered_add (a b : Change) : (a + b).entered = a.entered + b.entered := rfl
@[simp] theorem left_add (a b : Change) : (a + b).left = a.left + b.left := rfl
@[simp] theorem translated_add (a b : Change) : (a + b).translated = a.translated + b.translated := rfl

/-- What a change moves a record's cost by, less what left it: what entered,
plus what was stepped up and realized, less what was denied. -/
def net (c : Change) : ℤ := c.entered + c.stepped + c.gain - c.denied

@[simp] theorem net_zero : (0 : Change).net = 0 := by simp [net]
@[simp] theorem net_add (a b : Change) : (a + b).net = a.net + b.net := by simp [net]; omega

theorem zero_add' {α β : Type} (c : α → β → Change) : (0 + c) = c := by
  funext a b; ext <;> simp [show ((0 : α → β → Change) + c) a b = 0 + c a b from rfl]

theorem add_assoc' {α β : Type} (x y z : α → β → Change) : x + y + z = x + (y + z) := by
  funext a b
  show x a b + y a b + z a b = x a b + (y a b + z a b)
  ext <;> simp <;> omega

end Change

/-- What a country's rule at a death gives some of the dead owner's shares of a
block as they pass (`Books.pass`): `shares` of them, some, go to the
successors at `value` rather than at their cost, the difference realized by a
deemed sale (`realized`) or stepped up. -/
structure Valued where
  shares : ℕ
  value : ℕ
  realized : Bool
  some : 0 < shares
deriving DecidableEq, Repr

namespace Valued

/-- What a dead owner's `shares` of a block, which left their record with
`cost`, carry to their successors: that cost, or, where a country's rule gives
some of them their value (`v`), that value in place of those shares' part of
the cost, in proportion and rounded down, as a sale takes it
(`Lot.basisOf`). A valuation of more shares than they hold there is none. -/
def carry : Option Valued → ℕ → ℕ → ℕ
  | .some v, shares, cost => if v.shares ≤ shares then cost - cost * v.shares / shares + v.value else cost
  | .none, _, cost => cost

/-- What passing reports for the dead owner, whose `shares` of a block left
their record with `cost`: what they carried (`carry`) as what left it, and
its difference from that cost, realized by a deemed sale and stepped up
otherwise. -/
def report (v : Option Valued) (shares cost : ℕ) : Change :=
  if v.any (·.realized) then { gain := (carry v shares cost : ℤ) - cost, left := carry v shares cost }
  else { stepped := (carry v shares cost : ℤ) - cost, left := carry v shares cost }

theorem report_spec (v : Option Valued) (shares cost : ℕ) :
    (report v shares cost).left = carry v shares cost ∧ (report v shares cost).denied = 0 ∧
      (report v shares cost).stepped + (report v shares cost).gain = (carry v shares cost : ℤ) - cost := by
  unfold report; split <;> simp

@[simp] theorem report_translated (v : Option Valued) (shares cost : ℕ) : (report v shares cost).translated = 0 := by
  unfold report; split <;> rfl

/-- No shares carry nothing but their cost. -/
theorem carry_zero (v : Option Valued) (cost : ℕ) : carry v 0 cost = cost := by
  cases v with
  | none => rfl
  | some v => have := v.some; simp only [carry]; split <;> omega

/-- Shares carry no more than their cost and the value given them. -/
theorem carry_le (v : Option Valued) (shares cost : ℕ) : carry v shares cost ≤ cost + v.elim 0 (·.value) := by
  cases v with
  | none => simp [carry]
  | some v =>
    have := Nat.sub_le cost (cost * v.shares / shares)
    simp only [carry, Option.elim]; split <;> omega

end Valued

namespace Books

variable {Jurisdiction Person Account Security Wrapper : Type} [DecidableEq Person] [DecidableEq Account]
  [DecidableEq Security] [Fintype Account]

/-! ## Records beside the holdings

Shares leave and enter each member's record in each country under a key, any
key a record is kept by. -/

section Entries

variable {K : Type} [DecidableEq K]

/-- `count member` shares of each member leave their record under `key j`, with
their cost. Gives each record after and the cost each gave up. -/
def leave (records : Jurisdiction → Person → Record K) (key : Jurisdiction → K)
    (count : Person → ℕ) (j : Jurisdiction) (member : Person) : Record K × ℕ :=
  ((records j member).take (key j) (count member)).getD (records j member, 0)

/-- `count member` shares of each member enter their record under `key j`, at
the cost `cost j member`. -/
def enter (records : Jurisdiction → Person → Record K) (key : Jurisdiction → K)
    (count : Person → ℕ) (cost : Jurisdiction → Person → ℕ) (j : Jurisdiction) (member : Person) :
    Record K :=
  if pos : 0 < count member then (records j member).put (key j) ⟨count member, cost j member, pos⟩
  else records j member

omit [DecidableEq Person] in
theorem sharesAt_enter (records : Jurisdiction → Person → Record K)
    (key : Jurisdiction → K) (count : Person → ℕ) (cost : Jurisdiction → Person → ℕ)
    (j : Jurisdiction) (member : Person) (k : K) :
    (enter records key count cost j member).sharesAt k
      = (records j member).sharesAt k + if key j = k then count member else 0 := by
  unfold enter
  split
  · rw [Record.sharesAt_put]
    by_cases same : key j = k
    · subst same; simp
    · have ne : k ≠ key j := fun e => same e.symm
      simp [same, ne]
  · by_cases same : key j = k <;> simp [same]
    omega

omit [DecidableEq Person] in
theorem basis_enter (records : Jurisdiction → Person → Record K)
    (key : Jurisdiction → K) (count : Person → ℕ) (cost : Jurisdiction → Person → ℕ)
    (j : Jurisdiction) (member : Person) :
    (enter records key count cost j member).basis
      = (records j member).basis + if 0 < count member then cost j member else 0 := by
  unfold enter
  split <;> simp [Record.basis_put, *]

omit [DecidableEq Person] in
/-- When the record holds the shares, they leave it: its shares under their
key fall by them, its cost by the cost given up, which is their proportion of
the entry's cost. -/
theorem leave_spec (records : Jurisdiction → Person → Record K)
    (key : Jurisdiction → K) (count : Person → ℕ) (j : Jurisdiction) (member : Person)
    (enough : count member ≤ (records j member).sharesAt (key j)) :
    (∀ k, (leave records key count j member).1.sharesAt k + (if key j = k then count member else 0)
      = (records j member).sharesAt k) ∧
    (leave records key count j member).1.basis + (leave records key count j member).2 = (records j member).basis ∧
    (leave records key count j member).2 = ((records j member).get (key j)).elim 0 (·.basisOf (count member)) := by
  unfold leave
  by_cases zero : count member = 0
  · have refused : (records j member).take (key j) (count member) = none := by
      cases taken : (records j member).take (key j) (count member) with
      | none => rfl
      | some _ => have := ((records j member).take_isSome (key j) (count member)).mp (by simp [taken]); omega
    rw [refused, zero]
    refine ⟨fun k => by simp, by simp, ?_⟩
    cases (records j member).get (key j) <;> simp [Lot.basisOf]
  · obtain ⟨⟨after, cost⟩, took⟩ := Option.isSome_iff_exists.mp
      (((records j member).take_isSome (key j) (count member)).mpr ⟨by omega, enough⟩)
    obtain ⟨held, found, -, -, rfl, -⟩ := Record.take_accepted _ _ _ _ _ took
    rw [took]
    refine ⟨fun k => ?_, Record.basis_take _ _ _ _ _ took, by simp [found]⟩
    have := Record.sharesAt_take _ _ _ _ _ took k
    by_cases same : key j = k
    · subst same; simpa using this
    · have ne : k ≠ key j := fun e => same e.symm
      simpa [same, ne] using this

omit [DecidableEq Person] in
/-- Shares that leave one key with their cost and enter another with it leave
a record's cost as it was. -/
theorem basis_enter_leave (records : Jurisdiction → Person → Record K)
    (key key' : Jurisdiction → K) (count : Person → ℕ) (j : Jurisdiction) (member : Person)
    (enough : count member ≤ (records j member).sharesAt (key j)) :
    (enter (fun j member => (leave records key count j member).1) key' count
      (fun j member => (leave records key count j member).2) j member).basis = (records j member).basis := by
  have spec := leave_spec records key count j member enough
  rw [basis_enter]
  split
  · exact spec.2.1
  · have none : count member = 0 := by omega
    have : (leave records key count j member).2 = 0 := by
      rw [spec.2.2, none]; cases (records j member).get (key j) <;> simp [Lot.basisOf]
    have := spec.2.1
    omega

end Entries

/-- The key in each country of the shares of `security` in slot `slot` of
`account`. -/
def keyOf (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot : ℕ)
    (security : Security) : Jurisdiction → Key Account Security :=
  fun j => Key.of (b.pools j) b.holdings.wrapper account slot security

/-- A member's shares of a block are no more than their record holds under the
block's key. -/
theorem block_le (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot : ℕ)
    (held : Block Person Security) (found : (b.holdings.lots account)[slot]? = some (some held)) (j : Jurisdiction)
    (member : Person) :
    held.owners.weightOf member ≤ (b.records j member).sharesAt (b.keyOf account slot held.security j) := by
  rw [b.agrees]
  exact b.holdings.weightOf_le_sharesUnder account slot held found (b.pools j) member

omit [DecidableEq Person] in
/-- A block's shares entering its owners' records under its key, in the
account's next slot, keep the records agreeing with the holdings that take
the block in. -/
theorem agrees_enter {records : Jurisdiction → Person → Record (Key Account Security)}
    {h : Holdings Person Account Security Wrapper} {pools : Jurisdiction → Wrapper → Bool} [DecidableEq Person]
    (agree : ∀ j member k, (records j member).sharesAt k = h.sharesUnder (pools j) member k) (account : Account)
    (next : ℕ) (at_end : (h.lots account).length = next) (blk : Block Person Security)
    (cost : Jurisdiction → Person → ℕ) (j : Jurisdiction) (member : Person) (k : Key Account Security) :
    (enter records (fun j => Key.of (pools j) h.wrapper account next blk.security)
        blk.owners.weightOf cost j member).sharesAt k = (h.addBlock account blk).sharesUnder (pools j) member k := by
  rw [sharesAt_enter, Holdings.sharesUnder_addBlock, agree, Holdings.under_eq, at_end]

omit [DecidableEq Person] in
/-- Shares taken out of a block leaving their owners' records under its key
keep the records agreeing with the holdings they leave. -/
theorem agrees_leave {records : Jurisdiction → Person → Record (Key Account Security)}
    {h after : Holdings Person Account Security Wrapper} {pools : Jurisdiction → Wrapper → Bool} [DecidableEq Person]
    (agree : ∀ j member k, (records j member).sharesAt k = h.sharesUnder (pools j) member k) (account : Account)
    (slot shares : ℕ) (taken : Block Person Security) (took : h.takeOut account slot shares = some (after, taken))
    (j : Jurisdiction) (member : Person) (k : Key Account Security) :
    (leave records (fun j => Key.of (pools j) h.wrapper account slot taken.security) taken.owners.weightOf j
      member).1.sharesAt k = after.sharesUnder (pools j) member k := by
  have moved := Holdings.sharesUnder_takeOut h after account slot shares taken took (pools j) member k
  obtain ⟨held, pos, found, enough, rfl, -⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
  have spec := (leave_spec records (fun j => Key.of (pools j) h.wrapper account slot (held.taken shares pos).security)
    (held.taken shares pos).owners.weightOf j member (by
      rw [agree]
      exact (Ownership.partOf_le held.owners shares enough member).trans
        (h.weightOf_le_sharesUnder account slot held found (pools j) member))).1 k
  rw [Holdings.under_eq] at moved
  rw [agree] at spec
  omega

/-! ## The operations -/

/-- Books that hold cash and no shares, with every record empty. Shares the
household holds when a plan begins are acquired into them, at each country's
cost (`acquire`, paying nothing). -/
def opening (wrapper : Account → Wrapper) (holding : Account → Holding Person) (cash : Account → ℕ)
    (pools : Jurisdiction → Wrapper → Bool) : Books Jurisdiction Person Account Security Wrapper where
  holdings := ⟨wrapper, holding, cash, fun _ => []⟩
  pools := pools
  records := fun _ _ => Record.empty
  agrees := fun _ _ _ => by
    simp [Record.sharesAt, Record.get, Record.empty, Record.find, sharesIn, Holdings.sharesUnder, Holdings.sum,
      Holdings.slotsSum]


/-- Add cash from outside the household to one account. -/
def deposit (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (amount : ℕ) :
    Books Jurisdiction Person Account Security Wrapper :=
  { b with holdings := b.holdings.deposit account amount, agrees := b.agrees }

/-- Take cash out of the household from one account. Refused if the account
does not hold that much. -/
def withdraw (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (amount : ℕ) :
    Option (Books Jurisdiction Person Account Security Wrapper) :=
  match drawn : b.holdings.withdraw account amount with
  | none => none
  | some after => some ⟨after, b.pools, b.records, by
      rw [Holdings.sharesUnder_eq (Holdings.lots_withdraw _ _ _ _ drawn)
        (by obtain ⟨-, rfl⟩ := Holdings.withdraw_accepted _ _ _ _ drawn; rfl)]
      exact b.agrees⟩

/-- What an accepted withdrawal did: the holdings' withdrawal, and nothing to
the pools or the records. -/
theorem withdraw_accepted (b after : Books Jurisdiction Person Account Security Wrapper) (account : Account)
    (amount : ℕ) (accepted : b.withdraw account amount = some after) :
    b.holdings.withdraw account amount = some after.holdings ∧ after.pools = b.pools ∧ after.records = b.records := by
  unfold withdraw at accepted
  split at accepted
  · cases accepted
  · rename_i drawn
    cases accepted
    exact ⟨drawn, rfl, rfl⟩

/-- Move cash from one account to another; no record changes. Refused if the
source does not hold that much. -/
def transfer (b : Books Jurisdiction Person Account Security Wrapper) (source target : Account) (amount : ℕ) :
    Option (Books Jurisdiction Person Account Security Wrapper) :=
  (b.withdraw source amount).map (·.deposit target amount)

/-- What an accepted transfer did: a withdrawal, then a deposit. -/
theorem transfer_accepted (b after : Books Jurisdiction Person Account Security Wrapper) (source target : Account)
    (amount : ℕ) (accepted : b.transfer source target amount = some after) :
    ∃ mid : Books Jurisdiction Person Account Security Wrapper, b.holdings.withdraw source amount = some mid.holdings ∧ mid.pools = b.pools ∧ mid.records = b.records ∧
      after = mid.deposit target amount := by
  simp only [transfer, Option.map_eq_some_iff] at accepted
  obtain ⟨mid, drawn, rfl⟩ := accepted
  obtain ⟨drawn, pools, records⟩ := withdraw_accepted b mid source amount drawn
  exact ⟨mid, drawn, pools, records, rfl⟩

theorem agrees_acquire (b : Books Jurisdiction Person Account Security Wrapper) (account : Account)
    (security : Security) (acquired : Date) (shares paid : ℕ) (cost : Jurisdiction → ℕ) (pos : 0 < shares)
    (after : Holdings Person Account Security Wrapper)
    (bought : b.holdings.acquire account security acquired shares paid = some after) :
    ∀ j member k, (enter b.records (b.keyOf account (b.holdings.lots account).length security)
        (b.holdings.block account security acquired shares pos).owners.weightOf
        (fun j member => (b.holdings.block account security acquired shares pos).owners.partOf (cost j) member)
        j member).sharesAt k = after.sharesUnder (b.pools j) member k := by
  obtain ⟨pos', paidFor, withdrawn, rfl⟩ := Holdings.acquire_accepted _ _ _ _ _ _ _ bought
  have lots := Holdings.lots_withdraw _ _ _ _ withdrawn
  have wrapper : paidFor.wrapper = b.holdings.wrapper := by
    obtain ⟨-, rfl⟩ := Holdings.withdraw_accepted _ _ _ _ withdrawn; rfl
  intro j member k
  have := agrees_enter (h := paidFor) (pools := b.pools) (by rw [Holdings.sharesUnder_eq lots wrapper]; exact b.agrees)
    account _ (by rw [lots]) (b.holdings.block account security acquired shares pos)
    (fun j member => (b.holdings.block account security acquired shares pos).owners.partOf (cost j) member) j member k
  rw [wrapper] at this
  exact this

/-- Acquire `shares` of `security` on `acquired` into the next slot of
`account`, paying `paid` from its cash: a purchase pays its cost, a receipt
nothing. Each owner takes their part of the shares, by the account's weights,
and in each country `j` their part enters their record at their part of
`cost j`, that country's cost of the shares, divided by the shares each
takes. Refused exactly when the holdings refuse it. -/
def acquire (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (security : Security)
    (acquired : Date) (shares paid : ℕ) (cost : Jurisdiction → ℕ) :
    Option (Books Jurisdiction Person Account Security Wrapper × (Jurisdiction → Person → Change)) :=
  if pos : 0 < shares then
    match bought : b.holdings.acquire account security acquired shares paid with
    | none => none
    | some after =>
      let block := b.holdings.block account security acquired shares pos
      some (⟨after, b.pools, enter b.records (b.keyOf account (b.holdings.lots account).length security)
          block.owners.weightOf fun j member => block.owners.partOf (cost j) member,
          agrees_acquire b account security acquired shares paid cost pos after bought⟩,
        fun j member => { entered := block.owners.partOf (cost j) member })
  else none

theorem agrees_sell (b : Books Jurisdiction Person Account Security Wrapper) (account : Account)
    (slot shares proceeds : ℕ) (after : Holdings Person Account Security Wrapper) (taken : Block Person Security)
    (sold : b.holdings.sell account slot shares proceeds = some (after, taken)) :
    ∀ j member k, (leave b.records (b.keyOf account slot taken.security) taken.owners.weightOf j member).1.sharesAt k
      = after.sharesUnder (b.pools j) member k := by
  obtain ⟨taking, took, rfl⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ sold
  intro j member k
  exact agrees_leave (after := taking) b.agrees account slot shares taken took j member k

/-- Sell `shares` out of the block in slot `slot` of `account`, paying `paid`
into the account's cash, an amount `x` of which each country `j` counts at
`proceeds j x`. Each owner gives their part of the shares, in proportion to
what each holds, and in each country their part leaves their record with its
cost. Each owner's part of the cash, divided by the shares each sold, is
counted on its own, as each owner's return counts it, and each owner realizes
it less that cost. Refused exactly when the holdings refuse it. -/
def sell (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot shares paid : ℕ)
    (proceeds : Jurisdiction → ℕ → ℕ) :
    Option (Books Jurisdiction Person Account Security Wrapper × (Jurisdiction → Person → Change)) :=
  match sold : b.holdings.sell account slot shares paid with
  | none => none
  | some (after, taken) =>
    let out := leave b.records (b.keyOf account slot taken.security) taken.owners.weightOf
    some (⟨after, b.pools, fun j member => (out j member).1,
        agrees_sell b account slot shares paid after taken sold⟩,
      fun j member =>
        { gain := (proceeds j (taken.owners.partOf paid member) : ℤ) - (out j member).2,
          left := proceeds j (taken.owners.partOf paid member),
          translated := (taken.owners.partOf paid member : ℤ) - proceeds j (taken.owners.partOf paid member) })

theorem agrees_split (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot shares : ℕ)
    (after : Holdings Person Account Security Wrapper) (taken : Block Person Security)
    (moved : b.holdings.split account slot shares = some (after, taken)) :
    ∀ j member k, (enter (fun j member =>
        (leave b.records (b.keyOf account slot taken.security) taken.owners.weightOf j member).1)
        (b.keyOf account (b.holdings.lots account).length taken.security) taken.owners.weightOf
        (fun j member => (leave b.records (b.keyOf account slot taken.security) taken.owners.weightOf j member).2)
        j member).sharesAt k = after.sharesUnder (b.pools j) member k := by
  obtain ⟨taking, took, rfl⟩ := Holdings.split_accepted _ _ _ _ _ _ moved
  have left := agrees_leave b.agrees account slot shares taken took
  obtain ⟨held, pos, found, enough, rfl, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
  intro j member k
  exact agrees_enter left account _ (by simp) (held.taken shares pos)
    (fun j member => (leave b.records (b.keyOf account slot (held.taken shares pos).security)
      (held.taken shares pos).owners.weightOf j member).2) j member k

/-- Split `shares` off the block in slot `slot` of `account` into a block of
their own, in its next slot. In each country each owner's part leaves the
old block's key with its cost and enters the new block's with that cost. No
cash moves and nothing is realized. Refused exactly when the holdings refuse
it. -/
def split (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot shares : ℕ) :
    Option (Books Jurisdiction Person Account Security Wrapper) :=
  match moved : b.holdings.split account slot shares with
  | none => none
  | some (after, taken) =>
    let out := leave b.records (b.keyOf account slot taken.security) taken.owners.weightOf
    some ⟨after, b.pools, enter (fun j member => (out j member).1)
        (b.keyOf account (b.holdings.lots account).length taken.security) taken.owners.weightOf
        (fun j member => (out j member).2),
      agrees_split b account slot shares after taken moved⟩

/-- The cost the dead owner's shares of a block take with them in each
country, divided among the successors by the shares each takes. -/
def passCost (successors : Ownership Person) (shares : ℕ) (cost : Jurisdiction → ℕ) (j : Jurisdiction)
    (member : Person) : ℕ :=
  if pos : 0 < shares then (successors.apportion shares pos).partOf (cost j) member else 0

/-- What leaves the dead owner's record at a death: their shares of the block. -/
def dying (died : Person) (shares : ℕ) (member : Person) : ℕ := if member = died then shares else 0

theorem agrees_pass (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot : ℕ)
    (died : Person) (successors : Ownership Person) (held : Block Person Security)
    (found : (b.holdings.lots account)[slot]? = some (some held)) (cost : Jurisdiction → Person → ℕ) :
    ∀ j member k, (enter (fun j member =>
        (leave b.records (b.keyOf account slot held.security) (dying died (held.owners.weightOf died)) j member).1)
        (b.keyOf account slot held.security) (successors.partOf (held.owners.weightOf died)) cost
        j member).sharesAt k
      = (b.holdings.passBlock account slot died successors).sharesUnder (b.pools j) member k := by
  intro j member k
  have enough : dying died (held.owners.weightOf died) member
      ≤ (b.records j member).sharesAt (b.keyOf account slot held.security j) := by
    unfold dying
    split
    · rename_i same; subst same; exact b.block_le account slot held found j member
    · exact Nat.zero_le _
  have spec := (leave_spec b.records (b.keyOf account slot held.security) (dying died (held.owners.weightOf died))
    j member enough).1 k
  have moved := Holdings.sharesUnder_passBlock b.holdings account slot died successors held found (b.pools j) member k
  have agree := b.agrees j member k
  rw [sharesAt_enter]
  simp only [keyOf, dying] at spec moved agree ⊢
  by_cases at_key : Key.of (b.pools j) b.holdings.wrapper account slot held.security = k <;>
    by_cases is_died : member = died <;> simp only [at_key, is_died, and_self, and_true, and_false, ite_true,
      ite_false] at spec moved agree ⊢ <;> omega

/-- At `died`'s death, their shares of the block in slot `slot` of `account`
pass to `successors`, each their part (`Ownership.passShares`). In each
country `j` they leave the dead owner's record with their cost, and each
successor's part enters theirs with its part of what they carry
(`Valued.carry`): that cost, a carryover, or, where the country's rule gives
some of them their value (`valued j`), that value for those and the cost for
the rest. The dead owner realizes or steps up the difference
(`Valued.report`). A slot that holds no block is left as it is. Never
refused. -/
def pass (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot : ℕ) (died : Person)
    (successors : Ownership Person) (valued : Jurisdiction → Option Valued) :
    Books Jurisdiction Person Account Security Wrapper × (Jurisdiction → Person → Change) :=
  match found : (b.holdings.lots account)[slot]? with
  | some (some held) =>
    let key := b.keyOf account slot held.security
    let out := leave b.records key (dying died (held.owners.weightOf died))
    let cost := passCost successors (held.owners.weightOf died) fun j =>
      Valued.carry (valued j) (held.owners.weightOf died) (out j died).2
    (⟨b.holdings.passBlock account slot died successors, b.pools,
        enter (fun j member => (out j member).1) key (successors.partOf (held.owners.weightOf died)) cost,
        agrees_pass b account slot died successors held found cost⟩,
      fun j member => { Valued.report (if member = died then valued j else none) (held.owners.weightOf died)
        (out j member).2 with entered := cost j member })
  | _ => (b, 0)

/-- One record replaced by one that holds the same shares under every key. -/
def withRecord [DecidableEq Jurisdiction] (b : Books Jurisdiction Person Account Security Wrapper) (j : Jurisdiction)
    (member : Person) (r : Record (Key Account Security)) (same : r.sharesAt = (b.records j member).sharesAt) :
    Books Jurisdiction Person Account Security Wrapper :=
  { b with
    records := Function.update b.records j (Function.update (b.records j) member r)
    agrees := fun j' member' k => by
      by_cases at_j : j' = j
      · subst at_j
        by_cases at_member : member' = member
        · subst at_member; simp [same, b.agrees]
        · simp [at_member, b.agrees]
      · simp [at_j, b.agrees] }

/-- The block in slot `slot` of `account` held from `start`, when that is
before the date it was acquired (`Holdings.holdFrom`); nothing else
changes. -/
def holdFrom (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot : ℕ) (start : Date) :
    Books Jurisdiction Person Account Security Wrapper :=
  { b with
    holdings := b.holdings.holdFrom account slot start
    agrees := fun j member key => by rw [b.agrees, Holdings.sharesUnder_holdFrom] }

/-- Each account held as `holding` says; nothing else changes. -/
def retitle (b : Books Jurisdiction Person Account Security Wrapper) (holding : Account → Holding Person) :
    Books Jurisdiction Person Account Security Wrapper :=
  { b with
    holdings := { b.holdings with holding }
    agrees := b.agrees }

variable [DecidableEq Jurisdiction]

/-- A change to one member's record in one country, and none to any other. -/
def only (j : Jurisdiction) (member : Person) (c : Change) : Jurisdiction → Person → Change :=
  fun j' member' => if j' = j ∧ member' = member then c else 0

@[simp] theorem gain_only (j : Jurisdiction) (member : Person) (c : Change) (j' : Jurisdiction) (member' : Person) :
    (only j member c j' member').gain = if j' = j ∧ member' = member then c.gain else 0 := by
  unfold only; split <;> rfl

/-- Add `amount` of `seller`'s loss to the cost of `acquirer`'s entry under
`key` in country `j`: a loss deferred into a replacement, the seller's own or
a spouse's (ITA s. 53(1)(f): "a superficial loss of any taxpayer"). The
seller realizes it back, and it leaves their record into the acquirer's.
Refused if the acquirer holds no shares under the key. -/
def defer (b : Books Jurisdiction Person Account Security Wrapper) (j : Jurisdiction) (seller acquirer : Person)
    (key : Key Account Security) (amount : ℕ) :
    Option (Books Jurisdiction Person Account Security Wrapper × (Jurisdiction → Person → Change)) :=
  match deferred : (b.records j acquirer).defer key amount with
  | none => none
  | some r => some (b.withRecord j acquirer r (Record.sharesAt_defer _ _ _ _ deferred),
      only j seller { gain := (amount : ℤ), left := amount } + only j acquirer { entered := amount })

/-- Give `shares` of `member`'s entry under `key` in country `j` the cost
`value`. Gives the books and the cost those shares had. Refused when they
are not held. -/
def rebase (b : Books Jurisdiction Person Account Security Wrapper) (j : Jurisdiction) (member : Person)
    (key : Key Account Security) (shares value : ℕ) :
    Option (Books Jurisdiction Person Account Security Wrapper × ℕ) :=
  match rebased : (b.records j member).rebase key shares value with
  | none => none
  | some (r, cost) => some (b.withRecord j member r (Record.sharesAt_rebase _ _ _ _ _ _ rebased), cost)

/-! ## Histories -/

/-- One of the things that can happen to the books. -/
inductive Op (Jurisdiction Person Account Security : Type) where
  | deposit (account : Account) (amount : ℕ)
  | withdraw (account : Account) (amount : ℕ)
  | transfer (source target : Account) (amount : ℕ)
  /-- A block acquired, paying `paid` from the account's cash, at `cost j`
  in each country `j`. -/
  | acquire (account : Account) (security : Security) (acquired : Date) (shares paid : ℕ)
      (cost : Jurisdiction → ℕ)
  /-- Shares sold, paying `paid` into the account's cash, an amount `x` of
  which country `j` counts at `proceeds j x`. -/
  | sell (account : Account) (slot shares paid : ℕ) (proceeds : Jurisdiction → ℕ → ℕ)
  | split (account : Account) (slot shares : ℕ)
  /-- At a death, the dead owner's shares of a block pass to the successors,
  at their cost or, where a country's rule gives some their value, at that. -/
  | pass (account : Account) (slot : ℕ) (died : Person) (successors : Ownership Person)
      (valued : Jurisdiction → Option Valued)
  /-- A seller's loss added to the cost of an acquirer's entry: a wash sale or
  a superficial loss. The seller realizes it back. -/
  | defer (jurisdiction : Jurisdiction) (seller acquirer : Person) (key : Key Account Security) (amount : ℕ)
  /-- A loss realized back and added to no cost, because its replacement is in
  an account the country shelters. -/
  | deny (jurisdiction : Jurisdiction) (member : Person) (amount : ℕ)
  /-- Shares given their value as their cost, realizing nothing. -/
  | stepUp (jurisdiction : Jurisdiction) (member : Person) (key : Key Account Security) (shares value : ℕ)
  /-- Shares treated as sold and bought back at their value. -/
  | deemSale (jurisdiction : Jurisdiction) (member : Person) (key : Key Account Security) (shares value : ℕ)
  /-- Each account comes to be held as `holding` says: at a death, its
  holding passes. Cash, blocks and records stay as they are. -/
  | retitle (holding : Account → Holding Person)
  /-- The block in slot `slot` of `account` held from `start`, when that is
  earlier than its acquisition: at a death that gives it its value whole,
  the US holds it as from the death (§1223(9)). Cash, shares and records
  stay as they are. -/
  | hold (account : Account) (slot : ℕ) (start : Date)

namespace Op

/-- Cash brought into the household. -/
def deposited : Op Jurisdiction Person Account Security → ℕ
  | deposit _ amount => amount
  | _ => 0

/-- Cash sent out of the household. -/
def withdrawn : Op Jurisdiction Person Account Security → ℕ
  | withdraw _ amount => amount
  | _ => 0

/-- What country `j` counts beyond the cash an operation moved: of a purchase,
the block's cost there less what was paid for it. An operation counted at its
cash takes in none; a sale reports each member's part (`Change.translated`). -/
def received (j : Jurisdiction) : Op Jurisdiction Person Account Security → ℤ
  | acquire _ _ _ _ paid cost => (cost j : ℤ) - paid
  | _ => 0

end Op

/-- Do one operation. Gives the books after and what it did to each record in
each country. Refused when the operation is. -/
def step (b : Books Jurisdiction Person Account Security Wrapper) :
    Op Jurisdiction Person Account Security →
      Option (Books Jurisdiction Person Account Security Wrapper × (Jurisdiction → Person → Change))
  | .deposit account amount => some (b.deposit account amount, 0)
  | .withdraw account amount => (b.withdraw account amount).map (·, 0)
  | .transfer source target amount => (b.transfer source target amount).map (·, 0)
  | .acquire account security acquired shares paid cost => b.acquire account security acquired shares paid cost
  | .sell account slot shares paid proceeds => b.sell account slot shares paid proceeds
  | .split account slot shares => (b.split account slot shares).map (·, 0)
  | .pass account slot died successors valued => some (b.pass account slot died successors valued)
  | .defer j seller acquirer key amount => b.defer j seller acquirer key amount
  | .deny j member amount => some (b, only j member { gain := (amount : ℤ), denied := amount })
  | .stepUp j member key shares value => (b.rebase j member key shares value).map fun (after, cost) =>
      (after, only j member { stepped := (value : ℤ) - cost })
  | .deemSale j member key shares value => (b.rebase j member key shares value).map fun (after, cost) =>
      (after, only j member { gain := (value : ℤ) - cost })
  | .retitle holding => some (b.retitle holding, 0)
  | .hold account slot start => some (b.holdFrom account slot start, 0)

/-- Do a history of operations in order. Gives the books at the end and what
the whole history did to each record: each operation's change, added up.
Refused if any operation is. -/
def run (b : Books Jurisdiction Person Account Security Wrapper) :
    List (Op Jurisdiction Person Account Security) →
      Option (Books Jurisdiction Person Account Security Wrapper × (Jurisdiction → Person → Change))
  | [] => some (b, 0)
  | op :: rest => (b.step op).bind fun (next, first) =>
      (next.run rest).map fun (after, later) => (after, first + later)

/-- Two histories run one after the other: the second from where the first
leaves the books, and what they did adds up. -/
theorem run_append (b : Books Jurisdiction Person Account Security Wrapper)
    (first later : List (Op Jurisdiction Person Account Security)) :
    b.run (first ++ later) = (b.run first).bind fun (mid, c) => (mid.run later).map fun (after, c') => (after, c + c') := by
  induction first generalizing b with
  | nil =>
    simp only [List.nil_append, run, Option.bind_some]
    cases b.run later <;> simp [Change.zero_add']
  | cons op rest ih =>
    simp only [List.cons_append, run, ih]
    cases b.step op with
    | none => rfl
    | some step =>
      simp only [Option.bind_some]
      cases step.1.run rest with
      | none => rfl
      | some mid => simp [Option.map_map, Function.comp_def, Change.add_assoc']

/-- No operation changes how an account is registered. -/
theorem wrapper_step (b after : Books Jurisdiction Person Account Security Wrapper)
    (op : Op Jurisdiction Person Account Security) (changes : Jurisdiction → Person → Change)
    (accepted : b.step op = some (after, changes)) : after.holdings.wrapper = b.holdings.wrapper := by
  cases op with
  | deposit account amount =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [← accepted.1]; rfl
  | withdraw account amount =>
    simp only [step, withdraw, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', drawn, rfl, -⟩ := accepted
    split at drawn
    · cases drawn
    · rename_i h' drawn'
      cases drawn
      obtain ⟨-, rfl⟩ := Holdings.withdraw_accepted _ _ _ _ drawn'
      rfl
  | transfer source target amount =>
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, -⟩ := accepted
    obtain ⟨mid, drawn, -, -, rfl⟩ := transfer_accepted _ _ _ _ _ moved
    obtain ⟨-, same⟩ := Holdings.withdraw_accepted _ _ _ _ drawn
    simp only [deposit, Holdings.deposit, same]
  | acquire account security acquired shares paid cost =>
    simp only [step, acquire] at accepted
    split at accepted
    · split at accepted
      · cases accepted
      · rename_i after' bought
        simp only [Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, -⟩ := accepted
        obtain ⟨_, paidFor, withdrawn, rfl⟩ := Holdings.acquire_accepted _ _ _ _ _ _ _ bought
        obtain ⟨-, rfl⟩ := Holdings.withdraw_accepted _ _ _ _ withdrawn
        rfl
    · cases accepted
  | sell account slot shares paid proceeds =>
    simp only [step, sell] at accepted
    split at accepted
    · cases accepted
    · rename_i after' taken sold
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, -⟩ := accepted
      obtain ⟨taking, took, rfl⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ sold
      obtain ⟨_, _, _, _, _, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
      rfl
  | split account slot shares =>
    simp only [step, split, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, -⟩ := accepted
    split at moved
    · cases moved
    · rename_i after'' taken split'
      cases moved
      obtain ⟨taking, took, rfl⟩ := Holdings.split_accepted _ _ _ _ _ _ split'
      obtain ⟨_, _, _, _, _, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
      rfl
  | pass account slot died successors valued =>
    simp only [step, pass, Option.some.injEq] at accepted
    split at accepted <;> simp only [Prod.mk.injEq] at accepted <;> obtain ⟨rfl, -⟩ := accepted
    · simp only [Holdings.passBlock]; split <;> rfl
    · rfl
  | defer j seller acquirer key amount =>
    simp only [step, defer] at accepted
    split at accepted
    · cases accepted
    · simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, -⟩ := accepted
      rfl
  | deny j member amount =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [← accepted.1]
  | stepUp j member key shares value | deemSale j member key shares value =>
    simp only [step, rebase, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨after', cost, rebased, rfl, -⟩ := accepted
    split at rebased
    · cases rebased
    · simp only [Option.some.injEq, Prod.mk.injEq] at rebased
      obtain ⟨rfl, -⟩ := rebased
      rfl
  | retitle holding =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, -⟩ := accepted
    rfl
  | hold account slot start =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, -⟩ := accepted
    exact (b.holdings.holdFrom_frame account slot start).2.1

/-- Only a retitling changes how an account is held. -/
theorem holding_step (b after : Books Jurisdiction Person Account Security Wrapper)
    (op : Op Jurisdiction Person Account Security) (changes : Jurisdiction → Person → Change)
    (accepted : b.step op = some (after, changes)) (other : ∀ holding, op ≠ .retitle holding) :
    after.holdings.holding = b.holdings.holding := by
  cases op with
  | deposit account amount =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [← accepted.1]; rfl
  | withdraw account amount =>
    simp only [step, withdraw, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', drawn, rfl, -⟩ := accepted
    split at drawn
    · cases drawn
    · rename_i h' drawn'
      cases drawn
      obtain ⟨-, rfl⟩ := Holdings.withdraw_accepted _ _ _ _ drawn'
      rfl
  | transfer source target amount =>
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, -⟩ := accepted
    obtain ⟨mid, drawn, -, -, rfl⟩ := transfer_accepted _ _ _ _ _ moved
    obtain ⟨-, same⟩ := Holdings.withdraw_accepted _ _ _ _ drawn
    simp only [deposit, Holdings.deposit, same]
  | acquire account security acquired shares paid cost =>
    simp only [step, acquire] at accepted
    split at accepted
    · split at accepted
      · cases accepted
      · rename_i after' bought
        simp only [Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, -⟩ := accepted
        obtain ⟨_, paidFor, withdrawn, rfl⟩ := Holdings.acquire_accepted _ _ _ _ _ _ _ bought
        obtain ⟨-, rfl⟩ := Holdings.withdraw_accepted _ _ _ _ withdrawn
        rfl
    · cases accepted
  | sell account slot shares paid proceeds =>
    simp only [step, sell] at accepted
    split at accepted
    · cases accepted
    · rename_i after' taken sold
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, -⟩ := accepted
      obtain ⟨taking, took, rfl⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ sold
      obtain ⟨_, _, _, _, _, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
      rfl
  | split account slot shares =>
    simp only [step, split, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, -⟩ := accepted
    split at moved
    · cases moved
    · rename_i after'' taken split'
      cases moved
      obtain ⟨taking, took, rfl⟩ := Holdings.split_accepted _ _ _ _ _ _ split'
      obtain ⟨_, _, _, _, _, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
      rfl
  | pass account slot died successors valued =>
    simp only [step, pass, Option.some.injEq] at accepted
    split at accepted <;> simp only [Prod.mk.injEq] at accepted <;> obtain ⟨rfl, -⟩ := accepted
    · simp only [Holdings.passBlock]; split <;> rfl
    · rfl
  | defer j seller acquirer key amount =>
    simp only [step, defer] at accepted
    split at accepted
    · cases accepted
    · simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, -⟩ := accepted
      rfl
  | deny j member amount =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [← accepted.1]
  | stepUp j member key shares value | deemSale j member key shares value =>
    simp only [step, rebase, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨after', cost, rebased, rfl, -⟩ := accepted
    split at rebased
    · cases rebased
    · simp only [Option.some.injEq, Prod.mk.injEq] at rebased
      obtain ⟨rfl, -⟩ := rebased
      rfl
  | retitle holding => exact absurd rfl (other holding)
  | hold account slot start =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, -⟩ := accepted
    exact (b.holdings.holdFrom_frame account slot start).2.2

/-- Nor does any history. -/
theorem wrapper_run (b after : Books Jurisdiction Person Account Security Wrapper)
    (history : List (Op Jurisdiction Person Account Security)) (changes : Jurisdiction → Person → Change)
    (accepted : b.run history = some (after, changes)) : after.holdings.wrapper = b.holdings.wrapper := by
  induction history generalizing b changes with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [accepted.1]
  | cons op rest ih =>
    simp only [run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨next, first, stepped, after', later, ran, rfl, rfl⟩ := accepted
    rw [ih next later ran, wrapper_step b next op first stepped]

/-- Nor does any history without one. -/
theorem holding_run (b after : Books Jurisdiction Person Account Security Wrapper)
    (history : List (Op Jurisdiction Person Account Security)) (changes : Jurisdiction → Person → Change)
    (accepted : b.run history = some (after, changes)) (other : ∀ op ∈ history, ∀ holding, op ≠ .retitle holding) :
    after.holdings.holding = b.holdings.holding := by
  induction history generalizing b changes with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [accepted.1]
  | cons op rest ih =>
    simp only [run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨next, first, stepped, after', later, ran, rfl, rfl⟩ := accepted
    rw [ih next later ran fun op mem => other op (List.mem_cons_of_mem _ mem),
      holding_step b next op first stepped (other op List.mem_cons_self)]

/-- Whether an operation acquires a security `of` picks. -/
def Op.acquires (of : Security → Bool) : Op Jurisdiction Person Account Security → Bool
  | .acquire _ security _ _ _ _ => of security
  | _ => false

/-- **Only an acquisition brings in shares of a security.** An operation that
acquires none of the securities `of` picks leaves no more shares of them than
there were. -/
theorem sharesOf_step (b after : Books Jurisdiction Person Account Security Wrapper)
    (op : Op Jurisdiction Person Account Security) (changes : Jurisdiction → Person → Change)
    (accepted : b.step op = some (after, changes)) (of : Security → Bool) (none : op.acquires of = false) :
    after.holdings.sharesOf of ≤ b.holdings.sharesOf of := by
  cases op with
  | deposit account amount =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [← accepted.1]; exact le_of_eq rfl
  | withdraw account amount =>
    simp only [step, withdraw, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', drawn, rfl, -⟩ := accepted
    split at drawn
    · cases drawn
    · rename_i h' drawn'
      cases drawn
      simp [Holdings.sharesOf, Holdings.sum, Holdings.lots_withdraw _ _ _ _ drawn']
  | transfer source target amount =>
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, -⟩ := accepted
    obtain ⟨mid, drawn, -, -, rfl⟩ := transfer_accepted _ _ _ _ _ moved
    simp [deposit, Holdings.deposit, Holdings.sharesOf, Holdings.sum, Holdings.lots_withdraw _ _ _ _ drawn]
  | acquire account security acquired shares paid cost =>
    simp only [step, acquire] at accepted
    split at accepted
    · split at accepted
      · cases accepted
      · rename_i after' bought
        simp only [Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, -⟩ := accepted
        exact le_of_eq (Holdings.sharesOf_acquire _ _ _ _ _ _ _ bought of none)
    · cases accepted
  | sell account slot shares paid proceeds =>
    simp only [step, sell] at accepted
    split at accepted
    · cases accepted
    · rename_i after' taken sold
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, -⟩ := accepted
      exact Holdings.sharesOf_sell _ _ _ _ _ _ _ sold of
  | split account slot shares =>
    simp only [step, split, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, -⟩ := accepted
    split at moved
    · cases moved
    · rename_i after'' taken split'
      cases moved
      exact le_of_eq (Holdings.sharesOf_split _ _ _ _ _ _ split' of)
  | pass account slot died successors valued =>
    simp only [step, pass, Option.some.injEq] at accepted
    split at accepted <;> simp only [Prod.mk.injEq] at accepted <;> obtain ⟨rfl, -⟩ := accepted
    · exact le_of_eq (Holdings.sharesOf_passBlock _ _ _ _ _ of)
    · exact le_refl _
  | defer j seller acquirer key amount =>
    simp only [step, defer] at accepted
    split at accepted
    · cases accepted
    · simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, -⟩ := accepted
      exact le_refl _
  | deny j member amount =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [← accepted.1]
  | stepUp j member key shares value | deemSale j member key shares value =>
    simp only [step, rebase, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨after', cost, rebased, rfl, -⟩ := accepted
    split at rebased
    · cases rebased
    · simp only [Option.some.injEq, Prod.mk.injEq] at rebased
      obtain ⟨rfl, -⟩ := rebased
      exact le_refl _
  | retitle holding =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, -⟩ := accepted
    exact le_refl _
  | hold account slot start =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, -⟩ := accepted
    exact le_of_eq (b.holdings.sum_holdFrom _ account slot start fun _ _ _ _ => rfl)

/-- Nor does a history that acquires none of them. -/
theorem sharesOf_run (b after : Books Jurisdiction Person Account Security Wrapper)
    (history : List (Op Jurisdiction Person Account Security)) (changes : Jurisdiction → Person → Change)
    (accepted : b.run history = some (after, changes)) (of : Security → Bool)
    (none : ∀ op ∈ history, op.acquires of = false) : after.holdings.sharesOf of ≤ b.holdings.sharesOf of := by
  induction history generalizing b changes with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at accepted
    rw [accepted.1]
  | cons op rest ih =>
    simp only [run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨next, first, stepped, after', later, ran, rfl, rfl⟩ := accepted
    exact (ih next later ran fun op mem => none op (List.mem_cons_of_mem _ mem)).trans
      (sharesOf_step b next op first stepped of (none op List.mem_cons_self))

/-- An operation that only sets a record's cost, on records holding `shares`
under each key: a denial, a deferral into shares the acquirer holds, or a
step-up or deemed sale of shares the member holds. -/
def Op.SetsCost (shares : Jurisdiction → Person → Key Account Security → ℕ) :
    Op Jurisdiction Person Account Security → Prop
  | .deny .. => True
  | .defer j _ acquirer key _ => 0 < shares j acquirer key
  | .stepUp j member key n _ | .deemSale j member key n _ => 0 < n ∧ n ≤ shares j member key
  | _ => False

/-- **Rules that only set cost, run in turn, are accepted**, and leave the
holdings, the pools and every record's shares as they were. -/
theorem run_setsCost (ops : List (Op Jurisdiction Person Account Security)) :
    ∀ b : Books Jurisdiction Person Account Security Wrapper,
      (∀ op ∈ ops, op.SetsCost fun j member => (b.records j member).sharesAt) →
      ∃ after changes, b.run ops = some (after, changes) ∧ after.holdings = b.holdings ∧ after.pools = b.pools ∧
        ∀ j member, (after.records j member).sharesAt = (b.records j member).sharesAt := by
  induction ops with
  | nil => intro b _; exact ⟨b, 0, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons op rest ih =>
    intro b each
    have one_record : ∀ (j : Jurisdiction) (member : Person) (r : Record (Key Account Security))
        (same : r.sharesAt = (b.records j member).sharesAt) (j' : Jurisdiction) (member' : Person),
        ((b.withRecord j member r same).records j' member').sharesAt = (b.records j' member').sharesAt := by
      intro j member r same j' member'
      simp only [withRecord]
      by_cases at_j : j' = j
      · subst at_j
        by_cases at_member : member' = member
        · subst at_member; simpa using same
        · simp [at_member]
      · simp [at_j]
    have step : ∃ next first, b.step op = some (next, first) ∧ next.holdings = b.holdings ∧ next.pools = b.pools ∧
        ∀ j member, (next.records j member).sharesAt = (b.records j member).sharesAt := by
      have this := each op List.mem_cons_self
      cases op with
      | deny j member amount => exact ⟨b, _, rfl, rfl, rfl, fun _ _ => rfl⟩
      | defer j seller acquirer key amount =>
        simp only [step, defer]
        split
        · rename_i refused
          have := ((b.records j acquirer).defer_isSome key amount).mpr this
          simp [refused] at this
        · rename_i r deferred
          exact ⟨_, _, rfl, rfl, rfl, one_record _ _ _ (Record.sharesAt_defer _ _ _ _ deferred)⟩
      | stepUp j member key n value | deemSale j member key n value =>
        simp only [step, rebase]
        split
        · rename_i refused
          have := ((b.records j member).rebase_isSome key n value).mpr this
          simp [refused] at this
        · rename_i r cost rebased
          exact ⟨_, _, rfl, rfl, rfl, one_record _ _ _ (Record.sharesAt_rebase _ _ _ _ _ _ rebased)⟩
      | _ => exact this.elim
    obtain ⟨next, first, stepped, holdings, pools, shares⟩ := step
    obtain ⟨after, later, ran, holdings', pools', shares'⟩ := ih next fun op found => by
      have := each op (List.mem_cons_of_mem _ found)
      simpa only [shares] using this
    refine ⟨after, first + later, ?_, holdings'.trans holdings, pools'.trans pools, fun j member => by
      rw [shares', shares]⟩
    simp [run, stepped, ran]

/-! ## Each record balances -/

/-- **Each record balances, operation by operation.** A record's cost, plus
what its shares that left fetched, is its cost before, plus the cost of the
shares that entered, plus what was stepped up and realized, less what was
denied. -/
theorem step_record (b after : Books Jurisdiction Person Account Security Wrapper)
    (op : Op Jurisdiction Person Account Security) (changes : Jurisdiction → Person → Change)
    (accepted : b.step op = some (after, changes)) (j : Jurisdiction) (member : Person) :
    ((after.records j member).basis : ℤ) + (changes j member).left
      = (b.records j member).basis + (changes j member).net := by
  cases op with
  | deposit account amount =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    simp [deposit, Change.net]
  | withdraw account amount =>
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', drawn, rfl, rfl⟩ := accepted
    unfold withdraw at drawn
    split at drawn
    · cases drawn
    · cases drawn; simp [Change.net]
  | transfer source target amount =>
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, rfl⟩ := accepted
    obtain ⟨mid, -, -, records, rfl⟩ := transfer_accepted _ _ _ _ _ moved
    simp [deposit, records, Change.net]
  | acquire account security acquired shares paid cost =>
    simp only [step, acquire] at accepted
    split at accepted
    · rename_i pos
      split at accepted
      · cases accepted
      · simp only [Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        simp only [basis_enter, Change.net]
        split
        · simp
        · rename_i none
          rw [Ownership.partOf_eq_zero _ _ _ (by omega)]
          simp
    · cases accepted
  | sell account slot shares paid proceeds =>
    simp only [step, sell] at accepted
    split at accepted
    · cases accepted
    · rename_i after' taken sold
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      obtain ⟨taking, took, -⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ sold
      obtain ⟨held, pos, found, enough, rfl, -⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
      have le := Ownership.partOf_le held.owners shares enough member
      have := (leave_spec b.records (b.keyOf account slot (held.taken shares pos).security)
        (held.taken shares pos).owners.weightOf j member ((b.block_le account slot held found j member).trans' le)).2.1
      simp only [Change.net]
      push_cast
      omega
  | split account slot shares =>
    simp only [step, split, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, rfl⟩ := accepted
    split at moved
    · cases moved
    · rename_i after'' taken split'
      cases moved
      obtain ⟨taking, took, -⟩ := Holdings.split_accepted _ _ _ _ _ _ split'
      obtain ⟨held, pos, found, enough, rfl, -⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
      have le := Ownership.partOf_le held.owners shares enough member
      have := basis_enter_leave b.records (b.keyOf account slot (held.taken shares pos).security)
        (b.keyOf account (b.holdings.lots account).length (held.taken shares pos).security)
        (held.taken shares pos).owners.weightOf j member ((b.block_le account slot held found j member).trans' le)
      simp only [Pi.zero_apply, Change.zero_fields, Change.net_zero, Nat.cast_zero, add_zero]
      exact congrArg Nat.cast this
  | pass account slot died successors valued =>
    simp only [step, pass, Option.some.injEq] at accepted
    split at accepted
    · rename_i held found
      simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      have enough : dying died (held.owners.weightOf died) member
          ≤ (b.records j member).sharesAt (b.keyOf account slot held.security j) := by
        unfold dying
        split
        · rename_i same; subst same; exact b.block_le account slot held found j member
        · exact Nat.zero_le _
      have spec := (leave_spec b.records (b.keyOf account slot held.security) (dying died (held.owners.weightOf died))
        j member enough).2.1
      obtain ⟨left, denied, net⟩ := Valued.report_spec (if member = died then valued j else none)
        (held.owners.weightOf died) (leave b.records (b.keyOf account slot held.security)
          (dying died (held.owners.weightOf died)) j member).2
      simp only [basis_enter, Change.net, left, denied] at net ⊢
      split
      · push_cast; omega
      · rename_i none
        have : passCost successors (held.owners.weightOf died) (fun j => Valued.carry (valued j)
            (held.owners.weightOf died) (leave b.records (b.keyOf account slot held.security)
              (dying died (held.owners.weightOf died)) j died).2) j member = 0 := by
          unfold passCost
          split
          · exact Ownership.partOf_eq_zero _ _ _ (by rw [Ownership.weightOf_apportion]; omega)
          · rfl
        rw [this]; push_cast; omega
    · simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simp [Change.net]
  | defer j' seller acquirer key amount =>
    simp only [step, defer] at accepted
    split at accepted
    · cases accepted
    · rename_i r deferred
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      have := Record.basis_defer _ _ _ _ deferred
      simp only [withRecord, only, Pi.add_apply, Change.net, Change.left_add, Change.entered_add, Change.gain_add,
        Change.stepped_add, Change.denied_add]
      by_cases at_j : j = j' <;> by_cases is_seller : member = seller <;> by_cases is_acquirer : member = acquirer <;>
        simp_all
      omega
  | deny j' member' amount =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    simp only [only, Change.net]
    split <;> simp
  | stepUp j' member' key shares value =>
    simp only [step, rebase, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨after', cost, rebased, rfl, rfl⟩ := accepted
    split at rebased
    · cases rebased
    · rename_i r cost' found
      simp only [Option.some.injEq, Prod.mk.injEq] at rebased
      obtain ⟨rfl, rfl⟩ := rebased
      have := Record.basis_rebase _ _ _ _ _ _ found
      by_cases here : j = j' ∧ member = member'
      · obtain ⟨rfl, rfl⟩ := here
        simp [withRecord, only, Change.net]; omega
      · simp only [withRecord, only, here, ite_false]
        by_cases at_j : j = j'
        · subst at_j
          have : member ≠ member' := fun same => here ⟨rfl, same⟩
          simp [this, Change.net]
        · simp [at_j, Change.net]
  | deemSale j' member' key shares value =>
    simp only [step, rebase, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨after', cost, rebased, rfl, rfl⟩ := accepted
    split at rebased
    · cases rebased
    · rename_i r cost' found
      simp only [Option.some.injEq, Prod.mk.injEq] at rebased
      obtain ⟨rfl, rfl⟩ := rebased
      have := Record.basis_rebase _ _ _ _ _ _ found
      by_cases here : j = j' ∧ member = member'
      · obtain ⟨rfl, rfl⟩ := here
        simp [withRecord, only, Change.net]; omega
      · simp only [withRecord, only, here, ite_false]
        by_cases at_j : j = j'
        · subst at_j
          have : member ≠ member' := fun same => here ⟨rfl, same⟩
          simp [this, Change.net]
        · simp [at_j, Change.net]
  | retitle holding =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    simp [retitle, Change.net]
  | hold account slot start =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    simp [holdFrom, Change.net]

/-- **Each record balances over a whole history.** -/
theorem run_record (b after : Books Jurisdiction Person Account Security Wrapper)
    (history : List (Op Jurisdiction Person Account Security)) (changes : Jurisdiction → Person → Change)
    (accepted : b.run history = some (after, changes)) (j : Jurisdiction) (member : Person) :
    ((after.records j member).basis : ℤ) + (changes j member).left
      = (b.records j member).basis + (changes j member).net := by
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

/-! ## Each operation is accepted exactly when it should be

The records never refuse what the holdings accept: each member's record holds
their shares of every block (`agrees`). -/

omit [DecidableEq Jurisdiction] in
theorem withdraw_isSome (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (amount : ℕ) :
    (b.withdraw account amount).isSome ↔ amount ≤ b.holdings.cash account := by
  rw [← b.holdings.withdraw_isSome account amount]
  unfold withdraw
  split <;> simp_all

omit [DecidableEq Jurisdiction] in
theorem transfer_isSome (b : Books Jurisdiction Person Account Security Wrapper) (source target : Account)
    (amount : ℕ) : (b.transfer source target amount).isSome ↔ amount ≤ b.holdings.cash source := by
  simp [transfer, withdraw_isSome]

omit [DecidableEq Jurisdiction] in
theorem acquire_isSome (b : Books Jurisdiction Person Account Security Wrapper) (account : Account)
    (security : Security) (acquired : Date) (shares paid : ℕ) (cost : Jurisdiction → ℕ) :
    (b.acquire account security acquired shares paid cost).isSome ↔ 0 < shares ∧ paid ≤ b.holdings.cash account := by
  rw [← b.holdings.acquire_isSome account security acquired shares paid]
  unfold acquire
  split
  · split <;> simp_all
  · simp_all [Holdings.acquire]

omit [DecidableEq Jurisdiction] in
theorem sell_isSome (b : Books Jurisdiction Person Account Security Wrapper) (account : Account)
    (slot shares paid : ℕ) (proceeds : Jurisdiction → ℕ → ℕ) :
    (b.sell account slot shares paid proceeds).isSome ↔
      ∃ held, (b.holdings.lots account)[slot]? = some (some held) ∧ 0 < shares ∧ shares ≤ held.shares := by
  rw [← b.holdings.sell_isSome account slot shares paid]
  unfold sell
  split <;> simp_all

omit [DecidableEq Jurisdiction] in
theorem split_isSome (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot shares : ℕ) :
    (b.split account slot shares).isSome ↔
      ∃ held, (b.holdings.lots account)[slot]? = some (some held) ∧ 0 < shares ∧ shares ≤ held.shares := by
  rw [← b.holdings.split_isSome account slot shares]
  unfold split
  split <;> simp_all

theorem defer_isSome (b : Books Jurisdiction Person Account Security Wrapper) (j : Jurisdiction)
    (seller acquirer : Person) (key : Key Account Security) (amount : ℕ) :
    (b.defer j seller acquirer key amount).isSome ↔ 0 < (b.records j acquirer).sharesAt key := by
  rw [← (b.records j acquirer).defer_isSome key amount]
  unfold defer
  split <;> simp_all

theorem rebase_isSome (b : Books Jurisdiction Person Account Security Wrapper) (j : Jurisdiction) (member : Person)
    (key : Key Account Security) (shares value : ℕ) :
    (b.rebase j member key shares value).isSome ↔ 0 < shares ∧ shares ≤ (b.records j member).sharesAt key := by
  rw [← (b.records j member).rebase_isSome key shares value]
  unfold rebase
  split <;> simp_all

/-! ## Under a pool, which block a sale takes does not change the gain -/

omit [DecidableEq Jurisdiction] in
/-- **A member's gain on a sale** is their part of the cash, counted in the
country, less the cost their record gives up under the block's key: the
shares they sold, their part of the shares taken, as a proportion of the
shares the entry holds, of its cost, rounded down. -/
theorem sell_gain (b after : Books Jurisdiction Person Account Security Wrapper) (account : Account)
    (slot shares paid : ℕ) (proceeds : Jurisdiction → ℕ → ℕ) (changes : Jurisdiction → Person → Change)
    (sold : b.sell account slot shares paid proceeds = some (after, changes)) :
    ∃ (held : Block Person Security) (pos : 0 < shares), (b.holdings.lots account)[slot]? = some (some held) ∧
      ∀ j member, (changes j member).gain = (proceeds j ((held.owners.apportion shares pos).partOf paid member) : ℤ)
        - ((b.records j member).get (b.keyOf account slot held.security j)).elim 0
            (·.basisOf (held.owners.partOf shares member)) := by
  unfold sell at sold
  split at sold
  · cases sold
  · rename_i after' taken sold'
    simp only [Option.some.injEq, Prod.mk.injEq] at sold
    obtain ⟨-, rfl⟩ := sold
    obtain ⟨taking, took, -⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ sold'
    obtain ⟨held, pos, found, enough, rfl, -⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
    refine ⟨held, pos, found, fun j member => ?_⟩
    have le := Ownership.partOf_le held.owners shares enough member
    have := (leave_spec b.records (b.keyOf account slot (held.taken shares pos).security)
      (held.taken shares pos).owners.weightOf j member ((b.block_le account slot held found j member).trans' le)).2.2
    simp only [this]
    rfl

omit [DecidableEq Account] [DecidableEq Security] [Fintype Account] in
/-- Every lot of a security in accounts a country pools falls under the
security's pool. -/
theorem Key.of_pooled (pools : Wrapper → Bool) (wrapper : Account → Wrapper) (account account' : Account)
    (slot slot' : ℕ) (security : Security) (pooled : pools (wrapper account)) (pooled' : pools (wrapper account')) :
    Key.of pools wrapper account slot security = Key.of pools wrapper account' slot' security := by
  simp [Key.of, pooled, pooled']

omit [DecidableEq Jurisdiction] in
/-- **Under a pool, which block a sale takes does not change the gain.** Two
sales a member might make from the same books, out of two blocks of one
security in accounts a country pools, selling the member as many shares for
the same part of the proceeds there, give the member the same gain in that
country: both give up the cost of the same shares of the one pool. A country
that keys each lot apart can give different gains for the same sale. -/
theorem sell_pooled (b after after' : Books Jurisdiction Person Account Security Wrapper)
    (account account' : Account) (slot slot' shares shares' paid paid' : ℕ)
    (proceeds proceeds' : Jurisdiction → ℕ → ℕ)
    (changes changes' : Jurisdiction → Person → Change)
    (sold : b.sell account slot shares paid proceeds = some (after, changes))
    (sold' : b.sell account' slot' shares' paid' proceeds' = some (after', changes')) (j : Jurisdiction) (member : Person)
    (held held' : Block Person Security) (found : (b.holdings.lots account)[slot]? = some (some held))
    (found' : (b.holdings.lots account')[slot']? = some (some held')) (security : held.security = held'.security)
    (pooled : b.pools j (b.holdings.wrapper account)) (pooled' : b.pools j (b.holdings.wrapper account'))
    (same_shares : held.owners.partOf shares member = held'.owners.partOf shares' member)
    (same_proceeds : ∀ pos pos', proceeds j ((held.owners.apportion shares pos).partOf paid member)
      = proceeds' j ((held'.owners.apportion shares' pos').partOf paid' member)) :
    (changes j member).gain = (changes' j member).gain := by
  obtain ⟨held₁, pos, found₁, gain⟩ := sell_gain b after account slot shares paid proceeds changes sold
  obtain ⟨held₂, pos', found₂, gain'⟩ := sell_gain b after' account' slot' shares' paid' proceeds' changes' sold'
  rw [found] at found₁
  rw [found'] at found₂
  cases found₁
  cases found₂
  rw [gain, gain', same_proceeds pos pos', same_shares, keyOf, keyOf, security,
    Key.of_pooled _ _ account account' slot slot' _ pooled pooled']

omit [DecidableEq Jurisdiction] in
/-- **A split leaves a pool as it was.** Where the block split and the block
split off fall under one key, as in a country that pools the account, every
member's record holds the same under every key after the split as before:
the shares leave the pool with their cost and enter it again with it. So a
split one country makes, to give a replacement's matched shares a loss of
their own, changes nothing a country that pools keeps. -/
theorem split_pooled (b after : Books Jurisdiction Person Account Security Wrapper) (account : Account)
    (slot shares : ℕ) (split : b.split account slot shares = some after) (j : Jurisdiction)
    (pooled : b.pools j (b.holdings.wrapper account)) (member : Person) (k : Key Account Security) :
    (after.records j member).get k = (b.records j member).get k := by
  unfold Books.split at split
  split at split
  · cases split
  · rename_i after' taken moved
    simp only [Option.some.injEq] at split
    subst split
    obtain ⟨taking, took, -⟩ := Holdings.split_accepted _ _ _ _ _ _ moved
    obtain ⟨held, pos, found, enough, rfl, -⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
    have same : b.keyOf account (b.holdings.lots account).length (held.taken shares pos).security j
        = b.keyOf account slot (held.taken shares pos).security j := by
      simp [keyOf, Key.of, pooled]
    simp only [enter, leave]
    have le := (Ownership.partOf_le held.owners shares enough member).trans (b.block_le account slot held found j member)
    split
    · rename_i some
      obtain ⟨⟨r, cost⟩, took'⟩ := Option.isSome_iff_exists.mp
        (((b.records j member).take_isSome (b.keyOf account slot (held.taken shares pos).security j)
          ((held.taken shares pos).owners.weightOf member)).mpr ⟨some, le⟩)
      simp only [took', Option.getD_some, same]
      exact Record.take_put _ _ _ _ _ some took' k
    · rename_i none
      have refused : (b.records j member).take (b.keyOf account slot (held.taken shares pos).security j)
          ((held.taken shares pos).owners.weightOf member) = Option.none := by
        cases taken : (b.records j member).take (b.keyOf account slot (held.taken shares pos).security j)
          ((held.taken shares pos).owners.weightOf member) with
        | none => rfl
        | some _ =>
          have := ((b.records j member).take_isSome (b.keyOf account slot (held.taken shares pos).security j)
            ((held.taken shares pos).owners.weightOf member)).mp (by simp [taken])
          omega
      simp [refused]

/-! ## Each country's books balance

The household's cash is one, and each member's cost is their own, so what
replaces each country's "cash plus basis" is the household's cash plus every
member's cost in that country. -/

omit [DecidableEq Person] [DecidableEq Jurisdiction] in
/-- No shares leave with none of their cost. -/
theorem leave_none {K : Type} [DecidableEq K] (records : Jurisdiction → Person → Record K)
    (key : Jurisdiction → K) (count : Person → ℕ) (j : Jurisdiction) (member : Person)
    (none : count member = 0) : leave records key count j member = (records j member, 0) := by
  have refused : (records j member).take (key j) (count member) = Option.none := by
    cases taken : (records j member).take (key j) (count member) with
    | none => rfl
    | some _ => have := ((records j member).take_isSome (key j) (count member)).mp (by simp [taken]); omega
  simp [leave, refused]

theorem sum_only (j : Jurisdiction) (member : Person) (c : Change) (f : Change → ℕ) (zero : f 0 = 0)
    [Fintype Person] (j' : Jurisdiction) :
    ∑ m, ((f (only j member c j' m) : ℕ) : ℤ) = if j' = j then (f c : ℤ) else 0 := by
  unfold only
  split
  · rename_i at_j
    rw [Finset.sum_eq_single member (fun m _ other => by simp [at_j, other, zero]) (by simp)]
    simp [at_j]
  · rename_i other
    exact Finset.sum_eq_zero fun m _ => by simp [other, zero]

variable [Fintype Person]

/-- What a country counted the cash an operation's sales paid at, short of
the cash, over every member: each member's part of the cash less what the
country counts that part at. -/
def translated (changes : Jurisdiction → Person → Change) (j : Jurisdiction) : ℤ :=
  ∑ member, (changes j member).translated

omit [DecidableEq Person] [DecidableEq Jurisdiction] in
@[simp] theorem translated_zero (j : Jurisdiction) : translated (0 : Jurisdiction → Person → Change) j = 0 := by
  simp [translated]

omit [DecidableEq Person] [DecidableEq Jurisdiction] in
@[simp] theorem translated_add (x y : Jurisdiction → Person → Change) (j : Jurisdiction) :
    translated (x + y) j = translated x j + translated y j := by
  simp [translated, Finset.sum_add_distrib]

@[simp] theorem translated_only (j : Jurisdiction) (member : Person) (c : Change) (j' : Jurisdiction) :
    translated (only j member c) j' = if j' = j then c.translated else 0 := by
  unfold translated only
  split
  · rename_i at_j
    rw [Finset.sum_eq_single member (fun m _ other => by simp [at_j, other]) (by simp)]
    simp [at_j]
  · rename_i other
    exact Finset.sum_eq_zero fun m _ => by simp [other]

/-- What an operation moves the household's cash by: what it deposits and
withdraws, the cost a country takes in without the household paying for it,
what left each member's record in that country less what entered it, and
what a sale paid each member beyond what the country counts. -/
theorem step_flows (b after : Books Jurisdiction Person Account Security Wrapper)
    (op : Op Jurisdiction Person Account Security) (changes : Jurisdiction → Person → Change)
    (accepted : b.step op = some (after, changes)) (j : Jurisdiction) :
    (after.holdings.totalCash : ℤ) + ∑ member, ((changes j member).entered : ℤ)
      = b.holdings.totalCash + op.deposited - op.withdrawn + op.received j
        + ∑ member, ((changes j member).left : ℤ) + translated changes j := by
  cases op with
  | deposit account amount =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    have := b.holdings.totalCash_deposit account amount
    simp [deposit, this, Op.deposited, Op.withdrawn, Op.received]
  | withdraw account amount =>
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', drawn, rfl, rfl⟩ := accepted
    unfold withdraw at drawn
    split at drawn
    · cases drawn
    · rename_i after'' drawn'
      cases drawn
      have := b.holdings.totalCash_withdraw after'' account amount drawn'
      simp [Op.deposited, Op.withdrawn, Op.received]
      omega
  | transfer source target amount =>
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, rfl⟩ := accepted
    obtain ⟨mid, drawn, -, -, rfl⟩ := transfer_accepted _ _ _ _ _ moved
    have := b.holdings.totalCash_withdraw _ source amount drawn
    have := mid.holdings.totalCash_deposit target amount
    simp only [deposit, Op.deposited, Op.withdrawn, Op.received, Pi.zero_apply, Change.zero_fields, Nat.cast_zero,
      Finset.sum_const_zero, translated_zero]
    omega
  | acquire account security acquired shares paid cost =>
    simp only [step, acquire] at accepted
    split at accepted
    · rename_i pos
      split at accepted
      · cases accepted
      · rename_i after' bought
        simp only [Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        have := b.holdings.totalCash_acquire after' account security acquired shares paid bought
        have sum : ∑ member, ((b.holdings.block account security acquired shares pos).owners.partOf (cost j) member : ℤ)
            = cost j := by exact_mod_cast (b.holdings.block account security acquired shares pos).owners.sum_partOf (cost j)
        simp only [Op.deposited, Op.withdrawn, Op.received]
        simp [sum, translated]
        omega
    · cases accepted
  | sell account slot shares paid proceeds =>
    simp only [step, sell] at accepted
    split at accepted
    · cases accepted
    · rename_i after' taken sold
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      have := b.holdings.totalCash_sell after' account slot shares paid taken sold
      -- Each owner's part is counted on its own, so the parts a country counts
      -- need not add up to the whole sale counted there; only the cash does.
      have sum : ∑ member, (taken.owners.partOf paid member : ℤ) = paid := by
        exact_mod_cast Ownership.sum_partOf taken.owners paid
      simp only [Op.deposited, Op.withdrawn, Op.received, translated]
      simp [sum]
      omega
  | split account slot shares =>
    simp only [step, split, Option.map_eq_some_iff, Prod.mk.injEq] at accepted
    obtain ⟨after', moved, rfl, rfl⟩ := accepted
    split at moved
    · cases moved
    · rename_i after'' taken split'
      cases moved
      have := b.holdings.cash_split after'' account slot shares taken split'
      simp [Holdings.totalCash, this, Op.deposited, Op.withdrawn, Op.received]
  | pass account slot died successors valued =>
    simp only [step, pass, Option.some.injEq] at accepted
    split at accepted
    · rename_i held found
      simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      have cash := b.holdings.cash_passBlock account slot died successors
      set carried := Valued.carry (valued j) (held.owners.weightOf died) (leave b.records
        (b.keyOf account slot held.security) (dying died (held.owners.weightOf died)) j died).2
      have others : ∀ member, member ≠ died →
          (leave b.records (b.keyOf account slot held.security) (dying died (held.owners.weightOf died)) j member).2
            = 0 := fun member other => by rw [leave_none]; simp [dying, other]
      have left : ∑ member, ((Valued.report (if member = died then valued j else none) (held.owners.weightOf died)
          (leave b.records (b.keyOf account slot held.security)
            (dying died (held.owners.weightOf died)) j member).2).left : ℤ) = carried :=
        (Finset.sum_eq_single died (fun member _ other => by
          simp [(Valued.report_spec _ _ _).1, others member other, other, Valued.carry]) (by simp)).trans
          (by simp [(Valued.report_spec _ _ _).1, carried])
      have entered : ∑ member, (passCost successors (held.owners.weightOf died) (fun j =>
          Valued.carry (valued j) (held.owners.weightOf died) (leave b.records (b.keyOf account slot held.security)
            (dying died (held.owners.weightOf died)) j died).2) j member : ℤ) = carried := by
        unfold passCost
        split
        · rename_i pos
          exact_mod_cast (successors.apportion (held.owners.weightOf died) pos).sum_partOf _
        · rename_i none
          have zero : held.owners.weightOf died = 0 := by omega
          simp only [carried, zero, Valued.carry_zero]
          rw [leave_none _ _ _ _ _ (by simp [dying])]
          simp
      simp only [Op.deposited, Op.withdrawn, Op.received, Holdings.totalCash, cash, left, entered]
      simp [translated]
    · simp only [Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simp [Op.deposited, Op.withdrawn, Op.received]
  | defer j' seller acquirer key amount =>
    simp only [step, defer] at accepted
    split at accepted
    · cases accepted
    · simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      simp only [Pi.add_apply, Change.entered_add, Change.left_add, Nat.cast_add, Finset.sum_add_distrib]
      rw [sum_only _ _ _ Change.entered rfl, sum_only _ _ _ Change.entered rfl, sum_only _ _ _ Change.left rfl,
        sum_only _ _ _ Change.left rfl]
      simp [withRecord, Op.deposited, Op.withdrawn, Op.received]
  | deny j' member' amount =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    rw [sum_only _ _ _ Change.entered rfl, sum_only _ _ _ Change.left rfl]
    simp [Op.deposited, Op.withdrawn, Op.received]
  | stepUp j' member' key shares value =>
    simp only [step, rebase, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨after', cost, rebased, rfl, rfl⟩ := accepted
    split at rebased
    · cases rebased
    · simp only [Option.some.injEq, Prod.mk.injEq] at rebased
      obtain ⟨rfl, rfl⟩ := rebased
      rw [sum_only _ _ _ Change.entered rfl, sum_only _ _ _ Change.left rfl]
      simp [withRecord, Op.deposited, Op.withdrawn, Op.received]
  | deemSale j' member' key shares value =>
    simp only [step, rebase, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨after', cost, rebased, rfl, rfl⟩ := accepted
    split at rebased
    · cases rebased
    · simp only [Option.some.injEq, Prod.mk.injEq] at rebased
      obtain ⟨rfl, rfl⟩ := rebased
      rw [sum_only _ _ _ Change.entered rfl, sum_only _ _ _ Change.left rfl]
      simp [withRecord, Op.deposited, Op.withdrawn, Op.received]
  | retitle holding =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    simp [retitle, Holdings.totalCash, Op.deposited, Op.withdrawn, Op.received]
  | hold account slot start =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    simp [holdFrom, Holdings.totalCash, (b.holdings.holdFrom_frame account slot start).1, Op.deposited, Op.withdrawn,
      Op.received]

/-- What an operation reports a country stepped up and realized, less what it
denied, over every member. -/
def realized (changes : Jurisdiction → Person → Change) (j : Jurisdiction) : ℤ :=
  ∑ member, ((changes j member).stepped + (changes j member).gain - (changes j member).denied)

/-- **Each country's books balance**, operation by operation. The household's
cash plus every member's cost in a country moves by what was deposited, less
what was withdrawn, plus the cost the country took in without the household
paying for it and what a sale paid beyond what the country counted, plus what
it stepped up and realized, less what it denied. A
purchase turns cash into cost, a sale cost into cash with the gain, and a
death's carryover moves cost from one member to others, so none of them
appears. -/
theorem step_balances (b after : Books Jurisdiction Person Account Security Wrapper)
    (op : Op Jurisdiction Person Account Security) (changes : Jurisdiction → Person → Change)
    (accepted : b.step op = some (after, changes)) (j : Jurisdiction) :
    (after.holdings.totalCash : ℤ) + ∑ member, ((after.records j member).basis : ℤ)
      = b.holdings.totalCash + ∑ member, ((b.records j member).basis : ℤ)
        + op.deposited - op.withdrawn + op.received j + translated changes j + realized changes j := by
  have flows := step_flows b after op changes accepted j
  have each : ∑ member, (((after.records j member).basis : ℤ) + (changes j member).left)
      = ∑ member, (((b.records j member).basis : ℤ) + (changes j member).net) :=
    Finset.sum_congr rfl fun member _ => step_record b after op changes accepted j member
  simp only [Finset.sum_add_distrib, Change.net, Finset.sum_sub_distrib, realized] at each ⊢
  omega

omit [DecidableEq Jurisdiction] in
/-- **A dead owner's shares pass at their value or at their cost.** What the
successors' records take in, in each country, when the dead owner's shares of
a block pass is what those shares carry (`Valued.carry`): where the country's
rule gives some of them their value, that value, and for the others their
part of the cost the dead owner's record held them at, in proportion
(`Lot.basisOf`). -/
theorem pass_entered (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot : ℕ)
    (died : Person) (successors : Ownership Person) (valued : Jurisdiction → Option Valued)
    (held : Block Person Security) (found : (b.holdings.lots account)[slot]? = some (some held))
    (some : 0 < held.owners.weightOf died) (j : Jurisdiction) :
    ∑ member, (((b.pass account slot died successors valued).2 j member).entered : ℤ)
      = Valued.carry (valued j) (held.owners.weightOf died)
          (((b.records j died).get (b.keyOf account slot held.security j)).elim 0
            (·.basisOf (held.owners.weightOf died))) := by
  have enough : dying died (held.owners.weightOf died) died
      ≤ (b.records j died).sharesAt (b.keyOf account slot held.security j) := by
    simpa [dying] using b.block_le account slot held found j died
  have cost := (leave_spec b.records (b.keyOf account slot held.security) (dying died (held.owners.weightOf died))
    j died enough).2.2
  simp only [dying, ite_true] at cost
  unfold pass
  split
  · rename_i held' found'
    rw [found] at found'
    cases found'
    simp only [passCost, some, ↓reduceDIte]
    rw [← cost]
    exact_mod_cast (successors.apportion (held.owners.weightOf died) some).sum_partOf _
  · rename_i none
    exact absurd found (none held)

/-- **Each country's books balance over a whole history.** -/
theorem run_balances (b after : Books Jurisdiction Person Account Security Wrapper)
    (history : List (Op Jurisdiction Person Account Security)) (changes : Jurisdiction → Person → Change)
    (accepted : b.run history = some (after, changes)) (j : Jurisdiction) :
    (after.holdings.totalCash : ℤ) + ∑ member, ((after.records j member).basis : ℤ)
      = b.holdings.totalCash + ∑ member, ((b.records j member).basis : ℤ)
        + (history.map fun op => (op.deposited : ℤ)).sum - (history.map fun op => (op.withdrawn : ℤ)).sum
        + (history.map (Op.received j)).sum + translated changes j + realized changes j := by
  induction history generalizing b changes with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    simp [realized]
  | cons op rest ih =>
    simp only [run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨next, first, stepped, after', later, ran, rfl, rfl⟩ := accepted
    have := step_balances b next op first stepped j
    have := ih next later ran
    simp only [realized, translated, Pi.add_apply, Change.stepped_add, Change.gain_add, Change.denied_add,
      Change.translated_add, List.map_cons, List.sum_cons, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Nat.cast_add] at *
    omega

end Books
end Merrillfront
