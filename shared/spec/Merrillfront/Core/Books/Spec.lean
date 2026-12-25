module

public import Merrillfront.Core.Holdings.Spec
public import Merrillfront.Core.Records.Spec

/-!
# The books: the holdings, and each country's records of each owner

The holdings, once (`Holdings`), and beside them, for each country, a record of
each person (`Record`): what that country's law keeps about their shares, the
cost by key. Each owner's part of a block enters that owner's records. A country
keys a block's shares by the block itself, or by its security in the accounts
where it pools identical properties (`pools`, `Key.of`): so the US keeps a cost
per lot and Canada one per pool, with one record type.

The books are well formed by construction: **each person's records agree with
the holdings** (`agrees`). For every country, person and key, the shares the
record holds under the key are that person's shares of the blocks whose shares
fall under it (`Holdings.sharesUnder`). Every operation keeps it, so it is a
field, and books whose records disagree with their holdings cannot be written
down.

* `deposit`, `withdraw`: cash in and out; no record changes.
* `acquire`: a block comes in, paid for or not; each owner's part enters their
  record in each country at that country's cost, divided among the owners by
  their shares.
* `sell`: shares leave a block, each owner giving their part; each owner's part
  leaves their record with its cost, and the cash it paid is divided among them
  by the shares each sold. It reports each owner's gain in each country
  (`Change`).

The records never refuse what the holdings accept: an operation is accepted
exactly when the cash or the shares are there (`withdraw_isSome`,
`acquire_isSome`, `sell_isSome`).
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

/-- What a sale did to one member's record in one country: the gain it
realized, and the member's part of what the shares that left it fetched. -/
structure Change where
  gain : ℤ := 0
  left : ℕ := 0
deriving DecidableEq, Repr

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

end Entries

/-- The key in each country of the shares of `security` in slot `slot` of
`account`. -/
def keyOf (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot : ℕ)
    (security : Security) : Jurisdiction → Key Account Security :=
  fun j => Key.of (b.pools j) b.holdings.wrapper account slot security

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
def opening (wrapper : Account → Wrapper) (ownership : Account → Ownership Person) (cash : Account → ℕ)
    (pools : Jurisdiction → Wrapper → Bool) : Books Jurisdiction Person Account Security Wrapper where
  holdings := ⟨wrapper, ownership, cash, fun _ => []⟩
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
    Option (Books Jurisdiction Person Account Security Wrapper) :=
  if pos : 0 < shares then
    match bought : b.holdings.acquire account security acquired shares paid with
    | none => none
    | some after =>
      let block := b.holdings.block account security acquired shares pos
      some ⟨after, b.pools, enter b.records (b.keyOf account (b.holdings.lots account).length security)
          block.owners.weightOf fun j member => block.owners.partOf (cost j) member,
          agrees_acquire b account security acquired shares paid cost pos after bought⟩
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
into the account's cash. Each owner gives their part of the shares, in
proportion to what each holds, and in each country their part leaves their
record with its cost. Each owner realizes their part of the cash, divided by the
shares each sold, less that cost. Refused exactly when the holdings refuse it. -/
def sell (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (slot shares paid : ℕ) :
    Option (Books Jurisdiction Person Account Security Wrapper × (Jurisdiction → Person → Change)) :=
  match sold : b.holdings.sell account slot shares paid with
  | none => none
  | some (after, taken) =>
    let out := leave b.records (b.keyOf account slot taken.security) taken.owners.weightOf
    some (⟨after, b.pools, fun j member => (out j member).1,
        agrees_sell b account slot shares paid after taken sold⟩,
      fun j member =>
        { gain := (taken.owners.partOf paid member : ℤ) - (out j member).2,
          left := taken.owners.partOf paid member })

/-! ## Histories -/

/-- One of the things that can happen to the books. -/
inductive Op (Jurisdiction Account Security : Type) where
  | deposit (account : Account) (amount : ℕ)
  | withdraw (account : Account) (amount : ℕ)
  /-- A block acquired, paying `paid` from the account's cash, at `cost j`
  in each country `j`. -/
  | acquire (account : Account) (security : Security) (acquired : Date) (shares paid : ℕ)
      (cost : Jurisdiction → ℕ)
  /-- Shares sold, paying `paid` into the account's cash. -/
  | sell (account : Account) (slot shares paid : ℕ)

/-- Do one operation. Gives the books after and what a sale did to each record in
each country. Refused when the operation is. -/
def step (b : Books Jurisdiction Person Account Security Wrapper) : Op Jurisdiction Account Security →
    Option (Books Jurisdiction Person Account Security Wrapper × (Jurisdiction → Person → Change))
  | .deposit account amount => some (b.deposit account amount, fun _ _ => {})
  | .withdraw account amount => (b.withdraw account amount).map (·, fun _ _ => {})
  | .acquire account security acquired shares paid cost =>
    (b.acquire account security acquired shares paid cost).map (·, fun _ _ => {})
  | .sell account slot shares paid => b.sell account slot shares paid

/-- Do a history of operations in order. Refused if any operation is. -/
def run (b : Books Jurisdiction Person Account Security Wrapper) :
    List (Op Jurisdiction Account Security) → Option (Books Jurisdiction Person Account Security Wrapper)
  | [] => some b
  | op :: rest => (b.step op).bind fun (next, _) => next.run rest

/-! ## Each operation is accepted exactly when it should be

The records never refuse what the holdings accept: each member's record holds
their shares of every block (`agrees`). -/

theorem withdraw_isSome (b : Books Jurisdiction Person Account Security Wrapper) (account : Account) (amount : ℕ) :
    (b.withdraw account amount).isSome ↔ amount ≤ b.holdings.cash account := by
  rw [← b.holdings.withdraw_isSome account amount]
  unfold withdraw
  split <;> simp_all

theorem acquire_isSome (b : Books Jurisdiction Person Account Security Wrapper) (account : Account)
    (security : Security) (acquired : Date) (shares paid : ℕ) (cost : Jurisdiction → ℕ) :
    (b.acquire account security acquired shares paid cost).isSome ↔ 0 < shares ∧ paid ≤ b.holdings.cash account := by
  rw [← b.holdings.acquire_isSome account security acquired shares paid]
  unfold acquire
  split
  · split <;> simp_all
  · simp_all [Holdings.acquire]

theorem sell_isSome (b : Books Jurisdiction Person Account Security Wrapper) (account : Account)
    (slot shares paid : ℕ) :
    (b.sell account slot shares paid).isSome ↔
      ∃ held, (b.holdings.lots account)[slot]? = some (some held) ∧ 0 < shares ∧ shares ≤ held.shares := by
  rw [← b.holdings.sell_isSome account slot shares paid]
  unfold sell
  split <;> simp_all

end Books
end Merrillfront
