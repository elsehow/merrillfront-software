module

public import Merrillfront.Core.Ownership.Spec
public import Merrillfront.Core.Time.Spec
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The household's holdings

What the household holds, once: each account's wrapper, how it is held and
its cash, and the blocks of shares it holds. A block (`Block`) is some shares
of one security acquired together on one date, and each owner's part of them,
as an `Ownership` whose weights are numbers of shares. So a block always has
shares, and a joint account's block says how many of its shares are each
owner's. Basis is not here: what each country's law keeps about each
taxpayer's shares is their record (`Books/Spec.lean`).

* `deposit`, `withdraw` move cash in and out of the household, and
  `transfer` from one account to another.
* `acquire` takes in a block, paying for it from the account's cash or not:
  its shares are divided among the account's owners by their weights
  (`Ownership.apportion`).
* `sell` takes shares out of a block, each owner giving their part of them in
  proportion to what each holds (`Ownership.less`), for proceeds.
* `split` takes shares out of a block the same way into a block of their own,
  in the account's next slot.
* `passBlock` passes a dead owner's shares of a block to the successors, each
  their part (`Ownership.passShares`).

Each account has one slot per block it ever took in, in order, holding what
is left of it, or nothing once it is all sold. A sale names the slot, so
selling one out never renumbers the others.

What is proved, for every holdings and every operation:

1. **Cash is conserved.** The household's cash changes only by what is
   deposited, withdrawn, paid or received.
2. **Shares are conserved.** An acquisition adds exactly its shares and a sale
   removes exactly the shares sold. A split, and passing a block at a death,
   change neither the total nor any block's total.
3. **Each operation is accepted exactly when it should be**: when the cash or
   the shares are there.

The theorems about totals are stated once, for any sum over the blocks
(`Holdings.sum`), and read for cash, shares, and each member's shares under a
record's key (`Books/Spec.lean`).
-/

@[expose] public section

namespace Merrillfront

/-- Some shares of `security`, acquired together on `acquired`, and each
owner's part of them: an `Ownership` whose weights are numbers of shares, so
a block has shares, and lists each owner once. -/
structure Block (Person Security : Type) where
  security : Security
  acquired : Date
  owners : Ownership Person
deriving DecidableEq, Repr

namespace Block

variable {Person Security : Type}

/-- The shares in a block: all its owners' parts. -/
def shares (b : Block Person Security) : ℕ := b.owners.total

theorem shares_pos (b : Block Person Security) : 0 < b.shares := b.owners.someWeight

/-- `shares` of the block taken out of it, each owner giving their part of
them, in proportion to what each holds. -/
def taken (b : Block Person Security) (shares : ℕ) (pos : 0 < shares) : Block Person Security :=
  { b with owners := b.owners.apportion shares pos }

/-- What is left of a block once `shares` are taken out: none if that is all
of them. -/
def less (b : Block Person Security) (shares : ℕ) : Option (Block Person Security) :=
  (b.owners.less shares).map fun owners => { b with owners }

theorem shares_taken (b : Block Person Security) (shares : ℕ) (pos : 0 < shares) :
    (b.taken shares pos).shares = shares :=
  b.owners.total_apportion shares pos

/-- The shares taken and the shares left add up to the block's. -/
theorem shares_less (b : Block Person Security) (shares : ℕ) (enough : shares ≤ b.shares) :
    (b.less shares).elim 0 Block.shares + shares = b.shares := by
  have := b.owners.total_less shares enough
  unfold less Block.shares at *
  cases left : b.owners.less shares <;> rw [left] at this <;> simpa using this

variable [DecidableEq Person]

/-- The block once `died`'s shares of it pass to `successors`, each their part. -/
def pass (b : Block Person Security) (died : Person) (successors : Ownership Person) : Block Person Security :=
  { b with owners := b.owners.passShares died successors }

/-- Each owner's shares taken and left add up to what they held. -/
theorem weightOf_less (b : Block Person Security) (shares : ℕ) (pos : 0 < shares) (enough : shares ≤ b.shares)
    (member : Person) :
    (b.less shares).elim 0 (·.owners.weightOf member) + (b.taken shares pos).owners.weightOf member
      = b.owners.weightOf member := by
  have := b.owners.weightOf_less shares enough member
  unfold less taken
  rw [Ownership.weightOf_apportion]
  cases left : b.owners.less shares <;> rw [left] at this <;> simpa using this

theorem shares_pass (b : Block Person Security) (died : Person) (successors : Ownership Person) :
    (b.pass died successors).shares = b.shares :=
  b.owners.total_passShares died successors

end Block

/-- What the household holds: each account's wrapper (how it is registered for
tax), how it is held (its owners, and whether jointly), its cash in cents, and
one slot per block of shares it took in, in the order it took them in. A slot
holds what is left of its block, or nothing once it is all sold. -/
structure Holdings (Person Account Security Wrapper : Type) where
  wrapper : Account → Wrapper
  holding : Account → Holding Person
  cash : Account → ℕ
  lots : Account → List (Option (Block Person Security))

/-- Changing one account's entry changes a total over the accounts by the
difference. -/
theorem sum_update_one {Account : Type} [Fintype Account] [DecidableEq Account] (f : Account → ℕ)
    (account : Account) (new : ℕ) :
    ∑ a, Function.update f account new a + f account = ∑ a, f a + new := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ account), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ f (Finset.mem_univ account)]
  omega

namespace Holdings

variable {Person Account Security Wrapper : Type} [DecidableEq Account]

/-! ## The operations -/

/-- Add cash from outside the household to one account. -/
def deposit (h : Holdings Person Account Security Wrapper) (account : Account) (amount : ℕ) :
    Holdings Person Account Security Wrapper :=
  { h with cash := Function.update h.cash account (h.cash account + amount) }

/-- Take cash out of the household from one account. Refused if the account
does not hold that much. -/
def withdraw (h : Holdings Person Account Security Wrapper) (account : Account) (amount : ℕ) :
    Option (Holdings Person Account Security Wrapper) :=
  if amount ≤ h.cash account then
    some { h with cash := Function.update h.cash account (h.cash account - amount) }
  else none

/-- Move cash from one account to another. Refused if the source does not
hold that much. -/
def transfer (h : Holdings Person Account Security Wrapper) (source target : Account) (amount : ℕ) :
    Option (Holdings Person Account Security Wrapper) :=
  (h.withdraw source amount).map (·.deposit target amount)

/-- Put a block in the next slot of an account. -/
def addBlock (h : Holdings Person Account Security Wrapper) (account : Account) (b : Block Person Security) :
    Holdings Person Account Security Wrapper :=
  { h with lots := Function.update h.lots account (h.lots account ++ [some b]) }

/-- The block of `shares` of `security` that `account` acquires on
`acquired`: each of its owners takes their part, by the account's weights. -/
def block (h : Holdings Person Account Security Wrapper) (account : Account) (security : Security)
    (acquired : Date) (shares : ℕ) (pos : 0 < shares) : Block Person Security :=
  ⟨security, acquired, (h.holding account).ownership.apportion shares pos⟩

/-- Acquire `shares` of `security` on `acquired` into the next slot of
`account`, paying `paid` from its cash: a purchase pays its cost, a receipt
nothing. Refused if there are no shares, or the account does not hold the
cash. -/
def acquire (h : Holdings Person Account Security Wrapper) (account : Account) (security : Security)
    (acquired : Date) (shares paid : ℕ) : Option (Holdings Person Account Security Wrapper) :=
  if pos : 0 < shares then
    (h.withdraw account paid).map (·.addBlock account (h.block account security acquired shares pos))
  else none

/-- Take `shares` out of the block in slot `slot` of an account, each owner
giving their part, leaving what is left of it in the slot. Gives the holdings
after and the shares taken, as a block. Refused if the slot holds no block, no
shares are taken, or the block holds fewer. A sale and a split are each this
and one more step. -/
def takeOut (h : Holdings Person Account Security Wrapper) (account : Account) (slot shares : ℕ) :
    Option (Holdings Person Account Security Wrapper × Block Person Security) :=
  match (h.lots account)[slot]? with
  | some (some held) =>
    if ok : 0 < shares ∧ shares ≤ held.shares then
      some ({ h with lots := Function.update h.lots account ((h.lots account).set slot (held.less shares)) },
        held.taken shares ok.1)
    else none
  | _ => none

/-- Sell `shares` out of the block in slot `slot` of an account for
`proceeds`, which go to its cash. Gives the holdings after and the shares
sold, each owner's part of them. -/
def sell (h : Holdings Person Account Security Wrapper) (account : Account) (slot shares proceeds : ℕ) :
    Option (Holdings Person Account Security Wrapper × Block Person Security) :=
  (h.takeOut account slot shares).map fun (after, taken) => (after.deposit account proceeds, taken)

/-- Split `shares` off the block in slot `slot` of an account into a block of
their own, in its next slot: the same security, date and owners, each with
their part. No cash moves. Refused exactly when a sale of those shares would
be. -/
def split (h : Holdings Person Account Security Wrapper) (account : Account) (slot shares : ℕ) :
    Option (Holdings Person Account Security Wrapper × Block Person Security) :=
  (h.takeOut account slot shares).map fun (after, taken) => (after.addBlock account taken, taken)

/-- At `died`'s death, their shares of the block in slot `slot` of an account
pass to `successors`, each their part. A slot that holds no block is left as
it is. -/
def passBlock [DecidableEq Person] (h : Holdings Person Account Security Wrapper) (account : Account) (slot : ℕ) (died : Person)
    (successors : Ownership Person) : Holdings Person Account Security Wrapper :=
  match (h.lots account)[slot]? with
  | some (some held) =>
    { h with lots := Function.update h.lots account ((h.lots account).set slot (some (held.pass died successors))) }
  | _ => h

/-- The block in slot `slot` of an account held from `start`, when that is
before the date it was acquired; nothing else about it changes. A slot that
holds no block, or a block acquired no later, is left as it is. -/
def holdFrom (h : Holdings Person Account Security Wrapper) (account : Account) (slot : ℕ) (start : Date) :
    Holdings Person Account Security Wrapper :=
  match (h.lots account)[slot]? with
  | some (some held) =>
    if start.days < held.acquired.days then
      { h with lots := Function.update h.lots account ((h.lots account).set slot (some { held with acquired := start })) }
    else h
  | _ => h

/-! ## Each operation is accepted exactly when it should be -/

theorem withdraw_isSome (h : Holdings Person Account Security Wrapper) (account) (amount : ℕ) :
    (h.withdraw account amount).isSome ↔ amount ≤ h.cash account := by
  unfold withdraw
  split <;> simp [*]

theorem transfer_isSome (h : Holdings Person Account Security Wrapper) (source target) (amount : ℕ) :
    (h.transfer source target amount).isSome ↔ amount ≤ h.cash source := by
  simp [transfer, withdraw_isSome]

theorem acquire_isSome (h : Holdings Person Account Security Wrapper) (account) (security) (acquired)
    (shares paid : ℕ) :
    (h.acquire account security acquired shares paid).isSome ↔ 0 < shares ∧ paid ≤ h.cash account := by
  unfold acquire
  split <;> simp [*, withdraw_isSome]

theorem takeOut_isSome (h : Holdings Person Account Security Wrapper) (account) (slot shares : ℕ) :
    (h.takeOut account slot shares).isSome ↔
      ∃ held, (h.lots account)[slot]? = some (some held) ∧ 0 < shares ∧ shares ≤ held.shares := by
  unfold takeOut
  split <;> rename_i found
  · split <;> simp [*]
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro held is_held
    exact absurd is_held (found held)

theorem sell_isSome (h : Holdings Person Account Security Wrapper) (account) (slot shares proceeds : ℕ) :
    (h.sell account slot shares proceeds).isSome ↔
      ∃ held, (h.lots account)[slot]? = some (some held) ∧ 0 < shares ∧ shares ≤ held.shares := by
  simp [sell, takeOut_isSome]

theorem split_isSome (h : Holdings Person Account Security Wrapper) (account) (slot shares : ℕ) :
    (h.split account slot shares).isSome ↔
      ∃ held, (h.lots account)[slot]? = some (some held) ∧ 0 < shares ∧ shares ≤ held.shares := by
  simp [split, takeOut_isSome]

/-! ## What an accepted operation did -/

theorem withdraw_accepted (h after : Holdings Person Account Security Wrapper) (account) (amount : ℕ)
    (accepted : h.withdraw account amount = some after) :
    amount ≤ h.cash account ∧
      after = { h with cash := Function.update h.cash account (h.cash account - amount) } := by
  unfold withdraw at accepted
  split at accepted
  · cases accepted; exact ⟨‹_›, rfl⟩
  · cases accepted

theorem acquire_accepted (h after : Holdings Person Account Security Wrapper) (account) (security) (acquired)
    (shares paid : ℕ) (accepted : h.acquire account security acquired shares paid = some after) :
    ∃ (pos : 0 < shares) (paidFor : Holdings Person Account Security Wrapper),
      h.withdraw account paid = some paidFor ∧
        after = paidFor.addBlock account (h.block account security acquired shares pos) := by
  unfold acquire at accepted
  split at accepted
  · rename_i pos
    simp only [Option.map_eq_some_iff] at accepted
    obtain ⟨paidFor, withdrawn, rfl⟩ := accepted
    exact ⟨pos, paidFor, withdrawn, rfl⟩
  · cases accepted

theorem takeOut_accepted (h after : Holdings Person Account Security Wrapper) (account) (slot shares : ℕ)
    (taken : Block Person Security) (accepted : h.takeOut account slot shares = some (after, taken)) :
    ∃ (held : Block Person Security) (pos : 0 < shares), (h.lots account)[slot]? = some (some held) ∧
      shares ≤ held.shares ∧ taken = held.taken shares pos ∧
      after = { h with lots := Function.update h.lots account ((h.lots account).set slot (held.less shares)) } := by
  unfold takeOut at accepted
  split at accepted
  · rename_i held found
    split at accepted
    · rename_i ok
      cases accepted
      exact ⟨held, ok.1, found, ok.2, rfl, rfl⟩
    · cases accepted
  · cases accepted

theorem sell_accepted (h after : Holdings Person Account Security Wrapper) (account) (slot shares proceeds : ℕ)
    (taken : Block Person Security) (accepted : h.sell account slot shares proceeds = some (after, taken)) :
    ∃ taking, h.takeOut account slot shares = some (taking, taken) ∧ after = taking.deposit account proceeds := by
  simp only [sell, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
  obtain ⟨taking, taken', took, rfl, rfl⟩ := accepted
  exact ⟨taking, took, rfl⟩

theorem split_accepted (h after : Holdings Person Account Security Wrapper) (account) (slot shares : ℕ)
    (taken : Block Person Security) (accepted : h.split account slot shares = some (after, taken)) :
    ∃ taking, h.takeOut account slot shares = some (taking, taken) ∧ after = taking.addBlock account taken := by
  simp only [split, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
  obtain ⟨taking, taken', took, rfl, rfl⟩ := accepted
  exact ⟨taking, took, rfl⟩

/-! ## Sums over the blocks

A total over the household's blocks, of any amount each block gives, read
from its account, its slot and itself: its shares, a member's shares, or a
member's shares under one key of a record. Every theorem about totals is
proved once here, for every such amount. -/

/-- `f slot block` of each block in `slots`, the first of which is slot number
`first`, added up. -/
def slotsSum (f : ℕ → Block Person Security → ℕ) : ℕ → List (Option (Block Person Security)) → ℕ
  | _, [] => 0
  | first, slot :: rest => slot.elim 0 (f first) + slotsSum f (first + 1) rest

omit [DecidableEq Account] in
theorem slotsSum_append (f : ℕ → Block Person Security → ℕ) (first : ℕ)
    (slots : List (Option (Block Person Security))) (slot : Option (Block Person Security)) :
    slotsSum f first (slots ++ [slot]) = slotsSum f first slots + slot.elim 0 (f (first + slots.length)) := by
  induction slots generalizing first with
  | nil => simp [slotsSum]
  | cons head rest ih =>
    simp only [List.cons_append, slotsSum, ih, List.length_cons]
    rw [show first + 1 + rest.length = first + (rest.length + 1) by omega]
    omega

omit [DecidableEq Account] in
/-- Replacing one slot changes the sum by the difference. -/
theorem slotsSum_set (f : ℕ → Block Person Security → ℕ) (first : ℕ)
    (slots : List (Option (Block Person Security))) (i : ℕ) (old new : Option (Block Person Security))
    (found : slots[i]? = some old) :
    slotsSum f first (slots.set i new) + old.elim 0 (f (first + i))
      = slotsSum f first slots + new.elim 0 (f (first + i)) := by
  induction slots generalizing first i with
  | nil => simp at found
  | cons head rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      simp only [List.set_cons_zero, slotsSum, Nat.add_zero]
      omega
    | succ i =>
      have := ih (first + 1) i (by simpa using found)
      simp only [List.set_cons_succ, slotsSum]
      rw [show first + (i + 1) = first + 1 + i by omega]
      omega

omit [DecidableEq Account] in
/-- One block's amount is no more than the sum. -/
theorem slotsSum_le (f : ℕ → Block Person Security → ℕ) (first : ℕ)
    (slots : List (Option (Block Person Security))) (i : ℕ) (b : Block Person Security)
    (found : slots[i]? = some (some b)) : f (first + i) b ≤ slotsSum f first slots := by
  induction slots generalizing first i with
  | nil => simp at found
  | cons head rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      simp [slotsSum]
    | succ i =>
      have := ih (first + 1) i (by simpa using found)
      simp only [slotsSum]
      rw [show first + (i + 1) = first + 1 + i by omega]
      omega

omit [DecidableEq Account] in
/-- A sum of amounts each no more than another's is no more than its sum. -/
theorem slotsSum_mono (f g : ℕ → Block Person Security → ℕ) (le : ∀ slot b, f slot b ≤ g slot b) :
    ∀ (first : ℕ) (slots : List (Option (Block Person Security))), slotsSum f first slots ≤ slotsSum g first slots
  | _, [] => le_refl _
  | first, slot :: rest => by
    have := slotsSum_mono f g le (first + 1) rest
    cases slot with
    | none => simp only [slotsSum, Option.elim_none]; omega
    | some b => have := le first b; simp only [slotsSum, Option.elim_some]; omega

theorem lots_withdraw (h after : Holdings Person Account Security Wrapper) (account) (amount : ℕ)
    (accepted : h.withdraw account amount = some after) : after.lots = h.lots := by
  obtain ⟨-, rfl⟩ := withdraw_accepted h after account amount accepted
  rfl

/-- Passing a block moves no cash. -/
theorem cash_passBlock [DecidableEq Person] (h : Holdings Person Account Security Wrapper) (account) (slot : ℕ) (died : Person)
    (successors : Ownership Person) : (h.passBlock account slot died successors).cash = h.cash := by
  unfold passBlock
  split <;> rfl

/-- Holding a block from an earlier date moves no cash and changes no wrapper
or holding. -/
theorem holdFrom_frame (h : Holdings Person Account Security Wrapper) (account) (slot : ℕ) (start : Date) :
    (h.holdFrom account slot start).cash = h.cash ∧ (h.holdFrom account slot start).wrapper = h.wrapper ∧
      (h.holdFrom account slot start).holding = h.holding := by
  unfold holdFrom
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- Holding a block from an earlier date changes at most the date of the block in each slot. -/
theorem holdFrom_lots (h : Holdings Person Account Security Wrapper) (account) (slot : ℕ) (start : Date)
    (acc : Account) (s : ℕ) : ∃ dated : Date → Date, ((h.holdFrom account slot start).lots acc)[s]? =
      ((h.lots acc)[s]?).map (Option.map fun blk => { blk with acquired := dated blk.acquired }) := by
  unfold holdFrom
  split
  · rename_i held found
    split
    · rename_i lt
      by_cases at_ : acc = account ∧ s = slot
      · obtain ⟨rfl, rfl⟩ := at_
        refine ⟨fun _ => start, ?_⟩
        rw [found]
        simp only [Function.update_self, Option.map_some, Option.map_some]
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1]
      · refine ⟨id, ?_⟩
        have same : ((Function.update h.lots account ((h.lots account).set slot
            (some { held with acquired := start }))) acc)[s]? = (h.lots acc)[s]? := by
          by_cases e : acc = account
          · subst e
            have : s ≠ slot := fun e' => at_ ⟨rfl, e'⟩
            simp only [Function.update_self]
            exact List.getElem?_set_ne (Ne.symm this)
          · simp [Function.update_of_ne e]
        simp only [same, id]
        rcases (h.lots acc)[s]? with _ | _ | _ <;> rfl
    · exact ⟨id, by rcases (h.lots acc)[s]? with _ | _ | _ <;> rfl⟩
  · exact ⟨id, by rcases (h.lots acc)[s]? with _ | _ | _ <;> rfl⟩

variable [Fintype Account]

/-- `f account slot block` of every block the household holds, added up. -/
def sum (h : Holdings Person Account Security Wrapper) (f : Account → ℕ → Block Person Security → ℕ) : ℕ :=
  ∑ account, slotsSum (f account) 0 (h.lots account)

/-- Changing one account's slots changes the sum by the difference. -/
theorem sum_update (h : Holdings Person Account Security Wrapper) (f : Account → ℕ → Block Person Security → ℕ)
    (account : Account) (slots : List (Option (Block Person Security))) :
    ({ h with lots := Function.update h.lots account slots } : Holdings Person Account Security Wrapper).sum f
        + slotsSum (f account) 0 (h.lots account)
      = h.sum f + slotsSum (f account) 0 slots := by
  have := sum_update_one (fun a => slotsSum (f a) 0 (h.lots a)) account (slotsSum (f account) 0 slots)
  simpa [sum, Function.apply_update fun a (slots : List (Option (Block Person Security))) =>
    slotsSum (f a) 0 slots] using this

/-- Replacing one slot changes the sum by the difference. -/
theorem sum_set (h : Holdings Person Account Security Wrapper) (f : Account → ℕ → Block Person Security → ℕ)
    (account : Account) (slot : ℕ) (old new : Option (Block Person Security))
    (found : (h.lots account)[slot]? = some old) :
    ({ h with lots := Function.update h.lots account ((h.lots account).set slot new) } :
        Holdings Person Account Security Wrapper).sum f + old.elim 0 (f account slot)
      = h.sum f + new.elim 0 (f account slot) := by
  have := h.sum_update f account ((h.lots account).set slot new)
  have := slotsSum_set (f account) 0 (h.lots account) slot old new found
  simp only [Nat.zero_add] at this
  omega

/-- A block in the next slot adds its amount. -/
theorem sum_addBlock (h : Holdings Person Account Security Wrapper) (f : Account → ℕ → Block Person Security → ℕ)
    (account : Account) (b : Block Person Security) :
    (h.addBlock account b).sum f = h.sum f + f account (h.lots account).length b := by
  have := h.sum_update f account (h.lots account ++ [some b])
  rw [slotsSum_append] at this
  simp only [addBlock, Nat.zero_add, Option.elim_some] at *
  omega

omit [DecidableEq Account] in
/-- One block's amount is no more than the sum. -/
theorem le_sum (h : Holdings Person Account Security Wrapper) (f : Account → ℕ → Block Person Security → ℕ)
    (account : Account) (slot : ℕ) (b : Block Person Security) (found : (h.lots account)[slot]? = some (some b)) :
    f account slot b ≤ h.sum f := by
  have := slotsSum_le (f account) 0 (h.lots account) slot b found
  simp only [Nat.zero_add] at this
  exact this.trans (Finset.single_le_sum (f := fun a => slotsSum (f a) 0 (h.lots a)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ account))

omit [DecidableEq Account] in
theorem sum_mono (h : Holdings Person Account Security Wrapper) (f g : Account → ℕ → Block Person Security → ℕ)
    (le : ∀ account slot b, f account slot b ≤ g account slot b) : h.sum f ≤ h.sum g :=
  Finset.sum_le_sum fun account _ => slotsSum_mono (f account) (g account) (le account) 0 (h.lots account)

omit [DecidableEq Account] in
/-- One account's amount is no more than the sum. -/
theorem slots_le_sum (h : Holdings Person Account Security Wrapper) (f : Account → ℕ → Block Person Security → ℕ)
    (account : Account) : slotsSum (f account) 0 (h.lots account) ≤ h.sum f :=
  Finset.single_le_sum (f := fun a => slotsSum (f a) 0 (h.lots a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ account)

theorem sum_deposit (h : Holdings Person Account Security Wrapper) (f) (account) (amount : ℕ) :
    (h.deposit account amount).sum f = h.sum f := rfl

/-- Taking shares out of a block changes the sum by the block's amount less
what is left of it. -/
theorem sum_takeOut (h after : Holdings Person Account Security Wrapper) (f) (account) (slot shares : ℕ)
    (taken : Block Person Security) (accepted : h.takeOut account slot shares = some (after, taken)) :
    ∃ (held : Block Person Security) (pos : 0 < shares), (h.lots account)[slot]? = some (some held) ∧
      shares ≤ held.shares ∧ taken = held.taken shares pos ∧
      after.sum f + f account slot held = h.sum f + (held.less shares).elim 0 (f account slot) := by
  obtain ⟨held, pos, found, enough, rfl, rfl⟩ := takeOut_accepted h after account slot shares taken accepted
  refine ⟨held, pos, found, enough, rfl, ?_⟩
  simpa using h.sum_set f account slot (some held) (held.less shares) found

/-- Passing a block changes the sum by the block's amount after less before. -/
theorem sum_passBlock [DecidableEq Person] (h : Holdings Person Account Security Wrapper) (f) (account) (slot : ℕ) (died : Person)
    (successors : Ownership Person) (held : Block Person Security)
    (found : (h.lots account)[slot]? = some (some held)) :
    (h.passBlock account slot died successors).sum f + f account slot held
      = h.sum f + f account slot (held.pass died successors) := by
  have := h.sum_set f account slot (some held) (some (held.pass died successors)) found
  simpa [passBlock, found] using this

/-- Holding a block from an earlier date changes no sum that does not read
the date. -/
theorem sum_holdFrom (h : Holdings Person Account Security Wrapper) (f : Account → ℕ → Block Person Security → ℕ)
    (account : Account) (slot : ℕ) (start : Date)
    (undated : ∀ a s (b : Block Person Security) d, f a s { b with acquired := d } = f a s b) :
    (h.holdFrom account slot start).sum f = h.sum f := by
  unfold holdFrom
  split
  · rename_i held found
    split
    · have := h.sum_set f account slot (some held) (some { held with acquired := start }) found
      simp only [Option.elim_some, undated] at this
      omega
    · rfl
  · rfl

/-! ## Totals -/

/-- All the cash the household holds. -/
def totalCash (h : Holdings Person Account Security Wrapper) : ℕ := ∑ account, h.cash account

/-- Every share the household holds. -/
def totalShares (h : Holdings Person Account Security Wrapper) : ℕ := h.sum fun _ _ => Block.shares

/-! ## Cash is conserved -/

theorem totalCash_deposit (h : Holdings Person Account Security Wrapper) (account) (amount : ℕ) :
    (h.deposit account amount).totalCash = h.totalCash + amount := by
  have := sum_update_one h.cash account (h.cash account + amount)
  simp only [deposit, totalCash]
  omega

theorem totalCash_withdraw (h after : Holdings Person Account Security Wrapper) (account) (amount : ℕ)
    (accepted : h.withdraw account amount = some after) : after.totalCash + amount = h.totalCash := by
  obtain ⟨enough, rfl⟩ := withdraw_accepted h after account amount accepted
  have := sum_update_one h.cash account (h.cash account - amount)
  simp only [totalCash]
  omega

/-- A transfer moves no cash out of the household. -/
theorem totalCash_transfer (h after : Holdings Person Account Security Wrapper) (source target) (amount : ℕ)
    (accepted : h.transfer source target amount = some after) : after.totalCash = h.totalCash := by
  simp only [transfer, Option.map_eq_some_iff] at accepted
  obtain ⟨paid, withdrawn, rfl⟩ := accepted
  have := totalCash_withdraw h paid source amount withdrawn
  rw [totalCash_deposit]
  omega

/-- An acquisition pays exactly what it pays. -/
theorem totalCash_acquire (h after : Holdings Person Account Security Wrapper) (account) (security) (acquired)
    (shares paid : ℕ) (accepted : h.acquire account security acquired shares paid = some after) :
    after.totalCash + paid = h.totalCash := by
  obtain ⟨_, paidFor, withdrawn, rfl⟩ := acquire_accepted h after account security acquired shares paid accepted
  exact totalCash_withdraw h paidFor account paid withdrawn

/-- A sale brings in exactly its proceeds. -/
theorem totalCash_sell (h after : Holdings Person Account Security Wrapper) (account) (slot shares proceeds : ℕ)
    (taken : Block Person Security) (accepted : h.sell account slot shares proceeds = some (after, taken)) :
    after.totalCash = h.totalCash + proceeds := by
  obtain ⟨taking, took, rfl⟩ := sell_accepted h after account slot shares proceeds taken accepted
  obtain ⟨_, _, _, _, _, rfl⟩ := takeOut_accepted h taking account slot shares taken took
  exact totalCash_deposit _ account proceeds

omit [Fintype Account] in
/-- A split moves no cash. -/
theorem cash_split (h after : Holdings Person Account Security Wrapper) (account) (slot shares : ℕ)
    (taken : Block Person Security) (accepted : h.split account slot shares = some (after, taken)) :
    after.cash = h.cash := by
  obtain ⟨taking, took, rfl⟩ := split_accepted h after account slot shares taken accepted
  obtain ⟨_, _, _, _, _, rfl⟩ := takeOut_accepted h taking account slot shares taken took
  rfl

/-! ## Shares are conserved -/

/-- An acquisition adds exactly its shares. -/
theorem totalShares_acquire (h after : Holdings Person Account Security Wrapper) (account) (security) (acquired)
    (shares paid : ℕ) (accepted : h.acquire account security acquired shares paid = some after) :
    after.totalShares = h.totalShares + shares := by
  obtain ⟨pos, paidFor, withdrawn, rfl⟩ := acquire_accepted h after account security acquired shares paid accepted
  have := sum_addBlock paidFor (fun _ _ => Block.shares) account (h.block account security acquired shares pos)
  simp only [totalShares, sum, lots_withdraw h paidFor account paid withdrawn] at *
  rw [this]
  simp [block, Block.shares, Ownership.total_apportion]

/-- A sale removes exactly the shares sold. -/
theorem totalShares_sell (h after : Holdings Person Account Security Wrapper) (account) (slot shares proceeds : ℕ)
    (taken : Block Person Security) (accepted : h.sell account slot shares proceeds = some (after, taken)) :
    after.totalShares + shares = h.totalShares := by
  obtain ⟨taking, took, rfl⟩ := sell_accepted h after account slot shares proceeds taken accepted
  obtain ⟨held, _, _, enough, -, sums⟩ := sum_takeOut h taking (fun _ _ => Block.shares) account slot shares taken took
  have := held.shares_less shares enough
  simp only [totalShares, sum_deposit] at *
  omega

/-- A split leaves the shares as they were. -/
theorem totalShares_split (h after : Holdings Person Account Security Wrapper) (account) (slot shares : ℕ)
    (taken : Block Person Security) (accepted : h.split account slot shares = some (after, taken)) :
    after.totalShares = h.totalShares := by
  obtain ⟨taking, took, rfl⟩ := split_accepted h after account slot shares taken accepted
  obtain ⟨held, pos, _, enough, rfl, sums⟩ := sum_takeOut h taking (fun _ _ => Block.shares) account slot shares taken took
  have := held.shares_less shares enough
  have := sum_addBlock taking (fun _ _ => Block.shares) account (held.taken shares pos)
  have := held.shares_taken shares pos
  simp only [totalShares] at *
  omega

/-- Passing a block at a death leaves the shares as they were. -/
theorem totalShares_passBlock [DecidableEq Person] (h : Holdings Person Account Security Wrapper) (account) (slot : ℕ) (died : Person)
    (successors : Ownership Person) :
    (h.passBlock account slot died successors).totalShares = h.totalShares := by
  cases found : (h.lots account)[slot]? with
  | none => simp [passBlock, found]
  | some slot' =>
    cases slot' with
    | none => simp [passBlock, found]
    | some held =>
      have := sum_passBlock h (fun _ _ => Block.shares) account slot died successors held found
      have := held.shares_pass died successors
      simp only [totalShares] at *
      omega

/-! ## The shares of some securities -/

/-- The shares the holdings hold of the securities `of` picks. -/
def sharesOf (h : Holdings Person Account Security Wrapper) (of : Security → Bool) : ℕ :=
  h.sum fun _ _ b => if of b.security then b.shares else 0

/-- Acquiring a security `of` does not pick adds none of its shares. -/
theorem sharesOf_acquire (h after : Holdings Person Account Security Wrapper) (account) (security) (acquired)
    (shares paid : ℕ) (accepted : h.acquire account security acquired shares paid = some after) (of : Security → Bool)
    (other : of security = false) : after.sharesOf of = h.sharesOf of := by
  obtain ⟨pos, paidFor, withdrawn, rfl⟩ := acquire_accepted h after account security acquired shares paid accepted
  have := sum_addBlock paidFor (fun _ _ b => if of b.security then b.shares else 0) account
    (h.block account security acquired shares pos)
  simp only [sharesOf, sum, lots_withdraw h paidFor account paid withdrawn] at *
  rw [this]
  simp [block, other]

/-- What is left of a block once `shares` are taken out is of its security. -/
theorem security_less (held : Block Person Security) (shares : ℕ) {rest : Block Person Security}
    (is : held.less shares = some rest) : rest.security = held.security := by
  simp only [Block.less, Option.map_eq_some_iff] at is
  obtain ⟨_, -, rfl⟩ := is
  rfl

/-- Of the securities `of` picks, what is left of a block and the shares taken
out of it add up to the block's. -/
theorem sharesOf_less (held : Block Person Security) (shares : ℕ) (enough : shares ≤ held.shares)
    (of : Security → Bool) :
    (held.less shares).elim 0 (fun b => if of b.security then b.shares else 0) + (if of held.security then shares else 0)
      = if of held.security then held.shares else 0 := by
  have less := held.shares_less shares enough
  cases is : held.less shares with
  | none => rw [is] at less; simp only [Option.elim_none] at less ⊢; split <;> omega
  | some rest =>
    rw [is] at less
    simp only [Option.elim_some, security_less held shares is] at less ⊢
    split <;> omega

/-- A sale leaves no more shares of any security than there were. -/
theorem sharesOf_sell (h after : Holdings Person Account Security Wrapper) (account) (slot shares proceeds : ℕ)
    (taken : Block Person Security) (accepted : h.sell account slot shares proceeds = some (after, taken))
    (of : Security → Bool) : after.sharesOf of ≤ h.sharesOf of := by
  obtain ⟨taking, took, rfl⟩ := sell_accepted h after account slot shares proceeds taken accepted
  obtain ⟨held, _, _, enough, -, sums⟩ :=
    sum_takeOut h taking (fun _ _ b => if of b.security then b.shares else 0) account slot shares taken took
  have parts := sharesOf_less held shares enough of
  simp only [sharesOf, sum_deposit] at *
  omega

/-- A split leaves the shares of every security as they were. -/
theorem sharesOf_split (h after : Holdings Person Account Security Wrapper) (account) (slot shares : ℕ)
    (taken : Block Person Security) (accepted : h.split account slot shares = some (after, taken))
    (of : Security → Bool) : after.sharesOf of = h.sharesOf of := by
  obtain ⟨taking, took, rfl⟩ := split_accepted h after account slot shares taken accepted
  obtain ⟨held, pos, _, enough, rfl, sums⟩ :=
    sum_takeOut h taking (fun _ _ b => if of b.security then b.shares else 0) account slot shares taken took
  have parts := sharesOf_less held shares enough of
  have added := sum_addBlock taking (fun _ _ b => if of b.security then b.shares else 0) account (held.taken shares pos)
  have taken : (if of (held.taken shares pos).security then (held.taken shares pos).shares else 0)
      = if of held.security then shares else 0 := by
    rw [held.shares_taken shares pos]; rfl
  simp only [sharesOf] at *
  omega

/-- Passing a block at a death leaves the shares of every security as they
were. -/
theorem sharesOf_passBlock [DecidableEq Person] (h : Holdings Person Account Security Wrapper) (account) (slot : ℕ)
    (died : Person) (successors : Ownership Person) (of : Security → Bool) :
    (h.passBlock account slot died successors).sharesOf of = h.sharesOf of := by
  cases found : (h.lots account)[slot]? with
  | none => simp [passBlock, found]
  | some slot' =>
    cases slot' with
    | none => simp [passBlock, found]
    | some held =>
      have sums := sum_passBlock h (fun _ _ b => if of b.security then b.shares else 0) account slot died successors
        held found
      have passed : (if of (held.pass died successors).security then (held.pass died successors).shares else 0)
          = if of held.security then held.shares else 0 := by
        rw [held.shares_pass died successors]; rfl
      simp only [sharesOf] at *
      omega

end Holdings
end Merrillfront
