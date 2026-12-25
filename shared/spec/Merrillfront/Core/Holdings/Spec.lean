module

public import Merrillfront.Core.Ownership.Spec
public import Merrillfront.Core.Time.Spec
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The holdings

What is held, once: each account's wrapper, its owners and its cash, and the
blocks of shares it holds. A block (`Block`) is some shares of one security
acquired together on one date, and each owner's part of them, as an `Ownership`
whose weights are numbers of shares. So a block always has shares. Its cost is
not here: what each country's law keeps about each owner's shares is their
record (`Books/Spec.lean`).

* `deposit`, `withdraw` move cash in and out.
* `acquire` takes in a block, paying for it from the account's cash or not:
  its shares are divided among the account's owners by their weights
  (`Ownership.apportion`).
* `sell` takes shares out of a block, each owner giving their part of them in
  proportion to what each holds (`Ownership.less`), for proceeds.

Each account has one slot per block it ever took in, in order, holding what
is left of it, or nothing once it is all sold. A sale names the slot, so
selling one out never renumbers the others.

Each operation is accepted exactly when the cash or the shares are there. What an
operation does to a sum over the blocks is stated once, for any sum
(`Holdings.sum`), and read for each owner's shares under a record's key
(`Books/Spec.lean`).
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

/-- `shares` of the block taken out of it, each owner giving their part of
them, in proportion to what each holds. -/
def taken (b : Block Person Security) (shares : ℕ) (pos : 0 < shares) : Block Person Security :=
  { b with owners := b.owners.apportion shares pos }

/-- What is left of a block once `shares` are taken out: none if that is all
of them. -/
def less (b : Block Person Security) (shares : ℕ) : Option (Block Person Security) :=
  (b.owners.less shares).map fun owners => { b with owners }

variable [DecidableEq Person]

/-- Each owner's shares taken and left add up to what they held. -/
theorem weightOf_less (b : Block Person Security) (shares : ℕ) (pos : 0 < shares) (enough : shares ≤ b.shares)
    (member : Person) :
    (b.less shares).elim 0 (·.owners.weightOf member) + (b.taken shares pos).owners.weightOf member
      = b.owners.weightOf member := by
  have := b.owners.weightOf_less shares enough member
  unfold less taken
  rw [Ownership.weightOf_apportion]
  cases left : b.owners.less shares <;> rw [left] at this <;> simpa using this

end Block

/-- What the household holds: each account's wrapper (how it is registered for
tax), its owners, its cash in cents, and one slot per block of shares it took in, in the order it took them in. A slot
holds what is left of its block, or nothing once it is all sold. -/
structure Holdings (Person Account Security Wrapper : Type) where
  wrapper : Account → Wrapper
  ownership : Account → Ownership Person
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

/-- Put a block in the next slot of an account. -/
def addBlock (h : Holdings Person Account Security Wrapper) (account : Account) (b : Block Person Security) :
    Holdings Person Account Security Wrapper :=
  { h with lots := Function.update h.lots account (h.lots account ++ [some b]) }

/-- The block of `shares` of `security` that `account` acquires on
`acquired`: each of its owners takes their part, by the account's weights. -/
def block (h : Holdings Person Account Security Wrapper) (account : Account) (security : Security)
    (acquired : Date) (shares : ℕ) (pos : 0 < shares) : Block Person Security :=
  ⟨security, acquired, (h.ownership account).apportion shares pos⟩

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
shares are taken, or the block holds fewer. A sale is this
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

/-! ## Each operation is accepted exactly when it should be -/

theorem withdraw_isSome (h : Holdings Person Account Security Wrapper) (account) (amount : ℕ) :
    (h.withdraw account amount).isSome ↔ amount ≤ h.cash account := by
  unfold withdraw
  split <;> simp [*]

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

theorem lots_withdraw (h after : Holdings Person Account Security Wrapper) (account) (amount : ℕ)
    (accepted : h.withdraw account amount = some after) : after.lots = h.lots := by
  obtain ⟨-, rfl⟩ := withdraw_accepted h after account amount accepted
  rfl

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

/-! ## Totals -/

/-! ## Cash is conserved -/

/-! ## The shares of some securities -/

end Holdings
end Merrillfront
