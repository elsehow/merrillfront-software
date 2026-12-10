module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The ledger

A household's accounts hold cash and lots. A lot is some shares bought
together, with what was paid for them: their basis. A lot always has shares;
once the last is sold there is no lot. Five things can happen:

* `deposit` brings cash in from outside the household.
* `withdraw` sends cash out of it.
* `transfer` moves cash between two accounts.
* `buy` pays cash for a new lot.
* `sell` sells shares out of one lot for cash.

The last four are refused (`none`) when the cash or the shares are not there.

What is proved, for every ledger and every operation:

1. **Cash is conserved.** The household's total cash changes only by the
   amount deposited, withdrawn, paid or received.
2. **Basis is conserved.** Basis enters only through a purchase, and is
   exactly the cash paid. It leaves only through a sale, and is exactly the
   basis that sale reports. None is invented and none is lost, including to
   rounding when part of a lot is sold.
3. **Shares are conserved.** A purchase adds exactly the shares bought and a
   sale removes exactly the shares sold.
4. **Each operation is accepted exactly when it should be.**

Amounts are whole cents and shares are whole units of whatever the smallest
share is, both `ℕ`. A ledger therefore cannot hold a negative amount of
anything, and no theorem is needed to say so.
-/

@[expose] public section

namespace Merrillfront

/-- Shares bought together, and what was paid for those still held. There is
no lot of zero shares: `held` is a proof that there are some, and a `Lot`
cannot be made without it. -/
structure Lot where
  shares : ℕ
  /-- In cents. -/
  basis : ℕ
  held : 0 < shares := by decide
deriving DecidableEq, Repr

namespace Lot

/-- The basis of `shares` sold out of a lot: their proportion of the lot's
basis, rounded down to a whole cent. -/
def basisOf (lot : Lot) (shares : ℕ) : ℕ := lot.basis * shares / lot.shares

/-- The basis of the shares sold is never more than the lot has. -/
theorem basisOf_le (lot : Lot) (shares : ℕ) (enough : shares ≤ lot.shares) :
    lot.basisOf shares ≤ lot.basis :=
  Nat.div_le_of_le_mul (Nat.mul_comm lot.basis shares ▸ Nat.mul_le_mul_right lot.basis enough)

/-- Selling a whole lot takes its whole basis. -/
theorem basisOf_all (lot : Lot) : lot.basisOf lot.shares = lot.basis :=
  Nat.mul_div_cancel _ lot.held

/-- What is left of a lot after `shares` are sold out of it: a smaller lot, or
nothing if that was all of them. The basis left is whatever the sale did not
take, so rounding moves a fraction of a cent between the two and loses none. -/
def less (lot : Lot) (shares : ℕ) : Option Lot :=
  if some_left : shares < lot.shares then
    some ⟨lot.shares - shares, lot.basis - lot.basisOf shares, by omega⟩
  else none

end Lot

/-- The basis in a purchase's slot: the lot's, or none once it is sold. -/
def basisIn (slot : Option Lot) : ℕ := slot.elim 0 (·.basis)

/-- The shares in a purchase's slot. -/
def sharesIn (slot : Option Lot) : ℕ := slot.elim 0 (·.shares)

namespace Lot

/-- A sale's basis and the basis left add up to what the lot had. -/
theorem basis_less (lot : Lot) (shares : ℕ) (enough : shares ≤ lot.shares) :
    basisIn (lot.less shares) + lot.basisOf shares = lot.basis := by
  have := lot.basisOf_le shares enough
  unfold less
  split
  · simp only [basisIn, Option.elim_some]; omega
  · have all : shares = lot.shares := by omega
    simp [basisIn, all, basisOf_all]

/-- The shares sold and the shares left add up to what the lot had. -/
theorem shares_less (lot : Lot) (shares : ℕ) (enough : shares ≤ lot.shares) :
    sharesIn (lot.less shares) + shares = lot.shares := by
  unfold less
  split
  · simp only [sharesIn, Option.elim_some]; omega
  · simp only [sharesIn, Option.elim_none]; omega

end Lot

/-- What each account holds: cash in cents, and one slot per purchase, in the
order they were made. A slot holds what is left of that purchase: a lot, or
nothing once it has all been sold. A sale names a purchase by its place in
that order, and that place never changes. -/
structure Ledger (Account : Type) where
  cash : Account → ℕ
  lots : Account → List (Option Lot)

namespace Ledger

-- `Account` is whatever type names an account. All we ask of it is that we
-- can tell two accounts apart (`DecidableEq`).
variable {Account : Type} [DecidableEq Account]

/-- No cash and no purchases. -/
def empty : Ledger Account := ⟨fun _ => 0, fun _ => []⟩

/-! ## The operations -/

/-- Add cash from outside the household to one account. -/
def deposit (l : Ledger Account) (account : Account) (amount : ℕ) : Ledger Account :=
  { l with cash := Function.update l.cash account (l.cash account + amount) }

/-- Take cash out of the household from one account. Refused if the account
does not hold that much. -/
def withdraw (l : Ledger Account) (account : Account) (amount : ℕ) : Option (Ledger Account) :=
  if amount ≤ l.cash account then
    some { l with cash := Function.update l.cash account (l.cash account - amount) }
  else none

/-- Move cash between two accounts: withdraw from one, deposit to the other. -/
def transfer (l : Ledger Account) (source target : Account) (amount : ℕ) :
    Option (Ledger Account) :=
  (l.withdraw source amount).map (·.deposit target amount)

/-- Record a purchase at the end of an account's list. -/
def addLot (l : Ledger Account) (account : Account) (lot : Lot) : Ledger Account :=
  { l with lots := Function.update l.lots account (l.lots account ++ [some lot]) }

/-- Pay `cost` from an account's cash for a new lot of `shares`. Refused if
there are no shares or the account does not hold that much cash. -/
def buy (l : Ledger Account) (account : Account) (shares cost : ℕ) : Option (Ledger Account) :=
  if some_shares : 0 < shares then
    (l.withdraw account cost).map (·.addLot account ⟨shares, cost, some_shares⟩)
  else none

/-- Sell `shares` out of what is left of an account's purchase number `lot`
for `proceeds`, which go to that account's cash. Gives the new ledger and the
basis of the shares sold. Refused if nothing is left of that purchase, no
shares are being sold, or the lot holds fewer. -/
def sell (l : Ledger Account) (account : Account) (lot shares proceeds : ℕ) :
    Option (Ledger Account × ℕ) :=
  match (l.lots account)[lot]? with
  | some (some held) =>
    if 0 < shares ∧ shares ≤ held.shares then
      let sold : Ledger Account :=
        { l with lots := Function.update l.lots account ((l.lots account).set lot (held.less shares)) }
      some (sold.deposit account proceeds, held.basisOf shares)
    else none
  | _ => none

/-! ## Each operation is accepted exactly when it should be -/

theorem withdraw_isSome (l : Ledger Account) (account) (amount : ℕ) :
    (l.withdraw account amount).isSome ↔ amount ≤ l.cash account := by
  unfold withdraw
  split <;> simp [*]

theorem transfer_isSome (l : Ledger Account) (source target) (amount : ℕ) :
    (l.transfer source target amount).isSome ↔ amount ≤ l.cash source := by
  simp [transfer, withdraw_isSome]

theorem buy_isSome (l : Ledger Account) (account) (shares cost : ℕ) :
    (l.buy account shares cost).isSome ↔ 0 < shares ∧ cost ≤ l.cash account := by
  unfold buy
  split <;> simp [*, withdraw_isSome]

theorem sell_isSome (l : Ledger Account) (account) (lot shares proceeds : ℕ) :
    (l.sell account lot shares proceeds).isSome ↔
      ∃ held, (l.lots account)[lot]? = some (some held) ∧ 0 < shares ∧ shares ≤ held.shares := by
  unfold sell
  split <;> rename_i found
  · split <;> simp [*]
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro held is_held
    exact absurd is_held (found held)

/-! ## What an accepted purchase or sale did -/

/-- It paid the cost, then recorded the lot. -/
theorem buy_accepted (l after : Ledger Account) (account) (shares cost : ℕ)
    (accepted : l.buy account shares cost = some after) :
    ∃ paid some_shares, l.withdraw account cost = some paid ∧
      after = paid.addLot account ⟨shares, cost, some_shares⟩ := by
  unfold buy at accepted
  split at accepted
  · simp only [Option.map_eq_some_iff] at accepted
    obtain ⟨paid, withdrawn, rfl⟩ := accepted
    exact ⟨paid, ‹_›, withdrawn, rfl⟩
  · cases accepted

/-- It took the shares out of a lot that had them, reported their basis, and
deposited the proceeds. -/
theorem sell_accepted (l after : Ledger Account) (account) (lot shares proceeds basis : ℕ)
    (accepted : l.sell account lot shares proceeds = some (after, basis)) :
    ∃ held, (l.lots account)[lot]? = some (some held) ∧ shares ≤ held.shares ∧
      basis = held.basisOf shares ∧
      after = deposit
        { l with lots := Function.update l.lots account ((l.lots account).set lot (held.less shares)) }
        account proceeds := by
  unfold sell at accepted
  split at accepted
  · rename_i held found
    split at accepted
    · rename_i ok
      cases accepted
      exact ⟨held, found, ok.2, rfl, rfl⟩
    · cases accepted
  · cases accepted

/-! ## Moving cash never touches a lot -/

/-- So it changes neither basis nor shares. -/
theorem lots_deposit (l : Ledger Account) (account) (amount : ℕ) :
    (l.deposit account amount).lots = l.lots := rfl

theorem lots_withdraw (l after : Ledger Account) (account) (amount : ℕ)
    (accepted : l.withdraw account amount = some after) : after.lots = l.lots := by
  unfold withdraw at accepted
  split at accepted <;> cases accepted
  rfl

theorem lots_transfer (l after : Ledger Account) (source target) (amount : ℕ)
    (accepted : l.transfer source target amount = some after) : after.lots = l.lots := by
  simp only [transfer, Option.map_eq_some_iff] at accepted
  obtain ⟨debited, withdrawn, rfl⟩ := accepted
  exact lots_withdraw l debited source amount withdrawn

/-! ## Totals -/

-- Adding up every account needs the household to have finitely many (`Fintype`).
variable [Fintype Account]

/-- All the cash the household holds. -/
def totalCash (l : Ledger Account) : ℕ := ∑ account, l.cash account

/-- The basis of every lot the household holds. -/
def totalBasis (l : Ledger Account) : ℕ := ∑ account, ((l.lots account).map basisIn).sum

/-- Every share the household holds. -/
def totalShares (l : Ledger Account) : ℕ := ∑ account, ((l.lots account).map sharesIn).sum

/-- Changing one account's entry changes a total by the difference. -/
theorem sum_update (f : Account → ℕ) (account) (new : ℕ) :
    ∑ a, Function.update f account new a + f account = ∑ a, f a + new := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ account), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ f (Finset.mem_univ account)]
  omega

/-- The same, for a total taken over each account's slots. -/
theorem sum_update_lots (lots : Account → List (Option Lot)) (account) (new : List (Option Lot))
    (f : Option Lot → ℕ) :
    ∑ a, ((Function.update lots account new a).map f).sum + ((lots account).map f).sum
      = ∑ a, ((lots a).map f).sum + (new.map f).sum := by
  have := sum_update (fun a => ((lots a).map f).sum) account (new.map f).sum
  simpa [Function.apply_update fun _ (slots : List (Option Lot)) => (slots.map f).sum] using this

/-- Replacing one slot changes a total over the slots by the difference. -/
theorem sum_set (slots : List (Option Lot)) (lot : ℕ) (old new : Option Lot) (f : Option Lot → ℕ)
    (found : slots[lot]? = some old) :
    ((slots.set lot new).map f).sum + f old = (slots.map f).sum + f new := by
  induction slots generalizing lot with
  | nil => simp at found
  | cons first rest ih =>
    cases lot with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ lot =>
      have := ih lot (by simpa using found)
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-! ## Cash is conserved -/

theorem totalCash_deposit (l : Ledger Account) (account) (amount : ℕ) :
    (l.deposit account amount).totalCash = l.totalCash + amount := by
  have := sum_update l.cash account (l.cash account + amount)
  simp only [deposit, totalCash]
  omega

theorem totalCash_withdraw (l after : Ledger Account) (account) (amount : ℕ)
    (accepted : l.withdraw account amount = some after) :
    after.totalCash + amount = l.totalCash := by
  unfold withdraw at accepted
  split at accepted
  · cases accepted
    have := sum_update l.cash account (l.cash account - amount)
    simp only [totalCash]
    omega
  · cases accepted

theorem totalCash_transfer (l after : Ledger Account) (source target) (amount : ℕ)
    (accepted : l.transfer source target amount = some after) :
    after.totalCash = l.totalCash := by
  simp only [transfer, Option.map_eq_some_iff] at accepted
  obtain ⟨debited, withdrawn, rfl⟩ := accepted
  have := totalCash_withdraw l debited source amount withdrawn
  have := totalCash_deposit debited target amount
  omega

/-- Buying spends exactly the cost. -/
theorem totalCash_buy (l after : Ledger Account) (account) (shares cost : ℕ)
    (accepted : l.buy account shares cost = some after) :
    after.totalCash + cost = l.totalCash := by
  obtain ⟨paid, _, withdrawn, rfl⟩ := buy_accepted l after account shares cost accepted
  exact totalCash_withdraw l paid account cost withdrawn

/-- Selling brings in exactly the proceeds. -/
theorem totalCash_sell (l after : Ledger Account) (account) (lot shares proceeds basis : ℕ)
    (accepted : l.sell account lot shares proceeds = some (after, basis)) :
    after.totalCash = l.totalCash + proceeds := by
  obtain ⟨held, -, -, -, rfl⟩ := sell_accepted l after account lot shares proceeds basis accepted
  exact totalCash_deposit _ account proceeds

/-! ## Basis and shares are conserved -/

/-- A purchase adds basis equal to the cost. -/
theorem totalBasis_buy (l after : Ledger Account) (account) (shares cost : ℕ)
    (accepted : l.buy account shares cost = some after) :
    after.totalBasis = l.totalBasis + cost := by
  obtain ⟨paid, some_shares, withdrawn, rfl⟩ := buy_accepted l after account shares cost accepted
  have := sum_update_lots paid.lots account
    (paid.lots account ++ [some ⟨shares, cost, some_shares⟩]) basisIn
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, basisIn, Option.elim_some] at this
  simp only [totalBasis, addLot, ← lots_withdraw l paid account cost withdrawn]
  omega

/-- So a purchase turns cash into basis, one for one. -/
theorem buy_conserves (l after : Ledger Account) (account) (shares cost : ℕ)
    (accepted : l.buy account shares cost = some after) :
    after.totalCash + after.totalBasis = l.totalCash + l.totalBasis := by
  have := totalCash_buy l after account shares cost accepted
  have := totalBasis_buy l after account shares cost accepted
  omega

/-- A purchase adds exactly the shares bought. -/
theorem totalShares_buy (l after : Ledger Account) (account) (shares cost : ℕ)
    (accepted : l.buy account shares cost = some after) :
    after.totalShares = l.totalShares + shares := by
  obtain ⟨paid, some_shares, withdrawn, rfl⟩ := buy_accepted l after account shares cost accepted
  have := sum_update_lots paid.lots account
    (paid.lots account ++ [some ⟨shares, cost, some_shares⟩]) sharesIn
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, sharesIn, Option.elim_some] at this
  simp only [totalShares, addLot, ← lots_withdraw l paid account cost withdrawn]
  omega

/-- A sale removes exactly the basis it reports. -/
theorem totalBasis_sell (l after : Ledger Account) (account) (lot shares proceeds basis : ℕ)
    (accepted : l.sell account lot shares proceeds = some (after, basis)) :
    after.totalBasis + basis = l.totalBasis := by
  obtain ⟨held, found, enough, rfl, rfl⟩ :=
    sell_accepted l after account lot shares proceeds basis accepted
  have := sum_update_lots l.lots account ((l.lots account).set lot (held.less shares)) basisIn
  have := sum_set (l.lots account) lot (some held) (held.less shares) basisIn found
  have := held.basis_less shares enough
  simp only [basisIn, Option.elim_some] at *
  simp only [totalBasis, deposit]
  omega

/-- A sale removes exactly the shares sold. -/
theorem totalShares_sell (l after : Ledger Account) (account) (lot shares proceeds basis : ℕ)
    (accepted : l.sell account lot shares proceeds = some (after, basis)) :
    after.totalShares + shares = l.totalShares := by
  obtain ⟨held, found, enough, rfl, rfl⟩ :=
    sell_accepted l after account lot shares proceeds basis accepted
  have := sum_update_lots l.lots account ((l.lots account).set lot (held.less shares)) sharesIn
  have := sum_set (l.lots account) lot (some held) (held.less shares) sharesIn found
  have := held.shares_less shares enough
  simp only [sharesIn, Option.elim_some] at *
  simp only [totalShares, deposit]
  omega

end Ledger
end Merrillfront
