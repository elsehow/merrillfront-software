module

public import Merrillfront.Core.Shares.Spec
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Basic

/-!
# Who owns an account

An account's ownership lists each owner once, with a weight. Only the
proportions matter, and the weights cannot all be zero. An amount is divided
among the owners by their weights as `Shares` does, so the parts add up to all of
it, each within a cent of the owner's share. The order of the owners is the order
it is divided in, which fixes where a carried cent lands.

The weights can also be numbers of shares, each owner's part of a block. Shares
taken out of a block are divided the same way, each owner giving their part, so
none is lost.
-/

@[expose] public section

namespace Merrillfront

variable {Person : Type} [DecidableEq Person]

/-! ## Who owns an account -/

/-- Who owns an account, and in what shares: each owner once, with a weight.
As for `Shares`, only the proportions matter, and the weights cannot all be
zero. So ownership that names a member twice, or names no one, cannot be
written down. -/
structure Ownership (Person : Type) where
  owners : List (Person × ℕ)
  once : (owners.map (·.1)).Nodup
  someWeight : 0 < (owners.map (·.2)).sum
deriving DecidableEq, Repr

namespace Ownership

/-- What `entries` give `member`: the amount listed against them, or nothing
if they are not listed. -/
def amountOf (member : Person) (entries : List (Person × ℕ)) : ℕ :=
  ((entries.filter fun entry => entry.1 = member).map (·.2)).sum

/-- Everyone who owns some of the account. -/
def members (o : Ownership Person) : List Person := o.owners.map (·.1)

/-- All the weights together. -/
def total (o : Ownership Person) : ℕ := (o.owners.map (·.2)).sum

/-- A member's weight: none if they are not an owner. -/
def weightOf (o : Ownership Person) (member : Person) : ℕ := amountOf member o.owners

/-- The weights, in order, to divide income by. -/
def shares (o : Ownership Person) : Shares := ⟨o.owners.map (·.2), o.someWeight⟩

/-- `amount` cents divided among the owners: each owner with their part. -/
def divide (o : Ownership Person) (amount : ℕ) : List (Person × ℕ) :=
  o.members.zip (o.shares.parts amount)

/-- A member's part of `amount` cents: none if they are not an owner. -/
def partOf (o : Ownership Person) (amount : ℕ) (member : Person) : ℕ :=
  amountOf member (o.divide amount)

/-! ### Lemmas about lists of members and amounts -/

section Entries

theorem amountOf_cons (member : Person) (entry : Person × ℕ) (rest : List (Person × ℕ)) :
    amountOf member (entry :: rest) = (if entry.1 = member then entry.2 else 0) + amountOf member rest := by
  unfold amountOf
  by_cases same : entry.1 = member <;> simp [same]

theorem amountOf_eq_zero (member : Person) (entries : List (Person × ℕ))
    (absent : member ∉ entries.map (·.1)) : amountOf member entries = 0 := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    simp [amountOf_cons, ih absent.2, Ne.symm absent.1]

/-- Leaving out a member's entries takes away exactly what they were listed with. -/
theorem sum_filter_ne (member : Person) (entries : List (Person × ℕ)) :
    (((entries.filter fun entry => entry.1 ≠ member).map (·.2)).sum + amountOf member entries)
      = (entries.map (·.2)).sum := by
  simpa [amountOf] using
    List.sum_map_filter_add_sum_map_filter_not (fun entry : Person × ℕ => entry.1 ≠ member) (·.2) entries

/-- What one member is listed with is no more than what all are. -/
theorem amountOf_le_sum (member : Person) (entries : List (Person × ℕ)) :
    amountOf member entries ≤ (entries.map (·.2)).sum := by
  have := sum_filter_ne member entries
  omega

omit [DecidableEq Person] in
/-- Each entry less the part taken from it. -/
def takeEach (entries : List (Person × ℕ)) (parts : List ℕ) : List (Person × ℕ) :=
  (entries.zip parts).map fun (entry, part) => (entry.1, entry.2 - part)

omit [DecidableEq Person] in
theorem keys_takeEach {entries : List (Person × ℕ)} {parts : List ℕ}
    (each : List.Forall₂ (fun (entry : Person × ℕ) part => part ≤ entry.2) entries parts) :
    (takeEach entries parts).map (·.1) = entries.map (·.1) := by
  induction each with
  | nil => rfl
  | cons _ _ ih => simp_all [takeEach]

omit [DecidableEq Person] in
/-- Taking from each entry no more than it holds takes exactly the parts. -/
theorem sum_takeEach {entries : List (Person × ℕ)} {parts : List ℕ}
    (each : List.Forall₂ (fun (entry : Person × ℕ) part => part ≤ entry.2) entries parts) :
    ((takeEach entries parts).map (·.2)).sum + parts.sum = (entries.map (·.2)).sum := by
  induction each with
  | nil => rfl
  | cons le _ ih =>
    simp only [takeEach, List.zip_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- And from each member exactly their part. -/
theorem amountOf_takeEach (member : Person) {entries : List (Person × ℕ)} {parts : List ℕ}
    (each : List.Forall₂ (fun (entry : Person × ℕ) part => part ≤ entry.2) entries parts) :
    amountOf member (takeEach entries parts) + amountOf member ((entries.map (·.1)).zip parts)
      = amountOf member entries := by
  induction each with
  | nil => rfl
  | cons le _ ih =>
    simp only [takeEach, List.zip_cons_cons, List.map_cons, amountOf_cons] at ih ⊢
    split <;> omega

end Entries

/-! ## What every ownership divides -/

omit [DecidableEq Person] in
/-- **Every account's ownership divides the whole.** Each owner gets one part
of an account's income, in order, and the parts are `Shares.parts`: they add
up to all of it (`Shares.sum_parts`). -/
theorem divide_whole (o : Ownership Person) (income : ℕ) :
    (o.divide income).map (·.1) = o.members ∧ (o.divide income).map (·.2) = o.shares.parts income ∧
      ((o.divide income).map (·.2)).sum = income := by
  have same : (o.shares.parts income).length = o.members.length := by
    simp [shares, Shares.parts, members, Shares.length_divide]
  have parts : (o.divide income).map (·.2) = o.shares.parts income := List.map_snd_zip (by omega)
  refine ⟨List.map_fst_zip (by omega), parts, ?_⟩
  rw [parts]
  exact o.shares.sum_parts income

/-! ## Shares held by owners

An ownership's weights can be numbers of shares: each owner's part of a block
of shares the household holds (`Block`, in `Holdings/Spec.lean`). Shares come
in divided among an account's owners by its weights (`apportion`); they go
out with each owner giving their part of what is taken, in proportion to what
each holds (`less`). Each is `divide`, so none is lost to rounding. -/

omit [DecidableEq Person] in
/-- `amount` divided among the owners by their weights, as an ownership whose
weights are the parts: shares coming into an account, each owner taking their
part. -/
def apportion (o : Ownership Person) (amount : ℕ) (some : 0 < amount) : Ownership Person where
  owners := o.divide amount
  once := by rw [(o.divide_whole amount).1]; exact o.once
  someWeight := by rw [(o.divide_whole amount).2.2]; exact some

theorem weightOf_apportion (o : Ownership Person) (amount : ℕ) (some : 0 < amount) (member : Person) :
    (o.apportion amount some).weightOf member = o.partOf amount member := rfl

omit [DecidableEq Person] in
/-- Each owner's part of an amount no more than all the weights is no more
than their weight. -/
theorem parts_le (o : Ownership Person) (amount : ℕ) (le : amount ≤ o.total) :
    List.Forall₂ (fun (entry : Person × ℕ) part => part ≤ entry.2) o.owners (o.shares.parts amount) :=
  List.forall₂_map_left_iff.mp (Shares.divide_le amount o.total le o.someWeight 0 (o.owners.map (·.2)))

/-- What is left of the weights once `amount` is taken out of them, each owner
giving their part (`partOf`): none if that is all of them. -/
def less (o : Ownership Person) (amount : ℕ) : Option (Ownership Person) :=
  if left : amount < o.total then
    some { owners := takeEach o.owners (o.shares.parts amount)
           once := by rw [keys_takeEach (o.parts_le amount left.le)]; exact o.once
           someWeight := by
             have := sum_takeEach (o.parts_le amount left.le)
             rw [o.shares.sum_parts] at this
             simp only [total] at left
             omega }
  else none

/-- Taking `amount` out takes each owner's part of it from what they hold: what
is left to them and their part add up to their weight. -/
theorem weightOf_less (o : Ownership Person) (amount : ℕ) (le : amount ≤ o.total) (member : Person) :
    (o.less amount).elim 0 (·.weightOf member) + o.partOf amount member = o.weightOf member := by
  have each := amountOf_takeEach member (o.parts_le amount le)
  have whole := sum_takeEach (o.parts_le amount le)
  have := amountOf_le_sum member (takeEach o.owners (o.shares.parts amount))
  rw [o.shares.sum_parts] at whole
  simp only [less, weightOf, partOf, divide, members] at each ⊢
  split
  · exact each
  · simp only [total] at *
    simp only [Option.elim_none]
    omega

/-- **Each owner's part is no more than what they hold.** -/
theorem partOf_le (o : Ownership Person) (amount : ℕ) (le : amount ≤ o.total) (member : Person) :
    o.partOf amount member ≤ o.weightOf member := by
  have := o.weightOf_less amount le member
  omega

end Ownership

end Merrillfront
