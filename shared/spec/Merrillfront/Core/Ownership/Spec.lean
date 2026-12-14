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

Who owns an account is stated here and nowhere else. An account's ownership lists each owner once, with a weight, and divides
the account's income by those weights as `Shares` does: only the proportions
matter, and the weights cannot all be zero. The weights are what each owner
furnished toward the account. Who inherits at a death, and in what shares, is
an ownership too, and so is how a country counts an account at a death
(`TaxTreatment.counts`, in `Law/Treatment.lean`). The order of the owners is
the order income is divided in, which fixes where a carried cent lands.

How an account is held (`Holding`) is its ownership and the form its owners
hold it in: alone or in common, each owner's share their own, or jointly with
right of survivorship. A joint holding has at least two owners, so one with a
single owner cannot be written down. A country counts an account at a death
from its holding.

A dead owner's share passes to successors (`passTo`) without rounding: every
other owner's weight is multiplied by the successors' total, and each
successor gains the dead owner's weight times theirs. Who the successors are
is the simulator's (`Simulator/Death/Spec.lean`).

What is proved, for every ownership:

1. **It divides the whole.** The parts of an account's income add up to all
   of it, one per owner, each within a cent of their share, as `Shares`
   divides it.
2. **A dead owner's share passes to their successors.** Every other owner's
   share is what it was plus their share of the successors times the dead
   owner's, and the dead owner owns nothing after.
3. **Shares held by owners are divided without loss** (below): shares taken
   out of a block, each owner giving their part, and a dead owner's shares
   passing to the successors.
-/

@[expose] public section

namespace Merrillfront

variable {Person : Type} [DecidableEq Person]

/-! ## Who owns an account -/

/-- Who owns an account, and in what shares: each owner once, with a weight.
As for `Shares`, only the proportions matter, and the weights cannot all be
zero. So ownership that names a member twice, or names no one, cannot be
written down. An account's weights are what each owner furnished toward it.
Who inherits, and in what shares, is one too, and so is how a country counts
an account among its owners at a death. -/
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

/-- A member's share of the account: their weight over all the weights. -/
def share (o : Ownership Person) (member : Person) : ℚ := o.weightOf member / o.total

/-- The weights, in order, to divide income by. -/
def shares (o : Ownership Person) : Shares := ⟨o.owners.map (·.2), o.someWeight⟩

/-- `amount` cents divided among the owners: each owner with their part. -/
def divide (o : Ownership Person) (amount : ℕ) : List (Person × ℕ) :=
  o.members.zip (o.shares.parts amount)

/-- A member's part of `amount` cents: none if they are not an owner. -/
def partOf (o : Ownership Person) (amount : ℕ) (member : Person) : ℕ :=
  amountOf member (o.divide amount)

omit [DecidableEq Person] in
/-- `members` owning alike, whatever each furnished: one owns all of it, two
own one-half each. -/
def alike (members : List Person) (once : members.Nodup) (someone : members ≠ []) :
    Ownership Person where
  owners := members.map (·, 1)
  once := by simpa [Function.comp_def] using once
  someWeight := by
    cases members with
    | nil => exact absurd rfl someone
    | cons _ _ => simp only [List.map_map, List.map_cons, List.sum_cons]; omega

omit [DecidableEq Person] in
/-- One member owns all of it. -/
def sole (member : Person) : Ownership Person := alike [member] (by simp) (by simp)

omit [DecidableEq Person] in
@[simp] theorem members_alike (members : List Person) (once : members.Nodup) (someone : members ≠ []) :
    (alike members once someone).members = members := by
  simp [alike, Ownership.members, Function.comp_def]

omit [DecidableEq Person] in
/-- Every ownership names someone. -/
theorem members_ne_nil (o : Ownership Person) : o.members ≠ [] := by
  have := o.someWeight
  intro none
  simp_all [Ownership.members]

/-- Add `amount` to what `member` is listed with, or list them with it. -/
def addTo (member : Person) (amount : ℕ) : List (Person × ℕ) → List (Person × ℕ)
  | [] => [(member, amount)]
  | entry :: rest =>
    if entry.1 = member then (entry.1, entry.2 + amount) :: rest
    else entry :: addTo member amount rest

/-! ### Lemmas about lists of members and amounts -/

section Entries

theorem amountOf_nil (member : Person) : amountOf member [] = 0 := rfl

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

theorem amountOf_filter_ne (dropped member : Person) (other : member ≠ dropped)
    (entries : List (Person × ℕ)) :
    amountOf member (entries.filter fun entry => entry.1 ≠ dropped) = amountOf member entries := by
  simp only [amountOf, List.filter_filter]
  congr 2
  exact List.filter_congr fun entry _ => by by_cases same : entry.1 = member <;> simp_all

omit [DecidableEq Person] in
theorem nodup_filter (keep : Person × ℕ → Bool) (entries : List (Person × ℕ))
    (once : (entries.map (·.1)).Nodup) : ((entries.filter keep).map (·.1)).Nodup :=
  once.sublist ((List.filter_sublist).map _)

omit [DecidableEq Person] in
/-- The owners `keep` says, with their weights, if any of them has weight. -/
def restrict (o : Ownership Person) (keep : Person → Bool) : Option (Ownership Person) :=
  if weight : 0 < ((o.owners.filter fun entry => keep entry.1).map (·.2)).sum then
    some ⟨o.owners.filter fun entry => keep entry.1, nodup_filter _ _ o.once, weight⟩
  else none

omit [DecidableEq Person] in
/-- Restricting names no one new. -/
theorem members_restrict {o o' : Ownership Person} {keep : Person → Bool} (is : o.restrict keep = some o')
    {member : Person} (named : member ∈ o'.members) : member ∈ o.members := by
  unfold restrict at is
  split at is
  · cases is
    simp only [Ownership.members, List.mem_map, List.mem_filter] at named ⊢
    obtain ⟨entry, ⟨found, -⟩, rfl⟩ := named
    exact ⟨entry, found, rfl⟩
  · cases is

omit [DecidableEq Person] in
/-- Every weight multiplied by `factor`. -/
def scale (factor : ℕ) (entries : List (Person × ℕ)) : List (Person × ℕ) :=
  entries.map fun entry => (entry.1, entry.2 * factor)

theorem amountOf_scale (factor : ℕ) (member : Person) (entries : List (Person × ℕ)) :
    amountOf member (scale factor entries) = amountOf member entries * factor := by
  simp [amountOf, scale, List.filter_map, Function.comp_def, List.sum_map_mul_right]

omit [DecidableEq Person] in
theorem sum_scale (factor : ℕ) (entries : List (Person × ℕ)) :
    ((scale factor entries).map (·.2)).sum = (entries.map (·.2)).sum * factor := by
  simp [scale, Function.comp_def, List.sum_map_mul_right]

omit [DecidableEq Person] in
theorem keys_scale (factor : ℕ) (entries : List (Person × ℕ)) :
    (scale factor entries).map (·.1) = entries.map (·.1) := by
  simp [scale, Function.comp_def]

theorem amountOf_addTo (added : Person) (amount : ℕ) (member : Person) :
    ∀ entries : List (Person × ℕ),
      amountOf member (addTo added amount entries)
        = amountOf member entries + if added = member then amount else 0
  | [] => by simp [addTo, amountOf_cons, amountOf_nil]
  | entry :: rest => by
    by_cases same : entry.1 = added
    · simp only [addTo, same, ite_true, amountOf_cons]
      split <;> omega
    · simp only [addTo, same, ite_false, amountOf_cons, amountOf_addTo added amount member rest]
      omega

theorem sum_addTo (added : Person) (amount : ℕ) :
    ∀ entries : List (Person × ℕ),
      ((addTo added amount entries).map (·.2)).sum = (entries.map (·.2)).sum + amount
  | [] => by simp [addTo]
  | entry :: rest => by
    by_cases same : entry.1 = added
    · simp only [addTo, same, ite_true, List.map_cons, List.sum_cons]
      omega
    · simp only [addTo, same, ite_false, List.map_cons, List.sum_cons, sum_addTo added amount rest]
      omega

theorem keys_addTo (added : Person) (amount : ℕ) :
    ∀ entries : List (Person × ℕ),
      (addTo added amount entries).map (·.1)
        = if added ∈ entries.map (·.1) then entries.map (·.1) else entries.map (·.1) ++ [added]
  | [] => by simp [addTo]
  | entry :: rest => by
    by_cases same : entry.1 = added
    · simp [addTo, same]
    · have : added ≠ entry.1 := Ne.symm same
      simp only [addTo, same, ite_false, List.map_cons, keys_addTo added amount rest,
        List.mem_cons, this, false_or]
      split <;> simp

theorem nodup_addTo (added : Person) (amount : ℕ) (entries : List (Person × ℕ))
    (once : (entries.map (·.1)).Nodup) : ((addTo added amount entries).map (·.1)).Nodup := by
  rw [keys_addTo]
  split
  · exact once
  · rename_i absent
    refine List.nodup_append.mpr ⟨once, List.nodup_singleton _, fun member found other is_added same => ?_⟩
    simp only [List.mem_singleton] at is_added
    subst same is_added
    exact absent found

theorem mem_addTo (added : Person) (amount : ℕ) (entries : List (Person × ℕ)) (member : Person)
    (found : member ∈ (addTo added amount entries).map (·.1)) :
    member ∈ entries.map (·.1) ∨ member = added := by
  rw [keys_addTo] at found
  split at found
  · exact .inl found
  · simpa using found

/-- Each of `parts` added to what its member is listed with, or listed. -/
def addAll (parts entries : List (Person × ℕ)) : List (Person × ℕ) :=
  parts.foldl (fun entries part => addTo part.1 part.2 entries) entries

theorem amountOf_addAll (member : Person) :
    ∀ parts entries : List (Person × ℕ),
      amountOf member (addAll parts entries) = amountOf member entries + amountOf member parts
  | [], entries => by simp [addAll, amountOf_nil]
  | part :: rest, entries => by
    have := amountOf_addAll member rest (addTo part.1 part.2 entries)
    simp only [addAll, List.foldl_cons] at *
    rw [this, amountOf_addTo, amountOf_cons]
    by_cases same : part.1 = member
    · simp [same]; omega
    · simp [same]

theorem sum_addAll :
    ∀ parts entries : List (Person × ℕ),
      ((addAll parts entries).map (·.2)).sum = (entries.map (·.2)).sum + (parts.map (·.2)).sum
  | [], entries => by simp [addAll]
  | part :: rest, entries => by
    have := sum_addAll rest (addTo part.1 part.2 entries)
    simp only [addAll, List.foldl_cons, List.map_cons, List.sum_cons] at *
    rw [this, sum_addTo]
    omega

theorem nodup_addAll :
    ∀ (parts entries : List (Person × ℕ)), (entries.map (·.1)).Nodup →
      ((addAll parts entries).map (·.1)).Nodup
  | [], _, once => once
  | _ :: rest, entries, once => nodup_addAll rest _ (nodup_addTo _ _ entries once)

theorem mem_addAll (member : Person) :
    ∀ (parts entries : List (Person × ℕ)),
      member ∈ (addAll parts entries).map (·.1) → member ∈ entries.map (·.1) ∨ member ∈ parts.map (·.1)
  | [], _, found => .inl found
  | _part :: rest, entries, found => by
    rcases mem_addAll member rest _ found with earlier | later
    · rcases mem_addTo _ _ entries member earlier with before | is_part
      · exact .inl before
      · exact .inr (by simp [is_part])
    · exact .inr (by simp [later])

/-- `weight` times each of `successors`' weights, added to `entries`. -/
def inherit (weight : ℕ) (successors entries : List (Person × ℕ)) : List (Person × ℕ) :=
  addAll (scale weight successors) entries

theorem amountOf_inherit (weight : ℕ) (member : Person) (successors entries : List (Person × ℕ)) :
    amountOf member (inherit weight successors entries)
      = amountOf member entries + weight * amountOf member successors := by
  rw [inherit, amountOf_addAll, amountOf_scale, Nat.mul_comm]

theorem sum_inherit (weight : ℕ) (successors entries : List (Person × ℕ)) :
    ((inherit weight successors entries).map (·.2)).sum
      = (entries.map (·.2)).sum + weight * (successors.map (·.2)).sum := by
  rw [inherit, sum_addAll, sum_scale, Nat.mul_comm]

theorem nodup_inherit (weight : ℕ) (successors entries : List (Person × ℕ))
    (once : (entries.map (·.1)).Nodup) : ((inherit weight successors entries).map (·.1)).Nodup :=
  nodup_addAll _ _ once

theorem mem_inherit (weight : ℕ) (member : Person) (successors entries : List (Person × ℕ))
    (found : member ∈ (inherit weight successors entries).map (·.1)) :
    member ∈ entries.map (·.1) ∨ member ∈ successors.map (·.1) := by
  rcases mem_addAll member _ entries found with before | scaled
  · exact .inl before
  · exact .inr (by rwa [keys_scale] at scaled)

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

/-! ## A dead owner's share passing -/

/-- The ownership of an account after `died`'s share of it passes to
`successors`. If the dead person had a share, every other owner's weight is
multiplied by the successors' total weight, and each successor gains the dead
person's weight times theirs. Nothing is rounded: the proportions come out
exactly. If they had no share, the account keeps its owners. Either way the
dead person is no longer listed. -/
def passTo (o : Ownership Person) (died : Person) (successors : Ownership Person) :
    Ownership Person :=
  if no_share : o.weightOf died = 0 then
    { owners := o.owners.filter fun entry => entry.1 ≠ died
      once := nodup_filter _ _ o.once
      someWeight := by
        have := sum_filter_ne died o.owners
        have := o.someWeight
        simp only [Ownership.weightOf] at no_share
        omega }
  else
    { owners := inherit (o.weightOf died) successors.owners
        (scale successors.total (o.owners.filter fun entry => entry.1 ≠ died))
      once := nodup_inherit _ _ _ (by rw [keys_scale]; exact nodup_filter _ _ o.once)
      someWeight := by
        rw [sum_inherit]
        have := Nat.mul_pos (Nat.pos_of_ne_zero no_share) successors.someWeight
        simp only [Ownership.total] at *
        omega }

/-- **A dead owner's share passes to their successors.** Every other member's
share of an account is what it was, plus their share of the succession times
the dead person's share of the account. -/
theorem passTo_share (o : Ownership Person) (died : Person) (successors : Ownership Person)
    (member : Person) (alive : member ≠ died) :
    (o.passTo died successors).share member = o.share member + o.share died * successors.share member := by
  have whole := sum_filter_ne died o.owners
  have positive := o.someWeight
  have succession := successors.someWeight
  unfold passTo
  split
  · rename_i no_share
    have no_share : amountOf died o.owners = 0 := no_share
    simp only [Ownership.share, Ownership.weightOf, Ownership.total] at *
    rw [amountOf_filter_ne _ _ alive, no_share, Nat.cast_zero, zero_div, zero_mul, add_zero]
    rw [no_share, Nat.add_zero] at whole
    rw [whole]
  · simp only [Ownership.share, Ownership.weightOf, Ownership.total] at *
    rw [amountOf_inherit, amountOf_scale, amountOf_filter_ne _ _ alive, sum_inherit, sum_scale,
      ← whole, ← Nat.add_mul]
    generalize amountOf member o.owners = mine at *
    generalize amountOf died o.owners = theirs at *
    generalize amountOf member successors.owners = inherited at *
    generalize (successors.owners.map (·.2)).sum = all at *
    generalize ((o.owners.filter fun entry => entry.1 ≠ died).map (·.2)).sum = others at *
    have : (all : ℚ) ≠ 0 := by exact_mod_cast succession.ne'
    have : ((others + theirs : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : others + theirs ≠ 0)
    push_cast at *
    field_simp

/-- **Once their share has passed, the dead owner owns nothing**, so long as
they are none of their own successors. No part of any income is divided to
them. -/
theorem passTo_died (o : Ownership Person) (died : Person) (successors : Ownership Person)
    (not_successor : died ∉ successors.members) :
    died ∉ (o.passTo died successors).members ∧
      ∀ income, (o.passTo died successors).partOf income died = 0 := by
  have absent : died ∉ (o.passTo died successors).members := by
    have filtered : died ∉ (o.owners.filter fun entry => entry.1 ≠ died).map (·.1) := by
      simp
    unfold passTo Ownership.members
    split
    · exact filtered
    · intro found
      rcases mem_inherit _ _ _ _ found with kept | successor
      · rw [keys_scale] at kept
        exact filtered kept
      · exact not_successor successor
  refine ⟨absent, fun income => amountOf_eq_zero _ _ fun found => absent ?_⟩
  obtain ⟨⟨who, part⟩, zipped, is_died⟩ := List.mem_map.mp found
  have listed := (List.of_mem_zip (l₂ := (o.passTo died successors).shares.parts income) zipped).1
  exact is_died ▸ listed

/-! ## What every ownership divides -/

omit [DecidableEq Person] in
/-- **Every account's ownership divides the whole.** Each owner gets one part
of an account's income, in order, and the parts are `Shares.parts`: they add
up to all of it (`Shares.sum_parts`), and each is that owner's share to the
cent (`Shares.parts_near`). This holds of every `Ownership`, so of every
account's ownership after a death. -/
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
each holds (`less`); and at a death the dead owner's shares are divided among
the successors by theirs (`passShares`). Each is `divide`, so none is lost to
rounding. -/

omit [DecidableEq Person] in
/-- `amount` divided among the owners by their weights, as an ownership whose
weights are the parts: shares coming into an account, each owner taking their
part. -/
def apportion (o : Ownership Person) (amount : ℕ) (some : 0 < amount) : Ownership Person where
  owners := o.divide amount
  once := by rw [(o.divide_whole amount).1]; exact o.once
  someWeight := by rw [(o.divide_whole amount).2.2]; exact some

omit [DecidableEq Person] in
theorem total_apportion (o : Ownership Person) (amount : ℕ) (some : 0 < amount) :
    (o.apportion amount some).total = amount :=
  (o.divide_whole amount).2.2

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

omit [DecidableEq Person] in
/-- And what is left adds up to the weights less the amount. -/
theorem total_less (o : Ownership Person) (amount : ℕ) (le : amount ≤ o.total) :
    (o.less amount).elim 0 total + amount = o.total := by
  have whole := sum_takeEach (o.parts_le amount le)
  rw [o.shares.sum_parts] at whole
  unfold less
  split
  · exact whole
  · simp only [total] at *
    simp only [Option.elim_none]
    omega

/-- **Each owner's part is no more than what they hold.** -/
theorem partOf_le (o : Ownership Person) (amount : ℕ) (le : amount ≤ o.total) (member : Person) :
    o.partOf amount member ≤ o.weightOf member := by
  have := o.weightOf_less amount le member
  omega

/-- Parts each near their weight's share give no part where every weight is
none. -/
theorem amountOf_zip_eq_zero (member : Person) (total amount : ℕ) {entries : List (Person × ℕ)} {parts : List ℕ}
    (near : List.Forall₂ (fun (entry : Person × ℕ) part => part * total < amount * entry.2 + total) entries parts)
    (none : amountOf member entries = 0) : amountOf member ((entries.map (·.1)).zip parts) = 0 := by
  induction near with
  | nil => rfl
  | @cons entry part _ _ first _ ih =>
    simp only [List.map_cons, List.zip_cons_cons, amountOf_cons] at none ⊢
    split
    · rename_i same
      simp only [same, ite_true] at none
      rw [show entry.2 = 0 by omega, Nat.mul_zero, Nat.zero_add] at first
      have : part * total < 1 * total := by omega
      have := Nat.lt_of_mul_lt_mul_right this
      have := ih (by omega)
      omega
    · rename_i other
      simp only [other, ite_false, Nat.zero_add] at none
      simpa using ih none

/-- An owner with no weight gets no part of any amount: a cost divided among a
block's owners by their shares gives none to an owner with no shares. -/
theorem partOf_eq_zero (o : Ownership Person) (amount : ℕ) (member : Person) (none : o.weightOf member = 0) :
    o.partOf amount member = 0 :=
  amountOf_zip_eq_zero member o.total amount
    ((List.forall₂_map_left_iff.mp (Shares.divide_near amount o.total o.someWeight 0 (o.owners.map (·.2)))).imp
      fun _ _ near => near.1) none

/-- **The parts add up to the whole**, member by member: over every member of
a household, their parts of an amount add up to all of it. -/
theorem sum_partOf [Fintype Person] (o : Ownership Person) (amount : ℕ) :
    ∑ member, o.partOf amount member = amount := by
  have each : ∀ entries : List (Person × ℕ), ∑ member, amountOf member entries = (entries.map (·.2)).sum := by
    intro entries
    induction entries with
    | nil => simp [amountOf_nil]
    | cons entry rest ih => simp [amountOf_cons, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
  simp only [partOf, each, (o.divide_whole amount).2.2]

/-- The weights once `died`'s pass to `successors`: divided among them by their
weights (`divide`), each part added to what they hold. `died` is listed no
more, and the total is what it was. -/
def passShares (o : Ownership Person) (died : Person) (successors : Ownership Person) : Ownership Person where
  owners := addAll (successors.divide (o.weightOf died)) (o.owners.filter fun entry => entry.1 ≠ died)
  once := nodup_addAll _ _ (nodup_filter _ _ o.once)
  someWeight := by
    rw [sum_addAll, (successors.divide_whole _).2.2]
    have := sum_filter_ne died o.owners
    have := o.someWeight
    simp only [weightOf]
    omega

theorem total_passShares (o : Ownership Person) (died : Person) (successors : Ownership Person) :
    (o.passShares died successors).total = o.total := by
  have := sum_filter_ne died o.owners
  simp only [total, passShares, sum_addAll, (successors.divide_whole _).2.2, weightOf] at *
  omega

/-- **The dead owner's shares pass to their successors.** Each member holds
what they held, plus their part of the dead owner's shares; the dead owner
holds none. -/
theorem weightOf_passShares (o : Ownership Person) (died : Person) (successors : Ownership Person)
    (member : Person) :
    (o.passShares died successors).weightOf member
      = (if member = died then 0 else o.weightOf member) + successors.partOf (o.weightOf died) member := by
  simp only [weightOf, passShares, amountOf_addAll, partOf]
  congr 1
  split
  · rename_i same
    subst same
    exact amountOf_eq_zero _ _ (by simp)
  · exact amountOf_filter_ne _ _ ‹_› _

end Ownership

/-- How an account is held: its owners, and the form they hold it in. Held
`inCommon`, by one owner or by several, each owner's share is their own and
passes by will or inheritance at their death. Held `joint`, as joint tenants
with right of survivorship or by spouses as tenants by the entirety, the
surviving owners take a dead owner's share. A joint holding names at least two
owners. -/
inductive Holding (Person : Type) where
  | inCommon (owners : Ownership Person)
  | joint (owners : Ownership Person) (several : 2 ≤ owners.members.length)
deriving DecidableEq

/-- Who owns the account, and in what shares, whatever the form. -/
def Holding.ownership {Person : Type} : Holding Person → Ownership Person
  | .inCommon owners | .joint owners _ => owners

end Merrillfront
