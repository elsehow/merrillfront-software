module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Fin

/-!
# A taxpayer's record

What one country's law keeps about one taxpayer's shares: for each key, the
shares held under it and their cost, as a `Lot`, so an entry always has
shares. A key (`Key`) is one lot of the household's holdings, or one
security's pool: the shares of it the taxpayer holds in every account the
country pools. Which key a block's shares fall under is the country's choice
(its treatment, in the law layer); the record is the same for every choice.

* `take`: shares leave an entry with their proportion of its cost, rounded
  down to a cent, the entry keeping the rest (`Lot.basisOf`, `Lot.less`).
* `put`: shares enter an entry with their cost, added to what it holds. Under
  a pool key, that is ITA s. 47(1)'s average: the cost of identical properties
  over their number.
* `defer`: an amount added to an entry's cost: a deferred loss.
* `rebase`: some of an entry's shares taken out and put back at a value: a
  step-up or a deemed sale of those shares.

What is proved, for every record:

1. **Cost is conserved.** A take removes exactly the cost it reports, a put
   adds exactly its cost, a deferral exactly its amount, and a rebase changes
   the cost by the value less the cost it took. Rounding loses none.
2. **Shares are conserved key by key.** A take removes its shares from its
   key, a put adds them to its key, and a deferral or a rebase changes no
   key's shares.
3. **Each operation is accepted exactly when the shares are there.**
-/

@[expose] public section

namespace Merrillfront

/-- Shares that entered a record together, or under one key, and their cost:
an entry of a record. There is no entry of no shares: `held` is a proof that
there are some, and a `Lot` cannot be made without it. -/
structure Lot where
  shares : ℕ
  /-- In cents. -/
  basis : ℕ
  held : 0 < shares := by decide
deriving DecidableEq, Repr

namespace Lot

/-- The cost of `shares` taken out of a lot: their proportion of its cost,
rounded down to a whole cent. -/
def basisOf (lot : Lot) (shares : ℕ) : ℕ := lot.basis * shares / lot.shares

/-- The cost of the shares taken is never more than the lot has. -/
theorem basisOf_le (lot : Lot) (shares : ℕ) (enough : shares ≤ lot.shares) :
    lot.basisOf shares ≤ lot.basis :=
  Nat.div_le_of_le_mul (Nat.mul_comm lot.basis shares ▸ Nat.mul_le_mul_right lot.basis enough)

/-- Taking a whole lot takes its whole cost. -/
theorem basisOf_all (lot : Lot) : lot.basisOf lot.shares = lot.basis :=
  Nat.mul_div_cancel _ lot.held

/-- What is left of a lot after `shares` are taken out of it: a smaller lot,
or nothing if that was all of them. The cost left is whatever the shares
taken did not take, so rounding moves a fraction of a cent between the two
and loses none. -/
def less (lot : Lot) (shares : ℕ) : Option Lot :=
  if some_left : shares < lot.shares then
    some ⟨lot.shares - shares, lot.basis - lot.basisOf shares, by omega⟩
  else none

end Lot

/-- The cost in a slot: its lot's, or none. -/
def basisIn (slot : Option Lot) : ℕ := slot.elim 0 (·.basis)

/-- The shares in a slot. -/
def sharesIn (slot : Option Lot) : ℕ := slot.elim 0 (·.shares)

namespace Lot

/-- The cost taken and the cost left add up to what the lot had. -/
theorem basis_less (lot : Lot) (shares : ℕ) (enough : shares ≤ lot.shares) :
    basisIn (lot.less shares) + lot.basisOf shares = lot.basis := by
  have := lot.basisOf_le shares enough
  unfold less
  split
  · simp only [basisIn, Option.elim_some]; omega
  · have all : shares = lot.shares := by omega
    simp [basisIn, all, basisOf_all]

/-- The shares taken and the shares left add up to what the lot had. -/
theorem shares_less (lot : Lot) (shares : ℕ) (enough : shares ≤ lot.shares) :
    sharesIn (lot.less shares) + shares = lot.shares := by
  unfold less
  split
  · simp only [sharesIn, Option.elim_some]; omega
  · simp only [sharesIn, Option.elim_none]; omega

end Lot

/-- What a record keeps a cost for: one lot of the holdings, named by its
account and slot, or the pool of one security. -/
inductive Key (Account Security : Type) where
  | lot (account : Account) (slot : ℕ)
  | pool (security : Security)
deriving DecidableEq, Repr

/-- More shares, with their cost, added to a lot. -/
def Lot.add (lot more : Lot) : Lot := ⟨lot.shares + more.shares, lot.basis + more.basis, Nat.lt_add_right _ lot.held⟩

/-- One taxpayer's record in one country: an entry for each key under which
they hold shares, each key once. -/
structure Record (Key : Type) where
  entries : List (Key × Lot)
  once : (entries.map (·.1)).Nodup

namespace Record

variable {Key : Type} [DecidableEq Key]

/-- No shares under any key. -/
def empty : Record Key := ⟨[], List.nodup_nil⟩

/-- The entry under `key` in `entries`, if there is one. -/
def find (key : Key) : List (Key × Lot) → Option Lot
  | [] => none
  | entry :: rest => if entry.1 = key then some entry.2 else find key rest

/-- The entry under `key`, if the taxpayer holds shares under it. -/
def get (r : Record Key) (key : Key) : Option Lot := find key r.entries

/-- The shares held under `key`. -/
def sharesAt (r : Record Key) (key : Key) : ℕ := sharesIn (r.get key)

/-- The cost of every entry. -/
def basis (r : Record Key) : ℕ := (r.entries.map (·.2.basis)).sum

/-- The record with the entry under `key` replaced by `slot`: none, or a lot. -/
def set (r : Record Key) (key : Key) (slot : Option Lot) : Record Key where
  entries := r.entries.filter (·.1 ≠ key) ++ slot.toList.map (key, ·)
  once := by
    have filtered : ((r.entries.filter (·.1 ≠ key)).map (·.1)).Nodup := r.once.sublist (List.filter_sublist.map _)
    cases slot with
    | none => simpa using filtered
    | some lot =>
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.map_append]
      refine List.nodup_append.mpr ⟨filtered, List.nodup_singleton _, ?_⟩
      intro k found k' same equal
      simp only [List.mem_singleton] at same
      subst same equal
      simp at found

/-! ## Lemmas about entries -/

theorem find_filter (key k : Key) (entries : List (Key × Lot)) :
    find k (entries.filter (·.1 ≠ key)) = if k = key then none else find k entries := by
  induction entries with
  | nil => simp [find]
  | cons entry rest ih =>
    by_cases dropped : entry.1 = key
    · rw [List.filter_cons_of_neg (by simp [dropped]), ih]
      by_cases at_k : k = key
      · simp [at_k]
      · have ne : entry.1 ≠ k := fun same => at_k (same ▸ dropped)
        simp [find, ne, at_k]
    · rw [List.filter_cons_of_pos (by simpa using dropped)]
      simp only [find]
      rw [ih]
      by_cases at_k : k = key
      · subst at_k; simp [dropped]
      · simp [at_k]

theorem find_eq_none (key : Key) (entries : List (Key × Lot)) (absent : key ∉ entries.map (·.1)) :
    find key entries = none := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    simp [find, Ne.symm absent.1, ih absent.2]

theorem find_append (k : Key) (first later : List (Key × Lot)) :
    find k (first ++ later) = (find k first).or (find k later) := by
  induction first with
  | nil => simp [find]
  | cons entry rest ih => by_cases same : entry.1 = k <;> simp [find, same, ih]

/-- What the record holds under `k` once `key`'s entry is replaced. -/
theorem get_set (r : Record Key) (key : Key) (slot : Option Lot) (k : Key) :
    (r.set key slot).get k = if k = key then slot else r.get k := by
  simp only [get, set, find_append, find_filter]
  by_cases at_k : k = key
  · subst at_k; cases slot <;> simp [find]
  · cases slot <;> simp [at_k, find, Ne.symm at_k]

/-- A total over the entries is the total over all but `key`'s, and `key`'s. -/
theorem sum_filter (f : Lot → ℕ) (key : Key) (entries : List (Key × Lot)) (once : (entries.map (·.1)).Nodup) :
    ((entries.filter (·.1 ≠ key)).map (f ·.2)).sum + (find key entries).elim 0 f = (entries.map (f ·.2)).sum := by
  induction entries with
  | nil => simp [find]
  | cons entry rest ih =>
    obtain ⟨absent, rest_once⟩ := List.nodup_cons.mp once
    by_cases here : entry.1 = key
    · have kept : rest.filter (·.1 ≠ key) = rest := List.filter_eq_self.mpr fun e mem => by
        simp only [ne_eq, decide_eq_true_eq]
        intro same
        have : e.1 ∈ rest.map (·.1) := List.mem_map_of_mem mem
        rw [same, ← here] at this
        exact absent this
      rw [List.filter_cons_of_neg (by simp [here]), kept]
      simp only [find, here, ite_true, Option.elim_some, List.map_cons, List.sum_cons]
      omega
    · have := ih rest_once
      rw [List.filter_cons_of_pos (by simpa using here)]
      simp only [find, here, ite_false, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- Replacing `key`'s entry changes a total over the entries by the difference. -/
theorem total_set (f : Lot → ℕ) (r : Record Key) (key : Key) (slot : Option Lot) :
    ((r.set key slot).entries.map (f ·.2)).sum + (r.get key).elim 0 f
      = (r.entries.map (f ·.2)).sum + slot.elim 0 f := by
  have := sum_filter f key r.entries r.once
  cases slot <;> simp [set, get] at * <;> omega

/-! ## The operations -/

/-- Take `shares` out of the entry under `key`: they take its proportion of
the cost, rounded down, and the entry keeps the rest (`Lot.less`). Gives the
record after and the cost taken. Refused if there is no entry, no shares are
taken, or it holds fewer. -/
def take (r : Record Key) (key : Key) (shares : ℕ) : Option (Record Key × ℕ) :=
  match r.get key with
  | some held => if 0 < shares ∧ shares ≤ held.shares then some (r.set key (held.less shares), held.basisOf shares)
    else none
  | none => none

/-- Put `lot`'s shares, with its cost, into the entry under `key`: added to
what it holds, or a new entry. -/
def put (r : Record Key) (key : Key) (lot : Lot) : Record Key :=
  r.set key (some ((r.get key).elim lot (·.add lot)))

/-- Add `amount` to the cost of the entry under `key`: a deferred loss.
Refused if there is no entry. -/
def defer (r : Record Key) (key : Key) (amount : ℕ) : Option (Record Key) :=
  (r.get key).map fun held => r.set key (some { held with basis := held.basis + amount })

/-- Give `shares` of the entry under `key` the cost `value`: they are taken out
with their cost and put back at the value, a step-up or a deemed sale. Gives
the record after and the cost they had. Refused when a take of them would
be. -/
def rebase (r : Record Key) (key : Key) (shares value : ℕ) : Option (Record Key × ℕ) :=
  if pos : 0 < shares then (r.take key shares).map fun (taken, cost) => (taken.put key ⟨shares, value, pos⟩, cost)
  else none

/-! ## Each operation is accepted exactly when the shares are there -/

theorem take_isSome (r : Record Key) (key : Key) (shares : ℕ) :
    (r.take key shares).isSome ↔ 0 < shares ∧ shares ≤ r.sharesAt key := by
  unfold take sharesAt
  cases r.get key with
  | none => simp [sharesIn]; omega
  | some held => split <;> simp_all [sharesIn]

theorem defer_isSome (r : Record Key) (key : Key) (amount : ℕ) :
    (r.defer key amount).isSome ↔ 0 < r.sharesAt key := by
  unfold defer sharesAt
  cases found : r.get key with
  | none => simp [sharesIn]
  | some held => simp [sharesIn, held.held]

theorem rebase_isSome (r : Record Key) (key : Key) (shares value : ℕ) :
    (r.rebase key shares value).isSome ↔ 0 < shares ∧ shares ≤ r.sharesAt key := by
  unfold rebase
  split
  · simp [take_isSome]
  · simp_all

/-! ## What an accepted take did -/

theorem take_accepted (r after : Record Key) (key : Key) (shares cost : ℕ)
    (accepted : r.take key shares = some (after, cost)) :
    ∃ held, r.get key = some held ∧ 0 < shares ∧ shares ≤ held.shares ∧ cost = held.basisOf shares ∧
      after = r.set key (held.less shares) := by
  unfold take at accepted
  split at accepted
  · rename_i held found
    split at accepted
    · rename_i ok
      cases accepted
      exact ⟨held, found, ok.1, ok.2, rfl, rfl⟩
    · cases accepted
  · cases accepted

/-! ## Cost is conserved -/

/-- A take removes exactly the cost it reports. -/
theorem basis_take (r after : Record Key) (key : Key) (shares cost : ℕ)
    (accepted : r.take key shares = some (after, cost)) : after.basis + cost = r.basis := by
  obtain ⟨held, found, -, enough, rfl, rfl⟩ := take_accepted r after key shares cost accepted
  have := total_set (·.basis) r key (held.less shares)
  have := held.basis_less shares enough
  simp only [basis, basisIn, found, Option.elim_some] at *
  omega

/-- A put adds exactly its cost. -/
theorem basis_put (r : Record Key) (key : Key) (lot : Lot) : (r.put key lot).basis = r.basis + lot.basis := by
  have := total_set (·.basis) r key (some ((r.get key).elim lot (·.add lot)))
  unfold put basis
  cases found : r.get key <;> simp only [found, Option.elim_none, Option.elim_some, Lot.add] at * <;> omega

/-- A deferral adds exactly its amount. -/
theorem basis_defer (r after : Record Key) (key : Key) (amount : ℕ)
    (accepted : r.defer key amount = some after) : after.basis = r.basis + amount := by
  unfold defer at accepted
  cases found : r.get key with
  | none => simp [found] at accepted
  | some held =>
    simp only [found, Option.map_some, Option.some.injEq] at accepted
    subst accepted
    have := total_set (·.basis) r key (some { held with basis := held.basis + amount })
    simp only [basis, found, Option.elim_some] at *
    omega

/-- A rebase moves the cost by the value less the cost the shares had. -/
theorem basis_rebase (r after : Record Key) (key : Key) (shares value cost : ℕ)
    (accepted : r.rebase key shares value = some (after, cost)) : after.basis + cost = r.basis + value := by
  unfold rebase at accepted
  split at accepted
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨taken, cost', took, rfl, rfl⟩ := accepted
    have := basis_take r taken key shares cost' took
    rw [basis_put]
    simp only
    omega
  · cases accepted

/-! ## Shares are conserved key by key -/

/-- A take removes its shares from its key, and from no other. -/
theorem sharesAt_take (r after : Record Key) (key : Key) (shares cost : ℕ)
    (accepted : r.take key shares = some (after, cost)) (k : Key) :
    after.sharesAt k + (if k = key then shares else 0) = r.sharesAt k := by
  obtain ⟨held, found, -, enough, -, rfl⟩ := take_accepted r after key shares cost accepted
  have := held.shares_less shares enough
  simp only [sharesAt, get_set]
  by_cases at_k : k = key
  · subst at_k; simpa [found, sharesIn] using this
  · simp [at_k]

/-- A put adds its shares to its key, and to no other. -/
theorem sharesAt_put (r : Record Key) (key : Key) (lot : Lot) (k : Key) :
    (r.put key lot).sharesAt k = r.sharesAt k + if k = key then lot.shares else 0 := by
  simp only [sharesAt, put, get_set]
  by_cases at_k : k = key
  · subst at_k; cases r.get k <;> simp [sharesIn, Lot.add]
  · simp [at_k]

/-- A deferral changes no key's shares. -/
theorem sharesAt_defer (r after : Record Key) (key : Key) (amount : ℕ)
    (accepted : r.defer key amount = some after) : after.sharesAt = r.sharesAt := by
  unfold defer at accepted
  cases found : r.get key with
  | none => simp [found] at accepted
  | some held =>
    simp only [found, Option.map_some, Option.some.injEq] at accepted
    subst accepted
    funext k
    simp only [sharesAt, get_set]
    by_cases at_k : k = key
    · subst at_k; simp [found, sharesIn]
    · simp [at_k]

/-- Nor does a rebase. -/
theorem sharesAt_rebase (r after : Record Key) (key : Key) (shares value cost : ℕ)
    (accepted : r.rebase key shares value = some (after, cost)) : after.sharesAt = r.sharesAt := by
  unfold rebase at accepted
  split at accepted
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at accepted
    obtain ⟨taken, cost', took, rfl, rfl⟩ := accepted
    funext k
    have := sharesAt_take r taken key shares cost' took k
    rw [sharesAt_put]
    by_cases at_k : k = key <;> simp_all
  · cases accepted

/-- Two lots of the same shares and cost are the same lot. -/
theorem _root_.Merrillfront.Lot.eq_of {a b : Lot} (shares : a.shares = b.shares) (basis : a.basis = b.basis) :
    a = b := by
  cases a; cases b; simp_all

/-- Shares taken out of an entry and put back under the same key with the cost
they took leave every entry as it was. -/
theorem take_put (r after : Record Key) (key : Key) (shares cost : ℕ) (pos : 0 < shares)
    (accepted : r.take key shares = some (after, cost)) (k : Key) :
    (after.put key ⟨shares, cost, pos⟩).get k = r.get k := by
  obtain ⟨held, found, -, enough, rfl, rfl⟩ := take_accepted r after key shares cost accepted
  have := held.basisOf_le shares enough
  by_cases at_k : k = key
  · subst at_k
    simp only [put, get_set, ite_true, found]
    by_cases left : shares < held.shares
    · have less : held.less shares = some ⟨held.shares - shares, held.basis - held.basisOf shares, by omega⟩ := by
        simp [Lot.less, left]
      rw [less]
      exact congrArg some (Lot.eq_of (by simp [Lot.add]; omega) (by simp [Lot.add]; omega))
    · have all : shares = held.shares := by omega
      have less : held.less shares = none := by simp [Lot.less, left]
      rw [less]
      subst all
      exact congrArg some (Lot.eq_of rfl held.basisOf_all)
  · simp [put, get_set, at_k]

end Record
end Merrillfront
