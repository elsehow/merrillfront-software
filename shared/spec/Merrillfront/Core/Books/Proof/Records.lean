module

public import Merrillfront.Core.Books.Proof.Owners
public import Merrillfront.Core.Books.Contract

/-!
# The Rust records keep cost by key as the specification does

A Rust record (`books.Record`) is kept for quick reading and writing: what it
holds under a lot, by the lot's account and then its slot (`lotIn`), and its
entries under pool keys as a list, each a key and the shares and cost held
under it (`books.Entry`). It stands for a specification `Record` when the two
hold the same under every key (`RecordRep`): under each lot, the same shares
and cost or none, and under pools the same entries in the same order as the
specification's own entries under pools (`poolsOf`). This is the abstraction
from the Rust to the specification: where the specification's record lists
its entries in the order they were last set, the Rust's finds a lot's entry
by its place. Reading an entry, replacing one, and taking shares out of one
or putting them into one then do what `Record.get`, `set`, `take` and `put`
do.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.RustBooks

theorem acct_inj {a b : Usize} : Acct.of a = Acct.of b ↔ a = b := by
  constructor
  · intro same
    have := congrArg Fin.val same
    simp only [Acct.of] at this
    exact (UScalar.eq_equiv _ _).mpr this
  · rintro rfl; rfl

/-- A Rust key as the specification's. -/
def key : books.Key → Key Acct ℕ
  | .Lot a s => .lot (Acct.of a) s.val
  | .Pool s => .pool s.val

/-- A Rust entry as a key, shares and cost. -/
def entry (e : books.Entry) : Key Acct ℕ × ℕ × ℕ := (key e.key, e.shares.val, e.cost.val)

/-- A specification entry as a key, shares and cost. -/
def specEntry (e : Key Acct ℕ × Lot) : Key Acct ℕ × ℕ × ℕ := (e.1, e.2.shares, e.2.basis)

/-- A Rust list of entries stands for a specification record: the same
entries in the same order. -/
def ListRep (v : alloc.vec.Vec books.Entry) (r : Record (Key Acct ℕ)) : Prop :=
  v.val.map entry = r.entries.map specEntry

theorem same_key_spec (a b : books.Key) : books.same_key a b ⦃ same => same = decide (key a = key b) ⦄ := by
  unfold books.same_key
  cases a <;> cases b <;> simp only [key]
  · rename_i a s a' s'
    split
    · rename_i same
      subst same
      simp [UScalar.eq_equiv]
    · rename_i other
      simp [acct_inj, other]
  · simp
  · simp
  · rename_i s s'
    simp [UScalar.eq_equiv]

theorem length_rep {v : alloc.vec.Vec books.Entry} {r : Record (Key Acct ℕ)} (rep : ListRep v r) :
    v.length = r.entries.length := by
  simpa using congrArg List.length rep

theorem entry_rep {v : alloc.vec.Vec books.Entry} {r : Record (Key Acct ℕ)} (rep : ListRep v r) (i : ℕ)
    (lt : i < v.length) : entry (v.val[i]'lt) = specEntry (r.entries[i]'(length_rep rep ▸ lt)) := by
  have := congrArg (·[i]?) rep
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (length_rep rep ▸ lt)] at this
  simpa using this

/-- The first entry under `k` is the one after every entry before it under
another key. -/
theorem find_at (k : Key Acct ℕ) :
    ∀ (es : List (Key Acct ℕ × Lot)) (i : ℕ) (lt : i < es.length), (∀ x ∈ es.take i, x.1 ≠ k) → es[i].1 = k →
      Record.find k es = some es[i].2
  | [], _, lt, _, _ => absurd lt (by simp)
  | e :: rest, 0, _, _, here => by simp_all [Record.find]
  | e :: rest, i + 1, lt, before, here => by
    have first : e.1 ≠ k := before e (by simp)
    simp only [Record.find, first, ↓reduceIte, List.getElem_cons_succ]
    exact find_at k rest i (by simpa using lt) (fun x mem => before x (by simp [List.take_succ_cons, mem]))
      (by simpa using here)

theorem find_absent (k : Key Acct ℕ) :
    ∀ (es : List (Key Acct ℕ × Lot)), (∀ x ∈ es, x.1 ≠ k) → Record.find k es = none
  | [], _ => rfl
  | e :: rest, absent => by
    have first : e.1 ≠ k := absent e (by simp)
    simp only [Record.find, first, ↓reduceIte]
    exact find_absent k rest fun x mem => absent x (by simp [mem])

theorem find_some_mem (k : Key Acct ℕ) :
    ∀ (es : List (Key Acct ℕ × Lot)) (l : Lot), Record.find k es = some l → ∃ x ∈ es, x.1 = k
  | [], _, found => by simp [Record.find] at found
  | e :: rest, l, found => by
    by_cases here : e.1 = k
    · exact ⟨e, by simp, here⟩
    · simp only [Record.find, here, ↓reduceIte] at found
      obtain ⟨x, mem, is⟩ := find_some_mem k rest l found
      exact ⟨x, by simp [mem], is⟩

theorem find_mem (k : Key Acct ℕ) :
    ∀ (es : List (Key Acct ℕ × Lot)) (l : Lot), Record.find k es = some l → (k, l) ∈ es
  | [], _, found => by simp [Record.find] at found
  | e :: rest, l, found => by
    by_cases here : e.1 = k
    · simp only [Record.find, here, ↓reduceIte, Option.some.injEq] at found
      subst found here
      simp
    · simp only [Record.find, here, ↓reduceIte] at found
      exact List.mem_cons_of_mem _ (find_mem k rest l found)

theorem find_spec (v : alloc.vec.Vec books.Entry) (k : books.Key) (r : Record (Key Acct ℕ))
    (rep : ListRep v r) :
    books.find v k ⦃ found => found.map entry = (r.get (key k)).map fun l => (key k, l.shares, l.basis) ⦄ := by
  unfold books.find books.find_loop
  apply loop.spec_decr_nat (measure := fun i => v.length - i.val)
    (inv := fun i => i.val ≤ v.length ∧ ∀ x ∈ r.entries.take i.val, x.1 ≠ key k)
  · rintro i ⟨le, before⟩
    unfold books.find_loop.body
    dsimp only
    split
    · have lt : i.val < v.length := by scalar_tac
      have lt' : i.val < r.entries.length := length_rep rep ▸ lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨e, e_eq⟩
      have at_i := entry_rep rep i.val lt
      rw [← e_eq] at at_i
      simp only [entry, specEntry, Prod.mk.injEq] at at_i
      step with same_key_spec e.key k as ⟨same, same_eq⟩
      split
      · have here : r.entries[i.val].1 = key k := by
          rw [← at_i.1]; simpa [same_eq] using ‹same = true›
        simp only [WP.spec_ok, Option.map_some, Record.get]
        rw [find_at (key k) r.entries i.val lt' before here]
        simp [entry, at_i.1, at_i.2, here]
      · have other : r.entries[i.val].1 ≠ key k := by
          rw [← at_i.1]; simpa [same_eq] using ‹¬same = true›
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, fun x mem => ?_, by simp only [alloc.vec.Vec.length] at lt ⊢; omega⟩
        rw [i1_eq, List.take_succ_eq_append_getElem lt'] at mem
        simp only [List.mem_append, List.mem_singleton] at mem
        rcases mem with earlier | rfl
        · exact before x earlier
        · exact other
    · have all : i.val = r.entries.length := by rw [← length_rep rep]; scalar_tac
      simp only [WP.spec_ok, Option.map_none, Record.get]
      rw [find_absent (key k) r.entries fun x mem => before x (by rw [all, List.take_length]; exact mem)]
      rfl
  · simp

/-- The entries of a record with `k`'s replaced. -/
theorem set_entries (r : Record (Key Acct ℕ)) (k : Key Acct ℕ) (slot : Option Lot) :
    (r.set k slot).entries.map specEntry
      = (r.entries.filter (·.1 ≠ k)).map specEntry ++ (slot.map fun l => (k, l.shares, l.basis)).toList := by
  cases slot <;> simp [Record.set, specEntry]

theorem set_spec (v : alloc.vec.Vec books.Entry) (k : books.Key) (slot : Option books.Entry)
    (r : Record (Key Acct ℕ)) (rep : ListRep v r) (s : Option Lot)
    (same : slot.map entry = s.map fun l => (key k, l.shares, l.basis))
    (room : (r.get (key k)).isSome ∨ r.entries.length < Usize.max) :
    books.set v k slot ⦃ w => ListRep w (r.set (key k) s) ⦄ := by
  unfold books.set alloc.vec.Vec.with_capacity
  have kept_spec : books.set_loop v k (alloc.vec.Vec.new books.Entry) 0#usize
      ⦃ kept => kept.val.map entry = (r.entries.filter (·.1 ≠ key k)).map specEntry ⦄ := by
    unfold books.set_loop
    apply loop.spec_decr_nat (measure := fun (_, i) => v.length - i.val)
      (inv := fun (kept, i) => i.val ≤ v.length ∧ kept.length ≤ i.val ∧
        kept.val.map entry = ((r.entries.take i.val).filter (·.1 ≠ key k)).map specEntry)
    · rintro ⟨kept, i⟩ ⟨le, length, eq⟩
      simp only
      unfold books.set_loop.body
      dsimp only
      split
      · have lt : i.val < v.length := by scalar_tac
        have lt' : i.val < r.entries.length := length_rep rep ▸ lt
        step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨e, e_eq⟩
        have at_i := entry_rep rep i.val lt
        rw [← e_eq] at at_i
        have taken : r.entries.take (i.val + 1) = r.entries.take i.val ++ [r.entries[i.val]] :=
          List.take_succ_eq_append_getElem lt'
        step with same_key_spec e.key k as ⟨same, same_eq⟩
        simp only [entry, specEntry, Prod.mk.injEq] at at_i
        split
        · have here : r.entries[i.val].1 = key k := by
            rw [← at_i.1]; simpa [same_eq] using ‹same = true›
          step as ⟨i1, i1_eq⟩
          refine ⟨by omega, by omega, ?_, by simp only [alloc.vec.Vec.length] at lt ⊢; omega⟩
          rw [eq, i1_eq, taken, List.filter_append]
          simp [here]
        · have other : r.entries[i.val].1 ≠ key k := by
            rw [← at_i.1]; simpa [same_eq] using ‹¬same = true›
          have room : kept.val.length < Usize.max := by
            have h1 : kept.val.length ≤ i.val := by simpa [alloc.vec.Vec.length] using length
            have h2 : v.val.length ≤ Usize.max := v.property
            have h3 : i.val < v.val.length := by simpa [alloc.vec.Vec.length] using lt
            omega
          step with alloc.vec.Vec.push_spec _ _ room as ⟨kept1, kept1_eq⟩
          step as ⟨i1, i1_eq⟩
          refine ⟨by omega, by simp [alloc.vec.Vec.length, kept1_eq] at length ⊢; omega, ?_,
            by simp only [alloc.vec.Vec.length] at lt ⊢; omega⟩
          rw [kept1_eq, i1_eq, taken, List.filter_append]
          simp [other, eq, entry, specEntry, at_i.1, at_i.2]
      · have all : i.val = r.entries.length := by rw [← length_rep rep]; scalar_tac
        simp only [WP.spec_ok]
        rw [eq, all, List.take_length]
    · simp
  step with kept_spec as ⟨kept, kept_eq⟩
  have kept_length : kept.val.length = (r.entries.filter (·.1 ≠ key k)).length := by
    simpa using congrArg List.length kept_eq
  cases slot with
  | none =>
    cases s with
    | none =>
      simp only [WP.spec_ok, ListRep]
      rw [set_entries, kept_eq]
      simp
    | some _ => simp at same
  | some new =>
    cases s with
    | none => simp at same
    | some l =>
      have room' : kept.val.length < Usize.max := by
        rw [kept_length]
        rcases room with held | short
        · obtain ⟨held, found⟩ := Option.isSome_iff_exists.mp held
          have : (r.entries.filter (·.1 ≠ key k)).length < r.entries.length := by
            apply List.length_filter_lt_length_iff_exists.mpr
            obtain ⟨x, mem, is⟩ := find_some_mem (key k) r.entries held found
            exact ⟨x, mem, by simp [is]⟩
          have := length_rep rep
          have := v.property
          simp only [alloc.vec.Vec.length] at *
          omega
        · exact (List.length_filter_le _ _).trans_lt short
      step with alloc.vec.Vec.push_spec _ _ room' as ⟨w, w_eq⟩
      simp only [ListRep]
      rw [set_entries, w_eq, List.map_append, kept_eq]
      simpa using same

/-! ## Entries under pools, and under lots -/

/-- Whether a key is a pool's. -/
def isPool : Key Acct ℕ → Bool
  | .pool _ => true
  | .lot _ _ => false

theorem find_filter_of (p : Key Acct ℕ → Bool) (k : Key Acct ℕ) (l : List (Key Acct ℕ × Lot)) :
    Record.find k (l.filter (p ·.1)) = if p k then Record.find k l else none := by
  induction l with
  | nil => split <;> rfl
  | cons e rest ih =>
    by_cases kept : p e.1
    · rw [List.filter_cons_of_pos (by simpa using kept)]
      by_cases here : e.1 = k
      · subst here; simp [Record.find, kept]
      · simp only [Record.find, here, ↓reduceIte, ih]
    · rw [List.filter_cons_of_neg (by simpa using kept), ih]
      by_cases here : e.1 = k
      · subst here; simp [kept]
      · simp [Record.find, here]

/-- A record's entries under pool keys, as a record of their own. -/
def poolsOf (r : Record (Key Acct ℕ)) : Record (Key Acct ℕ) where
  entries := r.entries.filter (isPool ·.1)
  once := r.once.sublist (List.filter_sublist.map _)

theorem poolsOf_get (r : Record (Key Acct ℕ)) (k : Key Acct ℕ) :
    (poolsOf r).get k = if isPool k then r.get k else none := by
  simp only [Record.get, poolsOf]
  exact find_filter_of isPool k r.entries

theorem poolsOf_length (r : Record (Key Acct ℕ)) : (poolsOf r).entries.length ≤ r.entries.length :=
  List.length_filter_le _ _

/-- Setting an entry sets it among the entries under pools, if it is under a
pool, and leaves them as they were otherwise. -/
theorem poolsOf_set (r : Record (Key Acct ℕ)) (k : Key Acct ℕ) (s : Option Lot) :
    (poolsOf (r.set k s)).entries = if isPool k then ((poolsOf r).set k s).entries else (poolsOf r).entries := by
  simp only [poolsOf, Record.set, List.filter_append, List.filter_filter]
  split
  · rename_i pool
    congr 1
    · congr 1; funext x; exact Bool.and_comm _ _
    · cases s <;> simp [pool]
  · rename_i lot
    have : (fun x : Key Acct ℕ × Lot => isPool x.1 && decide (x.1 ≠ k)) = fun x => isPool x.1 := by
      funext x
      by_cases at_k : x.1 = k
      · subst at_k; simp [lot]
      · simp [at_k]
    rw [this]
    cases s <;> simp [lot]

/-- What a Rust record's lots hold under a lot, by its account and slot. -/
def lotIn (lots : alloc.vec.Vec (alloc.vec.Vec (Option books.Held))) (a s : ℕ) : Option (ℕ × ℕ) :=
  ((lots.val[a]?).bind fun slots => (slots.val[s]?).join).map fun h => (h.shares.val, h.cost.val)

/-- What a specification entry holds, as shares and cost. -/
def held (l : Option Lot) : Option (ℕ × ℕ) := l.map fun l => (l.shares, l.basis)

/-- What a Rust entry holds, as shares and cost. -/
def rheld (h : Option books.Held) : Option (ℕ × ℕ) := h.map fun h => (h.shares.val, h.cost.val)

/-- **When a Rust record stands for a specification record**: the same
entries under pools in the same order, and under every lot the same shares
and cost, or none. -/
def RecordRep (v : books.Record) (r : Record (Key Acct ℕ)) : Prop :=
  ListRep v.pools (poolsOf r) ∧ ∀ (a : Acct) (s : ℕ), lotIn v.lots a.val s = held (r.get (.lot a s))

/-- A record that holds nothing stands for one with no entries. -/
theorem empty_rep (r : Record (Key Acct ℕ)) (empty : r.entries = []) :
    RecordRep { lots := alloc.vec.Vec.new _, pools := alloc.vec.Vec.new _ } r := by
  refine ⟨?_, fun a s => ?_⟩
  · simp [ListRep, poolsOf, empty]
  · simp [lotIn, held, Record.get, empty, Record.find]

/-- Room for one more entry under `k`, if it is a pool's: a record with no
entry under it has fewer entries under pools than Rust can count. -/
def PoolRoom (r : Record (Key Acct ℕ)) (k : Key Acct ℕ) : Prop :=
  isPool k = true → (r.get k).isSome ∨ (poolsOf r).entries.length < Usize.max

theorem poolRoom_of (r : Record (Key Acct ℕ)) (k : Key Acct ℕ)
    (room : (r.get k).isSome ∨ r.entries.length < Usize.max) : PoolRoom r k := fun _ =>
  room.imp id fun short => (poolsOf_length r).trans_lt short

/-- A key whose account and slot, if it is a lot's, Rust can count past. -/
def KeyFits : Key Acct ℕ → Prop
  | .lot a s => a.val < Usize.max ∧ s < Usize.max
  | .pool _ => True

/-- A lot a Rust record holds an entry under is one Rust can count past. -/
theorem keyFits_of_held {v : books.Record} {r : Record (Key Acct ℕ)} (rep : RecordRep v r) (k : Key Acct ℕ)
    (some_held : (r.get k).isSome) : KeyFits k := by
  cases k with
  | pool _ => trivial
  | lot a s =>
    have at_lot := rep.2 a s
    obtain ⟨l, found⟩ := Option.isSome_iff_exists.mp some_held
    rw [found] at at_lot
    simp only [lotIn, held, Option.map_some, Option.map_eq_some_iff] at at_lot
    obtain ⟨h, inside, -⟩ := at_lot
    obtain ⟨slots, at_a, at_s⟩ := Option.bind_eq_some_iff.mp inside
    have a_lt : a.val < v.lots.val.length := (List.getElem?_eq_some_iff.mp at_a).1
    have s_lt : s < slots.val.length := by
      by_contra past
      rw [List.getElem?_eq_none (by omega)] at at_s
      simp at at_s
    have := v.lots.property
    have := slots.property
    exact ⟨by omega, by omega⟩

/-! ## Reading an entry -/

theorem get_spec (v : books.Record) (k : books.Key) (r : Record (Key Acct ℕ)) (rep : RecordRep v r) :
    books.get v k ⦃ found => rheld found = held (r.get (key k)) ⦄ := by
  unfold books.get
  cases k with
  | Lot a s =>
    simp only [key]
    have at_lot : lotIn v.lots a.val s.val = held (r.get (.lot (Acct.of a) s.val)) := rep.2 (Acct.of a) s.val
    split
    · have lt : a.val < v.lots.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨slots, slots_eq⟩
      split
      · have lt_s : s.val < slots.length := by scalar_tac
        step with alloc.vec.Vec.index_usize_spec _ _ lt_s as ⟨o, o_eq⟩
        rw [← at_lot]
        simp [lotIn, rheld, List.getElem?_eq_getElem lt, ← slots_eq, List.getElem?_eq_getElem lt_s, o_eq]
      · have past : slots.length ≤ s.val := by scalar_tac
        simp only [WP.spec_ok]
        rw [← at_lot]
        simp [lotIn, rheld, List.getElem?_eq_getElem lt, ← slots_eq, List.getElem?_eq_none (by simpa using past)]
    · have past : v.lots.length ≤ a.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [← at_lot]
      simp [lotIn, rheld, List.getElem?_eq_none (by simpa using past)]
  | Pool sec =>
    step with find_spec v.pools (.Pool sec) (poolsOf r) rep.1 as ⟨found, found_eq⟩
    rw [poolsOf_get] at found_eq
    simp only [key, isPool, ↓reduceIte] at found_eq
    cases found with
    | none =>
      have none : r.get (.pool sec.val) = none := by
        cases h : r.get (.pool sec.val) <;> simp_all
      simp [rheld, held, key, none]
    | some e =>
      cases is_held : r.get (.pool sec.val) with
      | none => rw [is_held] at found_eq; simp at found_eq
      | some l =>
        rw [is_held] at found_eq
        simp only [Option.map_some, Option.some.injEq, entry, Prod.mk.injEq] at found_eq
        simp [rheld, held, key, is_held, found_eq.2.1, found_eq.2.2]

/-- What `get` found, when the record holds an entry under the key. -/
theorem got_some {found : Option books.Held} {k : Key Acct ℕ} {r : Record (Key Acct ℕ)} {l : Lot}
    (found_eq : rheld found = held (r.get k)) (is_held : r.get k = some l) :
    ∃ h, found = some h ∧ h.shares.val = l.shares ∧ h.cost.val = l.basis := by
  rw [is_held] at found_eq
  cases found with
  | none => simp [rheld, held] at found_eq
  | some h =>
    simp only [rheld, held, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found_eq
    exact ⟨h, rfl, found_eq.1, found_eq.2⟩

theorem got_none {found : Option books.Held} {k : Key Acct ℕ} {r : Record (Key Acct ℕ)}
    (found_eq : rheld found = held (r.get k)) (is_held : r.get k = none) : found = none := by
  rw [is_held] at found_eq
  cases found with
  | none => rfl
  | some h => simp [rheld, held] at found_eq

/-! ## Replacing an entry -/

theorem join_push_none {α : Type} (l : List (Option α)) (s : ℕ) : ((l ++ [none])[s]?).join = (l[s]?).join := by
  by_cases lt : s < l.length
  · rw [List.getElem?_append_left lt]
  · rw [List.getElem?_eq_none (l := l) (by omega)]
    rcases Nat.lt_or_ge s (l.length + 1) with h | h
    · have : s = l.length := by omega
      subst this; simp
    · rw [List.getElem?_eq_none (by simp; omega)]

theorem lotIn_set_set (lots : alloc.vec.Vec (alloc.vec.Vec (Option books.Held))) (a s : Usize)
    (lt : a.val < lots.length) (lt_s : s.val < (lots.val[a.val]'lt).length) (x : Option books.Held) (a' s' : ℕ) :
    lotIn (lots.set a ((lots.val[a.val]'lt).set s x)) a' s' =
      if a' = a.val ∧ s' = s.val then rheld x else lotIn lots a' s' := by
  simp only [lotIn, alloc.vec.Vec.set_val_eq, rheld]
  by_cases at_a : a' = a.val
  · subst at_a
    rw [List.getElem?_set_self (by simpa using lt), List.getElem?_eq_getElem lt]
    simp only [Option.bind_some, alloc.vec.Vec.set_val_eq]
    by_cases at_s : s' = s.val
    · subst at_s; rw [List.getElem?_set_self (by simpa using lt_s)]; simp
    · rw [List.getElem?_set_ne (Ne.symm at_s)]; simp [at_s]
  · rw [List.getElem?_set_ne (Ne.symm at_a)]; simp [at_a]

/-- Pushing nothing on the end changes what no lot holds. -/
theorem lotIn_push_outer (lots w : alloc.vec.Vec (alloc.vec.Vec (Option books.Held)))
    (pushed : w.val = lots.val ++ [alloc.vec.Vec.new _]) (a s : ℕ) : lotIn w a s = lotIn lots a s := by
  simp only [lotIn, pushed]
  by_cases lt : a < lots.val.length
  · rw [List.getElem?_append_left lt]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (show lots.val.length ≤ a by omega)]
    rcases Nat.eq_zero_or_pos (a - lots.val.length) with z | p
    · simp [z]
    · rw [List.getElem?_eq_none (by simp; omega)]

theorem lotIn_set (lots : alloc.vec.Vec (alloc.vec.Vec (Option books.Held))) (i : Usize)
    (lt : i.val < lots.length) (slots : alloc.vec.Vec (Option books.Held)) (a s : ℕ) :
    lotIn (lots.set i slots) a s =
      if a = i.val then rheld (slots.val[s]?).join else lotIn lots a s := by
  simp only [lotIn, alloc.vec.Vec.set_val_eq, rheld]
  split
  · rename_i at_i; subst at_i
    rw [List.getElem?_set_self (by simpa using lt)]
    simp
  · rename_i other
    rw [List.getElem?_set_ne (Ne.symm other)]

theorem replace_loop0_spec (v : books.Record) (a : Usize) (fits : a.val < Usize.max) :
    books.replace_loop0 v a ⦃ lots pools => pools = v.pools ∧ a.val < lots.length ∧
      ∀ a' s', lotIn lots a' s' = lotIn v.lots a' s' ⦄ := by
  unfold books.replace_loop0
  apply loop.spec_decr_nat (measure := fun (x : books.Record) => a.val + 1 - x.lots.length)
    (inv := fun x => x.pools = v.pools ∧ ∀ a' s', lotIn x.lots a' s' = lotIn v.lots a' s')
  · rintro x ⟨pools, same⟩
    unfold books.replace_loop0.body
    dsimp only
    split
    · rename_i short
      have room : x.lots.val.length < Usize.max := by simp only [alloc.vec.Vec.len] at short; scalar_tac
      step with alloc.vec.Vec.push_spec _ _ room as ⟨w, w_eq⟩
      refine ⟨pools, fun a' s' => by rw [lotIn_push_outer _ _ w_eq, same], ?_⟩
      simp only [alloc.vec.Vec.len] at short
      simp only [alloc.vec.Vec.length, w_eq, List.length_append, List.length_singleton]
      scalar_tac
    · rename_i enough
      simp only [WP.spec_ok]
      exact ⟨pools, by simp only [alloc.vec.Vec.len] at enough; scalar_tac, same⟩
  · exact ⟨rfl, fun _ _ => rfl⟩

theorem replace_loop1_spec (lots : alloc.vec.Vec (alloc.vec.Vec (Option books.Held))) (a s : Usize)
    (lt : a.val < lots.length) (fits : s.val < Usize.max) :
    books.replace_loop1 lots a s ⦃ w => ∃ lt' : a.val < w.length, s.val < (w.val[a.val]'lt').length ∧
      ∀ a' s', lotIn w a' s' = lotIn lots a' s' ⦄ := by
  unfold books.replace_loop1
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec (alloc.vec.Vec (Option books.Held))) =>
      s.val + 1 - ((x.val[a.val]?).map (·.length)).getD 0)
    (inv := fun x => a.val < x.length ∧ ∀ a' s', lotIn x a' s' = lotIn lots a' s')
  · rintro x ⟨lt_x, same⟩
    unfold books.replace_loop1.body
    step with alloc.vec.Vec.index_usize_spec _ _ lt_x as ⟨slots, slots_eq⟩
    split
    · rename_i short
      step with alloc.vec.Vec.index_mut_usize_spec _ _ lt_x as ⟨slots', back, slots'_eq, back_eq⟩
      subst slots'_eq back_eq
      have room : (x.val[a.val]).val.length < Usize.max := by
        simp only [alloc.vec.Vec.len, slots_eq] at short; scalar_tac
      step with alloc.vec.Vec.push_spec _ _ room as ⟨w, w_eq⟩
      refine ⟨by simpa using lt_x, fun a' s' => ?_, ?_⟩
      · rw [lotIn_set x a lt_x w a' s', ← same]
        split
        · rename_i at_a; subst at_a
          simp only [lotIn, rheld, List.getElem?_eq_getElem lt_x, Option.bind_some, w_eq, join_push_none]
        · rfl
      · simp only [alloc.vec.Vec.set_val_eq]
        rw [List.getElem?_set_self (by simpa using lt_x), List.getElem?_eq_getElem lt_x]
        simp only [Option.map_some, Option.getD_some, alloc.vec.Vec.length, w_eq, List.length_append,
          List.length_singleton]
        simp only [alloc.vec.Vec.len, slots_eq] at short
        scalar_tac
    · rename_i enough
      simp only [WP.spec_ok]
      refine ⟨lt_x, ?_, same⟩
      simp only [alloc.vec.Vec.len, slots_eq] at enough
      scalar_tac
  · exact ⟨lt, fun _ _ => rfl⟩

theorem replace_spec (v : books.Record) (k : books.Key) (slot : Option books.Held) (r : Record (Key Acct ℕ))
    (rep : RecordRep v r) (s : Option Lot) (same : rheld slot = held s)
    (room : PoolRoom r (key k)) (fits : KeyFits (key k)) :
    books.replace v k slot ⦃ w => RecordRep w (r.set (key k) s) ⦄ := by
  unfold books.replace
  cases k with
  | Lot a s' =>
    simp only [key, KeyFits] at room fits ⊢
    step with replace_loop0_spec v a fits.1 as ⟨lots, pools, pools_eq, lt, lots_same⟩
    step with replace_loop1_spec lots a s' lt fits.2 as ⟨lots', lt', lt_s, lots'_same⟩
    step with alloc.vec.Vec.index_mut_usize_spec _ _ lt' as ⟨slots, back, slots_eq, back_eq⟩
    subst slots_eq back_eq
    step with alloc.vec.Vec.index_mut_usize_spec _ _ lt_s as ⟨_, back1, _, back1_eq⟩
    subst back1_eq
    refine ⟨?_, fun a'' s'' => ?_⟩
    · have : (poolsOf (r.set (.lot (Acct.of a) s'.val) s)).entries = (poolsOf r).entries := by
        rw [poolsOf_set]; simp [isPool]
      unfold ListRep; rw [this, pools_eq]; exact rep.1
    · rw [lotIn_set_set lots' a s' lt' lt_s, Record.get_set]
      by_cases here : a''.val = a.val ∧ s'' = s'.val
      · obtain ⟨h1, h2⟩ := here
        have a''_eq : a'' = Acct.of a := Fin.ext h1
        subst a''_eq h2
        have : (Acct.of a).val = a.val := rfl
        simpa [this] using same
      · have : ¬ (Key.lot a'' s'' : Key Acct ℕ) = .lot (Acct.of a) s'.val := by
          intro e; cases e; exact here ⟨rfl, rfl⟩
        simp only [here, this, ↓reduceIte]; rw [lots'_same, lots_same]; exact rep.2 a'' s''
  | Pool sec =>
    have pool_room : ((poolsOf r).get (key (.Pool sec))).isSome ∨ (poolsOf r).entries.length < Usize.max := by
      rw [poolsOf_get]
      simp only [key, isPool, ↓reduceIte]
      exact room rfl
    have rest : ∀ e : Option books.Entry, e.map entry = s.map (fun l => (key (.Pool sec), l.shares, l.basis)) →
        books.set v.pools (.Pool sec) e ⦃ w => RecordRep { v with pools := w } (r.set (key (.Pool sec)) s) ⦄ := by
      intro e e_eq
      step with set_spec v.pools (.Pool sec) e (poolsOf r) rep.1 s e_eq pool_room as ⟨w, w_rep⟩
      refine ⟨?_, fun a s'' => ?_⟩
      · unfold ListRep
        rw [poolsOf_set]
        simp only [key, isPool, ↓reduceIte]
        exact w_rep
      · rw [Record.get_set]
        have : ¬ ((Key.lot a s'' : Key Acct ℕ) = key (.Pool sec)) := by simp [key]
        simp only [this, ↓reduceIte]
        exact rep.2 a s''
    cases slot with
    | none =>
      cases s with
      | some _ => simp [rheld, held] at same
      | none =>
        simp only
        step with rest none rfl as ⟨w, w_rep⟩
        exact w_rep
    | some h =>
      cases s with
      | none => simp [rheld, held] at same
      | some l =>
        simp only [rheld, held, Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
        simp only
        step with rest (some { key := .Pool sec, shares := h.shares, cost := h.cost })
          (by simp [entry, same.1, same.2]) as ⟨w, w_rep⟩
        exact w_rep

/-! ## Taking shares out, and putting them in -/

/-- What a Rust take reports stands for what the specification's does: the
same refusal, leaving the record as it was, or a record standing for the
specification's and the same cost. -/
def TakeRel (v : books.Record) : Option U64 × books.Record → Option (Record (Key Acct ℕ) × ℕ) → Prop
  | (some c, w), some (r', c') => RecordRep w r' ∧ c.val = c'
  | (none, w), none => w = v
  | _, _ => False

theorem take_spec (v : books.Record) (k : books.Key) (shares : U64) (r : Record (Key Acct ℕ))
    (rep : RecordRep v r) :
    books.take v k shares ⦃ res w => TakeRel v (res, w) (r.take (key k) shares.val) ⦄ := by
  unfold books.take
  step with get_spec v k r rep as ⟨found, found_eq⟩
  cases is_held : r.get (key k) with
  | none =>
    have := got_none found_eq is_held
    subst this
    simp [Record.take, is_held, TakeRel]
  | some held =>
    obtain ⟨e, rfl, same_shares, same_cost⟩ := got_some found_eq is_held
    have fits := keyFits_of_held rep (key k) (by simp [is_held])
    simp only
    by_cases some_shares : 0 < shares.val
    · have : 0#u64 < shares := by scalar_tac
      simp only [this, ↓reduceIte]
      by_cases enough : shares.val ≤ held.shares
      · have : shares ≤ e.shares := by scalar_tac
        simp only [this, ↓reduceIte]
        step with portion_spec e.cost shares e.shares (by rw [same_shares]; exact held.held) (by omega)
          as ⟨cost, cost_eq⟩
        have cost_is : cost.val = held.basisOf shares.val := by
          rw [cost_eq, same_cost, same_shares, Lot.basisOf]
        have cost_le : cost.val ≤ e.cost.val := by
          rw [cost_is, same_cost]; exact held.basisOf_le shares.val enough
        have left_spec : (if shares < e.shares then do
              let i ← e.shares - shares
              let i1 ← e.cost - cost
              Result.ok (some ({ shares := i, cost := i1 } : books.Held))
            else Result.ok none)
            ⦃ left => rheld left = RustBooks.held (held.less shares.val) ⦄ := by
          by_cases some_left : shares.val < held.shares
          · have : shares < e.shares := by scalar_tac
            simp only [this, ↓reduceIte]
            step as ⟨i, i_eq⟩
            step as ⟨i1, i1_eq⟩
            simp [Lot.less, some_left, rheld, RustBooks.held, i_eq, i1_eq, same_shares, same_cost, cost_is]
          · have : ¬ shares < e.shares := by scalar_tac
            simp [this, Lot.less, some_left, rheld, RustBooks.held]
        step with left_spec as ⟨left, left_eq⟩
        step with replace_spec v k left r rep (held.less shares.val) left_eq (fun _ => .inl (by simp [is_held])) fits
          as ⟨w, w_rep⟩
        simp [Record.take, is_held, some_shares, enough, TakeRel, w_rep, cost_is]
      · have : ¬ shares ≤ e.shares := by scalar_tac
        simp [this, Record.take, is_held, enough, TakeRel]
    · have : ¬ 0#u64 < shares := by scalar_tac
      simp [this, Record.take, is_held, some_shares, TakeRel]

theorem put_spec (v : books.Record) (k : books.Key) (shares cost : U64) (r : Record (Key Acct ℕ))
    (rep : RecordRep v r) (pos : 0 < shares.val)
    (fits : sharesIn (r.get (key k)) + shares.val ≤ U64.max ∧ basisIn (r.get (key k)) + cost.val ≤ U64.max)
    (room : PoolRoom r (key k)) (key_fits : KeyFits (key k)) :
    books.put v k shares cost ⦃ w => RecordRep w (r.put (key k) ⟨shares.val, cost.val, pos⟩) ⦄ := by
  unfold books.put
  step with get_spec v k r rep as ⟨found, found_eq⟩
  cases is_held : r.get (key k) with
  | none =>
    have := got_none found_eq is_held
    subst this
    simp only
    step with replace_spec v k (some { shares := shares, cost := cost }) r rep
      (some ⟨shares.val, cost.val, pos⟩) (by simp [rheld, held]) room key_fits as ⟨w, w_rep⟩
    simpa [Record.put, is_held] using w_rep
  | some held =>
    obtain ⟨e, rfl, same_shares, same_cost⟩ := got_some found_eq is_held
    simp only [is_held, sharesIn, basisIn, Option.elim_some] at fits
    simp only
    step as ⟨i, i_eq⟩
    step as ⟨i1, i1_eq⟩
    step with replace_spec v k (some { shares := i, cost := i1 }) r rep
      (some (held.add ⟨shares.val, cost.val, pos⟩))
      (by simp [rheld, RustBooks.held, Lot.add, i_eq, i1_eq, same_shares, same_cost]) room key_fits as ⟨w, w_rep⟩
    simpa [Record.put, is_held] using w_rep

/-- Every entry of a record Rust holds fits in a `u64`. -/
theorem get_fits {v : books.Record} {r : Record (Key Acct ℕ)} (rep : RecordRep v r) (k : Key Acct ℕ)
    (l : Lot) (found : r.get k = some l) : l.shares ≤ U64.max ∧ l.basis ≤ U64.max := by
  cases k with
  | lot a s =>
    have at_lot := rep.2 a s
    rw [found] at at_lot
    simp only [lotIn, held, Option.map_some, Option.map_eq_some_iff, Prod.mk.injEq] at at_lot
    obtain ⟨h, -, e1, e2⟩ := at_lot
    rw [← e1, ← e2]
    exact ⟨by scalar_tac, by scalar_tac⟩
  | pool sec =>
    have pooled : (poolsOf r).get (.pool sec) = some l := by rw [poolsOf_get]; simpa [isPool] using found
    have mem : specEntry (.pool sec, l) ∈ v.pools.val.map entry := by
      rw [rep.1]; exact List.mem_map_of_mem (find_mem _ _ l pooled)
    obtain ⟨e, -, is⟩ := List.mem_map.mp mem
    simp only [entry, specEntry, Prod.mk.injEq] at is
    rw [← is.2.1, ← is.2.2]
    exact ⟨by scalar_tac, by scalar_tac⟩

end Merrillfront.RustBooks
