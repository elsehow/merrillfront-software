module

public import Merrillfront.Simulator.Ledger.LotsDeath

/-!
# What `Books.pass` does to the records

The facts the walk over a death's lots needs of the specification: one sole successor takes the
whole of what passes; the heir holds a positive entry under the passed block's key afterwards; the
two owners' shares and cost under that key add up as before; every other key is as it was.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

variable {W : Type}

/-- Dividing among one owner gives that owner everything. -/
theorem divide_single (o : Ownership ℕ) (h x : ℕ) (e : o.owners = [(h, x)]) (amount : ℕ) :
    o.divide amount = [(h, amount)] := by
  obtain ⟨h1, -, h3⟩ := o.divide_whole amount
  have hm : o.members = [h] := by simp [Ownership.members, e]
  rw [hm] at h1
  rcases hL : o.divide amount with _ | ⟨⟨a, y⟩, rest⟩
  · simp [hL] at h1
  · rw [hL] at h1 h3
    cases rest with
    | nil => simp at h1 h3; simp [h1, h3]
    | cons r rest' => simp at h1

theorem partOf_single (o : Ownership ℕ) (h x : ℕ) (e : o.owners = [(h, x)]) (amount : ℕ) :
    o.partOf amount h = amount := by
  simp [Ownership.partOf, divide_single o h x e, Ownership.amountOf]

theorem sole_owners (heir : ℕ) : (sole heir).owners = [(heir, 1)] := rfl

/-- The one successor takes the dead owner's whole cost. -/
theorem passCost_sole (heir w c : ℕ) (pos : 0 < w) :
    ((sole heir).apportion w pos).partOf c heir = c := by
  refine partOf_single _ heir w ?_ c
  simp [Ownership.apportion, divide_single (sole heir) heir 1 (sole_owners heir)]

/-- With only two people, the weights of the two are the whole. -/
theorem total_two (o : Ownership ℕ) (hlt : ∀ x ∈ o.owners, x.1 < 2) :
    o.total = o.weightOf 0 + o.weightOf 1 := by
  have h0 := Ownership.sum_filter_ne 0 o.owners
  have h1 := Ownership.sum_filter_ne 1 (o.owners.filter fun entry => entry.1 ≠ 0)
  have empty : (o.owners.filter fun entry => entry.1 ≠ 0).filter (fun entry => entry.1 ≠ 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x mx
    obtain ⟨m0, n0⟩ := List.mem_filter.mp mx
    have lt := hlt x m0
    have n0' : x.1 ≠ 0 := by simpa using n0
    simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
    omega
  rw [empty] at h1
  have e := Ownership.amountOf_filter_ne 0 1 (by omega) o.owners
  simp only [List.map_nil, List.sum_nil, zero_add] at h1
  simp only [Ownership.total, Ownership.weightOf]
  rw [e] at h1
  omega

/-- **After a pass the heir holds some of the block.** The heir holds what they held and what the
dead owner held, and the block has some weight, held by the two. -/
theorem heir_weight_pos (held : Block ℕ ℕ) (died heir : ℕ) (hd : died < 2) (hh : heir < 2) (ne : heir ≠ died)
    (owned : ∀ x ∈ held.owners.owners, x.1 < 2) :
    0 < (held.pass died (sole heir)).owners.weightOf heir := by
  have w := Ownership.weightOf_passShares held.owners died (sole heir) heir
  have p := partOf_single (sole heir) heir 1 (sole_owners heir) (held.owners.weightOf died)
  have tot := total_two held.owners owned
  have pos := held.owners.someWeight
  simp only [Ownership.total, Ownership.weightOf] at tot pos
  show 0 < (held.owners.passShares died (sole heir)).weightOf heir
  simp only [w, p, ne, ↓reduceIte]
  simp only [Ownership.weightOf] at *
  have : (died = 0 ∧ heir = 1) ∨ (died = 1 ∧ heir = 0) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem partOf_sole_ne (heir w m : ℕ) (ne : m ≠ heir) : (sole heir).partOf w m = 0 := by
  simp [Ownership.partOf, divide_single (sole heir) heir 1 (sole_owners heir) w, Ownership.amountOf, Ne.symm ne]

theorem leaveOne_zero (f : ℕ → Record (Key Acct ℕ)) (p : ℕ) (k : Key Acct ℕ) :
    leaveOne f p k 0 = (f p, 0) := by
  have : ((f p).take k 0).isSome = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := (Record.take_isSome (f p) k 0).mp (by simpa using h)
    omega
  simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
  simp [leaveOne, this]

theorem enter_zero (records : ℕ → Record (Key Acct ℕ)) (key : Key Acct ℕ) (count : ℕ → ℕ)
    (cost : ℕ → ℕ) (m : ℕ) (zero : count m = 0) :
    (if pos : 0 < count m then (records m).put key ⟨count m, cost m, pos⟩ else records m) = records m := by
  simp [zero]

theorem set_length_le (r : Record (Key Acct ℕ)) (key : Key Acct ℕ) (slot : Option Lot) :
    (r.set key slot).entries.length ≤ r.entries.length + 1 := by
  simp only [Record.set, List.length_append]
  exact Nat.add_le_add (List.length_filter_le _ _) (by cases slot <;> simp)

/-- **What a pass does to the records.** Under the passed block's key the heir's and the dead
owner's shares and cost together are what they were; under every other key, and for every other
person, nothing changes; a record gains at most one entry. -/
theorem pass_records (b : RustSpecBooks 2 W) (a : Acct) (slot died heir : ℕ) (hne : heir ≠ died)
    (held : Block ℕ ℕ) (found : (b.holdings.lots a)[slot]? = some (some held)) (j : Fin 2) :
    let b' := (b.pass a slot died (sole heir) (fun _ => none)).1
    (∀ m key', key' ≠ b.keyOf a slot held.security j → (b'.records j m).get key' = (b.records j m).get key') ∧
    (∀ m, m ≠ heir → m ≠ died → (b'.records j m).get (b.keyOf a slot held.security j) =
      (b.records j m).get (b.keyOf a slot held.security j)) ∧
    sharesIn ((b'.records j heir).get (b.keyOf a slot held.security j)) +
        sharesIn ((b'.records j died).get (b.keyOf a slot held.security j)) =
      sharesIn ((b.records j heir).get (b.keyOf a slot held.security j)) +
        sharesIn ((b.records j died).get (b.keyOf a slot held.security j)) ∧
    basisIn ((b'.records j heir).get (b.keyOf a slot held.security j)) +
        basisIn ((b'.records j died).get (b.keyOf a slot held.security j)) =
      basisIn ((b.records j heir).get (b.keyOf a slot held.security j)) +
        basisIn ((b.records j died).get (b.keyOf a slot held.security j)) ∧
    (∀ m, (b'.records j m).entries.length ≤ (b.records j m).entries.length + 1) := by
  intro b'
  obtain ⟨-, -, hrec⟩ := pass_fields b a slot died (sole heir) (fun _ => none) held found
  have rec' : ∀ m, b'.records j m = Books.enter
      (fun j m => (leaveOne (b.records j) m (b.keyOf a slot held.security j)
        (Books.dying died (held.owners.weightOf died) m)).1)
      (b.keyOf a slot held.security) ((sole heir).partOf (held.owners.weightOf died))
      (Books.passCost (sole heir) (held.owners.weightOf died) fun j =>
        Valued.carry none (held.owners.weightOf died) (leaveOne (b.records j) died
          (b.keyOf a slot held.security j) (Books.dying died (held.owners.weightOf died) died)).2) j m := by
    intro m; rw [show b' = _ from rfl, hrec]
  by_cases w0 : held.owners.weightOf died = 0
  · have same : ∀ m, b'.records j m = b.records j m := by
      intro m
      rw [rec' m]
      simp only [Books.enter, w0]
      have hp : (sole heir).partOf 0 m = 0 := by
        by_cases e : m = heir
        · subst e; exact partOf_single _ m 1 (sole_owners m) 0
        · exact partOf_sole_ne heir 0 m e
      simp only [hp, lt_irrefl, ↓reduceDIte, Books.dying, leaveOne_zero, ite_self]
    refine ⟨fun m k _ => by rw [same], fun m _ _ => by rw [same], by rw [same, same], by rw [same, same],
      fun m => by rw [same]; omega⟩
  · have wpos : 0 < held.owners.weightOf died := Nat.pos_of_ne_zero w0
    have enough := b.block_le a slot held found j died
    have some_take : ((b.records j died).take (b.keyOf a slot held.security j) (held.owners.weightOf died)).isSome :=
      (Record.take_isSome _ _ _).mpr ⟨wpos, by simpa [Books.dying] using enough⟩
    obtain ⟨⟨after, c⟩, ht⟩ := Option.isSome_iff_exists.mp some_take
    obtain ⟨hd, hdfound, -, hdenough, hcost, hafter⟩ := Record.take_accepted _ _ _ _ _ ht
    have lo : leaveOne (b.records j) died (b.keyOf a slot held.security j) (held.owners.weightOf died) = (after, c) := by
      simp [leaveOne, ht]
    have lo' : ∀ m, m ≠ died →
        (leaveOne (b.records j) m (b.keyOf a slot held.security j) (Books.dying died (held.owners.weightOf died) m)).1
          = b.records j m := by
      intro m ne
      simp [Books.dying, ne, leaveOne_zero]
    have rec2 : ∀ m, b'.records j m = if m = heir then (b.records j heir).put (b.keyOf a slot held.security j) ⟨held.owners.weightOf died, c, wpos⟩
        else (if m = died then after else b.records j m) := by
      intro m
      rw [rec' m]
      simp only [Books.enter]
      by_cases e : m = heir
      · subst e
        have hp : (sole m).partOf (held.owners.weightOf died) m = held.owners.weightOf died :=
          partOf_single _ m 1 (sole_owners m) _
        have hne' : m ≠ died := hne
        have dd : Books.dying died (held.owners.weightOf died) died = held.owners.weightOf died := by
          simp [Books.dying]
        simp only [hp, wpos, ↓reduceDIte, ite_true, Books.passCost, dd, lo, Valued.carry]
        rw [lo' m hne', passCost_sole m _ _ wpos]
      · have hp : (sole heir).partOf (held.owners.weightOf died) m = 0 := partOf_sole_ne heir _ m e
        simp only [hp, lt_irrefl, ↓reduceDIte, e, ite_false]
        by_cases md : m = died
        · subst md; simp [Books.dying, lo]
        · simp [lo' m md, md]
    set K := b.keyOf a slot held.security j with hK
    have hKd : (b.records j died).get K = some hd := hdfound
    have putget : ∀ (r : Record (Key Acct ℕ)) (lot : Lot), (r.put K lot).get K =
        some ((r.get K).elim lot (·.add lot)) := by
      intro r lot; simp [Record.put, Record.get_set]
    have hh : (b'.records j heir).get K = some (((b.records j heir).get K).elim ⟨held.owners.weightOf died, c, wpos⟩
          (·.add ⟨held.owners.weightOf died, c, wpos⟩)) := by rw [rec2 heir]; simp [putget]
    have hdd : (b'.records j died).get K = hd.less (held.owners.weightOf died) := by
      rw [rec2 died]; simp [Ne.symm hne, hafter, Record.get_set]
    refine ⟨fun m key' hk => ?_, fun m h1 h2 => ?_, ?_, ?_, fun m => ?_⟩
    · rw [rec2 m]
      by_cases e : m = heir
      · subst e; simp [Record.put, Record.get_set, hk]
      · by_cases md : m = died
        · subst md; simp [e, hafter, Record.get_set, hk]
        · simp [e, md]
    · rw [rec2 m]; simp [h1, h2]
    · rw [hh, hdd, hKd]
      have := Lot.shares_less hd _ hdenough
      cases hg : (b.records j heir).get K <;> simp [sharesIn, Lot.add] at this ⊢ <;> omega
    · rw [hh, hdd, hKd]
      have := Lot.basis_less hd _ hdenough
      cases hg : (b.records j heir).get K <;> simp [basisIn, Lot.add] at this ⊢ <;> omega
    · rw [rec2 m]
      by_cases e : m = heir
      · subst e; simpa [Record.put] using set_length_le _ _ _
      · by_cases md : m = died
        · subst md; simpa [e, hafter] using set_length_le _ _ _
        · simp [e, md]

/-- **After a pass the heir's entry under the lot's key is not empty.** -/
theorem heir_entry_pos (b : RustSpecBooks 2 W) (a : Acct) (slot died heir : ℕ) (hd : died < 2) (hh : heir < 2)
    (hne : heir ≠ died) (held : Block ℕ ℕ) (found : (b.holdings.lots a)[slot]? = some (some held))
    (owned : ∀ x ∈ held.owners.owners, x.1 < 2) (j : Fin 2) :
    0 < sharesIn (((b.pass a slot died (sole heir) (fun _ => none)).1.records j heir).get
      (b.keyOf a slot held.security j)) := by
  obtain ⟨-, hwrap, -, hpools, -, -⟩ := pass_frame b a slot died (sole heir) (fun _ => none)
  have found' : ((b.pass a slot died (sole heir) (fun _ => none)).1.holdings.lots a)[slot]? =
      some (some (held.pass died (sole heir))) := by
    obtain ⟨hh, -, -⟩ := pass_fields b a slot died (sole heir) (fun _ => none) held found
    have lt := (List.getElem?_eq_some_iff.mp found).1
    rw [hh]
    simp [Holdings.passBlock, found, List.getElem?_set_self lt]
  have le := (b.pass a slot died (sole heir) (fun _ => none)).1.block_le a slot _ found' j heir
  have pos := heir_weight_pos held died heir hd hh hne owned
  have key : (b.pass a slot died (sole heir) (fun _ => none)).1.keyOf a slot held.security j =
      b.keyOf a slot held.security j := by
    simp only [Books.keyOf, hwrap, hpools]
  simp only [Block.pass] at le pos
  rw [key] at le
  simp only [Record.sharesAt] at le
  omega

/-! ## Where an entry of a record comes from -/

theorem slotsSum_pos_exists (f : ℕ → Block ℕ ℕ → ℕ) :
    ∀ (first : ℕ) (slots : List (Option (Block ℕ ℕ))), 0 < Holdings.slotsSum f first slots →
      ∃ i blk, slots[i]? = some (some blk) ∧ 0 < f (first + i) blk
  | _, [], h => by simp [Holdings.slotsSum] at h
  | first, slot :: rest, h => by
    cases slot with
    | none =>
      simp only [Holdings.slotsSum, Option.elim_none, zero_add] at h
      obtain ⟨i, blk, hf, hp⟩ := slotsSum_pos_exists f (first + 1) rest h
      exact ⟨i + 1, blk, by simpa using hf, by rw [show first + (i + 1) = first + 1 + i by omega]; exact hp⟩
    | some b =>
      simp only [Holdings.slotsSum, Option.elim_some] at h
      by_cases hb : 0 < f first b
      · exact ⟨0, b, rfl, by simpa using hb⟩
      · have : Holdings.slotsSum f (first + 1) rest > 0 := by omega
        obtain ⟨i, blk, hf, hp⟩ := slotsSum_pos_exists f (first + 1) rest this
        exact ⟨i + 1, blk, by simpa using hf, by rw [show first + (i + 1) = first + 1 + i by omega]; exact hp⟩

/-- **An entry of a record is some block's.** If a member holds shares under a key, some block
that falls under the key has some of them. -/
theorem entry_block (b : RustSpecBooks 2 W) (j : Fin 2) (m : ℕ) (k : Key Acct ℕ) (lot : Lot)
    (h : (b.records j m).get k = some lot) :
    ∃ (a : Acct) (s : ℕ) (blk : Block ℕ ℕ), (b.holdings.lots a)[s]? = some (some blk) ∧
      Key.of (b.pools j) b.holdings.wrapper a s blk.security = k ∧ 0 < blk.owners.weightOf m := by
  have ag := b.agrees j m k
  have pos : 0 < (b.records j m).sharesAt k := by simp [Record.sharesAt, h, sharesIn, lot.held]
  rw [ag] at pos
  simp only [Holdings.sharesUnder, Holdings.sum] at pos
  have : ∃ a : Acct, 0 < Holdings.slotsSum (Holdings.under (b.pools j) b.holdings.wrapper m k a) 0 (b.holdings.lots a) := by
    by_contra hn
    simp only [not_exists, not_lt] at hn
    have : ∑ a, Holdings.slotsSum (Holdings.under (b.pools j) b.holdings.wrapper m k a) 0 (b.holdings.lots a) = 0 :=
      Finset.sum_eq_zero fun a _ => Nat.le_zero.mp (hn a)
    omega
  obtain ⟨a, ha⟩ := this
  obtain ⟨i, blk, hf, hp⟩ := slotsSum_pos_exists _ 0 _ ha
  simp only [Nat.zero_add, Holdings.under_eq] at hp
  split at hp
  · rename_i e; exact ⟨a, i, blk, hf, e, hp⟩
  · omega

/-- The passed block sits where the block was. -/
theorem pass_found (b : RustSpecBooks 2 W) (a : Acct) (s died : ℕ) (heirs : Ownership ℕ)
    (valued : Fin 2 → Option Valued) (held : Block ℕ ℕ) (found : (b.holdings.lots a)[s]? = some (some held)) :
    ((b.pass a s died heirs valued).1.holdings.lots a)[s]? = some (some (held.pass died heirs)) := by
  obtain ⟨hh, -, -⟩ := pass_fields b a s died heirs valued held found
  have lt := (List.getElem?_eq_some_iff.mp found).1
  rw [hh]
  simp [Holdings.passBlock, found, List.getElem?_set_self lt]

/-- A passed block has none of the dead owner's shares. -/
theorem weight_pass_died (held : Block ℕ ℕ) (died heir : ℕ) (hne : heir ≠ died) :
    (held.pass died (sole heir)).owners.weightOf died = 0 := by
  show (held.owners.passShares died (sole heir)).weightOf died = 0
  rw [Ownership.weightOf_passShares]
  simp [partOf_sole_ne heir _ died (Ne.symm hne)]

/-- **After a pass the dead owner holds nothing under the lot's own key.** -/
theorem pass_died_gone (b : RustSpecBooks 2 W) (a : Acct) (s died heir : ℕ) (hne : heir ≠ died)
    (held : Block ℕ ℕ) (found : (b.holdings.lots a)[s]? = some (some held)) :
    ((b.pass a s died (sole heir) (fun _ => none)).1.records 0 died).get (.lot a s) = none := by
  cases h : ((b.pass a s died (sole heir) (fun _ => none)).1.records 0 died).get (.lot a s) with
  | none => rfl
  | some lot =>
    exfalso
    obtain ⟨a', s', blk', hf, hk, hw⟩ := entry_block _ 0 died _ lot h
    have same : a' = a ∧ s' = s := by
      unfold Key.of at hk
      split at hk
      · cases hk
      · injection hk with h1 h2
        exact ⟨h1, h2⟩
    obtain ⟨rfl, rfl⟩ := same
    rw [pass_found b a' s' died (sole heir) (fun _ => none) held found] at hf
    cases hf
    have := weight_pass_died held died heir hne
    omega

/-- A person none of the blocks name holds nothing. -/
theorem entry_small (raw : books.Books) (b : RustSpecBooks 2 W) (ok : ShardOk raw b) (j : Fin 2) (m : ℕ)
    (big : 2 ≤ m) (k : Key Acct ℕ) : (b.records j m).get k = none := by
  cases h : (b.records j m).get k with
  | none => rfl
  | some lot =>
    exfalso
    obtain ⟨a, s, blk, hf, -, hw⟩ := entry_block b j m k lot h
    have small : a.val < 3 := by
      by_contra nl
      have := ok.represents.1 a (by have o := ok.opened; simp at o ⊢; omega)
      rw [this.2] at hf
      simp at hf
    have mem := ok.blockOwned a small s blk hf
    by_cases inl : m ∈ blk.owners.owners.map (·.1)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp inl
      have := mem x hx; omega
    · have := Ownership.amountOf_eq_zero m blk.owners.owners inl
      simp only [Ownership.weightOf] at hw
      omega

theorem record_find_of_mem (k : Key Acct ℕ) (lot : Lot) :
    ∀ l : List (Key Acct ℕ × Lot), (l.map (·.1)).Nodup → (k, lot) ∈ l → Record.find k l = some lot
  | [], _, h => by simp at h
  | (k0, l0) :: rest, nd, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [Record.find]
    · have ne : k0 ≠ k := fun e => nd.1 ⟨(k, lot), h, e.symm⟩
      simp [Record.find, ne, record_find_of_mem k lot rest nd.2 h]

/-- **A record has no more entries than its books have slots.** -/
theorem entries_le_slots (b : RustSpecBooks 2 W) (j : Fin 2) (m : ℕ) :
    (b.records j m).entries.length ≤ ∑ a, (b.holdings.lots a).length := by
  classical
  let keyAt : (Σ _ : Acct, ℕ) → Option (Key Acct ℕ) := fun p =>
    match (b.holdings.lots p.1)[p.2]? with
    | some (some blk) => some (Key.of (b.pools j) b.holdings.wrapper p.1 p.2 blk.security)
    | _ => none
  let S : Finset (Σ _ : Acct, ℕ) := Finset.univ.sigma fun a => Finset.range (b.holdings.lots a).length
  have hS : S.card = ∑ a, (b.holdings.lots a).length := by simp [S, Finset.card_sigma]
  have sub : ((b.records j m).entries.map (·.1)).toFinset.image some ⊆ S.image keyAt := by
    intro x hx
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨k, ⟨⟨k', lot⟩, hmem, rfl⟩, rfl⟩ := hx
    have hget : (b.records j m).get k' = some lot := record_find_of_mem k' lot _ (b.records j m).once hmem
    obtain ⟨a, s, blk, hf, hk, -⟩ := entry_block b j m k' lot hget
    refine Finset.mem_image.mpr ⟨⟨a, s⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and]
      exact (List.getElem?_eq_some_iff.mp hf).1
    · simp [keyAt, hf, hk]
  have c1 : (((b.records j m).entries.map (·.1)).toFinset.image some).card =
      ((b.records j m).entries.map (·.1)).toFinset.card :=
    Finset.card_image_of_injective _ (Option.some_injective _)
  have c2 : ((b.records j m).entries.map (·.1)).toFinset.card = (b.records j m).entries.length := by
    rw [List.toFinset_card_of_nodup (b.records j m).once]; simp
  have := Finset.card_le_card sub
  have := Finset.card_image_le (s := S) (f := keyAt)
  omega

/-! ## Room for a pass -/

/-- The bound of `PassFits` leaves room for any two entries. -/
theorem bound_room : 2 * passBound ≤ U64.max := by
  simp [passBound, U64.max, U64.numBits_eq]

/-- **A pass has room.** If the two owners' entries under a key add up to no more than the bound,
every record has room for the dead owner's entry added to it: nobody else holds anything, and the
record has fewer entries than the books have slots. -/
theorem rooms_ok {raw : books.Books} {bm : RustSpecBooks 2 W} (ok : ShardOk raw bm) (died heir : ℕ)
    (hd : died < 2) (hh : heir < 2) (ne : heir ≠ died)
    (slots : ∑ a, (bm.holdings.lots a).length < Usize.max) (j : Fin 2) (key : Key Acct ℕ)
    (pairS : sharesIn ((bm.records j heir).get key) + sharesIn ((bm.records j died).get key) ≤ passBound)
    (pairC : basisIn ((bm.records j heir).get key) + basisIn ((bm.records j died).get key) ≤ passBound)
    (member : ℕ) :
    (bm.records j member).Room key (sharesIn ((bm.records j died).get key)) (basisIn ((bm.records j died).get key)) := by
  have room := bound_room
  have len := entries_le_slots bm j member
  refine ⟨?_, ?_, by omega⟩
  · by_cases big : 2 ≤ member
    · rw [entry_small raw bm ok j member big key, show sharesIn (none : Option Lot) = 0 from rfl]
      omega
    · have : member = heir ∨ member = died := by omega
      rcases this with rfl | rfl <;> omega
  · by_cases big : 2 ≤ member
    · rw [entry_small raw bm ok j member big key, show basisIn (none : Option Lot) = 0 from rfl]
      omega
    · have : member = heir ∨ member = died := by omega
      rcases this with rfl | rfl <;> omega

end Merrillfront.Simulator.Ledger.Lots
