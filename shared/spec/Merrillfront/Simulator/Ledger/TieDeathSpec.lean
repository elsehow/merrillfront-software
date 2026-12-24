module

public import Merrillfront.Simulator.Ledger.Dates
public import Merrillfront.Simulator.Ledger.TieDeathRun

/-!
# The specification's death in closed form

`Household.die` runs a history on the household's books: the blocks no country deems sold pass, each
country's deemed sales, the other blocks pass, each country's step-ups, the blocks stepped up whole are
held from the death, and the holdings pass. Here that history is run (`die_runs`), and what it leaves is
said without it:

* every block is the block it was with the dead owner's shares passed to whoever takes their share of
  its account, perhaps held from an earlier date, and no pooling and no wrapper changes (`die_blocks`);
* the dead owner's records hold nothing (`die_gone`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Merrillfront

section Entry

variable {Jc Pn Ac Sc Wr : Type} [DecidableEq Pn] [DecidableEq Ac] [DecidableEq Sc] [Fintype Ac]

/-- **An entry of a record is some block's**, on any books: a member who holds shares under a key holds
some of a block that falls under it. -/
theorem entry_block_gen (b : Books Jc Pn Ac Sc Wr) (j : Jc) (m : Pn) (k : Key Ac Sc)
    (pos : 0 < (b.records j m).sharesAt k) :
    ∃ a s blk, (b.holdings.lots a)[s]? = some (some blk) ∧ b.keyOf a s blk.security j = k ∧
      0 < blk.owners.weightOf m := by
  rw [b.agrees] at pos
  simp only [Holdings.sharesUnder, Holdings.sum] at pos
  have : ∃ a : Ac, 0 < Holdings.slotsSum (Holdings.under (b.pools j) b.holdings.wrapper m k a) 0
      (b.holdings.lots a) := by
    by_contra hn
    simp only [not_exists, not_lt] at hn
    have : ∑ a, Holdings.slotsSum (Holdings.under (b.pools j) b.holdings.wrapper m k a) 0
        (b.holdings.lots a) = 0 := Finset.sum_eq_zero fun a _ => Nat.le_zero.mp (hn a)
    omega
  obtain ⟨a, ha⟩ := this
  obtain ⟨i, blk, hf, hp⟩ := slotsSum_pos_exists' _ 0 _ ha
  simp only [Nat.zero_add, Holdings.under_eq] at hp
  split at hp
  · rename_i e
    exact ⟨a, i, blk, hf, e, hp⟩
  · omega

omit [DecidableEq Pn] [DecidableEq Sc] in
/-- A sum over slots of amounts that are all nothing is nothing. -/
theorem slotsSum_zero (f : ℕ → Block Pn Sc → ℕ) (first : ℕ) (slots : List (Option (Block Pn Sc)))
    (z : ∀ i blk, slots[i]? = some (some blk) → f (first + i) blk = 0) : Holdings.slotsSum f first slots = 0 := by
  by_contra hn
  obtain ⟨i, blk, hf, hp⟩ := slotsSum_pos_exists' f first slots (Nat.pos_of_ne_zero hn)
  rw [z i blk hf] at hp
  omega

omit [DecidableEq Pn] [DecidableEq Sc] in
/-- A sum over slots of amounts that are nothing but at one slot is that slot's. -/
theorem slotsSum_single (f : ℕ → Block Pn Sc → ℕ) (y : Block Pn Sc) :
    ∀ (n first : ℕ) (slots : List (Option (Block Pn Sc))), slots[n]? = some (some y) →
      (∀ i blk, slots[i]? = some (some blk) → i ≠ n → f (first + i) blk = 0) →
      Holdings.slotsSum f first slots = f (first + n) y
  | _, _, [], found, _ => by simp at found
  | 0, first, head :: rest, found, z => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    have : Holdings.slotsSum f (first + 1) rest = 0 := slotsSum_zero f (first + 1) rest fun i blk hf => by
      have := z (i + 1) blk (by simpa using hf) (by omega)
      rwa [show first + (i + 1) = first + 1 + i by omega] at this
    simp [Holdings.slotsSum, this]
  | n + 1, first, head :: rest, found, z => by
    have hd : head.elim 0 (f first) = 0 := by
      cases head with
      | none => rfl
      | some blk => simpa using z 0 blk rfl (by omega)
    have := slotsSum_single f y n (first + 1) rest (by simpa using found) fun i blk hf hi => by
      have := z (i + 1) blk (by simpa using hf) (by omega)
      rwa [show first + (i + 1) = first + 1 + i by omega] at this
    simp only [Holdings.slotsSum, hd, Nat.zero_add, this]
    rw [show first + (n + 1) = first + 1 + n by omega]

omit [DecidableEq Pn] [DecidableEq Sc] [DecidableEq Ac] in
/-- **A sum over the holdings of amounts that are nothing but at one block is that block's.** -/
theorem sum_single (hold : Holdings Pn Ac Sc Wr) (f : Ac → ℕ → Block Pn Sc → ℕ) (t : Ac) (n : ℕ)
    (y : Block Pn Sc) (found : (hold.lots t)[n]? = some (some y))
    (z : ∀ acc s blk, (hold.lots acc)[s]? = some (some blk) → ¬(acc = t ∧ s = n) → f acc s blk = 0) :
    hold.sum f = f t n y := by
  unfold Holdings.sum
  rw [Finset.sum_eq_single t]
  · have := slotsSum_single (f t) y n 0 (hold.lots t) found
      (fun i blk hf hi => by simpa using z t i blk hf (fun e => hi e.2))
    simpa using this
  · intro acc _ ne
    exact slotsSum_zero _ _ _ (fun i blk hf => by simpa using z acc i blk hf (fun e => ne e.1))
  · intro hn
    exact absurd (Finset.mem_univ t) hn

/-- A sum over a list without repeats of amounts that are nothing but at one member is that member's. -/
theorem list_sum_single {α : Type} (f : α → ℕ) (x : α) :
    ∀ l : List α, l.Nodup → x ∈ l → (∀ p ∈ l, p ≠ x → f p = 0) → (l.map f).sum = f x
  | [], _, mem, _ => by simp at mem
  | p :: rest, nd, mem, z => by
    obtain ⟨hp, nd'⟩ := List.nodup_cons.mp nd
    by_cases e : p = x
    · subst e
      have : (rest.map f).sum = 0 := List.sum_eq_zero (by
        intro v hv
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
        exact z q (List.mem_cons_of_mem _ hq) (fun e => hp (e ▸ hq)))
      simp [this]
    · have hx : x ∈ rest := by
        rcases List.mem_cons.mp mem with e' | e'
        · exact absurd e'.symm e
        · exact e'
      rw [List.map_cons, List.sum_cons, z p List.mem_cons_self e, Nat.zero_add]
      exact list_sum_single f x rest nd' hx (fun q hq => z q (List.mem_cons_of_mem _ hq))

/-- A sum over a list without repeats of amounts that are nothing but at two members is theirs. -/
theorem list_sum_two {α : Type} [DecidableEq α] (f : α → ℕ) (x y : α) (ne : x ≠ y) (l : List α) (nd : l.Nodup)
    (hx : x ∈ l) (hy : y ∈ l) (z : ∀ p ∈ l, p ≠ x → p ≠ y → f p = 0) : (l.map f).sum = f x + f y := by
  have e : l.map f = l.map (fun p => (if p = x then f x else 0) + (if p = y then f y else 0)) :=
    List.map_congr_left fun p hp => by
      by_cases e1 : p = x
      · subst e1
        simp [ne]
      · by_cases e2 : p = y
        · subst e2
          simp [e1]
        · simp [e1, e2, z p hp e1 e2]
  rw [e, List.sum_map_add, list_sum_single _ x l nd hx (fun p _ hp => by simp [hp]),
    list_sum_single _ y l nd hy (fun p _ hp => by simp [hp])]
  simp

/-- **Dividing among those who acquire, when one member alone does, gives that member all of it.** -/
theorem weighing_single [FinEnum Pn] (w : Pn → ℕ) (x : Pn) (pos : 0 < w x) (z : ∀ p, p ≠ x → w p = 0)
    (amount : ℕ) : (Passing.weighing w).elim 0 (·.partOf amount x) = amount := by
  cases hw : Passing.weighing w with
  | none =>
    exfalso
    unfold Passing.weighing at hw
    split at hw
    · cases hw
    · rename_i np
      have : w x ≤ ((FinEnum.toList Pn).map w).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (FinEnum.mem_toList x))
      omega
  | some o =>
    have ow : o.owners = ((FinEnum.toList Pn).filter fun p => decide (0 < w p)).map fun p => (p, w p) := by
      unfold Passing.weighing at hw
      split at hw
      · cases hw
        rfl
      · cases hw
    have wz : ∀ m, m ≠ x → o.weightOf m = 0 := fun m hm =>
      Ownership.amountOf_eq_zero m o.owners (by rw [ow]; simp [z m hm])
    have s := o.sum_partOf amount
    rw [Finset.sum_eq_single x (fun m _ hm => o.partOf_eq_zero amount m (wz m hm))
      (fun hn => absurd (Finset.mem_univ x) hn)] at s
    simpa using s

omit [DecidableEq Pn] [DecidableEq Sc] in
/-- Sums over slots of amounts that are the same at every block held are the same. -/
theorem slotsSum_congr (f g : ℕ → Block Pn Sc → ℕ) :
    ∀ (first : ℕ) (slots : List (Option (Block Pn Sc))),
      (∀ i blk, slots[i]? = some (some blk) → f (first + i) blk = g (first + i) blk) →
      Holdings.slotsSum f first slots = Holdings.slotsSum g first slots
  | _, [], _ => rfl
  | first, head :: rest, same => by
    have hd : head.elim 0 (f first) = head.elim 0 (g first) := by
      cases head with
      | none => rfl
      | some blk => simpa using same 0 blk rfl
    have := slotsSum_congr f g (first + 1) rest fun i blk hf => by
      have := same (i + 1) blk (by simpa using hf)
      rwa [show first + (i + 1) = first + 1 + i by omega] at this
    simp only [Holdings.slotsSum, hd, this]

omit [DecidableEq Pn] [DecidableEq Sc] [DecidableEq Ac] in
/-- Sums over the holdings of amounts that are the same at every block held are the same. -/
theorem sum_congr_held (hold : Holdings Pn Ac Sc Wr) (f g : Ac → ℕ → Block Pn Sc → ℕ)
    (same : ∀ acc s blk, (hold.lots acc)[s]? = some (some blk) → f acc s blk = g acc s blk) :
    hold.sum f = hold.sum g := by
  unfold Holdings.sum
  exact Finset.sum_congr rfl fun acc _ =>
    slotsSum_congr _ _ 0 _ (fun i blk hf => by simpa using same acc i blk hf)

omit [DecidableEq Pn] [DecidableEq Sc] in
theorem slotsSum_mul (f : ℕ → Block Pn Sc → ℕ) (c : ℕ) :
    ∀ (first : ℕ) (slots : List (Option (Block Pn Sc))),
      Holdings.slotsSum (fun s blk => f s blk * c) first slots = Holdings.slotsSum f first slots * c
  | _, [] => by simp [Holdings.slotsSum]
  | first, head :: rest => by
    have := slotsSum_mul f c (first + 1) rest
    cases head <;> simp [Holdings.slotsSum, this, Nat.add_mul]

omit [DecidableEq Pn] [DecidableEq Sc] [DecidableEq Ac] in
/-- A sum over the holdings of amounts each times one number is the sum times it. -/
theorem sum_mul_const (hold : Holdings Pn Ac Sc Wr) (f : Ac → ℕ → Block Pn Sc → ℕ) (c : ℕ) :
    (hold.sum fun acc s blk => f acc s blk * c) = hold.sum f * c := by
  unfold Holdings.sum
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun acc _ => slotsSum_mul _ c 0 _

omit [DecidableEq Pn] [DecidableEq Sc] [DecidableEq Ac] in
/-- A sum over the holdings of amounts that are nothing at every block held is nothing. -/
theorem sum_zero_held (hold : Holdings Pn Ac Sc Wr) (f : Ac → ℕ → Block Pn Sc → ℕ)
    (z : ∀ acc s blk, (hold.lots acc)[s]? = some (some blk) → f acc s blk = 0) : hold.sum f = 0 := by
  unfold Holdings.sum
  exact Finset.sum_eq_zero fun acc _ => slotsSum_zero _ _ _ (fun i blk hf => by simpa using z acc i blk hf)

omit [DecidableEq Pn] [DecidableEq Sc] [DecidableEq Ac] in
/-- A sum over the holdings that is something has an account whose slots' sum is something. -/
theorem sum_pos_account (hold : Holdings Pn Ac Sc Wr) (f : Ac → ℕ → Block Pn Sc → ℕ) (pos : 0 < hold.sum f) :
    ∃ acc, 0 < Holdings.slotsSum (f acc) 0 (hold.lots acc) := by
  by_contra hn
  simp only [not_exists, not_lt] at hn
  have : hold.sum f = 0 := Finset.sum_eq_zero fun acc _ => Nat.le_zero.mp (hn acc)
  omega

/-- An owner's part of all a block's shares, divided by the shares each holds, is the shares they hold. -/
theorem partOf_whole [Fintype Pn] (o : Ownership Pn) (m : Pn) : o.partOf o.total m = o.weightOf m := by
  have le := fun m => o.partOf_le o.total (Nat.le_refl _) m
  have s1 := o.sum_partOf o.total
  have each : ∀ entries : List (Pn × ℕ),
      ∑ member, Ownership.amountOf member entries = (entries.map (·.2)).sum := by
    intro entries
    induction entries with
    | nil => simp [Ownership.amountOf_nil]
    | cons entry rest ih => simp [Ownership.amountOf_cons, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
  have s2 : ∑ m, o.weightOf m = o.total := each o.owners
  by_contra hn
  have lt : o.partOf o.total m < o.weightOf m := lt_of_le_of_ne (le m) hn
  have : ∑ m, o.partOf o.total m < ∑ m, o.weightOf m :=
    Finset.sum_lt_sum (fun i _ => le i) ⟨m, Finset.mem_univ m, lt⟩
  omega

/-- **A country that counts a block as its owners hold it counts the dead owner's own shares**, and
nobody else's. -/
theorem counted_own [Fintype Pn] (o : Ownership Pn) (died m : Pn) :
    Passing.counted o o died m = if m = died then o.weightOf died else 0 := by
  unfold Passing.counted
  split
  · simp [partOf_whole]
  · rw [partOf_whole, Nat.sub_self]
    cases Passing.others o died with
    | none => rfl
    | some x => simp [partOf_nothing]

/-- A lot key is the key of the block in its slot of its account only. -/
theorem keyOf_lot {b : Books Jc Pn Ac Sc Wr} {acc t : Ac} {s n : ℕ} {sec : Sc} {j : Jc}
    (e : b.keyOf acc s sec j = .lot t n) : acc = t ∧ s = n := by
  unfold Books.keyOf Key.of at e
  split at e
  · cases e
  · simpa using e

/-- A pool key is the key of blocks of its security only. -/
theorem keyOf_pool {b : Books Jc Pn Ac Sc Wr} {acc : Ac} {s : ℕ} {sec sec' : Sc} {j : Jc}
    (e : b.keyOf acc s sec j = .pool sec') : sec = sec' := by
  unfold Books.keyOf Key.of at e
  split at e
  · simpa using e
  · cases e

end Entry

section Die

variable {Jc Pn Ac Sc Wr Status Item Carry : Type} {Rates : Jc → Type} {year : TaxYear}
  [DecidableEq Jc] [DecidableEq Pn] [DecidableEq Ac] [DecidableEq Sc] [Fintype Ac] [FinEnum Jc] [FinEnum Pn]
  [FinEnum Ac]

/-- The slots `keep` says, of every account, each once. -/
def slotsWhere (h : Household Jc Pn Ac Sc Wr Status Item Carry) (keep : Ac → ℕ → Bool) : List (Ac × ℕ) :=
  (FinEnum.toList Ac).flatMap fun a =>
    ((List.range (h.books.holdings.lots a).length).filter (keep a)).map fun s => (a, s)

omit [DecidableEq Jc] [FinEnum Jc] [FinEnum Pn] in
theorem passesWhere_ops (h : Household Jc Pn Ac Sc Wr Status Item Carry) (d : Death Pn) (keep : Ac → ℕ → Bool) :
    (h.passesWhere d keep).map (·.1) = passOps d.died (h.successorsAt d) (slotsWhere h keep) := by
  simp [Household.passesWhere, passOps, slotsWhere, List.map_flatMap, Function.comp_def]

omit [DecidableEq Jc] [FinEnum Jc] [FinEnum Pn] in
theorem mem_slotsWhere (h : Household Jc Pn Ac Sc Wr Status Item Carry) (keep : Ac → ℕ → Bool) (a : Ac) (s : ℕ) :
    (a, s) ∈ slotsWhere h keep ↔ s < (h.books.holdings.lots a).length ∧ keep a s = true := by
  simp [slotsWhere, FinEnum.mem_toList]

omit [DecidableEq Jc] [FinEnum Jc] [FinEnum Pn] in
theorem nodup_slotsWhere (h : Household Jc Pn Ac Sc Wr Status Item Carry) (keep : Ac → ℕ → Bool) :
    (slotsWhere h keep).Nodup := by
  rw [slotsWhere, List.nodup_flatMap]
  refine ⟨fun a _ => ((List.nodup_range).filter _).map (fun s s' e => (Prod.mk.inj e).2), ?_⟩
  refine List.Pairwise.imp ?_ (FinEnum.nodup_toList (α := Ac))
  intro a b ne x hx hy
  simp only [List.mem_map] at hx hy
  obtain ⟨_, -, rfl⟩ := hx
  obtain ⟨_, -, e⟩ := hy
  exact ne (Prod.mk.inj e).1.symm

omit [FinEnum Jc] [FinEnum Pn] in
/-- **What passing the blocks `keep` says does to the holdings**: each of them passes, once. -/
theorem passes_lots (h : Household Jc Pn Ac Sc Wr Status Item Carry) (d : Death Pn) (keep : Ac → ℕ → Bool)
    {b b' : Books Jc Pn Ac Sc Wr} {ch : Jc → Pn → Change}
    (ran : b.run ((h.passesWhere d keep).map (·.1)) = some (b', ch)) :
    b'.pools = b.pools ∧ b'.holdings.wrapper = b.holdings.wrapper ∧
      b'.holdings.holding = b.holdings.holding ∧
      ∀ a s, (b'.holdings.lots a)[s]? =
        if s < (h.books.holdings.lots a).length ∧ keep a s = true then
          ((b.holdings.lots a)[s]?).map (Option.map (·.pass d.died (h.successorsAt d a)))
        else (b.holdings.lots a)[s]? := by
  rw [passesWhere_ops] at ran
  obtain ⟨p, w, hh, l⟩ := run_passOps_lots d.died (h.successorsAt d) _ b b' ch ran (nodup_slotsWhere h keep)
  refine ⟨p, w, hh, fun a s => ?_⟩
  rw [l a s]
  simp only [mem_slotsWhere]

omit [DecidableEq Jc] in
/-- **Which blocks a death holds from the inherited start** (`Household.holds`): those some country steps
up whole, each once, from the one start. -/
theorem mem_holds (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (d : Death Pn) (date : Date) (op : Books.Op Jc Pn Ac Sc) :
    op ∈ h.holds law d date ↔ ∃ start acc s blk, Law.US.inheritedHoldingStart date = some start ∧
      op = .hold acc s start ∧ (h.books.holdings.lots acc)[s]? = some (some blk) ∧
      (FinEnum.toList Jc).any (fun j => (law j).stepsWhole h.books j (h.factsAt d.died (law j).moment) d.died
        (h.successorsAt d) acc s blk) = true := by
  unfold Household.holds
  cases inherited : Law.US.inheritedHoldingStart date with
  | none => simp
  | some start =>
    simp only [Option.elim_some, List.mem_flatMap, List.mem_filterMap, Option.some.injEq]
    constructor
    · rintro ⟨acc, -, ⟨found, s⟩, mem, e⟩
      rw [List.mem_zipIdx_iff_getElem?] at mem
      cases found with
      | none => simp at e
      | some blk =>
        simp only [Option.bind_some] at e
        split at e
        · rename_i whole
          cases e
          exact ⟨start, acc, s, blk, rfl, rfl, mem, whole⟩
        · cases e
    · rintro ⟨_, acc, s, blk, rfl, rfl, found, whole⟩
      refine ⟨acc, FinEnum.mem_toList _, (some blk, s), List.mem_zipIdx_iff_getElem?.mpr found, ?_⟩
      simp only [Option.bind_some, whole, ↓reduceIte]

open Classical in
/-- The date the block in slot `s` of `acc`, acquired on `acquired`, has after `died`'s death on `date`:
the inherited start if the death holds it from then (`Household.holds`) and that is earlier, its own
date otherwise. -/
noncomputable def heldDate (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (died : Pn) (date : Date) (acc : Ac) (s : ℕ) (acquired : Date) : Date :=
  match Law.US.inheritedHoldingStart date with
  | some start =>
    if Books.Op.hold acc s start ∈ h.holds law (h.death died) date ∧ start.days < acquired.days then start
    else acquired
  | none => acquired

/-- **The household's books after a death, against the books its step-ups leave** (`e`): the same
records, pooling and wrappers, every account held as its holding passes, and each slot's block the same
but for its date: the blocks stepped up whole are held from the inherited start (`heldDate`). -/
structure DiedBooks (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (died : Pn) (date : Date) (e after : Books Jc Pn Ac Sc Wr) : Prop where
  records : after.records = e.records
  pools : after.pools = e.pools
  wrapper : after.holdings.wrapper = e.holdings.wrapper
  holding : after.holdings.holding = fun account => (h.death died).passHolding (h.books.holdings.holding account)
  lots : ∀ (acc : Ac) (s : ℕ), (after.holdings.lots acc)[s]? = ((e.holdings.lots acc)[s]?).map
    (Option.map fun (blk : Block Pn Sc) => { blk with acquired := heldDate h law died date acc s blk.acquired })

/-- **A death's history, run**: the books after each of its four parts, and the household's books after
it, its blocks held from the death and retitled. -/
theorem die_runs (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (price : Sc → ℕ) (exchange : Jc → ℕ → ℕ) (date : Date) (died : Pn)
    {h' : Household Jc Pn Ac Sc Wr Status Item Carry} {ops : List (Books.Op Jc Pn Ac Sc)}
    (hd : h.die law price exchange date died = some (h', ops)) :
    ∃ (a b c e : Books Jc Pn Ac Sc Wr) (ch1 ch2 ch3 ch4 : Jc → Pn → Change),
      h.books.run ((h.firstPasses law (h.death died)).map (·.1)) = some (a, ch1) ∧
      a.run ((h.rules law (h.death died) price exchange a).map (·.1)) = some (b, ch2) ∧
      b.run ((h.lastPasses law (h.death died)).map (·.1)) = some (c, ch3) ∧
      c.run ((h.steps law (h.death died) price exchange c).map (·.1)) = some (e, ch4) ∧
      DiedBooks h law died date e h'.books := by
  simp only [Household.die, Household.dieWith, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.mk.injEq] at hd
  obtain ⟨⟨a, r₁⟩, k1, ⟨b, r₂⟩, k2, ⟨c, r₃⟩, k3, ⟨e, r₄⟩, k4, ⟨x, y⟩, k5, rfl, -⟩ := hd
  obtain ⟨ch1, ran1⟩ := run_of_book date _ _ _ _ _ k1
  obtain ⟨ch2, ran2⟩ := run_of_book date _ _ _ _ _ k2
  obtain ⟨ch3, ran3⟩ := run_of_book date _ _ _ _ _ k3
  obtain ⟨ch4, ran4⟩ := run_of_book date _ _ _ _ _ k4
  refine ⟨a, b, c, e, ch1, ch2, ch3, ch4, ran1, ran2, ran3, ran4, ?_⟩
  have lots : ∀ (f : Books Jc Pn Ac Sc Wr), e.run (h.holds law (h.death died) date) = some (f, 0) →
      ∀ (acc : Ac) (s : ℕ), (f.holdings.lots acc)[s]? = ((e.holdings.lots acc)[s]?).map
        (Option.map fun (blk : Block Pn Sc) => { blk with acquired := heldDate h law died date acc s blk.acquired }) := by
    intro f ranF acc s
    unfold heldDate
    cases inherited : Law.US.inheritedHoldingStart date with
    | none =>
      have : h.holds law (h.death died) date = [] := by simp [Household.holds, inherited]
      rw [this] at ranF
      simp only [Books.run, Option.some.injEq, Prod.mk.injEq] at ranF
      rw [← ranF.1]
      rcases (e.holdings.lots acc)[s]? with _ | _ | _ <;> rfl
    | some start =>
      obtain ⟨f', ranF', -, -, -, -, -, fl⟩ := Books.run_holdsAt (h.holds law (h.death died) date)
        (h.holds_hold law (h.death died) date) e
      rw [ranF] at ranF'
      cases ranF'
      rw [fl acc s start (fun st mem => by
        obtain ⟨start', acc', s', -, e', eq, -⟩ := (mem_holds h law _ date _).mp mem
        rw [inherited] at e'
        cases e'
        cases eq
        rfl)]
      rcases (e.holdings.lots acc)[s]? with _ | _ | blk
      · rfl
      · rfl
      · simp only [Option.map_some, Option.some.injEq]
        split_ifs <;> rfl
  obtain ⟨f, ranH, fh, -, fw, fp, fr, -⟩ := Household.run_holds _ (h.holds_hold law (h.death died) date) e
  rw [Books.run_append, ranH] at k5
  simp only [Books.run, Books.step, Household.retitling, Option.bind_some, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at k5
  rw [← k5.1]
  exact ⟨fr, fp, fw, rfl, lots f ranH⟩

omit [DecidableEq Jc] in
/-- A country's deemed sale in a death's history, with the account it is booked in: of whose shares,
under which key, how many and at what value, the account holding some of them. -/
theorem mem_rules_pair {h : Household Jc Pn Ac Sc Wr Status Item Carry} {law : Laws Jc Pn Wr Status Rates year}
    {d : Death Pn} {price : Sc → ℕ} {exchange : Jc → ℕ → ℕ} {a : Books Jc Pn Ac Sc Wr}
    {x : Books.Op Jc Pn Ac Sc × Ac} (mem : x ∈ h.rules law d price exchange a) :
    ∃ j member key, x.1 = .deemSale j member key
        (a.holdings.sum ((law j).reached a j (h.factsAt d.died (law j).moment) d.died (h.successorsAt d)
          .deemSale member key fun _ => 1))
        (exchange j (Share.cents (a.holdings.sum ((law j).reached a j (h.factsAt d.died (law j).moment)
          d.died (h.successorsAt d) .deemSale member key price)))) ∧
      0 < Holdings.slotsSum ((law j).reached a j (h.factsAt d.died (law j).moment) d.died (h.successorsAt d)
        .deemSale member key (fun _ => 1) x.2) 0 (a.holdings.lots x.2) := by
  simp only [Household.rules, TaxTreatment.atDeathOn, List.mem_flatMap, List.mem_filterMap,
    List.mem_singleton, exists_eq_left] at mem
  obtain ⟨j, -, member, -, key, -, mem⟩ := mem
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Passing.op, Option.some.injEq,
    exists_eq_left'] at mem
  obtain ⟨account, hf, rfl⟩ := mem
  have := List.find?_some hf
  exact ⟨j, member, key, rfl, by simpa using this⟩

omit [DecidableEq Jc] in
/-- A country's deemed sale in a death's history: of whose shares, under which key, how many and at
what value, and an account that holds some of them. -/
theorem mem_rules {h : Household Jc Pn Ac Sc Wr Status Item Carry} {law : Laws Jc Pn Wr Status Rates year}
    {d : Death Pn} {price : Sc → ℕ} {exchange : Jc → ℕ → ℕ} {a : Books Jc Pn Ac Sc Wr}
    {op : Books.Op Jc Pn Ac Sc} (mem : op ∈ (h.rules law d price exchange a).map (·.1)) :
    ∃ j member key account, op = .deemSale j member key
        (a.holdings.sum ((law j).reached a j (h.factsAt d.died (law j).moment) d.died (h.successorsAt d)
          .deemSale member key fun _ => 1))
        (exchange j (Share.cents (a.holdings.sum ((law j).reached a j (h.factsAt d.died (law j).moment)
          d.died (h.successorsAt d) .deemSale member key price)))) ∧
      0 < Holdings.slotsSum ((law j).reached a j (h.factsAt d.died (law j).moment) d.died (h.successorsAt d)
        .deemSale member key (fun _ => 1) account) 0 (a.holdings.lots account) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  obtain ⟨j, member, key, e, pos⟩ := mem_rules_pair hx
  exact ⟨j, member, key, x.2, e, pos⟩

omit [DecidableEq Jc] in
/-- A country's step-up in a death's history: of whose record, under which key, the whole of it, at the
cost `stepCost` says, for a member who acquires counted shares. -/
theorem mem_steps {h : Household Jc Pn Ac Sc Wr Status Item Carry} {law : Laws Jc Pn Wr Status Rates year}
    {d : Death Pn} {price : Sc → ℕ} {exchange : Jc → ℕ → ℕ} {c : Books Jc Pn Ac Sc Wr}
    {op : Books.Op Jc Pn Ac Sc} (mem : op ∈ (h.steps law d price exchange c).map (·.1)) :
    ∃ j member key, op = .stepUp j member key ((c.records j member).sharesAt key)
        ((law j).stepCost h.books c j (h.factsAt d.died (law j).moment) d.died (h.successorsAt d) price
          (exchange j) member key) ∧
      0 < (law j).acquired h.books j (h.factsAt d.died (law j).moment) d.died (h.successorsAt d) key member := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  simp only [Household.steps, TaxTreatment.steppedOn, List.mem_flatMap] at hx
  obtain ⟨j, -, member, -, key, -, hx⟩ := hx
  split at hx
  · rename_i cond
    split at hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨j, member, key, rfl, cond.1⟩
    · simp at hx
  · simp at hx

omit [DecidableEq Jc] in
theorem rules_rebase (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (d : Death Pn) (price : Sc → ℕ) (exchange : Jc → ℕ → ℕ) (a : Books Jc Pn Ac Sc Wr) :
    ∀ op ∈ (h.rules law d price exchange a).map (·.1), IsRebase op := by
  intro op mem
  obtain ⟨j, member, key, account, rfl, -⟩ := mem_rules mem
  trivial

omit [DecidableEq Jc] in
theorem steps_rebase (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (d : Death Pn) (price : Sc → ℕ) (exchange : Jc → ℕ → ℕ) (c : Books Jc Pn Ac Sc Wr) :
    ∀ op ∈ (h.steps law d price exchange c).map (·.1), IsRebase op := by
  intro op mem
  obtain ⟨j, member, key, rfl, -⟩ := mem_steps mem
  trivial

/-- **A death's history, with its holdings**: after the first passes the blocks no country deems sold
have passed; the deemed sales change no block; after the last passes every block has passed; the
step-ups change no block. -/
theorem die_trace (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (price : Sc → ℕ) (exchange : Jc → ℕ → ℕ) (date : Date) (died : Pn)
    {h' : Household Jc Pn Ac Sc Wr Status Item Carry} {ops : List (Books.Op Jc Pn Ac Sc)}
    (hd : h.die law price exchange date died = some (h', ops)) :
    ∃ (a b c e : Books Jc Pn Ac Sc Wr) (ch1 ch2 ch3 ch4 : Jc → Pn → Change),
      h.books.run ((h.firstPasses law (h.death died)).map (·.1)) = some (a, ch1) ∧
      a.run ((h.rules law (h.death died) price exchange a).map (·.1)) = some (b, ch2) ∧
      b.run ((h.lastPasses law (h.death died)).map (·.1)) = some (c, ch3) ∧
      c.run ((h.steps law (h.death died) price exchange c).map (·.1)) = some (e, ch4) ∧
      DiedBooks h law died date e h'.books ∧
      (a.pools = h.books.pools ∧ a.holdings.wrapper = h.books.holdings.wrapper ∧
        a.holdings.holding = h.books.holdings.holding ∧
        ∀ (acc : Ac) (s : ℕ), (a.holdings.lots acc)[s]? =
          if h.deemedBlock law (h.death died) acc s = true then (h.books.holdings.lots acc)[s]?
          else ((h.books.holdings.lots acc)[s]?).map
            (Option.map (Block.pass · died (h.successorsAt (h.death died) acc)))) ∧
      (b.holdings = a.holdings ∧ b.pools = a.pools) ∧
      (c.pools = h.books.pools ∧ c.holdings.wrapper = h.books.holdings.wrapper ∧
        c.holdings.holding = h.books.holdings.holding ∧
        ∀ (acc : Ac) (s : ℕ), (c.holdings.lots acc)[s]? = ((h.books.holdings.lots acc)[s]?).map
          (Option.map (Block.pass · died (h.successorsAt (h.death died) acc)))) ∧
      (e.holdings = c.holdings ∧ e.pools = c.pools) := by
  obtain ⟨a, b, c, e, ch1, ch2, ch3, ch4, ran1, ran2, ran3, ran4, after⟩ := die_runs h law price exchange date died hd
  obtain ⟨pa, wa, ha, la⟩ := passes_lots h (h.death died) _ ran1
  obtain ⟨hb, pb, -, -⟩ := run_rebases _ a b ch2 ran2 (rules_rebase h law (h.death died) price exchange a)
  obtain ⟨pc, wc, hc, lc⟩ := passes_lots h (h.death died) _ ran3
  obtain ⟨he, pe, -, -⟩ := run_rebases _ c e ch4 ran4 (steps_rebase h law (h.death died) price exchange c)
  have la' : ∀ (acc : Ac) (s : ℕ), (a.holdings.lots acc)[s]? =
      if h.deemedBlock law (h.death died) acc s = true then (h.books.holdings.lots acc)[s]?
      else ((h.books.holdings.lots acc)[s]?).map
        (Option.map (Block.pass · died (h.successorsAt (h.death died) acc))) := by
    intro acc s
    rw [la acc s]
    by_cases lt : s < (h.books.holdings.lots acc).length
    · cases hdb : h.deemedBlock law (h.death died) acc s <;> simp [lt, Household.death]
    · simp [lt]
  refine ⟨a, b, c, e, ch1, ch2, ch3, ch4, ran1, ran2, ran3, ran4, after, ⟨pa, wa, ha, la'⟩, ⟨hb, pb⟩,
    ⟨by rw [pc, pb, pa], by rw [wc, hb, wa], by rw [hc, hb, ha], fun acc s => ?_⟩, ⟨he, pe⟩⟩
  rw [lc acc s, hb, la' acc s]
  by_cases lt : s < (h.books.holdings.lots acc).length
  · cases hdb : h.deemedBlock law (h.death died) acc s <;> simp [lt, Household.death]
  · simp [lt]

/-- **After a death every block is the block it was, passed**: the dead owner's shares of it to whoever
takes their share of its account, perhaps held from an earlier date. No pooling and no wrapper
changes. -/
theorem die_blocks (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (price : Sc → ℕ) (exchange : Jc → ℕ → ℕ) (date : Date) (died : Pn)
    {h' : Household Jc Pn Ac Sc Wr Status Item Carry} {ops : List (Books.Op Jc Pn Ac Sc)}
    (hd : h.die law price exchange date died = some (h', ops)) :
    h'.books.pools = h.books.pools ∧ h'.books.holdings.wrapper = h.books.holdings.wrapper ∧
      ∀ (acc : Ac) (s : ℕ), ∃ dated : Date → Date, (h'.books.holdings.lots acc)[s]? =
        ((h.books.holdings.lots acc)[s]?).map
          (Option.map fun (blk : Block Pn Sc) => { blk.pass died (h.successorsAt (h.death died) acc) with
            acquired := dated blk.acquired }) := by
  obtain ⟨a, b, c, e, ch1, ch2, ch3, ch4, -, -, -, -, after, -, -, ⟨pc, wc, -, lc⟩, ⟨he, pe⟩⟩ :=
    die_trace h law price exchange date died hd
  refine ⟨after.pools.trans (pe.trans pc), by rw [after.wrapper, he, wc], fun acc s => ?_⟩
  refine ⟨heldDate h law died date acc s, ?_⟩
  rw [after.lots acc s, he, lc acc s]
  rcases (h.books.holdings.lots acc)[s]? with _ | _ | _ <;> rfl

omit [DecidableEq Jc] [FinEnum Jc] [FinEnum Pn] [FinEnum Ac] in
/-- Whoever takes the dead owner's share of an account is someone else. -/
theorem died_out (h : Household Jc Pn Ac Sc Wr Status Item Carry) (died : Pn) (acc : Ac) :
    died ∉ (h.successorsAt (h.death died) acc).members :=
  (h.death died).died_not_successorOf _

omit [DecidableEq Jc] [FinEnum Jc] [FinEnum Pn] [FinEnum Ac] in
/-- The dead owner holds nothing of a household's blocks once all have passed. -/
theorem gone_of_passed (h : Household Jc Pn Ac Sc Wr Status Item Carry) (died : Pn)
    (c : Books Jc Pn Ac Sc Wr)
    (lc : ∀ (acc : Ac) (s : ℕ), ∃ dated : Date → Date, (c.holdings.lots acc)[s]? =
      ((h.books.holdings.lots acc)[s]?).map
        (Option.map fun (blk : Block Pn Sc) => { blk.pass died (h.successorsAt (h.death died) acc) with
          acquired := dated blk.acquired })) (j : Jc) (k : Key Ac Sc) :
    (c.records j died).get k = none := by
  apply slot_none_of_shares
  by_contra hn
  obtain ⟨acc, s, blk, found, -, pos⟩ := entry_block_gen c j died k (Nat.pos_of_ne_zero hn)
  obtain ⟨dated, ed⟩ := lc acc s
  rw [ed] at found
  simp only [Option.map_eq_some_iff] at found
  obtain ⟨o1, -, held0, -, rfl⟩ := found
  have w := weight_passed held0 died _ (died_out h died acc)
  exact Nat.pos_iff_ne_zero.mp pos w

/-- **After a death the dead owner's records hold nothing**, in any country, under any key. -/
theorem die_gone (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (price : Sc → ℕ) (exchange : Jc → ℕ → ℕ) (date : Date) (died : Pn)
    {h' : Household Jc Pn Ac Sc Wr Status Item Carry} {ops : List (Books.Op Jc Pn Ac Sc)}
    (hd : h.die law price exchange date died = some (h', ops)) (j : Jc) (k : Key Ac Sc) :
    (h'.books.records j died).get k = none :=
  gone_of_passed h died h'.books (die_blocks h law price exchange date died hd).2.2 j k

/-- The parts of a share country `j` counts blocks in at `died`'s death (`TaxTreatment.parts`). -/
def stepParts (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (died : Pn) (j : Jc) : ℕ :=
  (law j).parts h.books (h.factsAt died (law j).moment) died

/-- `member`'s part of a block that country `j` counts as the dead owner's and steps up, in parts of a share
(`stepParts`), if the block falls under `key` (`TaxTreatment.steppedParts`). -/
def stepReach (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (died : Pn) (j : Jc) (member : Pn) (key : Key Ac Sc) (acc : Ac) (s : ℕ) (blk : Block Pn Sc) : ℕ :=
  (law j).steppedParts h.books j (h.factsAt died (law j).moment) died (h.successorsAt (h.death died))
    member key acc s blk

omit [DecidableEq Jc] [FinEnum Jc] [FinEnum Pn] in
/-- **A member with no shares of a block is counted no part of it.** -/
theorem stepReach_none (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (died : Pn) (j : Jc) (member : Pn) (key : Key Ac Sc) (acc : Ac) (s : ℕ) (blk : Block Pn Sc)
    (none : blk.owners.weightOf member = 0) : stepReach h law died j member key acc s blk = 0 := by
  unfold stepReach TaxTreatment.steppedParts
  split
  · exact Passing.countedParts_none _ _ _ _ _ none
  · rfl

omit [DecidableEq Jc] in
/-- A member who acquires counted shares under a key they hold shares under, some block falling under
it, has their record under it stepped up. -/
theorem steps_mem {h : Household Jc Pn Ac Sc Wr Status Item Carry} {law : Laws Jc Pn Wr Status Rates year}
    {d : Death Pn} {price : Sc → ℕ} {exchange : Jc → ℕ → ℕ} {c : Books Jc Pn Ac Sc Wr} (j : Jc) (member : Pn)
    (key : Key Ac Sc)
    (acq : 0 < (law j).acquired h.books j (h.factsAt d.died (law j).moment) d.died (h.successorsAt d) key member)
    (held : 0 < (c.records j member).sharesAt key) (acc : Ac)
    (some : 0 < Holdings.slotsSum
      (fun slot block => if h.books.keyOf acc slot block.security j = key then block.shares else 0) 0
      (h.books.holdings.lots acc)) :
    Books.Op.stepUp j member key ((c.records j member).sharesAt key)
        ((law j).stepCost h.books c j (h.factsAt d.died (law j).moment) d.died (h.successorsAt d) price
          (exchange j) member key) ∈ (h.steps law d price exchange c).map (·.1) := by
  have hkey : key ∈ (c.records j member).entries.map (·.1) := by
    by_contra absent
    have := Record.find_eq_none key _ absent
    simp [Record.sharesAt, Record.get, this, sharesIn] at held
  have isSome : ((FinEnum.toList Ac).find? fun account => decide (0 < Holdings.slotsSum
      (fun slot block => if h.books.keyOf account slot block.security j = key then block.shares else 0) 0
      (h.books.holdings.lots account))).isSome :=
    List.find?_isSome.mpr ⟨acc, FinEnum.mem_toList acc, by simpa using some⟩
  obtain ⟨acc', hfind⟩ := Option.isSome_iff_exists.mp isSome
  refine List.mem_map.mpr ⟨(_, acc'), ?_, rfl⟩
  simp only [Household.steps, TaxTreatment.steppedOn, List.mem_flatMap]
  refine ⟨j, FinEnum.mem_toList j, member, FinEnum.mem_toList member, key, hkey, ?_⟩
  simp only [acq, held, and_self, ↓reduceIte, hfind, List.mem_singleton]

/-- **A lot's cost after a death, in a country that keys by lot and never deems a sale**: the block's
two owners being the dead owner and the one who takes the dead owner's share of its account, the
survivor's record under the lot's key holds the shares the two held, at the cost the law's formula gives
the whole lot (`Passing.stepped`): the two's cost, moved toward the lot's value by the fraction of its
shares the country counts as the dead owner's (`stepReach`). -/
theorem die_lot (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (price : Sc → ℕ) (exchange : Jc → ℕ → ℕ) (date : Date) (died : Pn)
    {h' : Household Jc Pn Ac Sc Wr Status Item Carry} {ops : List (Books.Op Jc Pn Ac Sc)}
    (hd : h.die law price exchange date died = some (h', ops))
    (j : Jc) (heir : Pn) (hne : heir ≠ died) (t : Ac) (n : ℕ) (y : Block Pn Sc)
    (found : (h.books.holdings.lots t)[n]? = some (some y))
    (lot : h.books.pools j (h.books.holdings.wrapper t) = false)
    (sole : (h.successorsAt (h.death died) t).owners = [(heir, 1)])
    (two : ∀ m, m ≠ died → m ≠ heir → y.owners.weightOf m = 0)
    (nodeem : ∀ st sp, (law j).atDeath st sp ≠ .deemSale) :
    sharesIn ((h'.books.records j heir).get (.lot t n)) = pairShares h.books j died heir (.lot t n) ∧
      basisIn ((h'.books.records j heir).get (.lot t n)) =
        Passing.stepped (pairBasis h.books j died heir (.lot t n))
          (exchange j (Share.cents (y.shares * price y.security)))
          (stepReach h law died j died (.lot t n) t n y + stepReach h law died j heir (.lot t n) t n y)
          (y.shares * stepParts h law died j) := by
  obtain ⟨a, b, c, e, ch1, ch2, ch3, ch4, ran1, ran2, ran3, ran4, after, ⟨pa, wa, -, -⟩, ⟨hb, pb⟩,
    ⟨pc, wc, -, lc⟩, -⟩ := die_trace h law price exchange date died hd
  have dd : (h.death died).died = died := rfl
  have keyT : ∀ sec, h.books.keyOf t n sec j = .lot t n := fun sec => by simp [Books.keyOf, Key.of, lot]
  generalize hk : (Key.lot t n : Key Ac Sc) = k at keyT ⊢
  have keyAt : ∀ (b' : Books Jc Pn Ac Sc Wr) acc s sec, b'.keyOf acc s sec j = k → acc = t ∧ s = n :=
    fun b' acc s sec e => keyOf_lot (e.trans hk.symm)
  -- the first passes keep the pair
  rw [Household.firstPasses, passesWhere_ops] at ran1
  obtain ⟨s1, z1⟩ := run_passOps_pairs died heir hne _ (died_out h died) j k _ h.books a ch1 ran1
    (fun acc s held _ e _ => by
      obtain ⟨rfl, -⟩ := keyAt _ acc s _ e
      exact sole)
  -- no deemed sale in this country
  obtain ⟨-, -, -, hg2⟩ := run_rebases _ a b ch2 ran2 (rules_rebase h law (h.death died) price exchange a)
  have none2 : ∀ m, ∀ op ∈ (h.rules law (h.death died) price exchange a).map (·.1), rebaseAt j m k op = none := by
    intro m op mem
    obtain ⟨j', member, key, account, rfl, pos⟩ := mem_rules mem
    simp only [rebaseAt]
    split
    · rename_i at_
      obtain ⟨rfl, rfl, rfl⟩ := at_
      exfalso
      obtain ⟨i, blk, -, hp⟩ := slotsSum_pos_exists' _ 0 _ pos
      simp only [TaxTreatment.reached] at hp
      split at hp
      · rename_i cond
        exact nodeem _ _ cond.2.1
      · omega
    · rfl
  have sb : pairShares b j died heir k = pairShares a j died heir k ∧
      pairBasis b j died heir k = pairBasis a j died heir k := by
    unfold pairShares pairBasis
    rw [(hg2 j died k).1 (none2 died), (hg2 j heir k).1 (none2 heir)]
    exact ⟨rfl, rfl⟩
  -- the last passes keep the pair
  rw [Household.lastPasses, passesWhere_ops] at ran3
  obtain ⟨s3, z3⟩ := run_passOps_pairs died heir hne _ (died_out h died) j k _ b c ch3 ran3
    (fun acc s held _ e _ => by
      obtain ⟨rfl, -⟩ := keyAt _ acc s _ e
      exact sole)
  -- after the passes: the dead owner's record is empty, and so is everyone's but the survivor's
  have gone := gone_of_passed h died c (fun acc s => ⟨id, by
    rw [lc acc s]; rcases (h.books.holdings.lots acc)[s]? with _ | _ | _ <;> rfl⟩) j k
  have cS : sharesIn ((c.records j heir).get k) = pairShares h.books j died heir k := by
    have : pairShares c j died heir k = pairShares h.books j died heir k := by rw [s3, sb.1, s1]
    unfold pairShares at this
    rw [gone] at this
    simpa [sharesIn, pairShares] using this
  have cB : basisIn ((c.records j heir).get k) = pairBasis h.books j died heir k := by
    have : pairBasis c j died heir k = pairBasis h.books j died heir k := by rw [z3, sb.2, z1]
    unfold pairBasis at this
    rw [gone] at this
    simpa [basisIn, pairBasis] using this
  have others : ∀ m, m ≠ died → m ≠ heir → (c.records j m).get k = none := by
    intro m hm1 hm2
    apply slot_none_of_shares
    by_contra hn
    obtain ⟨acc, s, blk, fnd, e, pos⟩ := entry_block_gen c j m k (Nat.pos_of_ne_zero hn)
    obtain ⟨rfl, rfl⟩ := keyAt _ acc s _ e
    rw [lc, found] at fnd
    simp only [Option.map_some, Option.some.injEq] at fnd
    subst fnd
    simp only [Block.pass, Ownership.weightOf_passShares, hm1, ↓reduceIte, two m hm1 hm2, Nat.zero_add,
      Ownership.partOf_single' _ heir sole, hm2] at pos
    omega
  -- what the country counts
  have rz : ∀ p acc s blk, (h.books.holdings.lots acc)[s]? = some (some blk) → ¬(acc = t ∧ s = n) →
      stepReach h law died j p k acc s blk = 0 := by
    intro p acc s blk _ far
    unfold stepReach TaxTreatment.steppedParts
    split
    · rename_i cond
      exact absurd (keyAt _ acc s _ cond.2.2) far
    · rfl
  have rother : ∀ p, p ≠ died → p ≠ heir → stepReach h law died j p k t n y = 0 := fun p h1 h2 =>
    stepReach_none h law died j p k t n y (two p h1 h2)
  have wholePos : 0 < y.shares * stepParts h law died j := Nat.mul_pos y.shares_pos (TaxTreatment.parts_pos _ _ _ _)
  have acq : ∀ p, (law j).acquired h.books j (h.factsAt died (law j).moment) died
      (h.successorsAt (h.death died)) k p =
      if p = heir then stepReach h law died j died k t n y + stepReach h law died j heir k t n y else 0 := by
    intro p
    unfold TaxTreatment.acquired
    rw [sum_single h.books.holdings _ t n y found (fun acc s blk fnd far => by
      have r1 := rz p acc s blk fnd far
      have r2 := rz died acc s blk fnd far
      unfold stepReach at r1 r2
      simp [r1, r2, partOf_nothing])]
    show (if p = died then 0 else stepReach h law died j p k t n y) +
      (h.successorsAt (h.death died) t).partOf (stepReach h law died j died k t n y) p = _
    rw [Ownership.partOf_single' _ heir sole]
    by_cases e1 : p = heir
    · subst e1
      simp only [hne, ↓reduceIte]
      omega
    · by_cases e2 : p = died
      · subst e2
        simp [e1]
      · simp [e1, e2, rother p e2 e1]
  have hV : 0 < stepReach h law died j died k t n y + stepReach h law died j heir k t n y →
      (law j).stepCost h.books c j (h.factsAt died (law j).moment) died (h.successorsAt (h.death died)) price
        (exchange j) heir k =
      Passing.stepped (pairBasis h.books j died heir k) (exchange j (Share.cents (y.shares * price y.security)))
        (stepReach h law died j died k t n y + stepReach h law died j heir k t n y)
        (y.shares * stepParts h law died j) := by
    intro pos
    have each : ∀ p, h.books.holdings.sum ((law j).steppedParts h.books j (h.factsAt died (law j).moment) died
        (h.successorsAt (h.death died)) p k) = stepReach h law died j p k t n y := fun p =>
      sum_single _ _ t n y found (fun acc s blk fnd far => rz p acc s blk fnd far)
    have hcount : ((FinEnum.toList Pn).map fun p => h.books.holdings.sum ((law j).steppedParts h.books j
        (h.factsAt died (law j).moment) died (h.successorsAt (h.death died)) p k)).sum =
        stepReach h law died j died k t n y + stepReach h law died j heir k t n y := by
      simp only [each]
      exact list_sum_two _ died heir (Ne.symm hne) _ FinEnum.nodup_toList (FinEnum.mem_toList _)
        (FinEnum.mem_toList _) (fun p _ h1 h2 => rother p h1 h2)
    have hwhole : (h.books.holdings.sum fun account slot block =>
        if h.books.keyOf account slot block.security j = k then block.shares else 0) = y.shares := by
      rw [sum_single h.books.holdings _ t n y found (fun acc s blk _ far => by
        by_cases e : h.books.keyOf acc s blk.security j = k
        · exact absurd (keyAt _ acc s _ e) far
        · simp [e])]
      simp [keyT]
    have hvalue : (h.books.holdings.sum fun account slot block =>
        if h.books.keyOf account slot block.security j = k then block.shares * price block.security else 0) =
        y.shares * price y.security := by
      rw [sum_single h.books.holdings _ t n y found (fun acc s blk _ far => by
        by_cases e : h.books.keyOf acc s blk.security j = k
        · exact absurd (keyAt _ acc s _ e) far
        · simp [e])]
      simp [keyT]
    have hbefore : ((FinEnum.toList Pn).map fun p => ((c.records j p).get k).elim 0 (·.basis)).sum =
        pairBasis h.books j died heir k := by
      rw [list_sum_single _ heir _ FinEnum.nodup_toList (FinEnum.mem_toList _) (fun p _ hp => by
        by_cases e : p = died
        · subst e
          simp [gone]
        · simp [others p e hp])]
      exact cB
    have hpart : ∀ amount, (Passing.weighing ((law j).acquired h.books j (h.factsAt died (law j).moment) died
        (h.successorsAt (h.death died)) k)).elim 0 (·.partOf amount heir) = amount := fun amount =>
      weighing_single _ heir (by rw [acq]; simpa using pos) (fun p hp => by rw [acq]; simp [hp]) amount
    have hc' : ((c.records j heir).get k).elim 0 (·.basis) = pairBasis h.books j died heir k := cB
    unfold TaxTreatment.stepCost
    simp only [hcount, hwhole, hvalue, hbefore, hpart, hc']
    show _ = Passing.stepped _ _ _ (y.shares * (law j).parts h.books (h.factsAt died (law j).moment) died)
    split <;> omega
  -- the step-ups
  obtain ⟨-, -, hs4, hg4⟩ := run_rebases _ c e ch4 ran4 (steps_rebase h law (h.death died) price exchange c)
  have fin : ∀ m, h'.books.records j m = e.records j m := fun m => by rw [after.records]
  have all4 : ∀ op ∈ (h.steps law (h.death died) price exchange c).map (·.1), rebaseAt j heir k op = none ∨
      rebaseAt j heir k op = some ((c.records j heir).sharesAt k,
        (law j).stepCost h.books c j (h.factsAt died (law j).moment) died (h.successorsAt (h.death died)) price
          (exchange j) heir k) := by
    intro op mem
    obtain ⟨j', member, key, rfl, -⟩ := mem_steps mem
    simp only [rebaseAt]
    split
    · rename_i at_
      obtain ⟨rfl, rfl, rfl⟩ := at_
      exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨?_, ?_⟩
  · rw [fin heir]
    show (e.records j heir).sharesAt k = _
    rw [hs4]
    exact cS
  · rw [fin heir]
    by_cases ex : ∃ op ∈ (h.steps law (h.death died) price exchange c).map (·.1), rebaseAt j heir k op ≠ none
    · rw [(hg4 j heir k).2 _ all4 ex]
      obtain ⟨op, mem, hop⟩ := ex
      obtain ⟨j', member, key, rfl, acqpos⟩ := mem_steps mem
      have at_ : j' = j ∧ member = heir ∧ key = k := by
        by_contra hn
        simp [rebaseAt, hn] at hop
      obtain ⟨rfl, rfl, rfl⟩ := at_
      simp only [dd] at acqpos
      rw [acq] at acqpos
      exact hV (by simpa using acqpos)
    · have none4 : ∀ op ∈ (h.steps law (h.death died) price exchange c).map (·.1), rebaseAt j heir k op = none :=
        fun op mem => by
          by_contra hn
          exact ex ⟨op, mem, hn⟩
      rw [(hg4 j heir k).1 none4, cB]
      have zero : stepReach h law died j died k t n y + stepReach h law died j heir k t n y = 0 := by
        by_contra hpos
        have pos := Nat.pos_of_ne_zero hpos
        apply ex
        have b1 := h.books.block_le t n y found j died
        have b2 := h.books.block_le t n y found j heir
        rw [keyT] at b1 b2
        have r1 := stepReach_none h law died j died k t n y
        have r2 := stepReach_none h law died j heir k t n y
        have held : 0 < (c.records j heir).sharesAt k := by
          show 0 < sharesIn ((c.records j heir).get k)
          rw [cS]
          unfold pairShares
          simp only [Record.sharesAt] at b1 b2
          omega
        have some : 0 < Holdings.slotsSum
            (fun slot block => if h.books.keyOf t slot block.security j = k then block.shares else 0) 0
            (h.books.holdings.lots t) := by
          have := Holdings.slotsSum_le
            (fun slot block => if h.books.keyOf t slot block.security j = k then block.shares else 0) 0
            (h.books.holdings.lots t) n y found
          simp only [Nat.zero_add, keyT, ↓reduceIte] at this
          have := y.shares_pos
          omega
        exact ⟨_, steps_mem (d := h.death died) j heir k (by rw [dd, acq]; simpa using pos) held t some,
          by simp [rebaseAt]⟩
      rw [zero]
      exact (Passing.stepped_none _ _ _ wholePos).symm

omit [DecidableEq Jc] in
/-- A member whose shares under a key they hold a country deems sold, some account holding some of them,
has a deemed sale under it. -/
theorem rules_mem {h : Household Jc Pn Ac Sc Wr Status Item Carry} {law : Laws Jc Pn Wr Status Rates year}
    {d : Death Pn} {price : Sc → ℕ} {exchange : Jc → ℕ → ℕ} {a : Books Jc Pn Ac Sc Wr} (j : Jc) (member : Pn)
    (key : Key Ac Sc) (held : 0 < (a.records j member).sharesAt key) (acc : Ac)
    (some : 0 < Holdings.slotsSum ((law j).reached a j (h.factsAt d.died (law j).moment) d.died
      (h.successorsAt d) .deemSale member key (fun _ => 1) acc) 0 (a.holdings.lots acc)) :
    Books.Op.deemSale j member key
        (a.holdings.sum ((law j).reached a j (h.factsAt d.died (law j).moment) d.died (h.successorsAt d)
          .deemSale member key fun _ => 1))
        (exchange j (Share.cents (a.holdings.sum ((law j).reached a j (h.factsAt d.died (law j).moment)
          d.died (h.successorsAt d) .deemSale member key price)))) ∈
      (h.rules law d price exchange a).map (·.1) := by
  have hkey : key ∈ (a.records j member).entries.map (·.1) := by
    by_contra absent
    have := Record.find_eq_none key _ absent
    simp [Record.sharesAt, Record.get, this, sharesIn] at held
  have isSome : ((FinEnum.toList Ac).find? fun account => decide (0 < Holdings.slotsSum
      ((law j).reached a j (h.factsAt d.died (law j).moment) d.died (h.successorsAt d) .deemSale member key
        (fun _ => 1) account) 0 (a.holdings.lots account))).isSome :=
    List.find?_isSome.mpr ⟨acc, FinEnum.mem_toList acc, by simpa using some⟩
  obtain ⟨acc', hfind⟩ := Option.isSome_iff_exists.mp isSome
  refine List.mem_map.mpr ⟨(_, acc'), ?_, rfl⟩
  simp only [Household.rules, TaxTreatment.atDeathOn, List.mem_flatMap, List.mem_filterMap,
    List.mem_singleton, exists_eq_left]
  refine ⟨j, FinEnum.mem_toList j, member, FinEnum.mem_toList member, key, hkey, ?_⟩
  simp only [hfind, Option.bind_some, Passing.op, Option.map_some]

/-- **The dead owner's record under a pool's key through a death's deemed sales**, in a country that
counts a block as its owners hold it, every block under the key that has some of the dead owner's shares
sitting in one account `t`. Where the country deems the dead owner's share of that account sold and they
hold shares under the key, the first passes leave every record under the key as it was and the deemed
sales give the dead owner's the value of all of those shares at once, counted in the country's currency;
otherwise the deemed sales leave the dead owner's record under the key as the first passes left it. -/
theorem rules_died (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (price : Sc → ℕ) (exchange : Jc → ℕ → ℕ) (died : Pn) (j : Jc) (t : Ac) (sec : Sc)
    {a b : Books Jc Pn Ac Sc Wr} {ch1 ch2 : Jc → Pn → Change}
    (ran1 : h.books.run ((h.firstPasses law (h.death died)).map (·.1)) = some (a, ch1))
    (ran2 : a.run ((h.rules law (h.death died) price exchange a).map (·.1)) = some (b, ch2))
    (pa : a.pools = h.books.pools) (wa : a.holdings.wrapper = h.books.holdings.wrapper)
    (la : ∀ (acc : Ac) (s : ℕ), (a.holdings.lots acc)[s]? =
      if h.deemedBlock law (h.death died) acc s = true then (h.books.holdings.lots acc)[s]?
      else ((h.books.holdings.lots acc)[s]?).map
        (Option.map (Block.pass · died (h.successorsAt (h.death died) acc))))
    (home : ∀ acc s held, (h.books.holdings.lots acc)[s]? = some (some held) →
      h.books.keyOf acc s held.security j = .pool sec → 0 < held.owners.weightOf died → acc = t)
    (counts : ∀ holding owners surv, (law j).counts holding owners died surv = owners) :
    ((((law j).shelters (h.books.holdings.wrapper t) = false ∧
        (law j).passing (h.factsAt died (law j).moment) died (h.successorsAt (h.death died)) t = .deemSale) ∧
        0 < (h.books.records j died).sharesAt (.pool sec)) →
      (∀ m, (a.records j m).get (.pool sec) = (h.books.records j m).get (.pool sec)) ∧
      basisIn ((b.records j died).get (.pool sec)) =
        exchange j (Share.cents ((h.books.records j died).sharesAt (.pool sec) * price sec))) ∧
    (¬(((law j).shelters (h.books.holdings.wrapper t) = false ∧
        (law j).passing (h.factsAt died (law j).moment) died (h.successorsAt (h.death died)) t = .deemSale) ∧
        0 < (h.books.records j died).sharesAt (.pool sec)) →
      (b.records j died).get (.pool sec) = (a.records j died).get (.pool sec)) := by
  have dd : (h.death died).died = died := rfl
  generalize hk : (Key.pool sec : Key Ac Sc) = k at home ⊢
  -- a block of the books between the passes that has some of the dead owner's shares has not passed
  have mid : ∀ acc s blk, (a.holdings.lots acc)[s]? = some (some blk) → 0 < blk.owners.weightOf died →
      (h.books.holdings.lots acc)[s]? = some (some blk) ∧ h.deemedBlock law (h.death died) acc s = true := by
    intro acc s blk fnd pos
    rw [la acc s] at fnd
    split at fnd
    · rename_i hdb
      exact ⟨fnd, hdb⟩
    · simp only [Option.map_eq_some_iff] at fnd
      obtain ⟨o1, -, held0, -, rfl⟩ := fnd
      rw [weight_passed held0 died _ (died_out h died acc)] at pos
      omega
  have keyA : ∀ acc s sc, a.keyOf acc s sc j = h.books.keyOf acc s sc j := fun acc s sc => by
    simp [Books.keyOf, pa, wa]
  have reachA : ∀ m w acc s blk, (law j).reached a j (h.factsAt died (law j).moment) died
      (h.successorsAt (h.death died)) .deemSale m k w acc s blk =
      if (law j).shelters (h.books.holdings.wrapper acc) = false ∧
          (law j).passing (h.factsAt died (law j).moment) died (h.successorsAt (h.death died)) acc = .deemSale ∧
          h.books.keyOf acc s blk.security j = k
      then (if m = died then blk.owners.weightOf died else 0) * w blk.security else 0 := by
    intro m w acc s blk
    unfold TaxTreatment.reached
    rw [counts, counted_own, keyA, wa]
  obtain ⟨-, -, -, hg2⟩ := run_rebases _ a b ch2 ran2 (rules_rebase h law (h.death died) price exchange a)
  refine ⟨fun ⟨ds, qpos⟩ => ?_, fun nds => ?_⟩
  · -- deemed: the first passes leave the records under the key
    have far : ∀ x ∈ slotsWhere h (fun account slot => !h.deemedBlock law (h.death died) account slot),
        ∀ held, (h.books.holdings.lots x.1)[x.2]? = some (some held) →
        h.books.keyOf x.1 x.2 held.security j = k → held.owners.weightOf died = 0 := by
      rintro ⟨xa, xs⟩ hx held fnd e
      by_contra hw
      have pos := Nat.pos_of_ne_zero hw
      have ht : xa = t := home xa xs held fnd e pos
      subst ht
      have hdb : h.deemedBlock law (h.death died) xa xs = true := by
        unfold Household.deemedBlock
        rw [List.any_eq_true]
        refine ⟨j, FinEnum.mem_toList j, ?_⟩
        simp only [fnd, decide_eq_true_eq, dd]
        unfold TaxTreatment.reached
        rw [counts, counted_own]
        simp [ds.1, ds.2, pos]
      have := (mem_slotsWhere h _ xa xs).mp hx
      simp [hdb] at this
    rw [Household.firstPasses, passesWhere_ops] at ran1
    have sameA : ∀ m, (a.records j m).get k = (h.books.records j m).get k :=
      run_passOps_same died _ (died_out h died) j k _ h.books a ch1 ran1 far
    have qa : (a.records j died).sharesAt k = (h.books.records j died).sharesAt k :=
      congrArg sharesIn (sameA died)
    have nA : a.holdings.sum ((law j).reached a j (h.factsAt died (law j).moment) died
        (h.successorsAt (h.death died)) .deemSale died k fun _ => 1) = (a.records j died).sharesAt k := by
      rw [a.agrees]
      unfold Holdings.sharesUnder
      apply sum_congr_held
      intro acc s blk fnd
      rw [reachA, Holdings.under_eq]
      have ek : Key.of (a.pools j) a.holdings.wrapper acc s blk.security = h.books.keyOf acc s blk.security j :=
        keyA acc s _
      rw [ek]
      by_cases e : h.books.keyOf acc s blk.security j = k
      · by_cases pos : 0 < blk.owners.weightOf died
        · have ht := home acc s blk (mid acc s blk fnd pos).1 e pos
          subst ht
          simp [e, ds.1, ds.2]
        · have : blk.owners.weightOf died = 0 := by omega
          simp [this]
      · simp [e]
    have vA : a.holdings.sum ((law j).reached a j (h.factsAt died (law j).moment) died
        (h.successorsAt (h.death died)) .deemSale died k price) = (a.records j died).sharesAt k * price sec := by
      rw [← nA, ← sum_mul_const]
      apply sum_congr_held
      intro acc s blk fnd
      rw [reachA, reachA]
      by_cases e : h.books.keyOf acc s blk.security j = k
      · have : blk.security = sec := keyOf_pool (e.trans hk.symm)
        simp [this]
      · simp [e]
    have allD : ∀ op ∈ (h.rules law (h.death died) price exchange a).map (·.1), rebaseAt j died k op = none ∨
        rebaseAt j died k op = some ((a.records j died).sharesAt k,
          exchange j (Share.cents ((h.books.records j died).sharesAt k * price sec))) := by
      intro op mem
      obtain ⟨j', member, key, account, rfl, -⟩ := mem_rules mem
      simp only [rebaseAt]
      split
      · rename_i at_
        obtain ⟨rfl, rfl, rfl⟩ := at_
        right
        simp only [dd, nA, vA, qa]
      · exact Or.inl rfl
    have exD : ∃ op ∈ (h.rules law (h.death died) price exchange a).map (·.1), rebaseAt j died k op ≠ none := by
      have hpos : 0 < a.holdings.sum ((law j).reached a j (h.factsAt died (law j).moment) died
          (h.successorsAt (h.death died)) .deemSale died k fun _ => 1) := by
        rw [nA, qa]
        exact qpos
      obtain ⟨acc, hacc⟩ := sum_pos_account _ _ hpos
      exact ⟨_, rules_mem (d := h.death died) j died k (by rw [qa]; exact qpos) acc hacc, by simp [rebaseAt]⟩
    exact ⟨sameA, (hg2 j died k).2 _ allD exD⟩
  · -- not deemed: no deemed sale of the dead owner's record under the key
    refine (hg2 j died k).1 fun op mem => ?_
    obtain ⟨j', member, key, account, rfl, pos⟩ := mem_rules mem
    simp only [rebaseAt]
    split
    · rename_i at_
      obtain ⟨rfl, rfl, rfl⟩ := at_
      exfalso
      obtain ⟨i, blk, fnd, hp⟩ := slotsSum_pos_exists' _ 0 _ pos
      simp only [dd, Nat.zero_add] at hp
      rw [reachA] at hp
      split at hp
      · rename_i cond
        simp only [↓reduceIte, Nat.mul_one] at hp
        obtain ⟨f0, -⟩ := mid account i blk fnd hp
        have ht := home account i blk f0 cond.2.2 hp
        subst ht
        have le := h.books.block_le account i blk f0 j' member
        rw [cond.2.2] at le
        exact nds ⟨⟨cond.1, cond.2.1⟩, by omega⟩
      · omega
    · rfl

/-- **A pool's cost after a death, in a country that pools, counts a block as its owners hold it and
never steps up**: every block that falls under the pool's key and has some of the dead owner's shares
sitting in one account, whose share of theirs passes to one survivor, the survivor's record under the
key holds the shares the two held. Its cost is the survivor's own cost and, where the country deems the
dead owner's share of that account sold and they hold shares under the key, the value of those shares
(all of them at once, counted in the country's currency); otherwise the dead owner's cost. -/
theorem die_pool (h : Household Jc Pn Ac Sc Wr Status Item Carry) (law : Laws Jc Pn Wr Status Rates year)
    (price : Sc → ℕ) (exchange : Jc → ℕ → ℕ) (date : Date) (died : Pn)
    {h' : Household Jc Pn Ac Sc Wr Status Item Carry} {ops : List (Books.Op Jc Pn Ac Sc)}
    (hd : h.die law price exchange date died = some (h', ops))
    (j : Jc) (heir : Pn) (hne : heir ≠ died) (t : Ac) (sec : Sc)
    (home : ∀ acc s held, (h.books.holdings.lots acc)[s]? = some (some held) →
      h.books.keyOf acc s held.security j = .pool sec → 0 < held.owners.weightOf died → acc = t)
    (sole : (h.successorsAt (h.death died) t).owners = [(heir, 1)])
    (counts : ∀ holding owners surv, (law j).counts holding owners died surv = owners)
    (nostep : ∀ st sp, (law j).atDeath st sp ≠ .stepUp) :
    sharesIn ((h'.books.records j heir).get (.pool sec)) = pairShares h.books j died heir (.pool sec) ∧
      (((law j).shelters (h.books.holdings.wrapper t) = false ∧
          (law j).passing (h.factsAt died (law j).moment) died (h.successorsAt (h.death died)) t = .deemSale) ∧
          0 < (h.books.records j died).sharesAt (.pool sec) →
        basisIn ((h'.books.records j heir).get (.pool sec)) =
          exchange j (Share.cents ((h.books.records j died).sharesAt (.pool sec) * price sec)) +
            basisIn ((h.books.records j heir).get (.pool sec))) ∧
      (¬(((law j).shelters (h.books.holdings.wrapper t) = false ∧
          (law j).passing (h.factsAt died (law j).moment) died (h.successorsAt (h.death died)) t = .deemSale) ∧
          0 < (h.books.records j died).sharesAt (.pool sec)) →
        basisIn ((h'.books.records j heir).get (.pool sec)) = pairBasis h.books j died heir (.pool sec)) := by
  obtain ⟨a, b, c, e, ch1, ch2, ch3, ch4, ran1, ran2, ran3, ran4, after, ⟨pa, wa, -, la⟩, ⟨hb, pb⟩,
    ⟨pc, wc, -, lc⟩, -⟩ := die_trace h law price exchange date died hd
  have rd := rules_died h law price exchange died j t sec ran1 ran2 pa wa la home counts
  have dd : (h.death died).died = died := rfl
  generalize hk : (Key.pool sec : Key Ac Sc) = k at home rd ⊢
  -- a block of the books between the passes that has some of the dead owner's shares has not passed
  have mid : ∀ acc s blk, (a.holdings.lots acc)[s]? = some (some blk) → 0 < blk.owners.weightOf died →
      (h.books.holdings.lots acc)[s]? = some (some blk) ∧ h.deemedBlock law (h.death died) acc s = true := by
    intro acc s blk fnd pos
    rw [la acc s] at fnd
    split at fnd
    · rename_i hdb
      exact ⟨fnd, hdb⟩
    · simp only [Option.map_eq_some_iff] at fnd
      obtain ⟨o1, -, held0, -, rfl⟩ := fnd
      rw [weight_passed held0 died _ (died_out h died acc)] at pos
      omega
  have keyA : ∀ acc s sc, a.keyOf acc s sc j = h.books.keyOf acc s sc j := fun acc s sc => by
    simp [Books.keyOf, pa, wa]
  have reachA : ∀ m w acc s blk, (law j).reached a j (h.factsAt died (law j).moment) died
      (h.successorsAt (h.death died)) .deemSale m k w acc s blk =
      if (law j).shelters (h.books.holdings.wrapper acc) = false ∧
          (law j).passing (h.factsAt died (law j).moment) died (h.successorsAt (h.death died)) acc = .deemSale ∧
          h.books.keyOf acc s blk.security j = k
      then (if m = died then blk.owners.weightOf died else 0) * w blk.security else 0 := by
    intro m w acc s blk
    unfold TaxTreatment.reached
    rw [counts, counted_own, keyA, wa]
  have K0 : ∀ acc s held, (h.books.holdings.lots acc)[s]? = some (some held) →
      h.books.keyOf acc s held.security j = k → 0 < held.owners.weightOf died →
      (h.successorsAt (h.death died) acc).owners = [(heir, 1)] := fun acc s held fnd e pos => by
    rw [home acc s held fnd e pos]
    exact sole
  have Kb : ∀ acc s held, (b.holdings.lots acc)[s]? = some (some held) → b.keyOf acc s held.security j = k →
      0 < held.owners.weightOf died → (h.successorsAt (h.death died) acc).owners = [(heir, 1)] := by
    intro acc s held fnd e pos
    rw [hb] at fnd
    have e' : h.books.keyOf acc s held.security j = k := by
      rw [← keyA]
      simpa [Books.keyOf, pb, hb] using e
    exact K0 acc s held (mid acc s held fnd pos).1 e' pos
  -- the passes keep the pair
  rw [Household.firstPasses, passesWhere_ops] at ran1
  obtain ⟨s1, z1⟩ := run_passOps_pairs died heir hne _ (died_out h died) j k _ h.books a ch1 ran1 K0
  rw [Household.lastPasses, passesWhere_ops] at ran3
  obtain ⟨s3, z3⟩ := run_passOps_pairs died heir hne _ (died_out h died) j k _ b c ch3 ran3 Kb
  -- the deemed sales leave the survivor's record
  obtain ⟨-, -, hs2, hg2⟩ := run_rebases _ a b ch2 ran2 (rules_rebase h law (h.death died) price exchange a)
  have noneH : ∀ op ∈ (h.rules law (h.death died) price exchange a).map (·.1), rebaseAt j heir k op = none := by
    intro op mem
    obtain ⟨j', member, key, account, rfl, pos⟩ := mem_rules mem
    simp only [rebaseAt]
    split
    · rename_i at_
      obtain ⟨rfl, rfl, rfl⟩ := at_
      exfalso
      obtain ⟨i, blk, -, hp⟩ := slotsSum_pos_exists' _ 0 _ pos
      simp only [dd] at hp
      rw [reachA] at hp
      simp [hne] at hp
    · rfl
  -- no step-up in this country
  obtain ⟨-, -, -, hg4⟩ := run_rebases _ c e ch4 ran4 (steps_rebase h law (h.death died) price exchange c)
  have none4 : ∀ m, ∀ op ∈ (h.steps law (h.death died) price exchange c).map (·.1), rebaseAt j m k op = none := by
    intro m op mem
    obtain ⟨j', member, key, rfl, acqpos⟩ := mem_steps mem
    simp only [rebaseAt]
    split
    · rename_i at_
      obtain ⟨rfl, rfl, rfl⟩ := at_
      exfalso
      simp only [dd] at acqpos
      rw [TaxTreatment.acquired, sum_zero_held _ _ (fun acc s blk _ => by
        have r : ∀ p, (law j').steppedParts h.books j' (h.factsAt died (law j').moment) died
            (h.successorsAt (h.death died)) p key acc s blk = 0 := by
          intro p
          unfold TaxTreatment.steppedParts
          split
          · rename_i cond
            exact absurd cond.2.1 (nostep _ _)
          · rfl
        simp [r, partOf_nothing])] at acqpos
      omega
    · rfl
  have fin : ∀ m, h'.books.records j m = e.records j m := fun m => by rw [after.records]
  have gone := gone_of_passed h died c (fun acc s => ⟨id, by
    rw [lc acc s]; rcases (h.books.holdings.lots acc)[s]? with _ | _ | _ <;> rfl⟩) j k
  have eS : sharesIn ((h'.books.records j heir).get k) = pairShares b j died heir k := by
    rw [fin, (hg4 j heir k).1 (none4 heir)]
    have := s3
    unfold pairShares at this
    rw [gone] at this
    simpa [sharesIn, pairShares] using this
  have eB : basisIn ((h'.books.records j heir).get k) = pairBasis b j died heir k := by
    rw [fin, (hg4 j heir k).1 (none4 heir)]
    have := z3
    unfold pairBasis at this
    rw [gone] at this
    simpa [basisIn, pairBasis] using this
  have sbS : pairShares b j died heir k = pairShares h.books j died heir k := by
    rw [← s1]
    show (b.records j died).sharesAt k + (b.records j heir).sharesAt k =
      (a.records j died).sharesAt k + (a.records j heir).sharesAt k
    rw [hs2 j died, hs2 j heir]
  refine ⟨eS.trans sbS, fun ⟨ds, qpos⟩ => ?_, fun nds => ?_⟩
  · obtain ⟨sameA, hbD⟩ := rd.1 ⟨ds, qpos⟩
    rw [eB]
    unfold pairBasis
    rw [hbD, (hg2 j heir k).1 noneH, sameA heir]
  · rw [eB]
    unfold pairBasis
    rw [rd.2 nds, (hg2 j heir k).1 noneH]
    exact z1

end Die

end Merrillfront.Simulator.Ledger.Tie
