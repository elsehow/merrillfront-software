module

public import Merrillfront.Simulator.Ledger.TieDeath

/-!
# A death's history, operation by operation

A death's history is passes, step-ups, deemed sales and one retitling (`Household.dieWith`). This file
says what such histories do to the blocks and to two members' records under one key, on any books:

* a pass changes one block's owners, and no record under a key the block does not fall under, nor any
  record when the dead owner holds none of the block (`pass_lots`, `pass_get_same`);
* a pass to one successor keeps what the dead owner's record and the successor's hold between them
  under the block's key, shares and cost (`pass_pair`);
* a run of passes of distinct slots passes each of them once (`run_passOps_lots`) and keeps the pair
  (`run_passOps_pairs`), or every record under a key none of them reaches (`run_passOps_same`);
* a run of step-ups and deemed sales changes no block and no record's shares, leaves an entry none of
  them names as it was, and gives an entry they rebase whole the cost they say (`run_rebases`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Merrillfront

section Records

variable {K : Type} [DecidableEq K]

/-- A slot with no shares is empty. -/
theorem slot_none_of_shares {x : Option Lot} (h : sharesIn x = 0) : x = none := by
  cases x with
  | none => rfl
  | some lot =>
    have := lot.held
    simp only [sharesIn, Option.elim_some] at h
    omega

/-- A take leaves every other key's entry as it was. -/
theorem get_take_ne {r after : Record K} {κ : K} {n cost : ℕ} (h : r.take κ n = some (after, cost)) (k : K)
    (hk : k ≠ κ) : after.get k = r.get k := by
  obtain ⟨held, -, -, -, -, rfl⟩ := Record.take_accepted r after κ n cost h
  simp [Record.get_set, hk]

/-- **A pass between two records keeps what they hold between them** under the key: shares and cost. -/
theorem passRec_pair (rd rh : Record K) (κ : K) (w : ℕ) (le : w ≤ rd.sharesAt κ) :
    sharesIn ((passRec rd rh κ w).1.get κ) + sharesIn ((passRec rd rh κ w).2.get κ)
        = sharesIn (rd.get κ) + sharesIn (rh.get κ) ∧
      basisIn ((passRec rd rh κ w).1.get κ) + basisIn ((passRec rd rh κ w).2.get κ)
        = basisIn (rd.get κ) + basisIn (rh.get κ) := by
  unfold passRec
  by_cases pos : 0 < w
  · simp only [pos, ↓reduceDIte]
    have some := (Record.take_isSome rd κ w).mpr ⟨pos, le⟩
    obtain ⟨⟨after, c⟩, took⟩ := Option.isSome_iff_exists.mp some
    simp only [took]
    obtain ⟨held, found, -, enough, rfl, rfl⟩ := Record.take_accepted rd after κ w c took
    have s := held.shares_less w enough
    have bz := held.basis_less w enough
    simp only [Record.put, Record.get_set, ↓reduceIte, found]
    cases rh.get κ <;> simp only [sharesIn, basisIn, Lot.add, Option.elim_some, Option.elim_none] at * <;>
      omega
  · simp [pos]

/-- **A rebase of the whole of an entry** gives it the value as its cost, and reports the cost it had. -/
theorem rebase_whole {r r2 : Record K} {κ : K} {n v cost : ℕ} (h : r.rebase κ n v = some (r2, cost))
    (all : r.sharesAt κ = n) : basisIn (r2.get κ) = v ∧ cost = basisIn (r.get κ) := by
  unfold Record.rebase at h
  by_cases pos : 0 < n
  · simp only [pos, ↓reduceDIte, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨tk, c0, ht, rfl, rfl⟩ := h
    obtain ⟨held, found, -, enough, rfl, rfl⟩ := Record.take_accepted r tk κ n _ ht
    have hn : n = held.shares := by simpa [Record.sharesAt, found, sharesIn] using all.symm
    subst hn
    simp [Record.put, Record.get_set, Lot.less, basisIn, found, Lot.basisOf_all]
  · simp [pos] at h

end Records

section Run

variable {Jc Pn Ac Sc Wr : Type} [DecidableEq Pn] [DecidableEq Ac] [DecidableEq Sc] [Fintype Ac]

/-- No part of nothing is anyone's. -/
theorem partOf_nothing (o : Ownership Pn) (m : Pn) : o.partOf 0 m = 0 := by
  have h := Ownership.amountOf_le_sum m (o.divide 0)
  rw [(o.divide_whole 0).2.2] at h
  exact Nat.le_zero.mp h

omit [DecidableEq Sc] in
/-- Once a block has passed, the dead owner holds none of it. -/
theorem weight_passed (held : Block Pn Sc) (d : Pn) (o : Ownership Pn) (out : d ∉ o.members) :
    (held.pass d o).owners.weightOf d = 0 := by
  have w : o.weightOf d = 0 := Ownership.amountOf_eq_zero d o.owners out
  simp [Block.pass, Ownership.weightOf_passShares, Ownership.partOf_eq_zero o _ d w]

/-- A pass of a slot that holds no block does nothing. -/
theorem pass_absent (b : Books Jc Pn Ac Sc Wr) (a : Ac) (slot : ℕ) (d : Pn) (o : Ownership Pn)
    (valued : Jc → Option Valued) (h : ∀ held, (b.holdings.lots a)[slot]? ≠ some (some held)) :
    b.pass a slot d o valued = (b, 0) := by
  unfold Books.pass
  split
  · rename_i held found
    exact absurd found (h held)
  · rfl

/-- **What a pass does to the holdings**: the block in the slot passes, and nothing else changes. -/
theorem pass_lots (b : Books Jc Pn Ac Sc Wr) (a : Ac) (slot : ℕ) (d : Pn) (o : Ownership Pn)
    (valued : Jc → Option Valued) :
    (b.pass a slot d o valued).1.pools = b.pools ∧
      (b.pass a slot d o valued).1.holdings.wrapper = b.holdings.wrapper ∧
      (b.pass a slot d o valued).1.holdings.holding = b.holdings.holding ∧
      ∀ a' s', ((b.pass a slot d o valued).1.holdings.lots a')[s']? =
        if a' = a ∧ s' = slot then ((b.holdings.lots a)[slot]?).map (Option.map (·.pass d o))
        else (b.holdings.lots a')[s']? := by
  by_cases found : ∃ held, (b.holdings.lots a)[slot]? = some (some held)
  · obtain ⟨held, found⟩ := found
    obtain ⟨-, hw, hh, hp, hl⟩ := Books.pass_frame_gen b a slot d o valued held found
    refine ⟨hp, hw, hh, fun a' s' => ?_⟩
    rw [hl]
    by_cases ha : a' = a
    · subst ha
      have lt : slot < (b.holdings.lots a').length := (List.getElem?_eq_some_iff.mp found).1
      by_cases hs : s' = slot
      · subst hs
        rw [found]
        simp [lt]
      · simp [hs, List.getElem?_set_ne (Ne.symm hs)]
    · simp [ha]
  · have none : ∀ held, (b.holdings.lots a)[slot]? ≠ some (some held) := fun held e => found ⟨held, e⟩
    rw [pass_absent b a slot d o valued none]
    refine ⟨rfl, rfl, rfl, fun a' s' => ?_⟩
    split
    · rename_i e
      obtain ⟨rfl, rfl⟩ := e
      rcases hx : (b.holdings.lots a')[s']? with _ | (_ | held)
      · rfl
      · rfl
      · exact absurd hx (none held)
    · rfl

/-- **A pass changes no record under a key its block does not fall under**, and none at all when the dead
owner holds none of the block. -/
theorem pass_get_same (b : Books Jc Pn Ac Sc Wr) (a : Ac) (slot : ℕ) (d : Pn) (o : Ownership Pn) (j : Jc)
    (k : Key Ac Sc)
    (far : ∀ held, (b.holdings.lots a)[slot]? = some (some held) → b.keyOf a slot held.security j = k →
      held.owners.weightOf d = 0) (m : Pn) :
    ((b.pass a slot d o (fun _ => none)).1.records j m).get k = (b.records j m).get k := by
  unfold Books.pass
  split
  · rename_i held found
    have far := far held found
    simp only [Books.enter, Books.leave, Books.dying]
    by_cases w0 : held.owners.weightOf d = 0
    · simp [w0, Record.take_zero, partOf_nothing]
    · have hk : k ≠ b.keyOf a slot held.security j := fun e => w0 (far e.symm)
      have left : ∀ m', (((b.records j m').take (b.keyOf a slot held.security j)
          (if m' = d then held.owners.weightOf d else 0)).getD (b.records j m', 0)).1.get k =
          (b.records j m').get k := by
        intro m'
        cases ht : (b.records j m').take (b.keyOf a slot held.security j)
            (if m' = d then held.owners.weightOf d else 0) with
        | none => rfl
        | some t =>
          obtain ⟨after, c⟩ := t
          exact get_take_ne ht k hk
      split
      · simp only [Record.put, Record.get_set, hk, ↓reduceIte]
        exact left m
      · exact left m
  · rfl

/-- **A pass to one successor keeps what the dead owner and the successor hold between them** under the
block's key, in every country: shares and cost. -/
theorem pass_pair (b : Books Jc Pn Ac Sc Wr) (a : Ac) (slot : ℕ) (d h : Pn) (o : Ownership Pn)
    (he : o.owners = [(h, 1)]) (hne : h ≠ d) (held : Block Pn Sc)
    (found : (b.holdings.lots a)[slot]? = some (some held)) (j : Jc) :
    sharesIn (((b.pass a slot d o (fun _ => none)).1.records j d).get (b.keyOf a slot held.security j)) +
        sharesIn (((b.pass a slot d o (fun _ => none)).1.records j h).get (b.keyOf a slot held.security j))
        = sharesIn ((b.records j d).get (b.keyOf a slot held.security j)) +
          sharesIn ((b.records j h).get (b.keyOf a slot held.security j)) ∧
      basisIn (((b.pass a slot d o (fun _ => none)).1.records j d).get (b.keyOf a slot held.security j)) +
        basisIn (((b.pass a slot d o (fun _ => none)).1.records j h).get (b.keyOf a slot held.security j))
        = basisIn ((b.records j d).get (b.keyOf a slot held.security j)) +
          basisIn ((b.records j h).get (b.keyOf a slot held.security j)) := by
  have rd := Books.pass_records_sole b a slot d h o he hne held found j d
  have rh := Books.pass_records_sole b a slot d h o he hne held found j h
  rw [rd, rh]
  simp only [Ne.symm hne, ↓reduceIte]
  exact passRec_pair _ _ _ _ (b.block_le a slot held found j d)

end Run

section Runs

variable {Jc Pn Ac Sc Wr : Type} [DecidableEq Jc] [DecidableEq Pn] [DecidableEq Ac] [DecidableEq Sc]
  [Fintype Ac]

/-- The shares two members' records hold between them under a key. -/
def pairShares (b : Books Jc Pn Ac Sc Wr) (j : Jc) (d h : Pn) (k : Key Ac Sc) : ℕ :=
  sharesIn ((b.records j d).get k) + sharesIn ((b.records j h).get k)

/-- The cost two members' records hold between them under a key. -/
def pairBasis (b : Books Jc Pn Ac Sc Wr) (j : Jc) (d h : Pn) (k : Key Ac Sc) : ℕ :=
  basisIn ((b.records j d).get k) + basisIn ((b.records j h).get k)

/-- The passes of the slots `l` at `d`'s death, each account's to `succ` of it. -/
def passOps (d : Pn) (succ : Ac → Ownership Pn) (l : List (Ac × ℕ)) : List (Books.Op Jc Pn Ac Sc) :=
  l.map fun x => .pass x.1 x.2 d (succ x.1) fun _ => none

theorem run_cons {b b' : Books Jc Pn Ac Sc Wr} {op : Books.Op Jc Pn Ac Sc} {rest : List (Books.Op Jc Pn Ac Sc)}
    {ch : Jc → Pn → Change} (h : b.run (op :: rest) = some (b', ch)) :
    ∃ b1 c1 c2, b.step op = some (b1, c1) ∧ b1.run rest = some (b', c2) := by
  simp only [Books.run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨next, first, stepped, after, later, ran, rfl, -⟩ := h
  exact ⟨next, first, later, stepped, ran⟩

/-- A booked history ran. -/
theorem run_of_book (date : Date) :
    ∀ (ops : List (Books.Op Jc Pn Ac Sc × Ac)) (b b' : Books Jc Pn Ac Sc Wr) (r r' : Books.Register Jc Pn Ac Sc Wr),
      Books.book date ops b r = some (b', r') → ∃ ch, b.run (ops.map (·.1)) = some (b', ch)
  | [], b, b', r, r', h => by
    simp only [Books.book, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨0, rfl⟩
  | (op, account) :: rest, b, b', r, r', h => by
    simp only [Books.book, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨next, c, st, booked⟩ := h
    obtain ⟨ch, ran⟩ := run_of_book date rest next b' _ r' booked
    exact ⟨c + ch, by simp [Books.run, st, ran]⟩

omit [DecidableEq Jc] in
/-- A pass keeps the pair under a key when the block's shares of the dead owner under that key pass to
the other of the pair alone. -/
theorem pass_pairs (b : Books Jc Pn Ac Sc Wr) (a : Ac) (slot : ℕ) (d h : Pn) (hne : h ≠ d) (o : Ownership Pn)
    (j : Jc) (k : Key Ac Sc)
    (sole : ∀ held, (b.holdings.lots a)[slot]? = some (some held) → b.keyOf a slot held.security j = k →
      0 < held.owners.weightOf d → o.owners = [(h, 1)]) :
    pairShares (b.pass a slot d o fun _ => none).1 j d h k = pairShares b j d h k ∧
      pairBasis (b.pass a slot d o fun _ => none).1 j d h k = pairBasis b j d h k := by
  by_cases hit : ∃ held, (b.holdings.lots a)[slot]? = some (some held) ∧ b.keyOf a slot held.security j = k ∧
      0 < held.owners.weightOf d
  · obtain ⟨held, found, rfl, pos⟩ := hit
    exact pass_pair b a slot d h o (sole held found rfl pos) hne held found j
  · have far : ∀ held, (b.holdings.lots a)[slot]? = some (some held) → b.keyOf a slot held.security j = k →
        held.owners.weightOf d = 0 := fun held found hk => by
      by_contra hw
      exact hit ⟨held, found, hk, Nat.pos_of_ne_zero hw⟩
    unfold pairShares pairBasis
    rw [pass_get_same b a slot d o j k far d, pass_get_same b a slot d o j k far h]
    exact ⟨rfl, rfl⟩

/-- **A run of passes of distinct slots passes each of them once**, and changes nothing else of the
holdings. -/
theorem run_passOps_lots (d : Pn) (succ : Ac → Ownership Pn) :
    ∀ (l : List (Ac × ℕ)) (b b' : Books Jc Pn Ac Sc Wr) (ch : Jc → Pn → Change),
      b.run (passOps d succ l) = some (b', ch) → l.Nodup →
      b'.pools = b.pools ∧ b'.holdings.wrapper = b.holdings.wrapper ∧
        b'.holdings.holding = b.holdings.holding ∧
        ∀ a s, (b'.holdings.lots a)[s]? =
          if (a, s) ∈ l then ((b.holdings.lots a)[s]?).map (Option.map (·.pass d (succ a)))
          else (b.holdings.lots a)[s]?
  | [], b, b', ch, h, _ => by
    simp only [passOps, List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | x :: rest, b, b', ch, h, nd => by
    rw [passOps, List.map_cons] at h
    obtain ⟨b1, c1, c2, st, ran⟩ := run_cons h
    simp only [Books.step, Option.some.injEq] at st
    have e1 : (b.pass x.1 x.2 d (succ x.1) fun _ => none).1 = b1 := by rw [st]
    subst e1
    obtain ⟨p1, w1, h1, l1⟩ := pass_lots b x.1 x.2 d (succ x.1) (fun _ => none)
    obtain ⟨hx, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨p2, w2, h2, l2⟩ := run_passOps_lots d succ rest _ b' c2 ran nd'
    refine ⟨p2.trans p1, w2.trans w1, h2.trans h1, fun a s => ?_⟩
    rw [l2 a s]
    by_cases e : (a, s) = x
    · subst e
      simp [hx, l1]
    · have e' : ¬(a = x.1 ∧ s = x.2) := fun ⟨e1, e2⟩ => e (Prod.ext e1 e2)
      simp only [List.mem_cons, e, false_or, l1 a s, e', ↓reduceIte]

/-- **A run of passes keeps the pair under a key** when every block that falls under it and has some of
the dead owner's shares passes to the other of the pair alone. -/
theorem run_passOps_pairs (d h : Pn) (hne : h ≠ d) (succ : Ac → Ownership Pn)
    (out : ∀ a, d ∉ (succ a).members) (j : Jc) (k : Key Ac Sc) :
    ∀ (l : List (Ac × ℕ)) (b b' : Books Jc Pn Ac Sc Wr) (ch : Jc → Pn → Change),
      b.run (passOps d succ l) = some (b', ch) →
      (∀ a s held, (b.holdings.lots a)[s]? = some (some held) → b.keyOf a s held.security j = k →
        0 < held.owners.weightOf d → (succ a).owners = [(h, 1)]) →
      pairShares b' j d h k = pairShares b j d h k ∧ pairBasis b' j d h k = pairBasis b j d h k
  | [], b, b', ch, hrun, _ => by
    simp only [passOps, List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -⟩ := hrun
    exact ⟨rfl, rfl⟩
  | x :: rest, b, b', ch, hrun, sole => by
    rw [passOps, List.map_cons] at hrun
    obtain ⟨b1, c1, c2, st, ran⟩ := run_cons hrun
    simp only [Books.step, Option.some.injEq] at st
    have e1 : (b.pass x.1 x.2 d (succ x.1) fun _ => none).1 = b1 := by rw [st]
    subst e1
    obtain ⟨p1, w1, -, l1⟩ := pass_lots b x.1 x.2 d (succ x.1) (fun _ => none)
    obtain ⟨s1, z1⟩ := pass_pairs b x.1 x.2 d h hne (succ x.1) j k (fun held => sole x.1 x.2 held)
    have inv : ∀ a s held, ((b.pass x.1 x.2 d (succ x.1) fun _ => none).1.holdings.lots a)[s]? = some (some held) →
        (b.pass x.1 x.2 d (succ x.1) fun _ => none).1.keyOf a s held.security j = k →
        0 < held.owners.weightOf d → (succ a).owners = [(h, 1)] := by
      intro a s held found hk pos
      rw [l1 a s] at found
      have hk' : b.keyOf a s held.security j = k := by simpa [Books.keyOf, p1, w1] using hk
      split at found
      · rename_i e
        obtain ⟨rfl, rfl⟩ := e
        simp only [Option.map_eq_some_iff] at found
        obtain ⟨o1, -, held0, -, rfl⟩ := found
        rw [weight_passed held0 d _ (out _)] at pos
        omega
      · exact sole a s held found hk' pos
    obtain ⟨s2, z2⟩ := run_passOps_pairs d h hne succ out j k rest _ b' c2 ran inv
    exact ⟨s2.trans s1, z2.trans z1⟩

/-- **A run of passes changes no record under a key** none of the passing blocks with some of the dead
owner's shares falls under. -/
theorem run_passOps_same (d : Pn) (succ : Ac → Ownership Pn) (out : ∀ a, d ∉ (succ a).members) (j : Jc)
    (k : Key Ac Sc) :
    ∀ (l : List (Ac × ℕ)) (b b' : Books Jc Pn Ac Sc Wr) (ch : Jc → Pn → Change),
      b.run (passOps d succ l) = some (b', ch) →
      (∀ x ∈ l, ∀ held, (b.holdings.lots x.1)[x.2]? = some (some held) → b.keyOf x.1 x.2 held.security j = k →
        held.owners.weightOf d = 0) →
      ∀ m, (b'.records j m).get k = (b.records j m).get k
  | [], b, b', ch, hrun, _ => by
    simp only [passOps, List.map_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -⟩ := hrun
    exact fun _ => rfl
  | x :: rest, b, b', ch, hrun, far => by
    rw [passOps, List.map_cons] at hrun
    obtain ⟨b1, c1, c2, st, ran⟩ := run_cons hrun
    simp only [Books.step, Option.some.injEq] at st
    have e1 : (b.pass x.1 x.2 d (succ x.1) fun _ => none).1 = b1 := by rw [st]
    subst e1
    obtain ⟨p1, w1, -, l1⟩ := pass_lots b x.1 x.2 d (succ x.1) (fun _ => none)
    have one := pass_get_same b x.1 x.2 d (succ x.1) j k (far x List.mem_cons_self)
    have inv : ∀ y ∈ rest, ∀ held,
        ((b.pass x.1 x.2 d (succ x.1) fun _ => none).1.holdings.lots y.1)[y.2]? = some (some held) →
        (b.pass x.1 x.2 d (succ x.1) fun _ => none).1.keyOf y.1 y.2 held.security j = k →
        held.owners.weightOf d = 0 := by
      intro y hy held found hk
      rw [l1 y.1 y.2] at found
      have hk' : b.keyOf y.1 y.2 held.security j = k := by simpa [Books.keyOf, p1, w1] using hk
      split at found
      · simp only [Option.map_eq_some_iff] at found
        obtain ⟨o1, -, held0, -, rfl⟩ := found
        exact weight_passed held0 d _ (out _)
      · exact far y (List.mem_cons_of_mem _ hy) held found hk'
    intro m
    rw [run_passOps_same d succ out j k rest _ b' c2 ran inv m, one m]

/-! ## Step-ups and deemed sales -/

/-- A step-up or a deemed sale. -/
def IsRebase : Books.Op Jc Pn Ac Sc → Prop
  | .stepUp .. => True
  | .deemSale .. => True
  | _ => False

/-- The shares and the value an operation gives the entry of `m` under `k` in country `j`, if it is a
step-up or a deemed sale of that entry. -/
def rebaseAt (j : Jc) (m : Pn) (k : Key Ac Sc) : Books.Op Jc Pn Ac Sc → Option (ℕ × ℕ)
  | .stepUp j' m' k' s v => if j' = j ∧ m' = m ∧ k' = k then some (s, v) else none
  | .deemSale j' m' k' s v => if j' = j ∧ m' = m ∧ k' = k then some (s, v) else none
  | _ => none

theorem rebase_facts {b b1 : Books Jc Pn Ac Sc Wr} {j' : Jc} {m' : Pn} {k' : Key Ac Sc} {s v cost : ℕ}
    (h : b.rebase j' m' k' s v = some (b1, cost)) :
    b1.holdings = b.holdings ∧ b1.pools = b.pools ∧
      (∀ j m, (b1.records j m).sharesAt = (b.records j m).sharesAt) ∧
      ∀ j m k, (¬(j' = j ∧ m' = m ∧ k' = k) → (b1.records j m).get k = (b.records j m).get k) ∧
        (j' = j ∧ m' = m ∧ k' = k → s = (b.records j m).sharesAt k → basisIn ((b1.records j m).get k) = v) := by
  obtain ⟨r, hr, hh, hp, hrec⟩ := Books.rebase_eq h
  refine ⟨hh, hp, fun j m => ?_, fun j m k => ⟨fun far => ?_, fun at_ all => ?_⟩⟩
  · rw [hrec]
    by_cases hj : j = j'
    · subst hj
      by_cases hm : m = m'
      · subst hm
        simpa using Record.sharesAt_rebase _ _ _ _ _ _ hr
      · simp [hm]
    · simp [hj]
  · rw [hrec]
    by_cases hj : j = j'
    · subst hj
      by_cases hm : m = m'
      · subst hm
        have hk : k ≠ k' := fun e => far ⟨rfl, rfl, e.symm⟩
        simpa using Record.get_rebase_ne hr k hk
      · simp [hm]
    · simp [hj]
  · obtain ⟨rfl, rfl, rfl⟩ := at_
    rw [hrec]
    simp only [Function.update_self]
    exact (rebase_whole hr all.symm).1

theorem step_rebase {b b1 : Books Jc Pn Ac Sc Wr} {op : Books.Op Jc Pn Ac Sc} {c : Jc → Pn → Change}
    (ir : IsRebase op) (st : b.step op = some (b1, c)) :
    b1.holdings = b.holdings ∧ b1.pools = b.pools ∧
      (∀ j m, (b1.records j m).sharesAt = (b.records j m).sharesAt) ∧
      ∀ j m k, (rebaseAt j m k op = none → (b1.records j m).get k = (b.records j m).get k) ∧
        ∀ v, rebaseAt j m k op = some ((b.records j m).sharesAt k, v) →
          basisIn ((b1.records j m).get k) = v := by
  cases op with
  | stepUp j' m' k' s v' =>
    simp only [Books.step, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at st
    obtain ⟨after, cost, hreb, rfl, -⟩ := st
    obtain ⟨hh, hp, hs, hg⟩ := rebase_facts hreb
    refine ⟨hh, hp, hs, fun j m k =>
      ⟨fun hn => (hg j m k).1 (fun at_ => by simp [rebaseAt, at_] at hn), fun v hv => ?_⟩⟩
    simp only [rebaseAt] at hv
    split at hv
    · rename_i at_
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      exact hv.2 ▸ (hg j m k).2 at_ hv.1
    · cases hv
  | deemSale j' m' k' s v' =>
    simp only [Books.step, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at st
    obtain ⟨after, cost, hreb, rfl, -⟩ := st
    obtain ⟨hh, hp, hs, hg⟩ := rebase_facts hreb
    refine ⟨hh, hp, hs, fun j m k =>
      ⟨fun hn => (hg j m k).1 (fun at_ => by simp [rebaseAt, at_] at hn), fun v hv => ?_⟩⟩
    simp only [rebaseAt] at hv
    split at hv
    · rename_i at_
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      exact hv.2 ▸ (hg j m k).2 at_ hv.1
    · cases hv
  | _ => exact ir.elim

/-- **What a run of step-ups and deemed sales does**: no block changes, no record's shares change, an
entry none of them names is as it was, and an entry they rebase whole, all to one value, has that value
as its cost. -/
theorem run_rebases : ∀ (ops : List (Books.Op Jc Pn Ac Sc)) (b b' : Books Jc Pn Ac Sc Wr)
    (ch : Jc → Pn → Change), b.run ops = some (b', ch) → (∀ op ∈ ops, IsRebase op) →
    b'.holdings = b.holdings ∧ b'.pools = b.pools ∧
      (∀ j m, (b'.records j m).sharesAt = (b.records j m).sharesAt) ∧
      ∀ j m k, ((∀ op ∈ ops, rebaseAt j m k op = none) → (b'.records j m).get k = (b.records j m).get k) ∧
        ∀ v, (∀ op ∈ ops, rebaseAt j m k op = none ∨
            rebaseAt j m k op = some ((b.records j m).sharesAt k, v)) →
          (∃ op ∈ ops, rebaseAt j m k op ≠ none) → basisIn ((b'.records j m).get k) = v
  | [], b, b', ch, h, _ => by
    simp only [Books.run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ => ⟨fun _ => rfl, fun _ _ ⟨_, mem, _⟩ => by simp at mem⟩⟩
  | op :: rest, b, b', ch, h, each => by
    obtain ⟨b1, c1, c2, st, ran⟩ := run_cons h
    obtain ⟨hh1, hp1, hs1, hg1⟩ := step_rebase (each op List.mem_cons_self) st
    obtain ⟨hh2, hp2, hs2, hg2⟩ := run_rebases rest b1 b' c2 ran (fun op mem => each op (List.mem_cons_of_mem _ mem))
    refine ⟨hh2.trans hh1, hp2.trans hp1, fun j m => (hs2 j m).trans (hs1 j m), fun j m k => ⟨fun none => ?_,
      fun v all some => ?_⟩⟩
    · rw [(hg2 j m k).1 (fun op mem => none op (List.mem_cons_of_mem _ mem)),
        (hg1 j m k).1 (none op List.mem_cons_self)]
    · by_cases later : ∃ op ∈ rest, rebaseAt j m k op ≠ none
      · refine (hg2 j m k).2 v (fun op mem => ?_) later
        rw [hs1 j m]
        exact all op (List.mem_cons_of_mem _ mem)
      · have none : ∀ op ∈ rest, rebaseAt j m k op = none := fun op mem => by
          by_contra hn
          exact later ⟨op, mem, hn⟩
        rw [(hg2 j m k).1 none]
        obtain ⟨op', mem, hop⟩ := some
        rcases List.mem_cons.mp mem with rfl | mem
        · rcases all op' List.mem_cons_self with e | e
          · exact absurd e hop
          · exact (hg1 j m k).2 v e
        · exact absurd (none op' mem) hop

end Runs

end Merrillfront.Simulator.Ledger.Tie
