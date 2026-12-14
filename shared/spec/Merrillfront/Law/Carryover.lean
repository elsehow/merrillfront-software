module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Carrying an amount to later years

An amount a year cannot use, carried to later years and used there as far as
each year's room allows, the earliest year's first: unused foreign tax
(IRC §904(c), "in that order", `US/Carryover.lean`), the minimum tax (ITA s.
120.2) and gifts (s. 118.1, `Canada/Carryover.lean`).

* `absorb`: what a year's room absorbs of the amounts carried into it, the
  earliest first: what is left of each, and of the room.
* `absorbPair`, `absorbBoth`: two lists absorbed year by year by two rooms,
  each by its own first, then, if shared, by what is left of the other's.
* `Forward`: amounts carried forward a fixed number of years, a year using
  what was carried and then its own (`Forward.year`); and two people's used
  by one room, each year's of the first before the second's
  (`Forward.both`).

What is proved: **nothing is absorbed twice or lost** (`absorb_sum`,
`absorbBoth_conserves`, `Forward.year_conserves`, `Forward.both_conserves`):
what is left of the amounts, with the room, is what they were, with what is
left of the room; and **the room absorbs all it can** (`absorb_room`,
`Forward.used_eq`): what is left of it is what it exceeds them by.
-/

@[expose] public section

namespace Merrillfront.Law

/-- **Amounts carried from earlier years absorbed by a year's `room`**, the
earliest year first: what is left of each year's, and of the room. -/
def absorb : ℕ → List ℕ → List ℕ × ℕ
  | room, [] => ([], room)
  | room, a :: rest => ((a - room) :: (absorb (room - a) rest).1, (absorb (room - a) rest).2)

theorem absorb_length : ∀ (room : ℕ) (l : List ℕ), (absorb room l).1.length = l.length
  | _, [] => rfl
  | room, a :: rest => by simp [absorb, absorb_length (room - a) rest]

theorem absorb_sum : ∀ (room : ℕ) (l : List ℕ), (absorb room l).1.sum + room = l.sum + (absorb room l).2
  | _, [] => by simp [absorb]
  | room, a :: rest => by
    have := absorb_sum (room - a) rest
    simp only [absorb, List.sum_cons]
    omega

theorem absorb_room : ∀ (room : ℕ) (l : List ℕ), (absorb room l).2 = room - l.sum
  | _, [] => by simp [absorb]
  | room, a :: rest => by
    have := absorb_room (room - a) rest
    simp only [absorb, List.sum_cons]
    omega

theorem absorb_room_le (room : ℕ) (l : List ℕ) : (absorb room l).2 ≤ room := by
  rw [absorb_room]; omega

theorem sum_headD_tail (l : List ℕ) : l.sum = l.headD 0 + l.tail.sum := by
  cases l <;> simp

theorem sum_zipWith_add : ∀ (l m : List ℕ), l.length = m.length → (List.zipWith (· + ·) l m).sum = l.sum + m.sum
  | [], [], _ => rfl
  | a :: l, b :: m, same => by
    have := sum_zipWith_add l m (by simpa using same)
    simp only [List.zipWith_cons_cons, List.sum_cons, this]
    omega
  | [], _ :: _, same | _ :: _, [], same => by simp at same

/-! ## Two lists absorbed together -/

/-- **Two amounts of one year, `a` and `b`, absorbed by two rooms `ra` and
`rb`**: each by its own first, then, if `shared`, by what is left of the
other's: what is left of each amount, and of each room. Two spouses' carried
foreign tax and their excess limitations (Treas. Reg. §1.904-3(f)(4), (5));
with no room of its own, `b` is absorbed after `a` by `a`'s room. -/
def absorbPair (shared : Bool) (a b ra rb : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if shared then ((a - ra - (rb - b), b - rb - (ra - a)), (ra - a - (b - rb), rb - b - (a - ra)))
  else ((a - ra, b - rb), (ra - a, rb - b))

theorem absorbPair_conserves (shared : Bool) (a b ra rb : ℕ) :
    (absorbPair shared a b ra rb).1.1 ≤ a ∧ (absorbPair shared a b ra rb).1.2 ≤ b ∧
      (absorbPair shared a b ra rb).1.1 + (absorbPair shared a b ra rb).1.2 + ra + rb =
        a + b + (absorbPair shared a b ra rb).2.1 + (absorbPair shared a b ra rb).2.2 := by
  cases shared <;> simp only [absorbPair, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Shared, the two limitations absorb the two taxes as one would their sum. -/
theorem absorbPair_shared (a b ra rb : ℕ) :
    (absorbPair true a b ra rb).1.1 + (absorbPair true a b ra rb).1.2 = a + b - (ra + rb) ∧
      (absorbPair true a b ra rb).2.1 + (absorbPair true a b ra rb).2.2 = ra + rb - (a + b) := by
  simp only [absorbPair, ↓reduceIte]
  omega

/-- **Two lists of amounts carried, each year's absorbed by two rooms**, the
earliest year first, each year's as `absorbPair` does: what is left of each
list's, and of each room. -/
def absorbBoth (shared : Bool) : ℕ × ℕ → List ℕ → List ℕ → (List ℕ × List ℕ) × (ℕ × ℕ)
  | rooms, a :: as, b :: bs =>
    ((((absorbPair shared a b rooms.1 rooms.2).1.1 :: (absorbBoth shared (absorbPair shared a b rooms.1 rooms.2).2 as bs).1.1),
      ((absorbPair shared a b rooms.1 rooms.2).1.2 :: (absorbBoth shared (absorbPair shared a b rooms.1 rooms.2).2 as bs).1.2)),
     (absorbBoth shared (absorbPair shared a b rooms.1 rooms.2).2 as bs).2)
  | rooms, _, _ => (([], []), rooms)

theorem absorbBoth_length (shared : Bool) : ∀ (rooms : ℕ × ℕ) (as bs : List ℕ), as.length = bs.length →
    (absorbBoth shared rooms as bs).1.1.length = as.length ∧ (absorbBoth shared rooms as bs).1.2.length = bs.length
  | _, [], [], _ => by simp [absorbBoth]
  | rooms, a :: as, b :: bs, same => by
    have := absorbBoth_length shared (absorbPair shared a b rooms.1 rooms.2).2 as bs (by simpa using same)
    simp [absorbBoth, this]
  | _, [], _ :: _, same | _, _ :: _, [], same => by simp at same

theorem absorbBoth_conserves (shared : Bool) : ∀ (rooms : ℕ × ℕ) (as bs : List ℕ), as.length = bs.length →
    (absorbBoth shared rooms as bs).1.1.sum ≤ as.sum ∧ (absorbBoth shared rooms as bs).1.2.sum ≤ bs.sum ∧
      (absorbBoth shared rooms as bs).1.1.sum + (absorbBoth shared rooms as bs).1.2.sum + rooms.1 + rooms.2 =
        as.sum + bs.sum + (absorbBoth shared rooms as bs).2.1 + (absorbBoth shared rooms as bs).2.2
  | _, [], [], _ => by simp [absorbBoth]
  | rooms, a :: as, b :: bs, same => by
    have := absorbBoth_conserves shared (absorbPair shared a b rooms.1 rooms.2).2 as bs (by simpa using same)
    have := absorbPair_conserves shared a b rooms.1 rooms.2
    simp only [absorbBoth, List.sum_cons]
    omega
  | _, [], _ :: _, same | _, _ :: _, [], same => by simp at same

/-- **Shared, two lists are absorbed as one**: for each year of origin, what
is left of the two is what is left of their sum absorbed by the two rooms
together, and so is what is left of those. -/
theorem absorbBoth_shared : ∀ (rooms : ℕ × ℕ) (as bs : List ℕ),
    List.zipWith (· + ·) (absorbBoth true rooms as bs).1.1 (absorbBoth true rooms as bs).1.2 =
        (absorb (rooms.1 + rooms.2) (List.zipWith (· + ·) as bs)).1 ∧
      (absorbBoth true rooms as bs).2.1 + (absorbBoth true rooms as bs).2.2 =
        (absorb (rooms.1 + rooms.2) (List.zipWith (· + ·) as bs)).2
  | rooms, a :: as, b :: bs => by
    have := absorbBoth_shared (absorbPair true a b rooms.1 rooms.2).2 as bs
    have pair := absorbPair_shared a b rooms.1 rooms.2
    rw [pair.2] at this
    simp only [absorbBoth, List.zipWith_cons_cons, absorb, pair.1, this, and_self]
  | _, [], _ => by simp [absorbBoth, absorb]
  | _, _ :: _, [] => by simp [absorbBoth, absorb]

/-! ## Amounts carried forward -/

/-- **Amounts carried forward `n` years**: what is left of each of the `n`
preceding years', the earliest first. -/
structure Forward (n : ℕ) where
  left : List ℕ
  length : left.length = n

/-- Nothing carried. -/
def Forward.none (n : ℕ) : Forward n := ⟨List.replicate n 0, by simp⟩

/-- What a year does with amounts carried forward: what it uses, what
expires, and what it adds. -/
structure Forward.Moved where
  used : ℕ
  expired : ℕ
  added : ℕ
deriving DecidableEq, Repr

/-- **A year of amounts carried forward**: the year's `room` uses what was
carried and then the year's own `added`, the earliest first (`absorb`); what
is left of the year `n` years before expires; the rest is carried on. -/
def Forward.year {n : ℕ} (c : Forward n) (room added : ℕ) : Forward n × Forward.Moved :=
  (⟨(absorb room (c.left ++ [added])).1.tail, by simp [absorb_length, c.length]⟩,
    ⟨room - (absorb room (c.left ++ [added])).2, (absorb room (c.left ++ [added])).1.headD 0, added⟩)

/-- **Nothing carried forward is used twice or lost**: what was carried in,
with the year's own, is what the year uses, lets expire and carries on. -/
theorem Forward.year_conserves {n : ℕ} (c : Forward n) (room added : ℕ) :
    c.left.sum + (c.year room added).2.added =
      (c.year room added).2.used + (c.year room added).2.expired + (c.year room added).1.left.sum := by
  have := absorb_sum room (c.left ++ [added])
  have := absorb_room_le room (c.left ++ [added])
  have := sum_headD_tail (absorb room (c.left ++ [added])).1
  simp only [Forward.year, List.sum_append, List.sum_cons, List.sum_nil] at *
  omega

/-- **A year uses all its room, up to what there is**. -/
theorem Forward.used_eq {n : ℕ} (c : Forward n) (room added : ℕ) :
    (c.year room added).2.used = min room (c.left.sum + added) := by
  have := absorb_room room (c.left ++ [added])
  simp only [Forward.year, List.sum_append, List.sum_cons, List.sum_nil] at *
  omega

/-- **A year of two lists of amounts carried forward, used by one room**: the
year's `room` uses what each carried and then each one's own `added`, the
earliest year first and, within a year, `a`'s before `b`'s (`absorbBoth`, `b`
with no room of its own); what is left of each one's year `n` years before
expires; the rest of each is carried on. What each uses is what it had less
what is left of it. -/
def Forward.both {n : ℕ} (a b : Forward n) (room addedA addedB : ℕ) :
    (Forward n × Forward.Moved) × (Forward n × Forward.Moved) :=
  let r := absorbBoth true (room, 0) (a.left ++ [addedA]) (b.left ++ [addedB])
  have len := absorbBoth_length true (room, 0) (a.left ++ [addedA]) (b.left ++ [addedB]) (by simp [a.length, b.length])
  ((⟨r.1.1.tail, by simp [r, len.1, a.length]⟩, ⟨a.left.sum + addedA - r.1.1.sum, r.1.1.headD 0, addedA⟩),
    (⟨r.1.2.tail, by simp [r, len.2, b.length]⟩, ⟨b.left.sum + addedB - r.1.2.sum, r.1.2.headD 0, addedB⟩))

/-- **Nothing carried forward on two lists is used twice or lost**: what each
carried in, with its own of the year, is what the year uses of it, lets expire
and carries on; and what the year uses of both is all its room, up to what
there is. -/
theorem Forward.both_conserves {n : ℕ} (a b : Forward n) (room addedA addedB : ℕ) :
    a.left.sum + (a.both b room addedA addedB).1.2.added =
        (a.both b room addedA addedB).1.2.used + (a.both b room addedA addedB).1.2.expired +
          (a.both b room addedA addedB).1.1.left.sum ∧
      b.left.sum + (a.both b room addedA addedB).2.2.added =
        (a.both b room addedA addedB).2.2.used + (a.both b room addedA addedB).2.2.expired +
          (a.both b room addedA addedB).2.1.left.sum ∧
      (a.both b room addedA addedB).1.2.used + (a.both b room addedA addedB).2.2.used =
        min room (a.left.sum + addedA + (b.left.sum + addedB)) := by
  have same : (a.left ++ [addedA]).length = (b.left ++ [addedB]).length := by simp [a.length, b.length]
  have c := absorbBoth_conserves true (room, 0) (a.left ++ [addedA]) (b.left ++ [addedB]) same
  have s := absorbBoth_shared (room, 0) (a.left ++ [addedA]) (b.left ++ [addedB])
  have zs := sum_zipWith_add (a.left ++ [addedA]) (b.left ++ [addedB]) same
  have rm := absorb_room (room + 0) (List.zipWith (· + ·) (a.left ++ [addedA]) (b.left ++ [addedB]))
  have ha := sum_headD_tail (absorbBoth true (room, 0) (a.left ++ [addedA]) (b.left ++ [addedB])).1.1
  have hb := sum_headD_tail (absorbBoth true (room, 0) (a.left ++ [addedA]) (b.left ++ [addedB])).1.2
  rw [← s.2, zs] at rm
  simp only [Forward.both, List.sum_append, List.sum_cons, List.sum_nil] at *
  omega

end Merrillfront.Law
