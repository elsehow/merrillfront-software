module

public import Merrillfront.Law.Engine.Returned.US

/-!
# Whatever the Rust returns of amounts carried is the law's

`schedule.rs`'s lists of amounts carried (`Law/Carryover.lean`), and `us.rs`'s
year of carried foreign tax, of one taxpayer or of two (`Law/US/Carryover.lean`).
A list of foreign tax carried is ten years long (`ten`).
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.Carry

variable {l m : alloc.vec.Vec U128} {r a b v : U128}

/-! ## Lists -/

@[grind →] theorem absorb {o : alloc.vec.Vec U128 × U128} : taxes.schedule.absorb r l = .ok o →
    nums o.1 = (Law.absorb r.val (nums l)).1 ∧ o.2.val = (Law.absorb r.val (nums l)).2 := by
  intro run
  have := list_loop l.val (·.2.2.val)
    (fun s l y => nums y.1 = nums s.1 ++ (Law.absorb s.2.1.val (l.map (·.val))).1 ∧ y.2.val = (Law.absorb s.2.1.val (l.map (·.val))).2)
    ?_ run
  · simpa [nums] using this
  · rintro ⟨_, _, _⟩ o; runs taxes.schedule.absorb_loop.body nums, Law.absorb

theorem absorb_pair {x y : U128} {q : (U128 × U128) × (U128 × U128)} : taxes.schedule.absorb_pair a b x y = .ok q →
    absorbPair a.val b.val x.val y.val = ((q.1.1.val, q.1.2.val), (q.2.1.val, q.2.2.val)) := by
  runs taxes.schedule.absorb_pair absorbPair

theorem both_step (x y : ℕ) (u w : List ℕ) (q : ℕ × ℕ) : absorbBoth q (x :: u) (y :: w) =
    let one := absorbPair x y q.1 q.2
    let rest := absorbBoth one.2 u w
    ((one.1.1 :: rest.1.1, one.1.2 :: rest.1.2), rest.2) := rfl

theorem both_none (u w : List ℕ) (q : ℕ × ℕ) (h : u = [] ∨ w = []) : absorbBoth q u w = (([], []), q) := by
  cases u <;> cases w <;> simp_all [absorbBoth]

@[grind →] theorem absorb_both {q : U128 × U128} {z : (alloc.vec.Vec U128 × alloc.vec.Vec U128) × (U128 × U128)} :
    taxes.schedule.absorb_both q l m = .ok z →
    absorbBoth (q.1.val, q.2.val) (nums l) (nums m) = ((nums z.1.1, nums z.1.2), (z.2.1.val, z.2.2.val)) := by
  unfold taxes.schedule.absorb_both; back; rintro ⟨x, y, a, b, run, rfl⟩
  have := list_loop (l.val.zip m.val) (·.2.2.2.val)
    (fun s e z => ∀ u w, l.val.drop s.2.2.2.val = u → m.val.drop s.2.2.2.val = w →
      let r := absorbBoth (s.2.2.1.1.val, s.2.2.1.2.val) (u.map (·.val)) (w.map (·.val))
      nums z.1 = nums s.1 ++ r.1.1 ∧ nums z.2.1 = nums s.2.1 ++ r.1.2 ∧ (z.2.2.1.val, z.2.2.2.val) = r.2) ?_ run _ _ rfl rfl
  · simp_all [nums, Prod.ext_iff]
  · rintro ⟨la, lb, ⟨p, q⟩, i⟩ z
    unfold taxes.schedule.absorb_both_loop.body; back
    rintro (⟨_, ⟨_, a, ha, b, hb, u, v, x, y, hr, la', hla, lb', hlb, j, hj, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩)
    · refine ⟨a, b, by simp [List.getElem?_zip_eq_some, ha, hb], hj, fun e z ih u w hu hw => ?_⟩
      have := absorb_pair hr
      have := ih _ _ rfl rfl
      have ea := List.drop_eq_getElem?_toList_append (l := l.val) (i := i.val)
      have eb := List.drop_eq_getElem?_toList_append (l := m.val) (i := i.val)
      simp only [ha, hb, Option.toList_some, List.singleton_append] at ea eb
      rw [← hu, ← hw, ea, eb, List.map_cons, List.map_cons, both_step]
      simp_all [nums]
    all_goals
      refine ⟨by simp; omega, fun u w hu hw => ?_⟩
      rw [both_none _ _ _ (by simp [← hu, ← hw]; omega)]; simp

@[grind →] theorem tail : taxes.schedule.tail l = .ok m → nums m = (nums l).tail := by
  intro run
  have := push_loop l.val (·.2.val) (·.1.val) (·.val) id ?_ run
  · simp_all [nums]
  · rintro ⟨_, _⟩ o; runs taxes.schedule.tail_loop.body

@[grind →] theorem shift : taxes.schedule.shift l a = .ok m → nums m = (nums l).tail ++ [a.val] := by
  unfold taxes.schedule.shift; back; rintro ⟨k, run, h⟩
  have := push_loop l.val (·.2.val) (·.1.val) (·.val) id ?_ run
  · simp_all [nums]
  · rintro ⟨_, _⟩ o; runs taxes.schedule.shift_loop.body

@[grind →] theorem head : taxes.schedule.head l = .ok a → a.val = (nums l).headD 0 := by
  unfold taxes.schedule.head; back
  rintro (⟨_, h⟩ | ⟨h, rfl⟩) <;> cases e : l.val <;> simp_all [nums]

theorem list_sum {i : Usize} : taxes.list_sum l i = .ok a → a.val = ((nums l).drop i.val).sum := by
  generalize e : l.val.drop i.val = r
  induction r generalizing i a with
  | nil => have : l.val[i.val]? = none := by simpa using e
           rw [taxes.list_sum]; back; grind [nums]
  | cons b r ih =>
    have := drop_cons e
    rw [taxes.list_sum]; back
    rintro (⟨_, x, hx, j, hj, y, hy, h⟩ | ⟨h, rfl⟩)
    · have := ih (i := j) (by simp [hj, this]) hy
      simp_all [nums, ← List.map_drop]
    · simp_all

/-- Ten years of foreign tax carried. -/
def ten (c : taxes.us.Carried) : Prop := c.left.val.length = 10

variable {c d : taxes.us.Carried} {y z : taxes.us.Year}

theorem carried_eq (h : ten c) : (carried c).left = nums c.left := years_eq (by simpa [ten] using h)

@[grind →] theorem excess : taxes.us.excess y = .ok a → a.val = (year y).excess := by runs taxes.us.excess year, US.Year.excess

@[grind →] theorem unused : taxes.us.unused y = .ok a → a.val = (year y).unused := by runs taxes.us.unused year, US.Year.unused

theorem carried_of {L : List ℕ} {n : ℕ} (hl : nums c.left = L) (len : L.length = 10) (hr : c.room.val = n) : carried c = ⟨L, len, n⟩ := by
  subst hl hr; simp [carried, years_eq len]

theorem carried_year {o : taxes.us.Carried × taxes.us.Moved} (h : ten c) : taxes.us.carried_year c y = .ok o →
    (carried o.1, moved o.2) = (carried c).year (year y) := by
  unfold taxes.us.carried_year; back
  rintro ⟨e, he, l, r, hl, u, hu, a, ha, v, hv, b, hb, m, hm, x, hx, rfl⟩
  have he := excess he; have hu := unused hu; have hl := absorb hl; have hx := head hx
  refine Prod.ext (carried_of ?_ _ ?_) ?_ <;>
    simp [US.Carried.year, moved, shift hv, hl, he, ha, hu, hb, hm, hx, carried_eq h, show (carried c).room = c.room.val from rfl]

theorem couple {o : (taxes.us.Carried × taxes.us.Carried) × (taxes.us.Moved × taxes.us.Moved)} (h : ten c) (h' : ten d) :
    taxes.us.couple c d y z = .ok o →
    ((carried o.1.1, carried o.1.2), (moved o.2.1, moved o.2.2)) = (carried c).couple (carried d) (year y) (year z) := by
  unfold taxes.us.couple; back
  rintro ⟨ua, h1, ub, h2, ea, h3, eb, h4, na, nb, ra, rb, hn, la, lb, xa, xb, hl, ba, bb, _, _, hb, va, h5, vb, h6, s1, h7, s2, h8, s3, h9,
    b1, h10, x1, h11, s4, h12, s5, h13, s6, h14, b2, h15, x2, h16, rfl⟩
  have hn := absorb_pair hn; have hl := absorb_both hl; have hb := absorb_pair hb
  rw [unused h1, unused h2, excess h3, excess h4] at hn
  rw [← carried_eq h, ← carried_eq h'] at hl
  simp only [US.Carried.couple, hn, hl, show (carried c).room = c.room.val from rfl, show (carried d).room = d.room.val from rfl, hb]
  refine Prod.ext (Prod.ext (carried_of (shift h5) _ rfl) (carried_of (shift h6) _ rfl)) (Prod.ext ?_ ?_) <;>
    simp [moved, h9, h10, h14, h15, head h11, head h16, list_sum h7, list_sum h8, list_sum h12, list_sum h13, carried_eq h, carried_eq h']

/-! ## Amounts carried forward -/

theorem forward_eq {n : ℕ} (h : l.val.length = n) : forward n l = ⟨nums l, by simpa using h⟩ := by
  simp [forward, years_eq (show (nums l).length = n by simpa using h)]

theorem copy_list : taxes.copy_list l = .ok m → m.val = l.val := by
  intro run
  rw [push_loop l.val (·.2.val) (·.1.val) (·.val) id ?_ run]
  · simp
  · rintro ⟨_, _⟩ o; runs taxes.copy_list_loop.body

theorem copy_carried {c d : taxes.us.Carried} : taxes.us.copy_carried c = .ok d → carried d = carried c := by
  unfold taxes.us.copy_carried; back; rintro ⟨l, hl, rfl⟩; simp [carried, nums, copy_list hl]

theorem zeros {n : Usize} : taxes.zeros n = .ok m → m.val = List.replicate n.val 0#u128 := by
  intro run
  have := push_loop (List.range n.val) (·.2.val) (·.1.val) (·.val) (fun _ => 0#u128) ?_ run
  · simpa [List.map_const'] using this
  · rintro ⟨_, _⟩ o; unfold taxes.zeros_loop.body; back
    rintro (⟨h, a, ha, b, hb, rfl⟩ | ⟨h, rfl⟩) <;> simp_all

/-- Whoever carries nothing in. -/
theorem carry_none {c : taxes.returns.Carry} : taxes.returns.carry_none = .ok c → carry c = Law.Carry.none := by
  unfold taxes.returns.carry_none taxes.us_year.carry_none taxes.us_year.none_carried taxes.us_year.none_from taxes.canada_year.carry_none; back
  rintro ⟨_, ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩, _, ⟨m, hm, g, hg, rfl⟩, rfl⟩
  have foreign : (usCarry ⟨⟨⟨⟨v, 0#u128⟩, ⟨v, 0#u128⟩, ⟨v, 0#u128⟩⟩, ⟨⟨v, 0#u128⟩, ⟨v, 0#u128⟩, ⟨v, 0#u128⟩⟩⟩, ⟨0#u128, 0#u128⟩⟩).foreign = fun _ _ => .none := by
    funext k s; cases k <;> cases s <;> simp [usCarry, perCategory, perSource, carried, US.Carried.none, nums, zeros hv, years]
  refine (Law.Carry.mk.injEq ..).mpr ⟨(US.Carry.mk.injEq ..).mpr ⟨foreign, rfl⟩, ?_⟩
  simp [canadaCarry, Canada.Carry.none, forward_eq (n := 7) (l := m) (by simp [zeros hm]), forward_eq (n := 5) (l := g) (by simp [zeros hg]),
    Forward.none, nums, zeros hm, zeros hg]

theorem copy_canada {c d : taxes.canada_year.Carry} : taxes.canada_year.copy_carry c = .ok d →
    canadaCarry d = canadaCarry c ∧ d.minimum.val = c.minimum.val ∧ d.gifts.val = c.gifts.val := by
  unfold taxes.canada_year.copy_carry; back; rintro ⟨a, ha, b, hb, rfl⟩; simp [canadaCarry, forward, nums, copy_list ha, copy_list hb]

theorem copied (hl : taxes.copy_list l = .ok m) {k : alloc.vec.Vec U128} (hk : k.val = m.val ++ [a]) : nums k = nums l ++ [a.val] := by
  simp [nums, hk, copy_list hl]

theorem forward_year {n : ℕ} {z : alloc.vec.Vec U128 × taxes.schedule.Moved} (h : l.val.length = n) :
    taxes.schedule.forward_year l r a = .ok z → (forward n z.1, forwardMoved z.2) = (forward n l).year r.val a.val := by
  unfold taxes.schedule.forward_year; back
  rintro ⟨c, hc, d, hd, k, u, hk, t, ht, e, he, x, hx, rfl⟩
  have hk := absorb hk; rw [copied hc hd] at hk; have ht := tail ht
  have len : t.val.length = n := by have := congrArg List.length ht; simp [hk, absorb_length] at this; omega
  rw [forward_eq h, forward_eq len]
  simp [Forward.year, forwardMoved, ht, hk, head hx, he]

end Merrillfront.Law.RustTaxes.Returned.Carry
