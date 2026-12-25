module

public import Merrillfront.Law.Engine.Returned.Carry

/-!
# Whatever the Rust makes of a year's carried foreign tax is the law's

One lemma for each function of `us/carryover.rs`: a year of one taxpayer, or
of two. A list of foreign tax carried is ten years long (`ten`).
-/

@[expose] public section

open Aeneas Aeneas.Std taxes.us

namespace Merrillfront.Law.RustTaxes.Returned.Carry

variable {l : alloc.vec.Vec U128} {a : U128}

/-- Ten years of foreign tax carried. -/
def ten (c : carryover.Carried) : Prop := c.left.val.length = 10

variable {c d : carryover.Carried} {y z : carryover.Year}

theorem carried_eq (h : ten c) : (carried c).left = nums c.left := years_eq (by simpa [ten] using h)

@[grind →] theorem excess : carryover.excess y = .ok a → a.val = (year y).excess := by runs carryover.excess year, US.Year.excess

@[grind →] theorem unused : carryover.unused y = .ok a → a.val = (year y).unused := by runs carryover.unused year, US.Year.unused

theorem carried_of {L : List ℕ} {n : ℕ} (hl : nums c.left = L) (len : L.length = 10) (hr : c.room.val = n) : carried c = ⟨L, len, n⟩ := by
  subst hl hr; simp [carried, years_eq len]

theorem carried_year {o : carryover.Carried × carryover.Moved} (h : ten c) : carryover.carried_year c y = .ok o →
    (carried o.1, moved o.2) = (carried c).year (year y) := by
  unfold carryover.carried_year; back
  rintro ⟨e, he, l, r, hl, u, hu, a, ha, v, hv, b, hb, m, hm, x, hx, rfl⟩
  have he := excess he; have hu := unused hu; have hl := absorb hl; have hx := head hx
  refine Prod.ext (carried_of ?_ _ ?_) ?_ <;>
    simp [US.Carried.year, moved, shift hv, hl, he, ha, hu, hb, hm, hx, carried_eq h, show (carried c).room = c.room.val from rfl]

theorem couple {o : (carryover.Carried × carryover.Carried) × (carryover.Moved × carryover.Moved)} (h : ten c) (h' : ten d) :
    carryover.couple c d y z = .ok o →
    ((carried o.1.1, carried o.1.2), (moved o.2.1, moved o.2.2)) = (carried c).couple (carried d) (year y) (year z) := by
  unfold carryover.couple; back
  rintro ⟨ua, h1, ub, h2, ea, h3, eb, h4, na, nb, ra, rb, hn, la, lb, xa, xb, hl, ba, bb, _, _, hb, va, h5, vb, h6, s1, h7, s2, h8, s3, h9,
    b1, h10, x1, h11, s4, h12, s5, h13, s6, h14, b2, h15, x2, h16, rfl⟩
  have hn := absorb_pair hn; have hl := absorb_both hl; have hb := absorb_pair hb
  rw [unused h1, unused h2, excess h3, excess h4] at hn
  rw [← carried_eq h, ← carried_eq h'] at hl
  simp only [US.Carried.couple, hn, hl, show (carried c).room = c.room.val from rfl, show (carried d).room = d.room.val from rfl, hb]
  refine Prod.ext (Prod.ext (carried_of (shift h5) _ rfl) (carried_of (shift h6) _ rfl)) (Prod.ext ?_ ?_) <;>
    simp [moved, h9, h10, h14, h15, head h11, head h16, list_sum h7, list_sum h8, list_sum h12, list_sum h13, carried_eq h, carried_eq h']

theorem copy_carried {c d : carryover.Carried} : carryover.copy_carried c = .ok d → carried d = carried c := by
  unfold carryover.copy_carried; back; rintro ⟨l, hl, rfl⟩; simp [carried, nums, copy_list hl]

theorem none_from {c : carryover.Carried} : carryover.none_from = .ok c → carried c = .none := by
  unfold carryover.none_from; back; rintro ⟨v, hv, rfl⟩
  simp [carried, US.Carried.none, nums, zeros hv, years]

end Merrillfront.Law.RustTaxes.Returned.Carry
