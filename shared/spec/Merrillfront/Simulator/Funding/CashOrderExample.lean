module

public import Merrillfront.Simulator.Funding.CashOrder

/-!
# Two invented accounts give 500 cents

The first gives all 200 it holds. The second is withheld a quarter, so it gives 400 for
the 300 still missing: its cash, and the rest from its bond fund.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice
open Merrillfront.Simulator.Ledger (netN rate)

namespace Merrillfront.CashOrderExample

open Merrillfront.OneBasket

def first : Sheltered := ⟨100#u64, 100#u64, 0#u64, 0#u64, true, true⟩
def second : Sheltered := ⟨50#u64, 400#u64, 500#u64, 250000000000#u64, true, true⟩

/-- **The accounts give 500 cents**: the first all it holds, the second what is missing. -/
theorem gives : Gives [first, second] 500
    [⟨100#u64, 0#u64, 100#u64, 200#u64⟩, ⟨50#u64, 350#u64, 0#u64, 300#u64⟩] 0 := by
  have more : ∀ g, 300 ≤ netN g 250000000000 → 400 ≤ g := by
    intro g h
    by_contra lt
    have := h.trans (Simulator.Ledger.netN_mono (g' := 399) (by simp [rate]) (by omega))
    simp [netN, nearest, rate] at this
  refine ⟨300, ⟨⟨⟨Or.inl (by simp [holds, first]), ?_⟩, by simp, by simp [first],
    by simp [first], by simp [netN, nearest, rate, first]⟩, rfl⟩, 0,
    ⟨⟨⟨Or.inr (by simp [netN, nearest, rate, second]), ?_⟩, by simp [second], by simp,
      by simp [second], by simp [netN, nearest, rate, second]⟩, rfl⟩, rfl⟩
  · rintro g (h | h)
    · simp [holds, first] at h ⊢; omega
    · simp [netN, first, nearest] at h ⊢; omega
  · rintro g (h | h)
    · simp [holds, second] at h ⊢; omega
    · have := more g (by simpa [second] using h)
      simpa using this

theorem turns_answers {ts : alloc.vec.Vec Turn} {short : U64} (accounts : Slice Sheltered)
    (h : accounts.val = [first, second])
    (run : turns accounts 500#u64 = ok (some (ts, short))) :
    ts.val = [⟨100#u64, 0#u64, 100#u64, 200#u64⟩, ⟨50#u64, 350#u64, 0#u64, 300#u64⟩] ∧
      short.val = 0 := by
  have right := turns_spec accounts 500#u64
  rw [run, WP.spec_ok] at right
  obtain ⟨a, b⟩ := (right ts short rfl).2 _ _ (h ▸ gives)
  exact ⟨a.symm, b.symm⟩

end Merrillfront.CashOrderExample
