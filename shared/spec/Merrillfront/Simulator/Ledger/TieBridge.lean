module

public import Merrillfront.Simulator.Ledger.TieFund

/-!
# The arithmetic that ties the two draws

Pure facts about the greedy draw: what it leaves unpaid, when it empties every account, how it reads
when the accounts are renamed, and what spending out of an income paid into one account comes to.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger

open Merrillfront.Household

theorem greedyCash_unpaid {α : Type} [DecidableEq α] (l : List α) (once : l.Nodup) :
    ∀ (c : α → ℕ) (m : ℕ), (greedyCash c l m).2 = m - (l.map c).sum := by
  induction l with
  | nil => intro c m; simp [greedyCash]
  | cons a rest ih =>
    obtain ⟨ha, once'⟩ := List.nodup_cons.mp once
    intro c m
    simp only [greedyCash]
    rw [ih once']
    have : (rest.map (Function.update c a (c a - min m (c a)))) = rest.map c := by
      apply List.map_congr_left
      intro b hb
      have : b ≠ a := fun e => ha (e ▸ hb)
      simp [Function.update_of_ne this]
    rw [this]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem greedyCash_emptied {α : Type} [DecidableEq α] (l : List α) (once : l.Nodup) :
    ∀ (c : α → ℕ) (m : ℕ), (l.map c).sum ≤ m → ∀ j ∈ l, (greedyCash c l m).1 j = 0 := by
  induction l with
  | nil => intro c m _ j hj; simp at hj
  | cons a rest ih =>
    obtain ⟨ha, once'⟩ := List.nodup_cons.mp once
    intro c m hsum j hj
    simp only [greedyCash]
    have hmap : (rest.map (Function.update c a (c a - min m (c a)))) = rest.map c := by
      apply List.map_congr_left
      intro b hb
      have : b ≠ a := fun e => ha (e ▸ hb)
      simp [Function.update_of_ne this]
    simp only [List.map_cons, List.sum_cons] at hsum
    rcases List.mem_cons.mp hj with rfl | hr
    · rw [greedyCash_apart rest _ _ _ ha]
      simp only [Function.update_self]
      omega
    · exact ih once' _ _ (by rw [hmap]; omega) j hr

/-- The greedy draw reads the same when the accounts are renamed by an injection. -/
theorem greedyCash_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (l : List α) :
    ∀ (c : α → ℕ) (c' : β → ℕ), (∀ a, c' (f a) = c a) → ∀ n : ℕ,
      (∀ a, (greedyCash c' (l.map f) n).1 (f a) = (greedyCash c l n).1 a) ∧
        (greedyCash c' (l.map f) n).2 = (greedyCash c l n).2 := by
  induction l with
  | nil => intro c c' h n; exact ⟨fun a => h a, rfl⟩
  | cons a rest ih =>
    intro c c' h n
    simp only [List.map_cons, greedyCash, h a]
    apply ih
    intro b
    by_cases hb : b = a
    · subst hb; simp
    · simp [Function.update_of_ne hb, Function.update_of_ne (fun e => hb (hf e)), h]

/-- **Spending out of an income paid into `X`**: when `X` holds `In` more than its floor and the sum
`n` to be paid is at least `In`, the income pays `In` of it and the accounts are then drawn on for the
rest from what they held before the income; when `n` is less, nothing is left unpaid. -/
theorem spendCash_income {α : Type} [DecidableEq α] (X : α) (ord : List α) (once : ord.Nodup)
    (c0 : α → ℕ) (In n : ℕ) :
    (In ≤ n → spendCash X (c0 X) ord (Function.update c0 X (c0 X + In)) n =
      greedyCash c0 ord (n - In)) ∧
    (spendCash X (c0 X) ord (Function.update c0 X (c0 X + In)) n).2 =
      (n - In) - (ord.map c0).sum := by
  have hX : Function.update c0 X (c0 X + In) X - c0 X = In := by simp
  have hmin : min n In = if In ≤ n then In else n := by split_ifs with h <;> omega
  constructor
  · intro h
    have : min n (Function.update c0 X (c0 X + In) X - c0 X) = In := by rw [hX]; omega
    unfold spendCash
    rw [this]
    have e : Function.update (Function.update c0 X (c0 X + In)) X
        (Function.update c0 X (c0 X + In) X - In) = c0 := by
      funext j
      by_cases hj : j = X
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [e]
  · by_cases h : In ≤ n
    · have : spendCash X (c0 X) ord (Function.update c0 X (c0 X + In)) n = greedyCash c0 ord (n - In) := by
        have : min n (Function.update c0 X (c0 X + In) X - c0 X) = In := by rw [hX]; omega
        unfold spendCash
        rw [this]
        have e : Function.update (Function.update c0 X (c0 X + In)) X
            (Function.update c0 X (c0 X + In) X - In) = c0 := by
          funext j
          by_cases hj : j = X
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        rw [e]
      rw [this, greedyCash_unpaid ord once]
    · have : min n (Function.update c0 X (c0 X + In) X - c0 X) = n := by rw [hX]; omega
      unfold spendCash
      rw [this, Nat.sub_self, greedyCash_zero]
      omega

end Merrillfront.Simulator.Ledger
