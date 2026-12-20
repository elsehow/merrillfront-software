module

public import Merrillfront.Simulator.Ledger.Draw

/-!
# The draw takes the accounts in the order given

`draw_laws` states the totals of a draw and that every listed account is empty if something is left
unfunded. It does not say which account pays what. For accounts that hold nothing to sell and are not
pretax, the draw is the greedy one: each listed account in turn gives all its cash or what is still
needed, whichever is less. That is `draw_greedy` here, by induction on the loop, and it also says the
loop does not fail.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger

/-- **The greedy draw on cash**: the accounts in turn, each giving all its cash or what is still
needed, whichever is less. Gives the cash after and what is left needed. -/
def greedyCash {α : Type} [DecidableEq α] (c : α → ℕ) : List α → ℕ → (α → ℕ) × ℕ
  | [], n => (c, n)
  | a :: l, n => greedyCash (Function.update c a (c a - min n (c a))) l (n - min n (c a))

theorem greedyCash_zero {α : Type} [DecidableEq α] (l : List α) (c : α → ℕ) :
    greedyCash c l 0 = (c, 0) := by
  induction l generalizing c with
  | nil => rfl
  | cons a rest ih => simp [greedyCash, ih]

theorem greedyCash_apart {α : Type} [DecidableEq α] (l : List α) :
    ∀ (c : α → ℕ) (n : ℕ) (a : α), a ∉ l → (greedyCash c l n).1 a = c a := by
  induction l with
  | nil => intro c n a _; rfl
  | cons b rest ih =>
    intro c n a ha
    have hab : a ≠ b := fun e => ha (e ▸ List.mem_cons_self ..)
    have har : a ∉ rest := fun e => ha (List.mem_cons_of_mem _ e)
    simp only [greedyCash]
    rw [ih _ _ a har, Function.update_of_ne hab]

theorem greedyCash_le {α : Type} [DecidableEq α] (l : List α) :
    ∀ (c : α → ℕ) (n : ℕ) (j : α), (greedyCash c l n).1 j ≤ c j := by
  induction l with
  | nil => intro c n j; simp [greedyCash]
  | cons a rest ih =>
    intro c n j
    refine (ih _ _ j).trans ?_
    by_cases hj : j = a
    · subst hj; simp
    · simp [Function.update_of_ne hj]

/-- Two passes over the same accounts are one pass over the sum: the cash is the same and what is
left unpaid adds up. -/
theorem greedyCash_seq {α : Type} [DecidableEq α] (l : List α) (once : l.Nodup) :
    ∀ (c : α → ℕ) (n1 n2 : ℕ),
      (greedyCash (greedyCash c l n1).1 l n2).1 = (greedyCash c l (n1 + n2)).1 ∧
      (greedyCash c l n1).2 + (greedyCash (greedyCash c l n1).1 l n2).2 = (greedyCash c l (n1 + n2)).2 := by
  induction l with
  | nil => intro c n1 n2; simp [greedyCash]
  | cons a rest ih =>
    obtain ⟨ha, once'⟩ := List.nodup_cons.mp once
    intro c n1 n2
    by_cases hle : n1 ≤ c a
    · have p1 : min n1 (c a) = n1 := Nat.min_eq_left hle
      have h1 : greedyCash c (a :: rest) n1 = (Function.update c a (c a - n1), 0) := by
        simp only [greedyCash, p1, Nat.sub_self, greedyCash_zero]
      have p3 : min (n1 + n2) (c a) = n1 + min n2 (c a - n1) := by omega
      rw [h1]
      simp only [greedyCash, p3]
      have e1 : Function.update (Function.update c a (c a - n1)) a
          (Function.update c a (c a - n1) a - min n2 (c a - n1)) =
          Function.update c a (c a - (n1 + min n2 (c a - n1))) := by
        funext j
        by_cases hj : j = a
        · subst hj; simp only [Function.update_self]; omega
        · simp [Function.update_of_ne hj]
      have e2 : min n2 (Function.update c a (c a - n1) a) = min n2 (c a - n1) := by simp
      rw [e2, e1]
      have e3 : n1 + n2 - (n1 + min n2 (c a - n1)) = n2 - min n2 (c a - n1) := by omega
      rw [e3]
      simp
    · have hlt : c a < n1 := by omega
      have p1 : min n1 (c a) = c a := Nat.min_eq_right hlt.le
      have p3 : min (n1 + n2) (c a) = c a := by omega
      set c' := Function.update c a 0 with hc'
      have h1 : greedyCash c (a :: rest) n1 = greedyCash c' rest (n1 - c a) := by
        simp only [greedyCash, p1, Nat.sub_self, hc']
      obtain ⟨i1, i2⟩ := ih once' c' (n1 - c a) n2
      have hzero : (greedyCash c' rest (n1 - c a)).1 a = 0 := by
        rw [greedyCash_apart rest _ _ a ha]; simp [hc']
      rw [h1]
      have h2 : greedyCash (greedyCash c' rest (n1 - c a)).1 (a :: rest) n2 =
          greedyCash (greedyCash c' rest (n1 - c a)).1 rest n2 := by
        simp only [greedyCash, hzero, Nat.min_zero, Nat.sub_zero]
        rw [Function.update_eq_self_iff.mpr hzero.symm]
      have h3 : greedyCash c (a :: rest) (n1 + n2) = greedyCash c' rest (n1 + n2 - c a) := by
        simp only [greedyCash, p3, Nat.sub_self, hc']
      rw [h2, h3]
      have e : n1 + n2 - c a = (n1 - c a) + n2 := by omega
      rw [e]
      exact ⟨i1, i2⟩

/-! ## One account's step, for an account with nothing to sell -/

theorem bookM_zero {a : ℕ} {m : MS} (h1 : (m.tk a).1 ≤ top) (h2 : (m.tk a).2 ≤ top) :
    bookM a 0 0 m = (m, some ()) := by
  unfold bookM
  have s1 : sumV (m.tk a).1 0 = some (m.tk a).1 := by simp [sumV, h1]
  have s2 : sumV (m.tk a).2 0 = some (m.tk a).2 := by simp [sumV, h2]
  rw [s1]
  simp only [s2]
  have : (if 0 - 0 < m.need then m.need - (0 - 0) else 0) = m.need := by
    split_ifs with h <;> omega
  simp only [this]
  simp

theorem unitSleeve_zero {tx a rt s : ℕ} {q : ℕ → ℕ} {m : MS}
    (hE : EmptyP (decide (a = tx)) (m.held tx a s) (q s))
    (h1 : (m.tk a).1 ≤ top) (h2 : (m.tk a).2 ≤ top) :
    unitSleeveM tx q a rt s m = (m, some ()) := by
  unfold unitSleeveM unitsM
  unfold EmptyP at hE
  rw [hE]
  simp only [↓reduceIte]
  have : { m with trd := Function.update m.trd s (m.trd s) } = m := by simp
  rw [this]
  exact bookM_zero h1 h2

theorem sleeves_zero {tx a rt : ℕ} {q : ℕ → ℕ} {m : MS}
    (hE : ∀ s, s < 2 → EmptyP (decide (a = tx)) (m.held tx a s) (q s))
    (h1 : (m.tk a).1 ≤ top) (h2 : (m.tk a).2 ≤ top) :
    sleevesM tx q a rt m = (m, some ()) := by
  unfold sleevesM
  by_cases hn : 0 < m.need
  · rw [ite_eq_left hn, unitSleeve_zero (hE 1 (by omega)) h1 h2]
    simp only
    by_cases hn1 : 0 < m.need
    · rw [ite_eq_left hn1, unitSleeve_zero (hE 0 (by omega)) h1 h2]
    · exact absurd hn hn1
  · rw [ite_eq_right hn]

theorem nearest_zero_rate : nearest (0 : ℕ) rate = 0 := by simp [nearest]

theorem partV_zero (g : ℕ) : partV g 0 = some 0 := by
  unfold partV
  rw [Nat.mul_zero, ratioV_ne (by unfold rate; omega)]
  simp [nearest_zero_rate]

theorem netN_zero (g : ℕ) : netN g 0 = g := by simp [netN, nearest_zero_rate]

theorem grossOfV_zero {value need : ℕ} (hv : value ≤ top) (hn : need ≤ top) :
    grossOfV value 0 need = some (min need value) := by
  unfold grossOfV
  rw [netV_eq (by unfold rate; omega) hv, netN_zero]
  simp only [Option.bind_some]
  by_cases hle : value ≤ need
  · rw [ite_eq_left hle, Nat.min_eq_right hle]
  · rw [ite_eq_right hle, Nat.min_eq_left (by omega)]
    apply grossForV_some (by unfold rate; omega)
    · rw [Nat.sub_zero, ratioUpV_ne (by unfold rate; omega)]
      have : (need * rate + rate - 1) / rate = need := by
        apply Nat.div_eq_of_lt_le <;> unfold rate <;> omega
      rw [this]; simp [hn]
    · exact hn
    · rw [netN_zero]
    · intro h hh; rw [netN_zero]; exact hh

/-- The draw's state after account `a` gives `g` cents of cash: its cash, the need and its row. -/
def _root_.Merrillfront.Simulator.Ledger.MS.takeCash (m : MS) (a g : ℕ) : MS :=
  { m with
    cash := Function.update m.cash a (m.cash a - g)
    need := m.need - g
    tk := Function.update m.tk a ((m.tk a).1 + g, (m.tk a).2) }

/-- What the cash step of an account with nothing withheld does: it gives all its cash or what is
needed, whichever is less, and books that. -/
theorem cashSleeve_exact {a : ℕ} {m : MS} (hK : m.cash a ≤ top) (hn : m.need ≤ top)
    (h1 : (m.tk a).1 + min m.need (m.cash a) ≤ top) (h2 : (m.tk a).2 ≤ top) :
    cashSleeveM a 0 m = (m.takeCash a (min m.need (m.cash a)), some ()) := by
  unfold cashSleeveM
  by_cases hpos : 0 < m.need
  · rw [ite_eq_left hpos]
    have h1' : (m.tk a).1 ≤ top := by omega
    unfold cashM
    by_cases hz : m.cash a = 0
    · simp only [hz, ite_true]
      rw [bookM_zero h1' h2]
      have hc : Function.update m.cash a 0 = m.cash := Function.update_eq_self_iff.mpr hz.symm
      simp [hz, hc, MS.takeCash]
    · simp only [hz, ite_false]
      rw [grossOfV_zero hK hn]
      simp only [partV_zero]
      unfold bookM
      have s1 : sumV (m.tk a).1 (min m.need (m.cash a)) = some ((m.tk a).1 + min m.need (m.cash a)) := by
        simp [sumV, h1]
      have s2 : sumV (m.tk a).2 0 = some (m.tk a).2 := by simp [sumV, h2]
      simp only [setCash_tk, s1, s2]
      simp only [MS.setCash, MS.takeCash, Nat.sub_zero]
      by_cases hlt : min m.need (m.cash a) < m.need
      · simp only [hlt, ↓reduceIte, Function.update_idem]
      · have e0 : m.need - min m.need (m.cash a) = 0 := by omega
        simp only [hlt, ↓reduceIte, e0, Function.update_idem]
  · rw [ite_eq_right hpos]
    have h0 : m.need = 0 := by omega
    cases m
    simp_all [MS.takeCash]

/-- **The draw takes the accounts in the order given.** When the listed accounts are each listed
once, hold nothing to sell, are not pretax and have no row booked yet, and the need and the cash fit,
the draw does not fail and is the greedy one: each account in turn gives all its cash or what is still
needed, whichever is less. The units, the lots and the traded units do not move. -/
theorem draw_greedy {tx : ℕ} {q : ℕ → ℕ} {rt : ℕ → ℕ} :
    ∀ (l : List ℕ) (m : MS), l.Nodup → CashOk m → m.need ≤ top → (∀ a ∈ l, rt a = 0) →
      (∀ a ∈ l, ∀ s, s < 2 → EmptyP (decide (a = tx)) (m.held tx a s) (q s)) →
      (∀ a ∈ l, m.tk a = (0, 0)) →
      ∃ m', drawM tx q rt l m = (m', some ()) ∧
        m'.cash = (greedyCash m.cash l m.need).1 ∧ m'.need = (greedyCash m.cash l m.need).2 ∧
        m'.units = m.units ∧ m'.lots = m.lots ∧ m'.trd = m.trd := by
  intro l
  induction l with
  | nil =>
    intro m _ _ _ _ _ _
    exact ⟨m, by simp [drawM], by simp [greedyCash]⟩
  | cons a rest ih =>
    intro m once hK hn hrt hE htk
    obtain ⟨ha, once'⟩ := List.nodup_cons.mp once
    have ha0 : rt a = 0 := hrt a (List.mem_cons_self ..)
    have hta : m.tk a = (0, 0) := htk a (List.mem_cons_self ..)
    have hg : min m.need (m.cash a) ≤ m.need := Nat.min_le_left _ _
    have e1 := cashSleeve_exact (a := a) (m := m) (hK a) hn (by rw [hta]; show 0 + _ ≤ top; omega) (by rw [hta]; simp [top])
    set m1 := m.takeCash a (min m.need (m.cash a)) with hm1
    have hk1 : CashOk m1 := fun j => by
      by_cases hj : j = a
      · subst hj; simp only [hm1, MS.takeCash, Function.update_self]; exact (Nat.sub_le _ _).trans (hK j)
      · simp only [hm1, MS.takeCash, Function.update_of_ne hj]; exact hK j
    have hs : sleevesM tx q a (rt a) m1 = (m1, some ()) := by
      apply sleeves_zero
      · intro s hs; exact hE a (List.mem_cons_self ..) s hs
      · simp only [hm1, MS.takeCash, Function.update_self, hta]; show 0 + _ ≤ top; omega
      · simp only [hm1, MS.takeCash, Function.update_self, hta]; show 0 ≤ top; omega
    have hacc : accountM tx q a (rt a) m = (m1, some ()) := by
      unfold accountM
      rw [ha0, e1]
      simp only
      rw [← ha0, hs]
    obtain ⟨m', hd, c', n', u', l', t'⟩ := ih m1 once' hk1 (by simp only [hm1, MS.takeCash]; omega)
      (fun b hb => hrt b (List.mem_cons_of_mem _ hb))
      (fun b hb s hs => hE b (List.mem_cons_of_mem _ hb) s hs)
      (fun b hb => by
        have hba : b ≠ a := fun e => ha (e ▸ hb)
        simp only [hm1, MS.takeCash, Function.update_of_ne hba]
        exact htk b (List.mem_cons_of_mem _ hb))
    refine ⟨m', ?_, ?_, ?_, u', l', t'⟩
    · unfold drawM; rw [hacc]; exact hd
    · rw [c']; rfl
    · rw [n']; rfl

end Merrillfront.Simulator.Ledger
