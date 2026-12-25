module

public import Merrillfront.Program.Proof.Next

/-! # A year reads the same, whatever happens after the January that follows it -/

@[expose] public section

namespace Domain.Tax.Proof
open Merrillfront.Law (Carry)

variable {f : Facts} {H : List Event} {e : Event} {h h' : Household} {w : Word}

/-! ## A year that is over -/

/-- Two households whose returns agree up to a year. -/
structure Same (f : Facts) (h h' : Household) (year : ℕ) : Prop where
  sales : ∀ y ≤ year, (f.sales h').filter (·.month / 12 = y) = (f.sales h).filter (·.month / 12 = y)
  paid : ∀ y ≤ year, during h'.history y = during h.history y
  died : ∀ p, ∀ y ≤ year + 1, (h'.history.any fun e => e.word = .died p ∧ e.month / 12 < y) = h.history.any fun e => e.word = .died p ∧ e.month / 12 < y
  held : ∀ y ≤ year, ∀ w, Facts.held h' y w = Facts.held h y w
  prices : ∀ y, f.first ≤ y → y ≤ year → Facts.prices h' y = Facts.prices h y

/-- Something happened in each year so far. -/
abbrev Lived (f : Facts) (h : Household) (year : ℕ) : Prop := ∀ y, f.first ≤ y → y ≤ year → ∃ e ∈ h.history, e.month / 12 = y

theorem same_ {year : ℕ} {later : List Event} (lived : Lived f h year) (now : h'.history = h.history ++ later) (late : ∀ e ∈ later, 12 * (year + 1) < e.month) :
    Same f h h' year := by
  have all (y) (hi : y ≤ year) : h'.history.filter (·.month / 12 = y) = h.history.filter (·.month / 12 = y) := by
    rw [now, List.filter_append, List.append_right_eq_self, List.filter_eq_nil_iff]
    intro e mem; have := late e mem; simp; omega
  have reads : ∀ y ≤ year, (f.sales h').filter (·.month / 12 = y) = (f.sales h).filter (·.month / 12 = y) ∧ during h'.history y = during h.history y := by
    clear all
    induction later using List.reverseRecOn generalizing h' with
    | nil => intro y _; simp only [Facts.sales, Facts.replaced, now, List.append_nil, and_self]
    | append_singleton l e ih =>
      intro y hi
      obtain ⟨k, before⟩ : ∃ k : Household, k.history = h.history ++ l := ⟨{ h with history := h.history ++ l }, rfl⟩
      have was := ih before (fun e mem => late e (List.mem_append_left _ mem)) y hi
      have late := late e (by simp)
      rw [← List.append_assoc, ← before] at now
      rw [← was.1, ← was.2]
      have all (k : Household) : f.sales k = (sold f k.history).map fun s => _ := rfl
      constructor
      · rw [all, all, now, sold_next, List.map_append, List.filter_append, (List.filter_eq_nil_iff (l := List.map _ (Option.toList _))).mpr, List.append_nil, List.filter_map, List.filter_map]
        · refine List.map_congr_left fun s mem => ?_
          obtain ⟨mem, at_⟩ := List.mem_filter.mp mem
          have at_ : s.month / 12 = y := by simpa using at_
          rw [replaced_next now (sold_before mem), replaces, ite_eq_right (by omega), add_zero]
        · intro s mem
          obtain ⟨s, sold, rfl⟩ := List.mem_map.mp mem
          have := (sale_when (Option.mem_toList.mp sold)).1
          simp; omega
      · rw [now, during_next, ite_eq_right (by omega), List.append_nil]
  refine ⟨fun y hi => (reads y hi).1, fun y hi => (reads y hi).2, fun p y hi => ?_, fun y hi w => ?_, fun y lo hi => ?_⟩
  · rw [now, List.any_append, Bool.or_eq_left_iff_imp, List.any_eq_true]
    rintro ⟨e, mem, h⟩; have := late e mem; simp at h; omega
  · have split (h : Household) : Facts.held h y w = (((h.history.filter (·.month / 12 = y)).filter (·.word = w)).map fun e => (cents e (went e)).toNat).sum := by
      simp [Facts.held, List.filter_filter, and_comm]
    rw [split, split, all y hi]
  · obtain ⟨e, mem, at_⟩ := lived y lo hi
    unfold Facts.prices; rw [all y hi]
    cases k : (h.history.filter (·.month / 12 = y)).getLast? with
    | none => rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at k; exact absurd (by simpa using at_) (k e mem)
    | some => rfl

/-- A year's figures follow from the prices up to that year, if the first is no later than the last enacted. -/
theorem near {year : ℕ} (early : f.first ≤ 2027) (begun : f.first ≤ year) (same : ∀ y, f.first ≤ y → y ≤ year → Facts.prices h' y = Facts.prices h y) :
    f.figures h' year = f.figures h year := by
  have (set : ℕ) (late : 2027 ≤ set) (past : ¬year ≤ set) : Facts.prices h' set = Facts.prices h set := same set (by omega) (by omega)
  have a := this 2027 le_rfl; have b := this 2030 (by omega)
  simp only [Facts.figures, indexed, growth, same year begun le_rfl]
  by_cases h : year ≤ 2027 <;> by_cases h' : year ≤ 2030 <;> simp [*]

namespace Same
variable {year y : ℕ} (same : Same f h h' year) (early : f.first ≤ 2027)
include same early

theorem returns (begun : f.first ≤ y) (past : y ≤ year) (k : (f.Member → Carry) × (Account → ℕ)) : f.returns h' y k = f.returns h y k := by
  have figures := near early begun fun z lo hi => same.prices z lo (hi.trans past)
  have paid := congrArg (List.flatMap fun (b, e) => (f.payments b e).filterMap fun x => (f.member? x.person).map ({ x with person := · })) (same.paid y past)
  simp only [during, List.flatMap_map] at paid
  unfold Facts.returns Facts.usLaw Facts.canadaLaw Facts.dollar
  simp only [same.sales y past, figures, same.prices y begun past, same.held y past, fun p => same.died p y (by omega), fun p => same.died p (y + 1) (by omega)]
  congr 1

theorem carried : ∀ y ≤ year + 1, f.carried h' y = f.carried h y
  | 0, _ => rfl
  | y + 1, past => by
    unfold Facts.carried; split
    · rfl
    · rw [same.returns early (by omega) (by omega), carried y (by omega)]

variable (begun : f.first ≤ year)
include begun

theorem returnsOf : f.returnsOf h' year = f.returnsOf h year := by
  unfold Facts.returnsOf; rw [same.returns early begun le_rfl, same.carried early year (by omega)]
theorem ofYear : f.ofYear h' year = f.ofYear h year := by
  funext c; unfold Facts.ofYear; rw [same.returnsOf early begun]
theorem base : f.base h' (year + 1) = f.base h (year + 1) := by
  funext c; unfold Facts.base; simp only [Nat.add_sub_cancel]
  rw [same.returnsOf early begun, near early begun same.prices, same.carried early year (by omega)]
end Same

end Domain.Tax.Proof
