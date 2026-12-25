module

public import Merrillfront.Program.Proof.Next

/-! # The steps to `Program/TaxTruths.lean`

A history with its moves taken out reads the same: a lemma for each thing the page reads of it. And a year reads the same whatever happens
after the January that follows it. -/

@[expose] public section

namespace Domain.Tax.Proof
open Merrillfront.Law (Carry)

variable {f : Facts} {H : List Event} {e : Event} {h h' : Household} {w : Word}

/-! ## Moves between ordinary accounts, taken out -/

/-- An event, unless it is a move between ordinary accounts. -/
def still (f : Facts) (e : Event) : Event :=
  if e.word = .move ∧ ∀ c ∈ e.changes, f.wrapper c.account = .ordinary then { e with word := .other 0, changes := [] } else e
theorem still_is (f : Facts) (e) : still f e = e ∨ e.word = .move ∧ (∀ c ∈ e.changes, f.wrapper c.account = .ordinary) ∧
    still f e = { e with word := .other 0, changes := [] } := by unfold still; split <;> simp_all
abbrev stilled (f : Facts) (h : Household) : Household := { h with history := h.history.map (still f) }

@[simp] theorem still_month : (still f e).month = e.month := by unfold still; split <;> rfl
@[simp] theorem still_market : (still f e).market = e.market := by unfold still; split <;> rfl
theorem still_same (move : e.word ≠ .move) : still f e = e := by simp [still, move]
theorem still_word (move : w ≠ .move) (other : w ≠ .other 0) : (still f e).word = w ↔ e.word = w := by
  unfold still; split <;> simp [*, move.symm, other.symm]
@[simp] theorem still_cost : f.cost (still f e) = f.cost e := by unfold still; split <;> simp [Facts.cost, *]
@[simp] theorem still_cents (c) : cents (still f e) c = cents e c := by simp [cents]

@[simp] theorem still_heir (p) : f.heir (H.map (still f)) p = f.heir H p := by simp [Facts.heir, List.all_map, Function.comp_def, still_word]
@[simp] theorem still_owner (a) : f.owner (H.map (still f)) a = f.owner H a := by
  simp [Facts.owner, List.zipIdx_map, List.foldl_map, still_word, ← List.map_take]

theorem still_worth {a : Account} (plan : f.wrapper a ≠ .ordinary) : Facts.worth (H.map (still f)) (still f e) a = Facts.worth H e a := by
  have : ((H.map (still f)).flatMap (·.changes)).filter (·.account = a) = (H.flatMap (·.changes)).filter (·.account = a) := by
    rw [List.filter_flatMap, List.filter_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun e _ => ?_
    unfold still; split
    · exact (List.filter_eq_nil_iff.mpr fun c mem => by grind).symm
    · rfl
  simp [Facts.worth, this]

theorem still_payments : f.payments (H.map (still f)) (still f e) = f.payments H e := by
  have plan {a} (p : (f.wrapper a).pension.isSome) : f.wrapper a ≠ .ordinary := fun o => by simp [o, Merrillfront.Law.Wrapper.pension] at p
  rcases still_is f e with same | ⟨move, own, gone⟩
  · have worth {a} (p : (f.wrapper a).pension.isSome) := still_worth (H := H) (e := e) (plan p)
    rw [same] at worth ⊢
    unfold Facts.payments; simp only [still_owner]; split <;> try rfl
    split <;> [rw [worth ‹_›]; rfl]
  · rw [gone]; unfold Facts.payments; rw [move]
    rcases p : went e with _ | p <;> rcases c : came e with _ | c <;> try rfl
    simp [own _ (List.mem_of_find?_eq_some p), own _ (List.mem_of_find?_eq_some c), Merrillfront.Law.Wrapper.pension]

theorem still_pools (x) : f.pools x (H.map (still f)) = f.pools x H := by
  induction H using List.reverseRecOn with
  | nil => rfl
  | append_singleton H e ih =>
    rw [List.map_append, List.map_singleton, pools_next, pools_next, ih]
    rcases still_is f e with same | ⟨move, -, gone⟩
    · simp [same]
    · simp [move, gone]

theorem still_basis (i paid c) : f.basis (H.map (still f)) i paid c = f.basis H i paid c := by
  simp only [Facts.basis, List.zipIdx_map, List.filter_map, Function.comp_def, Prod.map, ← List.map_take, still_owner, still_word, List.getLast?_map, id, ne_eq, reduceCtorEq, not_false_eq_true]
  cases (H.zipIdx.filter _).getLast? <;> simp

theorem still_came (bought : (f.cost e).isSome) : came (still f e) = came e := by
  rw [still_same fun w => by simp [Facts.cost, w] at bought]

theorem still_sale : f.sale (H.map (still f)) (still f e) = f.sale H e := by
  by_cases m : e.word = .move
  · have : ∀ i, (still f e).word ≠ .sell i := fun i => by rw [ne_eq, still_word] <;> simp [m]
    unfold Facts.sale; rw [m]; split <;> simp_all
  · rw [still_same m]
    unfold Facts.sale; split <;> [skip; rfl]
    rw [List.getElem?_map]
    rcases H[_]? with _ | b
    · rfl
    · rcases k : f.cost b with _ | cost
      · simp [k]
      · simp [k, still_came, still_basis, still_pools]

theorem still_sales : f.sales (stilled f h) = f.sales h := by
  have replaced (s) : f.replaced (stilled f h) s = f.replaced h s := by
    simp only [Facts.replaced, List.zipIdx_map, List.filter_map, List.map_map, Function.comp_def, Prod.map, still_cost, still_month, id]
    congr 1; refine List.map_congr_left fun e mem => ?_
    rw [still_came (of_decide_eq_true (List.mem_filter.mp mem).2).1]
  simp only [Facts.sales, replaced, List.zipIdx_map, List.filterMap_map, Function.comp_def, Prod.map, ← List.map_take, still_sale, id]

theorem still_prices : Facts.prices (stilled f h) = Facts.prices h := by
  funext y; simp only [Facts.prices, List.filter_map, Function.comp_def, still_month, List.getLast?_map]
  cases (h.history.filter _).getLast? <;> simp

/-- Whatever picks events by more than a move picks the same ones. -/
theorem still_picked {p : Event → Bool} (same : ∀ e, p (still f e) = p e) (move : ∀ e, p e → e.word ≠ .move) : (H.map (still f)).filter p = H.filter p := by
  rw [List.filter_map, show p ∘ still f = p from funext same]
  exact (List.map_congr_left fun e mem => still_same (move e (List.mem_filter.mp mem).2)).trans (List.map_id _)

theorem still_held {year : ℕ} (move : w ≠ .move) (other : w ≠ .other 0) : Facts.held (stilled f h) year w = Facts.held h year w := by
  rw [Facts.held, still_picked (by simp [still_word move other]) (by simp +contextual [move])]; rfl
theorem still_paid {x} (move : w ≠ .move) (other : w ≠ .other 0) : (stilled f h).paid w x = h.paid w x := by
  rw [Domain.Household.paid, still_picked (by simp [still_word move other]) (by simp +contextual [move])]; rfl

theorem still_returns (y k) : f.returns (stilled f h) y k = f.returns h y k := by
  unfold Facts.returns Facts.usLaw Facts.canadaLaw Facts.dollar Facts.figures
  simp only [still_sales, still_prices, still_held, still_payments, still_month, still_word, ne_eq, reduceCtorEq, not_false_eq_true, List.any_map, Function.comp_def,
    List.zipIdx_map, List.filter_map, List.flatMap_map, Prod.map, ← List.map_take, id]

theorem still_carried : ∀ y, f.carried (stilled f h) y = f.carried h y
  | 0 => rfl
  | y + 1 => by unfold Facts.carried; rw [still_returns, still_carried y]

theorem still_due (c y) : f.due (stilled f h) c y = f.due h c y := by
  have before : ({ stilled f h with history := (stilled f h).history.filter (·.month < h.month) } : Household) =
      stilled f { h with history := h.history.filter (·.month < h.month) } := by simp [List.filter_map, Function.comp_def]
  unfold Facts.due
  simp only [before, ← apply_ite (stilled f)]
  cases c <;> simp only [Facts.ofYear, Facts.base, Facts.returnsOf, Facts.dollar, Facts.figures, still_returns, still_carried, still_paid, still_held, still_prices, ne_eq, reduceCtorEq, not_false_eq_true]

theorem moving {i : ℕ} (there : h.history[i]? = some e) (move : e.word = .move) (own : ∀ c ∈ e.changes, f.wrapper c.account = .ordinary) :
    f.law { h with history := h.history.set i { e with word := .other 0, changes := [] } } = f.law h := by
  have all (h : Household) : f.law (stilled f h) = f.law h := by simp only [Facts.law, still_due]
  have same : still f { e with word := .other 0, changes := [] } = still f e := by
    simp only [still, move, true_and, ite_eq_left own]; simp
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp there
  rw [← all h, ← all]; simp only [stilled, List.map_set, same]
  rw [← List.map_set, List.set_getElem_self]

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

theorem past_year {year month : ℕ} {market : Market} {later : List Event} (lived : Lived f h year) (late : ∀ e ∈ later, 12 * (year + 1) < e.month)
    (early : f.first ≤ 2027) (begun : f.first ≤ year) : let after : Household := ⟨h.history ++ later, month, market⟩
    f.ofYear after year = f.ofYear h year ∧ f.base after (year + 1) = f.base h (year + 1) :=
  have same := same_ lived rfl late
  ⟨same.ofYear early begun, same.base early begun⟩

end Domain.Tax.Proof
