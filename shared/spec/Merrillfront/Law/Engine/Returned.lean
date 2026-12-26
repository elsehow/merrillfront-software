module

public import Merrillfront.Law.Engine.Reading

/-!
# Whatever the Rust returns

The lemmas here read a run backwards: from `f x = .ok y`, what each step of
`f` gave. A step's result is a Rust integer, so it already fits its type, and
no lemma needs a bound: `x + y = .ok z` says no more and no less than
`z = x + y`. A run that panics or overflows returns nothing, and nothing is
claimed of it.

`runs f d₁, d₂, …` proves `f x = .ok y → read y = g (read x)` for a function
without a loop: it unfolds `f`, rewrites the run with these lemmas (`back`),
and closes with the law's definitions `dᵢ` and the lemmas already proved of
the functions `f` calls (each marked `grind →`). `fold_loop` is the one lemma
about loops; `sum_loop` and `push_loop` are its two common cases.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Law.RustTaxes.Returned

/-! ## Steps -/

section Steps

variable {α β : Type} {ty : UScalarTy} {it : IScalarTy}

theorem bind_inv {m : Result α} {f : α → Result β} {y : β} :
    Std.bind m f = .ok y ↔ ∃ a, m = .ok a ∧ f a = .ok y := by
  cases m <;> simp

theorem ite_inv {c : Prop} [Decidable c] {m n : Result α} {y : α} :
    (if c then m else n) = .ok y ↔ c ∧ m = .ok y ∨ ¬c ∧ n = .ok y := by
  split <;> simp_all

/-- A call that must give `n` returns just that. -/
theorem ok_unique {m : Result (UScalar ty)} {n : ℕ} (s : m ⦃ r => r.val = n ⦄) {z : UScalar ty} :
    m = .ok z ↔ z.val = n := by
  cases m <;> simp at s
  rw [Result.ok.injEq]; exact ⟨fun h => h ▸ s, fun h => UScalar.eq_of_val_eq (s.trans h.symm)⟩

theorem le_max (z : UScalar ty) : z.val ≤ UScalar.max ty := by
  have := z.hmax; simp only [UScalar.max]; omega

theorem add_inv {x y z : UScalar ty} : (x + y : Result _) = .ok z ↔ z.val = x.val + y.val := by
  refine ⟨fun h => ?_, fun h => (ok_unique (UScalar.add_spec (h ▸ le_max z))).2 h⟩
  have := UScalar.add_equiv x y; rw [h] at this; exact this.2.1

theorem mul_inv {x y z : UScalar ty} : (x * y : Result _) = .ok z ↔ z.val = x.val * y.val := by
  refine ⟨fun h => ?_, fun h => (ok_unique (UScalar.mul_spec (h ▸ le_max z))).2 h⟩
  have := UScalar.mul_equiv x y; rw [show UScalar.mul x y = _ from h] at this; exact this.2.1

theorem take_inv {x y z : UScalar ty} : (x - y : Result _) = .ok z ↔ x.val = z.val + y.val := by
  have := UScalar.sub_equiv x y
  constructor
  · intro h; rw [h] at this; have := this.2.1; omega
  · intro h; split at this <;> simp_all [UScalar.eq_equiv]

theorem div_inv {x y z : U128} : (x / y : Result _) = .ok z ↔ y.val ≠ 0 ∧ z.val = x.val / y.val := by
  by_cases h : y.val = 0
  · have : (x / y : Result _) = .fail .divisionByZero := by
      show UScalar.div x y = _
      simp [UScalar.div, UScalar.eq_of_val_eq (h.trans (by rfl : 0 = (0#u128).val))]
    simp [this, h]
  · rw [ok_unique (U128.div_spec x h)]; simp [h]

theorem rem_inv {x y z : U128} : (x % y : Result _) = .ok z ↔ y.val ≠ 0 ∧ z.val = x.val % y.val := by
  by_cases h : y.val = 0
  · have : (x % y : Result _) = .fail .divisionByZero := by
      show UScalar.rem x y = _
      simp [UScalar.rem, UScalar.eq_of_val_eq (h.trans (by rfl : 0 = (0#u128).val))]
    simp [this, h]
  · rw [ok_unique (U128.rem_spec x h)]; simp [h]

theorem iadd_inv {x y z : IScalar it} : (x + y : Result _) = .ok z ↔ z.val = x.val + y.val := by
  have := IScalar.add_equiv x y; have := z.hBounds
  constructor <;> intro h <;> split at * <;> simp_all [IScalar.inBounds, IScalar.eq_equiv]

theorem isub_inv {x y z : IScalar it} : (x - y : Result _) = .ok z ↔ z.val = x.val - y.val := by
  have := IScalar.sub_equiv x y; have := z.hBounds
  constructor <;> intro h <;> split at * <;> simp_all [IScalar.inBounds, IScalar.eq_equiv]

theorem index_inv {v : alloc.vec.Vec α} {i : Usize} {a : α} :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok a ↔ v.val[i.val]? = some a := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  show (match v.val[i.val]? with | none => _ | some x => _) = _ ↔ _
  split <;> simp_all

theorem at_inv {n i : Usize} {v : Array α n} {a : α} : Array.index_usize v i = .ok a ↔ v.val[i.val]? = some a := by
  unfold Array.index_usize; rw [Array.getElem?_Usize_eq]; split <;> simp_all

theorem set_inv {v : alloc.vec.Vec α} {i : Usize} {a : α} {b : α → alloc.vec.Vec α} :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = .ok (a, b) ↔ v.val[i.val]? = some a ∧ b = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, ← alloc.vec.Vec.index_slice_index]
  change Std.bind _ _ = _ ↔ _
  simp only [bind_inv, index_inv, Result.ok.injEq, Prod.mk.injEq]; grind

theorem push_inv {v w : alloc.vec.Vec α} {a : α} : alloc.vec.Vec.push v a = .ok w ↔ w.val = v.val ++ [a] := by
  have fits := w.property
  unfold alloc.vec.Vec.push; dsimp only; split
  · rw [Result.ok.injEq]; exact ⟨fun h => by simp [← h], fun h => alloc.vec.Vec.ext _ _ (by simp [h])⟩
  · refine ⟨fun h => by simp at h, fun h => absurd ?_ ‹_›⟩
    rw [h] at fits; simp at fits; simp; omega

theorem zero_iff {y : U128} : y = 0#u128 ↔ y.val = 0 := UScalar.eq_equiv _ _

theorem sub_inv {x y z : U128} : taxes.sub x y = .ok z ↔ z.val = x.val - y.val := by
  simp only [taxes.sub, ite_inv, take_inv, Result.ok.injEq, UScalar.eq_equiv, UScalar.lt_equiv, UScalar.ofNatCore_val_eq]
  omega

theorem min_inv {x y z : U128} : taxes.min x y = .ok z ↔ z.val = min x.val y.val := by
  simp only [taxes.min, ite_inv, Result.ok.injEq, UScalar.eq_equiv, UScalar.le_equiv]; omega

theorem max_inv {x y z : U128} : taxes.max x y = .ok z ↔ z.val = max x.val y.val := by
  simp only [taxes.max, ite_inv, Result.ok.injEq, UScalar.eq_equiv, UScalar.le_equiv]; omega

theorem over_inv {x y z : U128} : taxes.div x y = .ok z ↔ z.val = x.val / y.val := by
  simp only [taxes.div, ite_inv, div_inv, Result.ok.injEq, UScalar.eq_equiv, UScalar.ofNatCore_val_eq]
  by_cases h : y.val = 0 <;> simp only [h, Nat.div_zero, true_and, false_and, not_true, not_false_eq_true,
    ne_eq, or_false, false_or, eq_comm]

theorem assert_inv {p : Prop} [Decidable p] {u : Unit} : massert p = .ok u ↔ p := by
  unfold massert; split <;> simp_all

theorem to_nat_spec (g : I128) : taxes.to_nat g ⦃ r => r.val = g.val.toNat ⦄ := by
  unfold taxes.to_nat
  split
  · simp only [WP.spec_ok, IScalar.hcast_val_eq]
    have : (0 : ℤ) < g.val := by scalar_tac
    have : g.val < 2 ^ 127 := by scalar_tac
    have : g.val % 2 ^ UScalarTy.U128.numBits = g.val :=
      Int.emod_eq_of_lt (by omega) (by simp [UScalarTy.numBits]; omega)
    rw [this]
  · simp only [WP.spec_ok]
    have : g.val ≤ 0 := by scalar_tac
    simp [Int.toNat_of_nonpos this]

theorem nat_inv {g : I128} {y : U128} : taxes.to_nat g = .ok y ↔ y.val = g.val.toNat := ok_unique (to_nat_spec g)

theorem cast_inv {x : U64} {y : U128} : lift (UScalar.cast .U128 x) = .ok y ↔ y.val = x.val := by
  simp only [lift, Result.ok.injEq, UScalar.eq_equiv, UScalar.cast_val_eq]
  have := x.hBounds; simp at *; omega

@[grind =] theorem cast_val {x : U64} : (UScalar.cast .U128 x).val = x.val := cast_inv.1 rfl

theorem signed_inv {x : U128} {g : I128} : taxes.signed x = .ok g ↔ g.val = x.val := by
  have := x.hBounds; have := g.hBounds
  unfold taxes.signed
  simp only [lift, bind_ok, bind_inv, assert_inv, Result.ok.injEq, IScalar.le_equiv, IScalar.eq_equiv, UScalar.hcast_val_eq, Int.bmod]
  simp at *
  constructor
  · rintro ⟨h, h'⟩; split at * <;> omega
  · intro h; split <;> omega
end Steps

/-- What each step of a run gave, from what the run returned. -/
macro "back" : tactic => `(tactic| try simp only [bind_inv, ite_inv, add_inv, mul_inv, take_inv, div_inv,
  iadd_inv, isub_inv, assert_inv, sub_inv, nat_inv, min_inv, max_inv, over_inv, index_inv, at_inv, set_inv, push_inv, signed_inv, cast_inv, zero_iff, UScalar.lt_equiv,
  UScalar.le_equiv, UScalar.ofNatCore_val_eq, Usize.ofNatCore_val_eq,
  IScalar.eq_equiv, IScalar.lt_equiv, IScalar.le_equiv, IScalar.ofInt_val_eq,
  alloc.vec.Vec.len, Prod.exists, Prod.mk.injEq, uncurry_apply_pair, Result.ok.injEq, ControlFlow.cont.injEq,
  ControlFlow.done.injEq, taxes.canada.foreign_tax_credit.FIFTEEN, taxes.canada.income_tax.MINIMUM_RATE])

/-- `f` returned `y`: read the run backwards, then close with the definitions given. -/
macro "runs" f:ident ds:ident,* : tactic => `(tactic| (unfold $f:ident; back; grind [$[$ds:ident],*]))

@[grind →] theorem loss {g : I128} {y : U128} : taxes.loss g = .ok y → y.val = (-g.val).toNat := by
  unfold taxes.loss; back; rintro (⟨_, a, h, rfl⟩ | ⟨_, rfl⟩)
  · rw [IScalar.hcast_val_eq]; simp at h ⊢; have := a.hBounds; scalar_tac
  · simp; omega

/-! ## Loops -/

theorem drop_cons {α : Type} {l rest : List α} {a : α} {i : ℕ} (h : l.drop i = a :: rest) :
    l[i]? = some a ∧ l.drop (i + 1) = rest :=
  ⟨by rw [← List.head?_drop, h]; rfl, by rw [← List.tail_drop, h]; rfl⟩

section Loops

variable {σ β ε τ : Type} {body : σ → Result (ControlFlow σ β)} {s : σ} {y : β}

/-- **A loop that reads a list in order, and may stop early**: `P s l y` says
what it returns, `y`, from the state `s` with the items `l` still to read, and
`at_` is its place in the list. -/
theorem stop_loop (xs : List ε) (at_ : σ → ℕ) (P : σ → List ε → β → Prop)
    (step : ∀ s o, body s = .ok o → match o with
      | .done y => xs[at_ s]? = none ∧ P s [] y ∨ ∃ e, xs[at_ s]? = some e ∧ ∀ l, P s (e :: l) y
      | .cont s' => ∃ e, xs[at_ s]? = some e ∧ at_ s' = at_ s + 1 ∧ ∀ l y, P s' l y → P s (e :: l) y)
    (run : loop body s = .ok y) : P s (xs.drop (at_ s)) y := by
  generalize h : xs.drop (at_ s) = l
  induction l generalizing s with
  | nil =>
    rw [loop, bind_inv] at run; obtain ⟨o, ho, run⟩ := run
    have := step s o ho
    cases o <;> simp_all
  | cons e rest ih =>
    rw [loop, bind_inv] at run; obtain ⟨o, ho, run⟩ := run
    obtain ⟨hd, tl⟩ := drop_cons h
    have := step s o ho
    cases o with
    | done => simp_all
    | cont s' =>
      obtain ⟨e', he, hi, hr⟩ := this
      obtain rfl : e' = e := by simp_all
      exact hr _ _ (ih run (hi ▸ tl))

/-- A loop that reads the whole list. -/
theorem list_loop (xs : List ε) (at_ : σ → ℕ) (P : σ → List ε → β → Prop)
    (step : ∀ s o, body s = .ok o → match o with
      | .done y => xs[at_ s]? = none ∧ P s [] y
      | .cont s' => ∃ e, xs[at_ s]? = some e ∧ at_ s' = at_ s + 1 ∧ ∀ l y, P s' l y → P s (e :: l) y)
    (run : loop body s = .ok y) : P s (xs.drop (at_ s)) y :=
  stop_loop xs at_ P (fun s o h => by have := step s o h; cases o <;> simp_all) run

/-- **A loop that folds the list it reads**: `read` and `out` are what its
state and its result mean. -/
theorem fold_loop (xs : List ε) (at_ : σ → ℕ) (read : σ → τ) (out : β → τ) (f : τ → ε → τ)
    (step : ∀ s o, body s = .ok o → match o with
      | .done y => xs[at_ s]? = none ∧ out y = read s
      | .cont s' => ∃ e, xs[at_ s]? = some e ∧ at_ s' = at_ s + 1 ∧ read s' = f (read s) e)
    (run : loop body s = .ok y) : out y = (xs.drop (at_ s)).foldl f (read s) := by
  refine list_loop xs at_ (fun s l y => out y = l.foldl f (read s)) (fun s o h => ?_) run
  have := step s o h; cases o <;> grind

/-- A loop that adds one amount for each item. -/
theorem sum_loop [AddMonoid τ] (xs : List ε) (at_ : σ → ℕ) (read : σ → τ) (out : β → τ) (g : ε → τ)
    (step : ∀ s o, body s = .ok o → match o with
      | .done y => xs[at_ s]? = none ∧ out y = read s
      | .cont s' => ∃ e, xs[at_ s]? = some e ∧ at_ s' = at_ s + 1 ∧ read s' = read s + g e)
    (run : loop body s = .ok y) : out y = read s + ((xs.drop (at_ s)).map g).sum := by
  rw [fold_loop xs at_ read out (fun t e => t + g e) step run]
  generalize xs.drop (at_ s) = l; generalize read s = t
  induction l generalizing t <;> simp_all [add_assoc]

/-- A loop that pushes one value for each item, or none for some. -/
theorem pick_loop (xs : List ε) (at_ : σ → ℕ) (read : σ → List τ) (out : β → List τ) (g : ε → Option τ)
    (step : ∀ s o, body s = .ok o → match o with
      | .done y => xs[at_ s]? = none ∧ out y = read s
      | .cont s' => ∃ e, xs[at_ s]? = some e ∧ at_ s' = at_ s + 1 ∧ read s' = read s ++ (g e).toList)
    (run : loop body s = .ok y) : out y = read s ++ (xs.drop (at_ s)).filterMap g := by
  rw [fold_loop xs at_ read out (fun t e => t ++ (g e).toList) step run]
  generalize xs.drop (at_ s) = l; generalize read s = t
  induction l generalizing t with
  | nil => simp
  | cons e l ih => cases h : g e <;> simp [ih, h]

theorem push_loop (xs : List ε) (at_ : σ → ℕ) (read : σ → List τ) (out : β → List τ) (g : ε → τ)
    (step : ∀ s o, body s = .ok o → match o with
      | .done y => xs[at_ s]? = none ∧ out y = read s
      | .cont s' => ∃ e, xs[at_ s]? = some e ∧ at_ s' = at_ s + 1 ∧ read s' = read s ++ [g e])
    (run : loop body s = .ok y) : out y = read s ++ (xs.drop (at_ s)).map g := by
  rw [pick_loop xs at_ read out (some ∘ g) step run, List.filterMap_eq_map]

/-- **A loop that returns the first thing it finds**, or nothing at the end. -/
theorem find_loop (xs : List ε) (at_ : σ → ℕ) (out : β → Option τ) (g : ε → Option τ)
    (step : ∀ s o, body s = .ok o → match o with
      | .done y => xs[at_ s]? = none ∧ out y = none ∨ ∃ e, xs[at_ s]? = some e ∧ out y = g e ∧ (g e).isSome
      | .cont s' => ∃ e, xs[at_ s]? = some e ∧ at_ s' = at_ s + 1 ∧ g e = none)
    (run : loop body s = .ok y) : out y = (xs.drop (at_ s)).findSome? g := by
  refine stop_loop xs at_ (fun _ l y => out y = l.findSome? g) (fun s o h => ?_) run
  have := step s o h
  cases o with
  | done y => rcases this with h | ⟨e, he, hy, hg⟩; exacts [.inl h, .inr ⟨e, he, fun l => by cases h : g e <;> simp_all⟩]
  | cont s' => obtain ⟨e, he, hs, hg⟩ := this; exact ⟨e, he, hs, fun l y ih => by simp_all⟩

/-- **A loop that makes a table**: one entry for each item, in order, each
related to its item. -/
theorem table_loop (xs : List ε) (at_ : σ → ℕ) (read : σ → List τ) (out : β → List τ) (R : τ → ε → Prop)
    (step : ∀ s o, body s = .ok o → match o with
      | .done y => xs[at_ s]? = none ∧ out y = read s
      | .cont s' => ∃ e r, xs[at_ s]? = some e ∧ at_ s' = at_ s + 1 ∧ read s' = read s ++ [r] ∧ R r e)
    (run : loop body s = .ok y) (start : read s = [] ∧ at_ s = 0) : List.Forall₂ R (out y) xs := by
  have := list_loop xs at_ (fun s l y => ∀ d, List.Forall₂ R (read s) d → List.Forall₂ R (out y) (d ++ l)) (fun s o h => ?_) run [] (by simp [start.1])
  · simpa [start.2] using this
  · have := step s o h
    cases o with
    | done => simp_all
    | cont s' =>
      obtain ⟨e, r, he, hi, hr, hR⟩ := this
      exact ⟨e, he, hi, fun l y h d hd => by simpa using h (d ++ [e]) (hr ▸ List.rel_append hd (by simp [hR]))⟩

/-- An entry of a table of people is its person's. -/
theorem table_at {n : ℕ} {l : List τ} {R : τ → Fin n → Prop} (h : List.Forall₂ R l (List.finRange n)) {p : Fin n} {r : τ}
    (hr : l[p.val]? = some r) : R r p := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hr
  simpa using (List.forall₂_iff_get.mp h).2 p.val hi (by simp)

end Loops

/-- `v` holds `read r = f p` for each person `p`. -/
def Table {n : ℕ} {α β : Type} (v : List α) (read : α → β) (f : Fin n → β) : Prop := List.Forall₂ (fun r p => read r = f p) v (List.finRange n)

theorem table_iff {n : ℕ} {α β : Type} {v : List α} {read : α → β} {f : Fin n → β} :
    Table v read f ↔ v.length = n ∧ ∀ (p : Fin n) r, v[p.val]? = some r → read r = f p := by
  refine ⟨fun h => ⟨by simpa using h.length_eq, fun p r hr => table_at (R := fun r p => read r = f p) h hr⟩, fun ⟨h, h'⟩ => ?_⟩
  exact List.forall₂_iff_get.mpr ⟨by simp [h], fun i hi hn => by simpa using h' ⟨i, h ▸ hi⟩ _ (by simp [hi])⟩

theorem Table.map {n : ℕ} {α β γ : Type} {v : List α} {read : α → β} {f : Fin n → β} (h : Table v read f) (k : β → γ) :
    Table v (fun r => k (read r)) (fun p => k (f p)) := h.imp fun _ _ h => congrArg k h

theorem rel_map {α β γ : Type} {l : List α} {m : List β} {f : α → γ} {g : β → γ} (h : List.Forall₂ (fun a b => f a = g b) l m) : l.map f = m.map g := by
  induction h <;> simp_all

theorem rel_left {α β : Type} {l : List α} {m : List β} {p : α → Prop} (h : List.Forall₂ (fun a _ => p a) l m) : ∀ a ∈ l, p a := by
  induction h <;> simp_all

end Merrillfront.Law.RustTaxes.Returned
