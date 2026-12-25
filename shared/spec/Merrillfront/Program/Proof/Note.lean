module

public import Merrillfront.Program.Proof.Next
public import Merrillfront.Law.Engine.Returned.Reading
public import Merrillfront.Law.Engine.Returned.Holding

/-! # What the law reads of an event

Each number that `act.rs` takes from an event is the page's, and so is what it writes of the event in the years. -/

@[expose] public section

namespace Domain.Tax.Proof
open Aeneas.Std Merrillfront.Law Merrillfront.Law.RustTaxes.Returned household

variable {f : Facts} {g : household.Facts} {r r' : household.Household} {h : Household} {m : household.Market} {market : Market}
  {w : household.Word} {cs : alloc.vec.Vec household.Change} {e : Event}

attribute [local grind =] UScalar.ofNatCore_val_eq Usize.ofNatCore_val_eq

/-! ## Numbers -/

theorem price_eq (n : U128) : price n = n.val / (SCALE.val : ℚ) := by unfold SCALE price; norm_num
theorem scale_pos : (SCALE.val : ℚ) ≠ 0 := by unfold SCALE; norm_num
theorem loonie : LOONIE.val = 1 := by unfold LOONIE; rfl
theorem dollar : DOLLAR.val = 0 := by unfold DOLLAR; rfl

theorem div32_inv {x y z : U32} : (x / y : Result _) = .ok z ↔ y.val ≠ 0 ∧ z.val = x.val / y.val := by
  by_cases h : y.val = 0
  · have : (x / y : Result _) = .fail .divisionByZero := by
      show UScalar.div x y = _
      simp [UScalar.div, UScalar.eq_of_val_eq (h.trans (by rfl : 0 = (0#u32).val))]
    simp [this, h]
  · rw [ok_unique (U32.div_spec x h)]; simp [h]

theorem rem32_inv {x y z : U32} (h : y.val ≠ 0) : (x % y : Result _) = .ok z ↔ z.val = x.val % y.val := ok_unique (U32.rem_spec x h)

section Arrays
variable {α : Type} {n i : Usize} {v t : Array α n} {a : α}
theorem at_inv : Array.index_usize v i = .ok a ↔ v.val[i.val]? = some a := by
  unfold Array.index_usize; rw [Array.getElem?_Usize_eq]; split <;> simp_all
theorem at_mut_inv {b : α → Array α n} : Array.index_mut_usize v i = .ok (a, b) ↔ v.val[i.val]? = some a ∧ b = v.set i := by
  unfold Array.index_mut_usize; change Aeneas.Std.bind _ _ = _ ↔ _
  simp only [bind_inv, at_inv, Result.ok.injEq, Prod.mk.injEq]; grind
theorem update_inv : Array.update v i a = .ok t ↔ (∃ b, v.val[i.val]? = some b) ∧ t = v.set i a := by
  unfold Array.update; rw [Array.getElem?_Usize_eq]; split <;> rename_i h <;> rw [h]
  · simp
  · simp only [Option.some.injEq, exists_eq', true_and, Result.ok.injEq]; exact eq_comm
end Arrays

/-- `back`, and then what this crate adds. -/
macro "back'" : tactic => `(tactic| (back; try simp only [div32_inv, at_inv, at_mut_inv, update_inv, lift, UScalar.lt_equiv, UScalar.le_equiv,
  UScalar.ofNatCore_val_eq, Usize.ofNatCore_val_eq, bind_inv, Result.ok.injEq]))

theorem part {x y z : U128} (run : act.part x y = .ok z) : (z.val : ℤ) = -(-(x.val : ℤ) / y.val) := by
  revert run; unfold act.part; back
  rintro (⟨h, rfl⟩ | ⟨h, a, ha, b, hb, -, hz⟩)
  · simp [h]
  · have pos : (0 : ℤ) < y.val := by omega
    have : z.val = (x.val + (y.val - 1)) / y.val := by rw [hz, hb]; congr 2; omega
    rw [this, eq_comm, neg_eq_iff_eq_neg]
    push_cast [show 1 ≤ y.val by omega]
    refine le_antisymm ?_ ?_
    · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul pos]
      have := Int.lt_ediv_add_one_mul_self ((x.val : ℤ) + (y.val - 1)) pos
      have := Int.ediv_mul_le ((x.val : ℤ) + (y.val - 1)) pos.ne'
      nlinarith
    · rw [Int.le_ediv_iff_mul_le pos]
      have := Int.lt_ediv_add_one_mul_self ((x.val : ℤ) + (y.val - 1)) pos
      nlinarith

theorem plus {x z : U128} {n : I128} (run : act.plus x n = .ok z) : (z.val : ℤ) = x.val + n.val := by
  revert run; unfold act.plus; back; rintro ⟨a, ha, b, hb, c, hc, h⟩; have := loss hc; omega

/-- A copy is the same. -/
theorem copied {α : Type} {c : core.clone.Clone α} (same : ∀ a, c.clone a = .ok a) (v : alloc.vec.Vec α) : alloc.vec.CloneVec.clone c v = .ok v := by
  have : Slice.clone c.clone v.slice = .ok v.slice := by
    have := Slice.clone_spec (s := v.slice) (clone := c.clone) fun a _ => same a
    cases h : Slice.clone c.clone v.slice <;> simp_all
  simp [alloc.vec.CloneVec.clone, this]

/-! ## What an event is -/

theorem asset_inj {x y : ℕ} : asset x = asset y ↔ x = y := by cases x <;> cases y <;> simp [asset]

theorem cents_is {c : Option household.Change} {n : U128} (prices : Prices m.sell e.market.sell) (run : act.cents m c = .ok n) :
    cents e (c.map change) = n.val := by
  cases c with
  | none => simp [act.cents] at run; simp [cents, ← run]
  | some c =>
    revert run; unfold act.cents; back; rintro ⟨a, ha, b, hb, s, hs, p, hp, t, ht, -, hn⟩
    have := loss hb
    have abs : |((change c).amount : ℚ)| = (s.val : ℚ) := by
      have : |c.amount.val| = (s.val : ℤ) := by rw [abs_eq_max_neg]; omega
      exact_mod_cast congrArg (Int.cast (R := ℚ)) this
    have := Rat.floor_natCast_div_natCast (s.val * p.val) SCALE.val
    change ⌊|((change c).amount : ℚ)| * e.market.sell (asset c.asset.val)⌋ = _
    rw [abs, prices _ _ hp, price_eq, hn, ht, ← mul_div_assoc]; exact_mod_cast this

theorem canadian_is {n z : U128} (told : Told g f) (prices : Prices m.sell e.market.sell) (run : act.canadian m n = .ok z) :
    f.canadian e n.val = z.val := by
  revert run; unfold act.canadian; back; rintro ⟨a, ha, p, hp, -, hz⟩
  rw [loonie] at hp
  have := Rat.floor_natCast_div_natCast (n.val * SCALE.val) p.val
  change ⌊(n.val : ℚ) / e.market.sell f.loonie⌋ = _
  rw [told.loonie, prices _ _ hp, price_eq, hz, ha, div_div_eq_mul_div]; exact_mod_cast this

theorem find_fold {α β : Type} (p : α → Bool) (g : α → β) (l : List α) :
    l.foldl (fun t c => if t.isNone && p c then some (g c) else t) none = (l.find? p).map g := by
  have : ∀ t : Option β, l.foldl (fun t c => if t.isNone && p c then some (g c) else t) t = t.or ((l.find? p).map g) := by
    induction l with
    | nil => simp
    | cons a l ih => intro t; rw [List.foldl_cons, ih]; cases t <;> by_cases h : p a <;> simp [h]
  simpa using this none

theorem came_find {o : Option household.Change} (run : act.came cs = .ok o) : o = cs.val.find? (0 < ·.amount.val) := by
  have := fold_loop cs.val (·.2.val) (·.1) id (fun t c => if t.isNone && 0 < c.amount.val then some c else t)
    (by rintro ⟨_, _⟩ o; runs act.came_loop.body core.option.Option.is_none) run
  simp only [id, find_fold _ fun c => c, Option.map_id'] at this; exact this
theorem came_is {o : Option household.Change} (all : e.changes = changes cs) (run : act.came cs = .ok o) : came e = o.map change := by
  rw [came_find run, came, all, changes, List.find?_map]; rfl

theorem went_find {o : Option household.Change} (run : act.went cs = .ok o) : o = cs.val.find? (·.amount.val < 0) := by
  have := fold_loop cs.val (·.2.val) (·.1) id (fun t c => if t.isNone && c.amount.val < 0 then some c else t)
    (by rintro ⟨_, _⟩ o; runs act.went_loop.body core.option.Option.is_none) run
  simp only [id, find_fold _ fun c => c, Option.map_id'] at this; exact this
theorem went_is {o : Option household.Change} (all : e.changes = changes cs) (run : act.went cs = .ok o) : went e = o.map change := by
  rw [went_find run, went, all, changes, List.find?_map]; rfl

theorem shares_is {n : Usize} (run : act.shares cs = .ok n) : n.val = (cs.val.filter (1 < ·.asset.val)).length := by
  have := sum_loop cs.val (·.2.val) (·.1.val) (·.val) (fun c => if 1 < c.asset.val then 1 else 0)
    (by rintro ⟨_, _⟩ o; unfold act.shares_loop.body; have := loonie; back; grind) run
  rw [this]; change 0 + (List.map _ cs.val).sum = _
  induction cs.val with
  | nil => rfl
  | cons c l ih => by_cases h : 1 < c.asset.val <;> simp [h] at ih ⊢ <;> omega

/-- The one change of shares is all there is of an asset. -/
theorem one_share {n : Usize} {c : household.Change} (run : act.shares cs = .ok n) (one : n.val = 1) (mem : c ∈ cs.val) (share : 1 < c.asset.val)
    {x : ℕ} (hx : 2 ≤ x) : (changes cs).filter (·.asset = asset x) = if c.asset.val = x then [change c] else [] := by
  rw [shares_is run, List.length_eq_one_iff] at one
  obtain ⟨d, alone⟩ := one
  have : c ∈ cs.val.filter (1 < ·.asset.val) := by simp [mem, share]
  rw [alone, List.mem_singleton] at this; subst this
  have : cs.val.filter (·.asset.val = x) = (cs.val.filter (1 < ·.asset.val)).filter (·.asset.val = x) := by
    rw [List.filter_filter]; congr 1; funext d; by_cases h : d.asset.val = x <;> simp [h]; omega
  rw [changes, List.filter_map]
  simp only [Function.comp_def, change, asset_inj]
  rw [this, alone]; by_cases h : c.asset.val = x <;> simp [h, change]

theorem no_share {n : Usize} (run : act.shares cs = .ok n) (none : n.val = 0) {x : ℕ} (hx : 2 ≤ x) :
    (changes cs).filter (·.asset = asset x) = [] := by
  rw [shares_is run, List.length_eq_zero_iff, List.filter_eq_nil_iff] at none
  rw [List.filter_eq_nil_iff, changes, List.forall_mem_map]
  intro c mem; have := none c mem; simp [change, asset_inj] at this ⊢; omega

/-! ## Payments -/

theorem plan_is {x : taxes.Wrapper} {o : Option taxes.us.Deferring} (run : taxes.returns.deferring x = .ok o) :
    o.isSome = (RustTaxes.wrapper x).deferring.isSome := by
  cases x <;> simp [taxes.returns.deferring] at run <;> subst run <;> rfl

theorem deferred_is {o : Option taxes.Deferral} (told : Told g f) (prices : Prices r.market.sell e.market.sell) (all : e.changes = changes cs)
    (run : act.deferred r g cs = .ok o) :
    ((e.changes.filter (0 < ·.amount)).find? fun c => (f.wrapper c.account).deferring.isSome).map (fun (c : Change) => ⟨c.account, (cents e c).toNat⟩) =
      o.map RustTaxes.deferral := by
  have := fold_loop cs.val (·.2.val) (·.1.map RustTaxes.deferral) (·.map RustTaxes.deferral)
    (fun t c => if t.isNone && (0 < c.amount.val ∧ (f.wrapper c.account.val).deferring.isSome) then
      some ⟨c.account.val, (cents e (some (change c))).toNat⟩ else t)
    (by
      rintro ⟨_, _⟩ o; have := @plan_is; have := told.wrapper; have := @cents_is r.market e
      runs act.deferred_loop.body core.option.Option.is_none, core.option.Option.is_some, Option.map, RustTaxes.deferral) run
  rw [Option.map_none, find_fold _ fun c => _] at this
  rw [this, List.find?_filter, all, changes, List.find?_map, Option.map_map]; rfl

theorem sum_filter {α : Type} (p : α → Bool) (n : α → ℕ) (l : List α) : ((l.filter p).map n).sum = (l.map fun a => if p a then n a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem pay_in_is {n : U128} (prices : Prices m.sell e.market.sell) (all : e.changes = changes cs) (run : act.pay_in m cs = .ok n) :
    ((e.changes.filter (0 < ·.amount)).map fun c => (cents e (some c)).toNat).sum = n.val := by
  have := sum_loop cs.val (·.2.val) (·.1.val) (·.val) (fun c => if 0 < c.amount.val then (cents e (some (change c))).toNat else 0)
    (by rintro ⟨_, _⟩ o; have := @cents_is m e; runs act.pay_in_loop.body Option.map) run
  rw [this, sum_filter, all, changes, List.map_map]
  simp [Function.comp_def, change]; congr!

/-- Where an asset is in the Rust's lists. -/
def place : Asset → ℕ
  | .dollar => 0
  | .other n => n + 1
theorem asset_place (x : Asset) : asset (place x) = x := by cases x <;> rfl

theorem worth_is {v : alloc.vec.Vec U128} {n : U128} {H : List Event} {a : Account} (prices : Prices m.sell e.market.sell)
    (owns : ∀ x, ((H.flatMap (·.changes)).map fun c => if c.account = a ∧ c.asset = asset x then c.amount else 0).sum = amount v.val[x]?)
    (run : act.worth m v = .ok n) : Facts.worth H e a = n.val := by
  revert run; unfold act.worth; back; rintro ⟨t, run, -, hn⟩
  have total := sum_loop (List.range v.val.length) (·.2.val) (fun s => (s.1.val : ℚ)) (·.val)
    (fun x => amount v.val[x]? * e.market.sell (asset x) * SCALE.val) (by
      rintro ⟨_, _⟩ o; unfold act.worth_loop.body; back
      rintro (⟨h, i, hi, p, hp, t, ht, s, hs, y, hy, rfl⟩ | ⟨h, rfl⟩)
      · refine ⟨_, List.getElem?_range (by simpa using h), hy, ?_⟩
        simp only [hs, ht, hi, prices _ _ hp, price_eq, amount, Option.map_some, Option.getD_some]
        have := scale_pos; push_cast; field_simp
      · simpa using h) run
  let L := H.flatMap (·.changes)
  have by_asset := sum_by_asset (Finset.range v.val.length ∪ (L.map (place ·.asset)).toFinset) a e.market.sell L
    (fun c mem => ⟨place c.asset, by simp; exact .inr ⟨c, mem, rfl⟩, (asset_place _).symm⟩)
  have : ((L.filter (·.account = a)).map fun c => c.amount * e.market.sell c.asset).sum = (t.val : ℚ) / SCALE.val := by
    rw [by_asset, ← Finset.sum_subset Finset.subset_union_left, eq_div_iff scale_pos, total, Finset.sum_mul]
    · simp only [owns, L, Int.cast_natCast, UScalar.ofNatCore_val_eq, List.drop_zero, Nat.cast_zero, zero_add]; rfl
    · intro x _ out; rw [owns]; simp [amount, List.getElem?_eq_none (by simpa using out)]
  have fl := Rat.floor_natCast_div_natCast t.val SCALE.val
  simp only [Facts.worth, L] at this ⊢
  rw [this]; change ⌊(t.val : ℚ) / SCALE.val⌋.toNat = _; rw [fl, hn]; rfl

theorem long_is {l : household.Lot} {o : Bool} (run : act.long l r.month = .ok o) : o = decide (l.inherited = true ∨
    US.classifyHoldingPeriod (day l.month.val) (day r.month.val) = US.GainCharacter.longTerm) := by
  have : US.classifyHoldingPeriod (day l.month.val) (day r.month.val) = US.GainCharacter.longTerm ↔ l.month.val + 12 < r.month.val := by
    rw [US.longTerm_iff, Merrillfront.Date.days_lt_iff]
    simp only [US.holdingAnniversary, Merrillfront.Date.withYear, day]
    have := Merrillfront.one_le_daysIn (l.month.val / 12 + 1) (l.month.val % 12 + 1)
    omega
  revert run; unfold act.long; back; simp only [this]; grind

/-! ## Lists changed in place -/

/-- **A loop that changes each item of a list**, `R` relating what was at a place to what is there now. -/
theorem in_place {α σ : Type} {body : σ → Result (ControlFlow σ (alloc.vec.Vec α))} (vec : σ → alloc.vec.Vec α) (at_ : σ → ℕ)
    (R : ℕ → α → α → Prop)
    (step : ∀ s o, body s = .ok o → match o with
      | .done y => (vec s).val[at_ s]? = none ∧ y = vec s
      | .cont s' => ∃ a b, (vec s).val[at_ s]? = some a ∧ R (at_ s) a b ∧ at_ s' = at_ s + 1 ∧
        ∀ i, (vec s').val[i]? = if i = at_ s then some b else (vec s).val[i]?)
    {s : σ} {y : alloc.vec.Vec α} (run : loop body s = .ok y) (start : at_ s = 0) : ∀ i, Option.Rel (R i) (vec s).val[i]? y.val[i]? := by
  suffices ∀ n s, (vec s).val.length - at_ s = n → loop body s = .ok y →
      ∀ i, if i < at_ s then y.val[i]? = (vec s).val[i]? else Option.Rel (R i) (vec s).val[i]? y.val[i]? by
    simpa [start] using this _ s rfl run
  intro n; induction n with
  | zero =>
    intro s len run i; rw [loop, bind_inv] at run; obtain ⟨o, ho, run⟩ := run
    have := step s o ho
    cases o with
    | done => simp at run this; obtain ⟨past, rfl⟩ := this; subst run; split; · rfl
              rw [List.getElem?_eq_none (by omega)]; exact .none
    | cont s' => obtain ⟨a, b, ha, -⟩ := this; have := (List.getElem?_eq_some_iff.mp ha).1; omega
  | succ n ih =>
    intro s len run i; rw [loop, bind_inv] at run; obtain ⟨o, ho, run⟩ := run
    have := step s o ho
    cases o with
    | done => simp at this; omega
    | cont s' =>
      obtain ⟨a, b, ha, hR, next, set⟩ := this
      have here := (List.getElem?_eq_some_iff.mp ha).1
      have same : (vec s').val.length = (vec s).val.length := by
        refine le_antisymm ?_ ?_ <;> refine List.getElem?_eq_none_iff.mp ?_ <;> grind
      have := ih s' (by omega) run i
      rw [set, next] at this
      rcases lt_trichotomy i (at_ s) with lt | rfl | gt
      · simp only [lt, ite_true, show i < at_ s + 1 by omega] at this ⊢; rw [this, ite_eq_right (by omega)]
      · simp only [lt_irrefl, ite_false, show at_ s < at_ s + 1 by omega, ite_true] at this ⊢
        rw [this, ha]; exact .some hR
      · simp only [show ¬ i < at_ s by omega, show ¬ i < at_ s + 1 by omega, ite_false] at this ⊢
        rwa [ite_eq_right (by omega)] at this

theorem put {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α} (b : α) (at_ : v.val[i.val]? = some a) (j : ℕ) :
    (v.set i b).val[j]? = if j = i.val then some b else v.val[j]? := by
  have := (List.getElem?_eq_some_iff.mp at_).1
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]; grind
theorem keep {α : Type} {l : List α} {i : ℕ} {a : α} (at_ : l[i]? = some a) (j : ℕ) : l[j]? = if j = i then some a else l[j]? := by grind

/-- When each item becomes one function of itself. -/
theorem map_of {α β : Type} {read : α → β} {F : β → β} {v y : List α}
    (h : ∀ i : ℕ, Option.Rel (fun a b => read b = F (read a)) v[i]? y[i]?) :
    y.map read = (v.map read).map F := by
  refine List.ext_getElem? fun i => ?_
  have := h i
  simp only [List.getElem?_map]
  cases k : v[i]? <;> cases l : y[i]? <;> simp_all

theorem replace_sold_is {v y : alloc.vec.Vec household.Sale} {x : Usize} {month : U32} {n : U128} (run : act.replace_sold v x month n = .ok y) :
    y.val.map (fun s => (sale s, (s.replaced.val : ℤ))) = v.val.map fun s =>
      (sale s, (s.replaced.val : ℤ) + if s.asset = x ∧ month.val ≤ s.month.val + 1 then (n.val : ℤ) else 0) := by
  have := in_place (·.1) (·.2.val) (fun _ a b => (sale b, (b.replaced.val : ℤ)) =
      (sale a, (a.replaced.val : ℤ) + if a.asset = x ∧ month.val ≤ a.month.val + 1 then (n.val : ℤ) else 0)) (by
    rintro ⟨_, _⟩ o; unfold act.replace_sold_loop.body; back
    rintro (⟨-, a, ha, t, ht, v, hv, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · rcases hv with ⟨hx, ⟨hn, b, hb, -, _, ⟨-, rfl⟩, rfl⟩ | ⟨hn, rfl⟩⟩ | ⟨hx, rfl⟩
      · exact ⟨a, _, ha, by simp [sale, hx, hb]; omega, hj, put _ ha⟩
      · exact ⟨a, a, ha, by simp [hx]; omega, hj, keep ha⟩
      · exact ⟨a, a, ha, by simp [hx], hj, keep ha⟩
    · exact ⟨by simpa using h, rfl⟩) run rfl
  refine List.ext_getElem? fun i => ?_
  have := this i
  simp only [List.getElem?_map]
  cases k : v.val[i]? <;> cases l : y.val[i]? <;> simp_all

/-! ## A year -/

def yearAt (years : alloc.vec.Vec household.Year) (i : ℕ) : household.Year := years.val[i]?.getD blank

/-- `year_next`, but for the prices. -/
structure Follows (f : Facts) (h : Household) (e : Event) (year : ℕ) (a b : household.Year) : Prop where
  payments : b.payments.val.map payment = a.payments.val.map payment ++ if e.month / 12 = year then f.payments h.history e else []
  sales : b.sales.val.map (fun s => (sale s, (s.replaced.val : ℤ))) = (a.sales.val.map fun s => (sale s, (s.replaced.val : ℤ) + replaces f e (sale s))) ++
    if e.month / 12 = year then ((f.sale h.history e).map fun s => (s, f.replaced h s)).toList else []
  held : ∀ c p, amount (entry b.held.val (slot c) p) =
    amount (entry a.held.val (slot c) p) + if e.word = .withheld c year p then (cents e (went e)).toNat else 0
  premiums : ∀ p, amount b.premiums.val[p]? = amount a.premiums.val[p]? + if e.word = .premiums year p then (cents e (went e)).toNat else 0
  paid : ∀ c, (b.paid.val[slot c]!.val : ℤ) = a.paid.val[slot c]!.val -
    if e.word = .tax c year then (e.changes.map fun x => if x.asset = unit f c then x.amount else 0).sum else 0
  prices : b.prices = a.prices

/-- One year of the list becomes another, and the rest stay. -/
theorem one_year {years : alloc.vec.Vec household.Year} {y : Usize} {a b : household.Year} (at_ : years.val[y.val]? = some a)
    {P : ℕ → household.Year → household.Year → Prop} (here : P y.val a b) (rest : ∀ i ≠ y.val, P i (yearAt years i) (yearAt years i)) :
    ∀ i, P i (yearAt years i) (yearAt (years.set y b) i) := by
  intro i; unfold yearAt; rw [put b at_]
  by_cases h : i = y.val
  · subst h; simpa [at_] using here
  · rw [ite_eq_right h]; exact rest i h

/-- What happened, as the page has it. -/
abbrev event (h : Household) (w : household.Word) (cs : alloc.vec.Vec household.Change) : Event := ⟨h.month, h.market, word w, changes cs⟩

theorem size {x : U32} : (UScalar.cast UScalarTy.Usize x).val = x.val := by
  have := x.hBounds; have : x.val < 2 ^ 32 := by scalar_tac
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac

theorem this_year_is {y : Usize} (run : act.this_year r g = .ok y) : g.first.val + y.val = r.month.val / 12 := by
  revert run; unfold act.this_year; back'; rintro ⟨a, ⟨-, ha⟩, b, hb, rfl⟩
  rw [size]; omega

/-- A year has so many more payments, and nothing else changes. -/
def Gains (l : List (Merrillfront.Payment Person Account Item)) (a b : household.Year) : Prop :=
  ∃ v, b = { a with payments := v } ∧ v.val.map payment = a.payments.val.map payment ++ l

/-- So much is paid today. -/
def Pays (f : Facts) (l : List (Merrillfront.Payment Person Account Item)) (r r' : household.Household) : Prop :=
  ∃ ys, r' = { r with years := ys } ∧ ∀ i, Gains (if r.month.val / 12 = f.first + i then l else []) (yearAt r.years i) (yearAt ys i)

theorem Pays.none : Pays f [] r r := ⟨_, rfl, fun i => ⟨(yearAt r.years i).payments, rfl, by simp⟩⟩
theorem Pays.and {l m} {r₁ r₂ : household.Household} (a : Pays f l r r₁) (b : ∀ ys, r₁ = { r with years := ys } → Pays f m r₁ r₂) :
    Pays f (l ++ m) r r₂ := by
  obtain ⟨ys, rfl, a⟩ := a; obtain ⟨zs, rfl, c⟩ := b ys rfl
  refine ⟨zs, rfl, fun i => ?_⟩
  obtain ⟨v, hv, a⟩ := a i; obtain ⟨w, hw, c⟩ := c i
  rw [hv] at hw c
  exact ⟨w, hw, by rw [c, a]; split <;> simp⟩

theorem paid_is {p a : Usize} {n : U128} {fl : taxes.Flow} (told : Told g f) (run : act.paid r g p a n fl = .ok r') :
    Pays f [⟨p.val, day r.month.val, a.val, n.val, RustTaxes.flow fl⟩] r r' := by
  revert run; unfold act.paid; back'
  rintro ⟨a1, ⟨-, h1⟩, _, rfl, a2, h2, a3, h3, _, rfl, y, hy, o, _, ⟨ho, rfl⟩, v, hv, rfl⟩
  have small {x : U32} : (UScalar.cast UScalarTy.U128 x).val = x.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac
  have date := (RustTaxes.Returned.Holding.reads_date (r := ⟨UScalar.cast .U128 a1, UScalar.cast .U128 a3, 1#u128⟩) (d := day r.month.val)
    ⟨by rw [small, h1]; rfl, by rw [small, h3, (rem32_inv (by simp)).mp h2]; rfl, rfl⟩).2
  have here := this_year_is hy; have first := told.first
  refine ⟨_, rfl, one_year ho (P := fun i => Gains (if _ = f.first + i then _ else [])) ⟨v, rfl, ?_⟩ fun i ne => ⟨(yearAt r.years i).payments, rfl, ?_⟩⟩
  · rw [hv, List.map_append, List.map_singleton, payment, date, ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]; simp

/-- An event that is no trade, no withholding and no tax. -/
structure Plain (f : Facts) (H : List Event) (e : Event) : Prop where
  sale : f.sale H e = none
  cost : f.cost e = none
  held : ∀ c y p, e.word ≠ .withheld c y p
  premiums : ∀ y p, e.word ≠ .premiums y p
  paid : ∀ c y, e.word ≠ .tax c y

/-- Only payments follow from a plain event. -/
theorem Plain.follows {year : ℕ} {a : household.Year} {v} (p : Plain f h.history e)
    (pays : v.val.map payment = a.payments.val.map payment ++ if e.month / 12 = year then f.payments h.history e else []) :
    Follows f h e year a { a with payments := v } where
  payments := pays
  sales := by simp [p.sale, replaces, buys, p.cost]
  held := by simp [p.held]
  premiums := by simp [p.premiums]
  paid := by simp [p.paid]
  prices := rfl

/-- What `note` does: it writes in the years, and nowhere else. -/
def Writes (f : Facts) (h : Household) (e : Event) (r r' : household.Household) : Prop :=
  ∃ ys, r' = { r with years := ys } ∧ ∀ i, Follows f h e (f.first + i) (yearAt r.years i) (yearAt ys i)

theorem Plain.writes {l} (p : Plain f h.history e) (now : e.month = r.month.val) (pays : Pays f l r r') (all : f.payments h.history e = l) :
    Writes f h e r r' := by
  obtain ⟨ys, rfl, pays⟩ := pays
  refine ⟨ys, rfl, fun i => ?_⟩
  obtain ⟨v, hv, pays⟩ := pays i
  rw [hv]; exact p.follows (by rw [pays, now, all])

theorem contributed_is {who : Usize} (told : Told g f) (now : e.month = r.month.val) (prices : Prices r.market.sell e.market.sell)
    (all : e.changes = changes cs) (run : act.contributed r g who cs = .ok r') :
    Pays f (((e.changes.filter (0 < ·.amount)).filter fun c => f.wrapper c.account = .rrsp).map fun (c : Change) =>
      ⟨who.val, day e.month, c.account, (cents e c).toNat, .contributed⟩) r r' := by
  have := list_loop cs.val (·.2.val) (fun s l y => e.month = s.1.month.val → Prices s.1.market.sell e.market.sell →
      Pays f ((((l.map change).filter (0 < ·.amount)).filter fun c => f.wrapper c.account = .rrsp).map fun (c : Change) =>
        ⟨who.val, day e.month, c.account, (cents e c).toNat, .contributed⟩) s.1 y) (by
    rintro ⟨r, i⟩ o; unfold act.contributed_loop.body; simp only [Reading.same_wrapper]; back
    rintro (⟨h, c, hc, w, hw, n, hn, _, -, b, rrsp, r₁, run, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨c, hc, hj, fun l y ih now prices => ?_⟩
      have w_is := told.wrapper _ _ hw
      have n_is := cents_is prices hn
      rw [← w_is] at rrsp; change decide (_ = Wrapper.rrsp) = _ at rrsp
      rcases run with ⟨pos, ⟨yes, run⟩ | ⟨no, rfl⟩⟩ | ⟨neg, rfl⟩
      · have is : f.wrapper c.account.val = .rrsp := by simpa [yes] using rrsp
        have := (paid_is told run).and fun ys same => by subst same; exact ih now prices
        simp only [Option.map_some, change] at n_is
        simpa [change, pos, is, n_is, now, RustTaxes.flow] using this
      · have is : f.wrapper c.account.val ≠ .rrsp := by simpa [no] using rrsp
        simpa [change, pos, is] using ih now prices
      · simpa [change, neg] using ih now prices
    · exact ⟨by simpa using h, fun _ _ => .none⟩) run now prices
  rw [all]; exact this

/-- Pay, or what something in an account earns. -/
theorem received_is {H : List Event} {i : taxes.Item} {who : Usize} {c : household.Change} (told : Told g f) (now : e.month = r.month.val)
    (prices : Prices r.market.sell e.market.sell) (all : e.changes = changes cs) (word : e.word = .received (RustTaxes.item i) who.val)
    (came : came e = some (change c)) (run : act.received r g i who c.account cs = .ok r') : Pays f (f.payments H e) r r' := by
  revert run; unfold act.received; back; rintro ⟨n, hn, run⟩
  have n_is := pay_in_is prices all hn
  simp only [Facts.payments, word, came]
  cases i <;> revert run <;> back <;> intro run <;> first
    | (have := paid_is told run; rw [← n_is, ← now] at this; exact this)
    | (obtain ⟨o, ho, r₁, first, rest⟩ := run
       have := (paid_is told first).and fun ys same => by subst same; exact contributed_is told now prices all rest
       rw [RustTaxes.flow, ← deferred_is told prices all ho, ← n_is, ← now] at this; exact this)

theorem ordinary_is {x : taxes.Wrapper} {b : Bool} (run : act.ordinary x = .ok b) : b = decide (RustTaxes.wrapper x = .ordinary) := by
  cases x <;> simp [act.ordinary] at run <;> subst run <;> rfl

theorem row {α : Type} {t : List (alloc.vec.Vec α)} {i : ℕ} {v : alloc.vec.Vec α} (at_ : t[i]? = some v) (j : ℕ) : entry t i j = v.val[j]? := by
  simp [entry, at_]

theorem entry_set {α : Type} {t : List (alloc.vec.Vec α)} {i : ℕ} {j : Usize} {v : alloc.vec.Vec α} {a : α} (b : α) (ht : t[i]? = some v)
    (hv : v.val[j.val]? = some a) (i' j' : ℕ) : entry (t.set i (v.set j b)) i' j' = if i' = i ∧ j' = j.val then some b else entry t i' j' := by
  obtain ⟨here, is⟩ := List.getElem?_eq_some_iff.mp ht
  have := put b hv j'; rw [alloc.vec.Vec.set_val_eq] at this
  simp only [entry, List.getElem?_set]
  by_cases h : i' = i
  · subst h; simp [here, is, this]
  · simp [h, Ne.symm h]

theorem slot_inj {c d : Country} : slot c = slot d ↔ c = d := by cases c <;> cases d <;> simp [slot]

theorem country_is {c : household.Country} {n : Usize} (run : act.country c = .ok n) : n.val = slot (country c) := by
  cases c <;> simp [act.country] at run <;> subst run <;> rfl

theorem unit_is {c : household.Country} {n : Usize} (told : Told g f) (run : act.unit c = .ok n) : asset n.val = unit f (country c) := by
  cases c <;> simp [act.unit] at run <;> subst run
  · rw [dollar]; rfl
  · rw [loonie]; exact told.loonie.symm

theorem total_is {x : Usize} {n : I128} (run : act.total cs x = .ok n) :
    n.val = ((changes cs).map fun c => if c.asset = asset x.val then c.amount else 0).sum := by
  have := sum_loop cs.val (·.2.val) (·.1.val) (·.val) (fun c => if c.asset.val = x.val then c.amount.val else 0)
    (by rintro ⟨_, _⟩ o; runs act.total_loop.body) run
  rw [this, changes, List.map_map]
  simp [Function.comp_def, change, asset_inj]

/-- **What is noted of an event that moves money only.** -/
theorem note_is (is : Is f r h) (told : Told g f) (run : act.note r g w cs = .ok r') (money : w ≠ .Buy ∧ (∀ a b, w ≠ .Had a b) ∧ (∀ p, w ≠ .Sell p))
    (alive : ∀ p, w ≠ .Died p) : Writes f h (event h w cs) r r' := by
  revert run; unfold act.note; back
  rintro ⟨gone, hgone, got, hgot, run⟩
  have out := went_is (e := event h w cs) rfl hgone
  have in_ := came_is (e := event h w cs) rfl hgot
  have month := is.month
  cases w with
  | Buy => exact absurd rfl money.1
  | Had => exact absurd rfl (money.2.1 _ _)
  | Sell => exact absurd rfl (money.2.2 _)
  | Died => exact absurd rfl (alive _)
  | Other n =>
    simp at run; subst run
    exact Plain.writes ⟨rfl, rfl, by simp [word], by simp [word], by simp [word]⟩ month .none rfl
  | Received i who =>
    have plain : Plain f h.history (event h (.Received i who) cs) := ⟨rfl, rfl, by simp [word], by simp [word], by simp [word]⟩
    cases got with
    | none => simp at run; subst run; exact plain.writes month .none (by simp [Facts.payments, word, in_])
    | some c =>
      exact plain.writes month (received_is told month is.sell rfl rfl (in_.trans (Option.map_some ..)) run) rfl
  | Move =>
    have plain : Plain f h.history (event h .Move cs) := ⟨rfl, rfl, by simp [word], by simp [word], by simp [word]⟩
    rcases gone with _ | p
    · simp at run; subst run; exact plain.writes month .none (by simp [Facts.payments, word, out])
    rcases got with _ | c
    · simp at run; subst run; exact plain.writes month .none (by simp [Facts.payments, word, in_])
    revert run; unfold act.moved; simp only [Reading.same_wrapper]; back; rintro ⟨_, -, _, -, n, hn, x, hx, o, ho, run⟩
    have n_is := cents_is (e := event h .Move cs) is.sell hn
    have wp := told.wrapper _ _ hx
    have pen := Reading.pension ho
    rcases run with ⟨some, _, -, _, -, _, -, who, hwho, v, hv, all, hall, run⟩ | ⟨none, x', hx', b, hb, run⟩
    all_goals simp only [Option.map_some] at n_is out in_; unfold change at n_is out in_
    · refine plain.writes month (paid_is told run) ?_
      have w_is := worth_is (e := event h .Move cs) (H := h.history) (a := p.account.val) is.sell
        (fun x => (is.owns _ x).trans (by rw [row hv])) hall
      simp only [Facts.payments, word, out, in_]
      rw [ite_eq_left (by rw [show f.wrapper p.account.val = _ from wp, ← pen]; exact some), n_is, w_is,
        show f.owner _ p.account.val = _ from is.owner _ _ hwho, month]; rfl
    · have not_pension : ¬ (f.wrapper p.account.val).pension.isSome := by
        rw [show f.wrapper p.account.val = _ from wp, ← pen]; exact none
      have ord := ordinary_is hb
      rw [← told.wrapper _ _ hx'] at ord
      rcases run with ⟨yes, rfl⟩ | ⟨no, _, _, _, -, who, hwho, run⟩
      · refine plain.writes month .none ?_
        simp only [Facts.payments, word, out, in_]
        rw [ite_eq_right not_pension, ite_eq_left (by simpa [yes] using ord)]
      · refine plain.writes month (paid_is told run) ?_
        simp only [Facts.payments, word, out, in_]
        rw [ite_eq_right not_pension, ite_eq_right (by simpa [no] using ord), n_is,
          show f.owner _ c.account.val = _ from is.owner _ _ hwho, month]; rfl
  | Gave =>
    have plain : Plain f h.history (event h .Gave cs) := ⟨rfl, rfl, by simp [word], by simp [word], by simp [word]⟩
    rcases gone with _ | p
    · simp at run; subst run; exact plain.writes month .none (by simp [Facts.payments, word, out])
    revert run; back; rintro ⟨who, hwho, n, hn, run⟩
    have n_is := cents_is (e := event h .Gave cs) is.sell hn
    refine plain.writes month (paid_is told run) ?_
    simp only [Facts.payments, word, out, Option.map_some]
    simp only [Option.map_some] at n_is
    rw [n_is, ← is.owner _ _ hwho, month]; rfl
  | Withheld c year who =>
    revert run; back'; rintro ⟨i, ⟨-, hi⟩, _, rfl, n, hn, y, hy, o, _, ⟨ho, rfl⟩, s, hs, v, _, ⟨hv, rfl⟩, m, _, ⟨hm, rfl⟩, t, ht, rfl⟩
    have n_is := cents_is (e := event h (.Withheld c year who) cs) is.sell hn
    rw [← out] at n_is
    have here := this_year_is hy
    refine ⟨_, rfl, one_year ho ⟨?_, ?_, ?_, ?_, ?_, rfl⟩ fun i ne => ⟨?_, ?_, ?_, ?_, ?_, rfl⟩⟩
    · simp [Facts.payments, word]
    · simp [Facts.sale, replaces, buys, Facts.cost, word]
    · intro c' p
      rw [country_is hs] at hv
      change amount (entry (o.held.set s (v.set who t)).val _ _) = _
      rw [Array.set_val_eq, country_is hs, entry_set t hv hm]
      by_cases k : c' = country c ∧ p = who.val
      · obtain ⟨rfl, rfl⟩ := k
        have : f.first + y.val = year.val := by rw [told.first]; omega
        simp [amount, row hv, hm, ht, n_is, word, this]
      · have : ¬ (word (.Withheld c year who) = .withheld c' (f.first + y.val) p) := by simp [word]; grind
        simp [k, slot_inj, this]
    · simp [word]
    · simp [word]
    · simp [Facts.payments, word]
    · simp [Facts.sale, replaces, buys, Facts.cost, word]
    · intro c' p
      have : ¬ year.val = f.first + i := by rw [told.first]; omega
      simp [word, this]
    · simp [word]
    · simp [word]
  | Premiums year who =>
    revert run; back'; rintro ⟨i, ⟨-, hi⟩, _, rfl, n, hn, y, hy, o, _, ⟨ho, rfl⟩, m, _, ⟨hm, rfl⟩, t, ht, rfl⟩
    have n_is := cents_is (e := event h (.Premiums year who) cs) is.sell hn
    rw [← out] at n_is
    have here := this_year_is hy
    refine ⟨_, rfl, one_year ho ⟨?_, ?_, ?_, ?_, ?_, rfl⟩ fun i ne => ⟨?_, ?_, ?_, ?_, ?_, rfl⟩⟩
    · simp [Facts.payments, word]
    · simp [Facts.sale, replaces, buys, Facts.cost, word]
    · simp [word]
    · intro p
      have : f.first + y.val = year.val := by rw [told.first]; omega
      rw [put t hm]
      by_cases k : p = who.val
      · subst k; simp [amount, hm, ht, n_is, word, this]
      · simp [k, Ne.symm k, word]
    · simp [word]
    · simp [Facts.payments, word]
    · simp [Facts.sale, replaces, buys, Facts.cost, word]
    · simp [word]
    · intro p
      have : ¬ year.val = f.first + i := by rw [told.first]; omega
      simp [word, this]
    · simp [word]
  | Tax c year =>
    revert run; back'; rintro ⟨i, hi, _, rfl, u, hu, n, hn, o, _, ⟨ho, rfl⟩, s, hs, m, hm, t, ht, a, ⟨-, rfl⟩, rfl⟩
    have n_is := total_is hn; rw [unit_is told hu] at n_is
    refine ⟨_, rfl, one_year ho ⟨?_, ?_, ?_, ?_, ?_, rfl⟩ fun i' ne => ⟨?_, ?_, ?_, ?_, ?_, rfl⟩⟩
    · simp [Facts.payments, word]
    · simp [Facts.sale, replaces, buys, Facts.cost, word]
    · simp [word]
    · simp [word]
    · intro c'
      rw [country_is hs] at hm
      change ((o.paid.set s t).val[slot c']!.val : ℤ) = _
      have : f.first + i.val = year.val := by rw [told.first]; omega
      rw [Array.set_val_eq, country_is hs, size, List.getElem!_eq_getElem?_getD, List.getElem?_set]
      have le : slot (country c) ≤ 1 := by cases c <;> simp [slot, country]
      by_cases k : c' = country c
      · subst k; simp [(List.getElem?_eq_some_iff.mp hm).2, ht, word, this, n_is, le]
      · simp [slot_inj, Ne.symm k, word]
    · simp [Facts.payments, word]
    · simp [Facts.sale, replaces, buys, Facts.cost, word]
    · simp [word]
    · simp [word]
    · intro c'
      have : ¬ year.val = f.first + i' := by rw [size] at ne; rw [told.first]; omega
      simp [word, this]

end Domain.Tax.Proof
