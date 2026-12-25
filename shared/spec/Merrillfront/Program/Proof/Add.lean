module

public import Merrillfront.Program.Proof.Note
public import Merrillfront.Law.Engine.Returned.US

/-! # Something happens

Whatever `add` returns is what the history comes to with one more event. It may refuse. -/

@[expose] public section

namespace Domain.Tax.Proof
open Aeneas.Std Merrillfront.Law Merrillfront.Law.RustTaxes.Returned household

variable {f : Facts} {g : household.Facts} {r r' : household.Household} {h : Household} {m : household.Market}
  {w : household.Word} {cs : alloc.vec.Vec household.Change} {c : household.Change} {e : Event}

theorem replace_eq {α : Type} (a b : α) : core.mem.replace a b = (a, b) := rfl

/-! ## Lots -/

/-- One of a list, by a key that each has once, becomes something else, or goes. -/
theorem filterMap_one {α : Type} {key : α → ℕ} {φ : α → Option α} {l : List α} (apart : l.Pairwise (key · < key ·)) {i : ℕ} {a : α}
    (at_ : l[i]? = some a) : l.filterMap (fun b => if key b = key a then φ b else some b) =
      match φ a with | some b => l.set i b | none => l.eraseIdx i := by
  induction l generalizing i with
  | nil => simp at at_
  | cons c l ih =>
    rw [List.pairwise_cons] at apart
    cases i with
    | zero =>
      obtain rfl : c = a := by simpa using at_
      have : l.filterMap (fun b => if key b = key c then φ b else some b) = l := by
        conv_rhs => rw [← List.filterMap_some (l := l)]
        exact List.filterMap_congr fun b mem => by simp [(apart.1 b mem).ne']
      cases k : φ c <;> simp [k, this]
    | succ i =>
      have at_ : l[i]? = some a := by simpa using at_
      have := (apart.1 a (List.mem_of_getElem? at_)).ne
      rw [List.filterMap_cons, ih apart.2 at_]
      cases φ a <;> simp [this]

theorem without_is {v y : alloc.vec.Vec household.Lot} {i : Usize} (run : act.without v i = .ok y) : y.val = v.val.eraseIdx i.val := by
  have := list_loop v.val (·.2.val) (fun s l y => y.val = s.1.val ++ if s.2.val ≤ i.val then l.eraseIdx (i.val - s.2.val) else l) (by
    rintro ⟨rest, j⟩ o; unfold act.without_loop.body; back
    rintro (⟨h, t, ht, k, hk, rfl⟩ | ⟨h, rfl⟩)
    · have here := List.getElem?_eq_getElem h
      refine ⟨_, here, hk, fun l y ih => ih.trans ?_⟩
      rcases ht with ⟨ne, a, ha, ht⟩ | ⟨eq, rfl⟩
      · obtain rfl := Option.some.inj (here.symm.trans ha)
        have : j.val ≠ i.val := fun e => by simp [UScalar.eq_of_val_eq e] at ne
        simp only [ht, hk, List.append_assoc]; congr 1
        by_cases le : j.val ≤ i.val
        · rw [ite_eq_left (by omega), ite_eq_left le, show i.val - j.val = i.val - (j.val + 1) + 1 by omega]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right le]; rfl
      · obtain rfl : j = i := UScalar.eq_of_val_eq (by simpa using eq)
        simp [hk]
    · exact ⟨by simpa using h, by simp⟩) run
  simpa [alloc.vec.Vec.with_capacity] using this

theorem stepped_is {v y : alloc.vec.Vec household.Lot} {owner : alloc.vec.Vec Usize} {who : Usize} (prices : Prices m.sell e.market.sell)
    (run : act.stepped v m owner who = .ok y) : ∀ i : ℕ, Option.Rel (fun a b : household.Lot => (∃ p, owner.val[a.account.val]? = some p ∧
      lot b = if p = who then { lot a with cost := cents e (some ⟨a.account.val, asset a.asset.val, a.bought.val⟩), inherited := true } else lot a) ∧
      b.account = a.account ∧ b.asset = a.asset ∧ b.left = a.left) v.val[i]? y.val[i]? := by
  have (l : household.Lot) (c : U128) (p : U128) (hp : m.sell.val[l.asset.val]? = some p) (hc : c.val = l.bought.val * p.val / SCALE.val) :
      cents e (some ⟨l.account.val, asset l.asset.val, l.bought.val⟩) = c.val := by
    have := Rat.floor_natCast_div_natCast (l.bought.val * p.val) SCALE.val
    change ⌊|((l.bought.val : ℤ) : ℚ)| * e.market.sell (asset l.asset.val)⌋ = _
    rw [prices _ _ hp, price_eq, Int.cast_natCast, Nat.abs_cast, hc, ← mul_div_assoc]; exact_mod_cast this
  refine in_place (·.1) (·.2.val) (fun _ (a b : household.Lot) => (∃ p, owner.val[a.account.val]? = some p ∧
      lot b = if p = who then { lot a with cost := cents e (some ⟨a.account.val, asset a.asset.val, a.bought.val⟩), inherited := true } else lot a) ∧
      b.account = a.account ∧ b.asset = a.asset ∧ b.left = a.left) ?_ run rfl
  rintro ⟨v, i⟩ o; unfold act.stepped_loop.body; back
  rintro (⟨h, a, ha, p, hp, t, ht, c, ⟨-, hc⟩, q, hq, w, hw, j, hj, rfl⟩ | ⟨h, rfl⟩)
  · rcases hw with ⟨rfl, _, _, ⟨-, rfl⟩, rfl⟩ | ⟨ne, rfl⟩
    · exact ⟨a, { a with cost := c, inherited := true }, ha, ⟨⟨_, hq, by simp [lot, this a c p hp (by rw [hc, ht])]⟩, rfl, rfl, rfl⟩, hj, put _ ha⟩
    · exact ⟨a, a, ha, ⟨⟨_, hq, by simp [ne]⟩, rfl, rfl, rfl⟩, hj, keep ha⟩
  · exact ⟨by simpa using h, rfl⟩

/-! ## A death -/

theorem heir_is {who p : Usize} (is : Is f r h) (told : Told g f) (run : act.heir r g who = .ok p) :
    f.heir h.history who.val = p.val := by
  have lives (s : Usize) (m : Option U32) (hm : r.died.val[s.val]? = some m) : (h.history.all (·.word ≠ .died s.val) = true) ↔ m = none := by
    have := is.died s m hm
    have all : (h.history.all (·.word ≠ .died s.val) = true) ↔ h.history.filter (·.word = .died s.val) = [] := by
      simp [List.filter_eq_nil_iff]
    cases m with
    | none => exact iff_of_true (all.mpr (List.map_eq_nil_iff.mp this)) rfl
    | some m => rw [all]; simp only [reduceCtorEq, iff_false]; intro none; simp [none] at this
  revert run; unfold act.heir; back; rintro ⟨o, ho, run⟩
  have ho := told.spouse _ _ ho
  unfold Facts.heir; rw [show f.spouse who.val = _ from ho]
  rcases o with _ | s
  · simp at run; subst run; rfl
  · revert run; back; rintro ⟨m, hm, run⟩
    have := lives s m hm
    cases m <;> simp only [core.option.Option.is_none] at run <;> simp at run <;> subst run <;>
      simp only [Option.map_some, Option.filter_some, this] <;> simp

theorem inherit_is {v y : alloc.vec.Vec Usize} {who next : Usize} (run : act.inherit v who next = .ok y) :
    ∀ a : ℕ, y.val[a]? = v.val[a]?.map fun p => if p = who then next else p := by
  have := in_place (·.1) (·.2.val) (fun _ (a b : Usize) => b = if a = who then next else a) (by
    rintro ⟨v, i⟩ o; unfold act.inherit_loop.body; back
    rintro (⟨h, a, ha, t, ht, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · rcases ht with ⟨rfl, _, _, ⟨-, rfl⟩, rfl⟩ | ⟨ne, rfl⟩
      · exact ⟨a, next, ha, by simp, hj, put _ ha⟩
      · exact ⟨a, a, ha, by simp [ne], hj, keep ha⟩
    · exact ⟨by simpa using h, rfl⟩) run rfl
  intro a; have := this a
  cases k : v.val[a]? <;> cases l : y.val[a]? <;> simp_all

theorem join_is {into gone y : alloc.vec.Vec household.Pool} (run : act.join into gone = .ok y) (x : ℕ) :
    pool y.val[x]? = pool into.val[x]? + pool gone.val[x]? := by
  have := list_loop gone.val (·.2.val) (fun s l y => ∀ x, pool y.val[x]? = pool s.1.val[x]? + if s.2.val ≤ x then pool l[x - s.2.val]? else 0) (by
    rintro ⟨v, i⟩ o; unfold act.join_loop.body; back
    rintro (⟨h, p, hp, q, hq, a, ha, b, hb, _, _, ⟨-, rfl⟩, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨q, hq, hj, fun l y ih x => (ih x).trans ?_⟩
      simp only [put _ hp, hj]
      rcases lt_trichotomy x i.val with lt | rfl | gt
      · simp [lt.ne, show ¬ i.val + 1 ≤ x by omega, show ¬ i.val ≤ x by omega]
      · simp [hp, pool, ha, hb]
      · simp [gt.ne', show i.val + 1 ≤ x by omega, gt.le, show x - i.val = x - (i.val + 1) + 1 by omega]
    · exact ⟨by simpa using h, fun x => by simp [pool]⟩) run x
  simpa using this

/-! ## What reading an event does -/

/-- What is left of the lots of an asset in an account. -/
def left (lots : List household.Lot) (a x : ℕ) : ℕ := ((lots.filter fun l => l.account.val = a ∧ l.asset.val = x).map (·.left.val)).sum

/-- What an event leaves of an account's asset. -/
def moves (cs : List Change) (a x : ℕ) : ℤ := (cs.map fun c => if c.account = a ∧ c.asset = asset x then c.amount else 0).sum

/-- `r'` is `r` after the event `e`, but for what is owned, the count of events and the prices. -/
structure Reads (f : Facts) (h : Household) (e : Event) (r r' : household.Household) : Prop where
  same : r'.month = r.month ∧ r'.market = r.market ∧ r'.events = r.events ∧ r'.owns = r.owns ∧ r'.bought_last = r.bought_last
  lots : r'.lots.val.map lot = lots f (h.history ++ [e])
  sold : ∀ i, e.word = .sell i → i < h.history.length
  owner : ∀ a p, r'.owner.val[a]? = some p → f.owner (h.history ++ [e]) a = p.val
  died : ∀ p m, r'.died.val[p]? = some m → ((h.history ++ [e]).filter (·.word = .died p)).map (·.month) = (m.map (·.val)).toList
  pools : ∀ p x, 2 ≤ x → f.pools (asset x) (h.history ++ [e]) p = pool (entry r'.pools.val p x)
  bought : ∀ x, (amount r'.bought.val[x]? : ℤ) = amount r.bought.val[x]? + buys f (asset x) e
  years : ∀ i, Follows f h e (f.first + i) (yearAt r.years i) (yearAt r'.years i)
  shares : ∀ l ∈ r'.lots.val, 1 < l.asset.val
  there : ∀ a x, 2 ≤ x → (left r'.lots.val a x : ℤ) ≤ left r.lots.val a x + moves e.changes a x

theorem moves_none {n : Usize} (run : act.shares cs = .ok n) (none : n.val = 0) {a x : ℕ} (hx : 2 ≤ x) : moves (changes cs) a x = 0 := by
  have := no_share run none hx
  refine List.sum_eq_zero fun d mem => ?_
  obtain ⟨c, mc, rfl⟩ := List.mem_map.mp mem
  exact ite_eq_right fun h => List.filter_eq_nil_iff.mp this c mc (by simpa using h.2)

/-- An event that moves money only. -/
theorem Writes.reads {n : Usize} (is : Is f r h) (none : act.shares cs = .ok n) (zero : n.val = 0) (all : e.changes = changes cs) (cost : f.cost e = Option.none)
    (sale : ∀ i, e.word ≠ .sell i) (alive : ∀ p, e.word ≠ .died p) (writes : Writes f h e r r') : Reads f h e r r' := by
  obtain ⟨ys, rfl, years⟩ := writes
  exact {
    same := ⟨rfl, rfl, rfl, rfl, rfl⟩
    lots := by rw [lots_next is.sold (fun i h => absurd h (sale i)), kept_same sale alive, is.lots]; simp [Proof.bought, cost]
    sold := fun i h => absurd h (sale i)
    owner := fun a p hp => by rw [owner_next, ite_eq_right (alive _)]; exact is.owner a p hp
    died := fun p m hm => by rw [List.filter_append, List.filter_singleton]; simpa [alive] using is.died p m hm
    pools := fun p x hx => by rw [pools_changes alive, all, no_share none zero hx]; exact is.pools _ _ hx
    bought := fun x => by simp [buys, cost]
    years, shares := is.shares
    there := fun a x hx => by simp [all, moves_none none zero hx] }

/-! ## A purchase -/

theorem pooled_is {x : taxes.Wrapper} {b : Bool} (run : act.pooled x = .ok b) : b = Canada.pools (RustTaxes.wrapper x) := by
  cases x <;> simp [act.pooled] at run <;> subst run <;> rfl

/-- The sales of a year listed are of that year, and none is later than now. -/
theorem listed (is : Is f r h) {i : ℕ} {s : household.Sale} (mem : s ∈ (yearAt r.years i).sales.val) :
    s.month.val / 12 = f.first + i ∧ s.month.val ≤ h.month := by
  have : (sale s, (s.replaced.val : ℤ)) ∈ (yearAt r.years i).sales.val.map fun s => (sale s, (s.replaced.val : ℤ)) := List.mem_map_of_mem mem
  rw [show (yearAt r.years i).sales.val.map _ = _ from (is.years i).sales, List.mem_map] at this
  obtain ⟨t, mem, eq⟩ := this
  obtain ⟨mem, year⟩ := List.mem_filter.mp mem
  obtain rfl : t = sale s := congrArg Prod.fst eq
  obtain ⟨⟨x, j⟩, at_, k⟩ := List.mem_filterMap.mp mem
  have m : s.month.val = x.month := (sale_when k).1
  exact ⟨by simpa [sale] using of_decide_eq_true year, m ▸ is.past x (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp at_))⟩

theorem yearAt_set {years : alloc.vec.Vec household.Year} {y : Usize} {o : household.Year} (b : household.Year) (ho : years.val[y.val]? = some o) (i : ℕ) :
    yearAt (years.set y b) i = if i = y.val then b else yearAt years i := by
  unfold yearAt; rw [put b ho]; split <;> rfl

theorem replace_in_is {years ys : alloc.vec.Vec household.Year} {y x : Usize} {month : U32} {n : U128} (run : act.replace_in years y x month n = .ok ys) :
    ∃ v, (∀ i, yearAt ys i = if i = y.val then { yearAt years i with sales := v } else yearAt years i) ∧ v.val.map (fun s => (sale s, (s.replaced.val : ℤ))) =
      (yearAt years y.val).sales.val.map fun s => (sale s, (s.replaced.val : ℤ) + if s.asset = x ∧ month.val ≤ s.month.val + 1 then (n.val : ℤ) else 0) := by
  revert run; unfold act.replace_in; back
  rintro ⟨o, _, ⟨ho, rfl⟩, run⟩; revert run; simp only [replace_eq]; back; rintro ⟨v, hv, o', _, ⟨ho', rfl⟩, rfl⟩
  have here : yearAt years y.val = o := by simp [yearAt, ho]
  refine ⟨v, fun i => ?_, here ▸ replace_sold_is hv⟩
  rw [yearAt_set _ ho', yearAt_set _ ho]
  rw [put _ ho, ite_eq_left rfl] at ho'
  obtain rfl := Option.some.inj ho'
  split <;> simp [*]

/-- The one change of shares. -/
structure One (e : Event) (c : household.Change) : Prop where
  share : 1 < c.asset.val
  alone : ∀ x, 2 ≤ x → e.changes.filter (·.asset = asset x) = if c.asset.val = x then [change c] else []

theorem One.moves (one : One e c) {a x : ℕ} (hx : 2 ≤ x) : moves e.changes a x = if c.account.val = a ∧ c.asset.val = x then c.amount.val else 0 := by
  have : Proof.moves e.changes a x = ((e.changes.filter (·.asset = asset x)).map fun c => if c.account = a then c.amount else 0).sum := by
    unfold Proof.moves; induction e.changes with
    | nil => rfl
    | cons d l ih => by_cases h : d.asset = asset x <;> simp [h, ih]
  rw [this, one.alone x hx]; by_cases h : c.asset.val = x <;> simp [h, change]

theorem One.pools (is : Is f r h) (told : Told g f) (one : One e c) (alive : ∀ p, e.word ≠ .died p) {w : taxes.Wrapper} {b : Bool}
    (hx : g.wrapper.val[c.account.val]? = some w) (hb : act.pooled w = .ok b) {ps : alloc.vec.Vec (alloc.vec.Vec household.Pool)}
    (run : (b = true ∧ ∃ (who : Usize) (v : _) (p q : household.Pool), r.owner.val[c.account.val]? = some who ∧ r.pools.val[who.val]? = some v ∧
      v.val[c.asset.val]? = some p ∧ ps = r.pools.set who (v.set c.asset q) ∧ (q.shares.val : ℤ) = p.shares.val + c.amount.val ∧
      (q.cost.val : ℤ) = p.cost.val + if 0 < c.amount.val then ((f.cost e).getD 0).2 else p.cost.val * c.amount.val / p.shares.val) ∨ b = false ∧ ps = r.pools) :
    ∀ p x, 2 ≤ x → f.pools (asset x) (h.history ++ [e]) p = pool (entry ps.val p x) := by
  intro p x hx'
  have b_is := pooled_is hb
  rw [← told.wrapper _ _ hx] at b_is
  rw [pools_changes alive, one.alone x hx']
  rcases run with ⟨rfl, who, v, q, q', hwho, hv, hq, rfl, shares, cost⟩ | ⟨rfl, rfl⟩
  · have : f.owner h.history c.account.val = who.val := is.owner _ _ hwho
    rw [alloc.vec.Vec.set_val_eq, entry_set q' hv hq]
    by_cases k : c.asset.val = x
    · subst k
      have now := is.pools who.val _ hx'
      rw [row hv, hq] at now
      simp only [ite_true, List.foldl_cons, List.foldl_nil, change] at this ⊢
      rw [← b_is, ite_eq_left rfl]
      rw [this]
      by_cases k : p = who.val
      · subst k; simp only [Function.update_self, now, pool, and_self, ite_true, shares, cost]
      · rw [Function.update_of_ne (by simpa using k), is.pools _ _ hx']; simp [k]
    · rw [ite_eq_right k, List.foldl_nil, ite_eq_right (fun h => k h.2.symm)]; exact is.pools _ _ hx'
  · rw [← is.pools _ _ hx']
    by_cases k : c.asset.val = x
    · simp only [k, ite_true, List.foldl_cons, List.foldl_nil, change]; rw [← b_is]; simp
    · simp [k]

/-- An event that only bears on sales. -/
theorem follows_sales {year : ℕ} {a : household.Year} {v} (word : e.word = .buy ∨ (∃ a b, e.word = .had a b) ∨ ∃ p, e.word = .sell p)
    (sales : v.val.map (fun s => (sale s, (s.replaced.val : ℤ))) = (a.sales.val.map fun s => (sale s, (s.replaced.val : ℤ) + replaces f e (sale s))) ++
      if e.month / 12 = year then ((f.sale h.history e).map fun s => (s, f.replaced h s)).toList else []) :
    Follows f h e year a { a with sales := v } := by
  constructor <;> rcases word with w | ⟨_, _, w⟩ | ⟨_, w⟩ <;> first | exact sales | simp [Facts.payment, w]

theorem buy_is {us ca : U128} (is : Is f r h) (told : Told g f) (one : One e c) (now : e.month = r.month.val) (came : came e = some (change c))
    (cost : f.cost e = some ((us.val : ℤ), (ca.val : ℤ))) (run : act.buy r g c us ca = .ok r') : Reads f h e r r' := by
  have word : e.word = .buy ∨ (∃ a b, e.word = .had a b) := by
    unfold Facts.cost at cost; split at cost <;> simp_all
  have sale : ∀ i, e.word ≠ .sell i := by rcases word with w | ⟨_, _, w⟩ <;> simp [w]
  have alive : ∀ p, e.word ≠ .died p := by rcases word with w | ⟨_, _, w⟩ <;> simp [w]
  have pos : 0 < c.amount.val := came_pos came
  have none : f.sale h.history e = Option.none := by unfold Facts.sale; split <;> simp_all
  have buys (x : ℕ) : buys f (asset x) e = if c.asset.val = x then c.amount.val else 0 := by
    by_cases k : c.asset.val = x <;> simp [Proof.buys, cost, came, change, asset_inj, k, Option.filter]
  have replaces {i : ℕ} {s : household.Sale} (mem : s ∈ (yearAt r.years i).sales.val) :
      replaces f e (Proof.sale s) = if s.asset = c.asset ∧ r.month.val ≤ s.month.val + 1 then c.amount.val else 0 := by
    have := (listed is mem).2; have := is.month
    simp only [Proof.replaces, Proof.sale, buys, now, UScalar.eq_equiv]; grind
  have m := is.month
  have years {ys : alloc.vec.Vec household.Year} (each : ∀ i, (yearAt ys i = yearAt r.years i ∧
      (f.first + i + 1 < r.month.val / 12 ∨ r.month.val / 12 < f.first + i)) ∨ ∃ v, yearAt ys i = { yearAt r.years i with sales := v } ∧
      v.val.map (fun s => (Proof.sale s, (s.replaced.val : ℤ))) = (yearAt r.years i).sales.val.map fun s =>
        (Proof.sale s, (s.replaced.val : ℤ) + if s.asset = c.asset ∧ r.month.val ≤ s.month.val + 1 then c.amount.val else 0)) :
      ∀ i, Follows f h e (f.first + i) (yearAt r.years i) (yearAt ys i) := by
    intro i
    obtain ⟨v, eq, sales⟩ : ∃ v, yearAt ys i = { yearAt r.years i with sales := v } ∧
        v.val.map (fun s => (Proof.sale s, (s.replaced.val : ℤ))) = (yearAt r.years i).sales.val.map fun s =>
          (Proof.sale s, (s.replaced.val : ℤ) + if s.asset = c.asset ∧ r.month.val ≤ s.month.val + 1 then c.amount.val else 0) := by
      rcases each i with ⟨eq, far⟩ | grown
      · refine ⟨_, eq, List.map_congr_left fun s mem => ?_⟩
        have := listed is mem
        rw [ite_eq_right (by omega), add_zero]
      · exact grown
    rw [eq]
    refine follows_sales (word.elim .inl fun w => .inr (.inl w)) ?_
    rw [sales, none]
    simpa using List.map_congr_left fun s mem => by rw [replaces mem]
  revert run; unfold act.buy; back
  rintro ⟨_, share, n, hn, v, hv, w, hw, b, hb, ps, hps, k, _, ⟨hk, rfl⟩, j, hj, t, ht, run⟩
  have amount : (n.val : ℤ) = c.amount.val := by rw [hn]; exact Int.toNat_of_nonneg pos.le
  have pools := one.pools is told alive hw hb (ps := ps) (by
    rcases hps with ⟨hb, who, hwho, v, hv, p, hp, s, hs, a, ha, _, _, ⟨hv', rfl⟩, _, _, ⟨-, rfl⟩, rfl⟩ | ⟨hb, rfl⟩
    · obtain rfl := Option.some.inj (hv.symm.trans hv')
      exact .inl ⟨hb, who, v, p, ⟨s, a⟩, hwho, hv, hp, rfl, by simp [hs, amount], by simp [ha, cost, pos]⟩
    · exact .inr ⟨by simpa using hb, rfl⟩)
  have lots_ : v.val.map lot = lots f (h.history ++ [e]) := by
    rw [lots_next is.sold (fun i h => absurd h (sale i)), kept_same sale alive, ← is.lots, hv, List.map_append]
    simp [Proof.bought, cost, came, lot, change, amount, is.events, now]
  suffices ∃ ys, r' = { r with lots := v, pools := ps, bought := r.bought.set c.asset j, years := ys } ∧
      ∀ i, Follows f h e (f.first + i) (yearAt r.years i) (yearAt ys i) by
    obtain ⟨ys, rfl, years⟩ := this
    exact {
      same := ⟨rfl, rfl, rfl, rfl, rfl⟩
      lots := lots_
      sold := fun i h => absurd h (sale i)
      owner := fun a p hp => by rw [owner_next, ite_eq_right (alive _)]; exact is.owner a p hp
      died := fun p m hm => by rw [List.filter_append, List.filter_singleton]; simpa [alive] using is.died p m hm
      pools, years
      bought := fun x => by
        rw [put j hk, buys]
        by_cases q : x = c.asset.val
        · subst q; simp [Proof.amount, hk, hj, amount]
        · simp [q, Ne.symm q]
      shares := fun l mem => by
        rw [hv, List.mem_append, List.mem_singleton] at mem
        rcases mem with mem | rfl
        · exact is.shares l mem
        · exact one.share
      there := fun a x hx => by
        rw [one.moves hx, hv, left, List.filter_append, List.map_append, List.sum_append]
        by_cases q : c.account.val = a ∧ c.asset.val = x <;> simp [left, q, amount] }
  have first := told.first
  have ht : t.val = r.month.val / 12 := (div32_inv.mp ht).2
  rcases run with ⟨now, y, hy, ys, hys, run⟩ | ⟨early, rfl⟩
  · have here : g.first.val + y.val = r.month.val / 12 := this_year_is hy
    obtain ⟨v₁, one, sales₁⟩ := replace_in_is hys
    rw [amount] at sales₁
    rcases run with ⟨later, z, hz, zs, hzs, rfl⟩ | ⟨start, rfl⟩
    · obtain ⟨v₂, two, sales₂⟩ := replace_in_is hzs
      refine ⟨zs, rfl, years fun i => ?_⟩
      have later : 0 < y.val := by simpa using later
      rw [one, ite_eq_right (by omega), amount] at sales₂
      rw [two, one]
      by_cases a : i = y.val
      · rw [ite_eq_right (by omega), ite_eq_left a, a]; exact .inr ⟨v₁, rfl, sales₁⟩
      by_cases b : i = z.val
      · rw [ite_eq_left b, ite_eq_right a, b]; exact .inr ⟨v₂, rfl, sales₂⟩
      · rw [ite_eq_right b, ite_eq_right a]; exact .inl ⟨rfl, by omega⟩
    · refine ⟨ys, rfl, years fun i => ?_⟩
      have start : y.val = 0 := by simpa using start
      rw [one]
      by_cases a : i = y.val
      · rw [ite_eq_left a, a]; exact .inr ⟨v₁, rfl, sales₁⟩
      · rw [ite_eq_right a]; exact .inl ⟨rfl, by omega⟩
  · exact ⟨r.years, rfl, years fun i => .inl ⟨rfl, by omega⟩⟩

/-! ## A sale -/

/-- What replaces a sale made now: what was bought this month and last, less the shares it sold themselves. -/
theorem replaced_now (is : Is f r h) {l : Lot} (mem : l ∈ lots f h.history) {s : Facts.Sale} (now : s.month = h.month) (of : s.purchase = l.purchase)
    {x : ℕ} (hx : s.asset = asset x) (same : l.asset = asset x) :
    f.replaced h s = amount r.bought.val[x]? + amount r.bought_last.val[x]? - if h.month ≤ l.month + 1 then l.bought else 0 := by
  obtain ⟨e, at_, cost, came, m, -⟩ := lot_is mem
  rw [replaced_is, of, sum_but (replaces f · s) at_, ← is.bought, ← is.boughtLast]
  have here : replaces f e s = if h.month ≤ l.month + 1 then l.bought else 0 := by
    have := is.past e (List.mem_of_getElem? at_)
    simp only [replaces, buys, cost, came, now, hx, same, m, ite_true, Option.filter, decide_true, Option.elim_some]; grind
  rw [here]; congr 1
  have past := is.past
  generalize h.history = H at past
  induction H with
  | nil => simp
  | cons e H ih =>
    have := past e List.mem_cons_self
    have ih := ih fun e mem => past e (List.mem_cons_of_mem _ mem)
    rw [List.map_cons, List.sum_cons, ih, replaces, now, hx]
    by_cases a : e.month = h.month
    · simp [a]; ring
    · by_cases b : e.month + 1 = h.month
      · simp [a, b, show e.month ≤ h.month + 1 by omega]; ring
      · simp [a, b, show ¬ h.month ≤ e.month + 1 by omega]

/-- One lot of the list changes, or goes. -/
theorem left_at {l : List household.Lot} {i : ℕ} {t : household.Lot} (at_ : l[i]? = some t) (a x : ℕ) :
    left (l.eraseIdx i) a x + (if t.account.val = a ∧ t.asset.val = x then t.left.val else 0) = left l a x ∧
    ∀ n, left (l.set i { t with left := n }) a x + (if t.account.val = a ∧ t.asset.val = x then t.left.val else 0) =
      left l a x + if t.account.val = a ∧ t.asset.val = x then n.val else 0 := by
  induction l generalizing i with
  | nil => simp at at_
  | cons b l ih =>
    cases i with
    | zero =>
      obtain rfl : b = t := by simpa using at_
      by_cases k : b.account.val = a ∧ b.asset.val = x <;> simp [left, k]; grind
    | succ i =>
      obtain ⟨e, s⟩ := ih (by simpa using at_)
      refine ⟨?_, fun n => ?_⟩
      · by_cases k : b.account.val = a ∧ b.asset.val = x <;> simp [left, k] at e ⊢; all_goals omega
      · have := s n
        by_cases k : b.account.val = a ∧ b.asset.val = x <;> simp [left, k] at this ⊢; all_goals omega

theorem sell_is {p : Usize} {c : household.Change} {got : Option household.Change} (is : Is f r h) (told : Told g f) (one : 1 < c.asset.val → One e c)
    (word : e.word = .sell p.val) (now : e.month = r.month.val) (prices : Prices r.market.sell e.market.sell) (gone : went e = some (change c))
    (got_ : came e = got.map change) (run : act.sell r g p c got = .ok r') : Reads f h e r r' := by
  have cost : f.cost e = none := by simp [Facts.cost, word]
  have alive : ∀ p, e.word ≠ .died p := by simp [word]
  have neg : c.amount.val < 0 := went_neg gone
  have m := is.month
  revert run; unfold act.sell; back
  rintro ⟨i, -, t, at_, _, rfl, _, acc, _, ass, n, hn, who, hwho, v, hv, q, hq, a, ha, part₁, hpart₁, fetched, hfetched, next, hnext, own, howned, y, hy, o, _,
    ⟨ho, rfl⟩, long, hlong, sf, hsf, b, hb, part₂, hpart₂, sp, hsp, us, hus, cad, hcad, sc, hsc, sq, hsq, ca, hca, b₁, hb₁, b₂, hb₂, both, hboth, rep, hrep,
    sales, hsales, w, hw, pooled, hpooled, ps, ys, hps, left_, hleft, run⟩
  have lost : (n.val : ℤ) = -c.amount.val := by have := Sales.loss hn; omega
  have mem : t ∈ r.lots.val := List.mem_of_getElem? at_
  have mem' : lot t ∈ Proof.lots f h.history := is.lots ▸ List.mem_map_of_mem mem
  have share := is.shares t mem
  have one := one (by rwa [ass] at share)
  have here : g.first.val + y.val = r.month.val / 12 := this_year_is hy
  obtain ⟨before, sale⟩ := sale_of mem' (by rw [word]; rfl) gone
  have whose : f.owner h.history c.account.val = who.val := is.owner _ _ hwho
  have pooled_ : f.pools (asset c.asset.val) h.history who.val = ((q.shares.val : ℤ), (q.cost.val : ℤ)) := by
    rw [is.pools _ _ one.share, row hv, hq]; rfl
  have fetched_ := cents_is prices hfetched
  have cad_ := canadian_is told prices hcad
  have part_ := part hpart₁
  have part_' := part hpart₂
  have long_ := long_is hlong
  let new : household.Sale := ⟨who, r.month, t.purchase, c.asset, n, c.account, long, us, ca, rep⟩
  have us_ : us.val = (fetched.val : ℤ) + c.amount.val * t.cost.val / t.bought.val := by
    rw [hus, hsf, hsp, part_', hb, show c.amount.val = -(n.val : ℤ) by omega, sub_neg_eq_add, neg_mul, mul_comm (n.val : ℤ)]; push_cast; rfl
  have ca_ : ca.val = (cad.val : ℤ) + q.cost.val * c.amount.val / q.shares.val := by
    rw [hca, hsc, hsq, part_, ha, show c.amount.val = -(n.val : ℤ) by omega, sub_neg_eq_add, mul_neg]; push_cast; rfl
  have sold : f.sale h.history e = some (Proof.sale new) := by
    rw [sale]
    simp only [change, whose, pooled_, got_, fetched_, cad_, lot, new, Proof.sale, now, long_, us_, ca_, lost]
  have replaced : f.replaced h (Proof.sale new) = rep.val := by
    rw [replaced_now is mem' (by simp [Proof.sale, new, m]) rfl rfl (by simp [lot, ass, new]), hb₁, hb₂, m]
    have : (0#u128).val = 0 := rfl
    rcases howned with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [amount, lot] <;> omega
  have years : ∀ i, Follows f h e (f.first + i) (yearAt r.years i) (yearAt (r.years.set y { o with sales }) i) := by
    have none (s : Facts.Sale) : replaces f e s = 0 := by simp [replaces, buys, cost]
    have hf := told.first
    have here' : yearAt r.years y.val = o := by simp [yearAt, ho]
    intro i
    rw [yearAt_set _ ho]
    by_cases k : i = y.val
    · rw [ite_eq_left k, k, here']
      refine follows_sales (.inr (.inr ⟨_, word⟩)) ?_
      rw [hsales, ite_eq_left (by omega), sold, List.map_append]
      simp [none, replaced, new]
    · rw [ite_eq_right k]
      refine follows_sales (v := (yearAt r.years i).sales) (.inr (.inr ⟨_, word⟩)) ?_
      rw [ite_eq_right (by omega)]; simp [none]
  have pools := one.pools is told alive hw hpooled (ps := ps) (by
    rcases hps with ⟨hb, a, ha', b, hb', _, _, ⟨hv', rfl⟩, _, _, ⟨-, rfl⟩, rfl, -⟩ | ⟨hb, rfl, -⟩
    · obtain rfl := Option.some.inj (hv.symm.trans hv')
      refine .inl ⟨hb, who, v, q, ⟨a, b⟩, hwho, hv, hq, rfl, by simp only [ha']; push_cast; omega, ?_⟩
      have : (part₁.val : ℤ) = -(q.cost.val * c.amount.val / q.shares.val) := by
        rw [part_, ha, show c.amount.val = -(n.val : ℤ) by omega, mul_neg]; push_cast; rfl
      rw [ite_eq_right (by omega)]; have hb' : (q.cost.val : ℤ) = b.val + part₁.val := mod_cast hb'
      linarith
    · exact .inr ⟨by simpa using hb, rfl⟩)
  obtain ⟨rfl⟩ : ys = r.years.set y { o with sales } := by rcases hps with ⟨_, _, _, _, _, _, _, _, _, _, _, -, h⟩ | ⟨-, -, h⟩ <;> exact h.symm
  have lots_ : Proof.lots f (h.history ++ [e]) = if 0 < left_.val then (r.lots.val.map lot).set i { lot t with left := left_.val }
      else (r.lots.val.map lot).eraseIdx i := by
    rw [lots_next is.sold (fun j h => by rw [word] at h; cases h; exact before), is.lots]
    have : (Proof.lots f h.history).filterMap (kept f h.history e) = (Proof.lots f h.history).filterMap fun b =>
        if b.purchase = (lot t).purchase then kept f h.history e b else some b := List.filterMap_congr fun l mem => by
      by_cases k : l.purchase = (lot t).purchase
      · rw [ite_eq_left k]
      · have k' : ¬ t.purchase.val = l.purchase := fun h => k h.symm
        simp [kept, word, k, k', lots_left mem]
    have kept_ : kept f h.history e (lot t) = if 0 < left_.val then some { lot t with left := left_.val } else none := by
      have : (lot t).left + c.amount.val = left_.val := by simp only [lot]; omega
      simp [kept, word, gone, change, lot] at this ⊢; simp [this]
    rw [this, filterMap_one lots_apart (i := i) (by rw [← is.lots, List.getElem?_map, at_]; rfl), kept_, ← is.lots]
    by_cases k : 0 < left_.val <;> simp [k, Proof.bought, cost]
  suffices ∀ ls : alloc.vec.Vec household.Lot, ls.val.map lot = Proof.lots f (h.history ++ [e]) → (∀ l ∈ ls.val, 1 < l.asset.val) →
      (∀ a x, (left ls.val a x : ℤ) = left r.lots.val a x + if c.account.val = a ∧ c.asset.val = x then c.amount.val else 0) →
      Reads f h e r { r with lots := ls, pools := ps, years := r.years.set y { o with sales } } by
    rcases run with ⟨zero, ls, hls, rfl⟩ | ⟨some, _, _, ⟨at', rfl⟩, rfl⟩
    · have hls := without_is hls
      refine this ls ?_ (fun l mem => is.shares l (List.mem_of_mem_eraseIdx (hls ▸ mem))) fun a x => ?_
      · rw [lots_, ite_eq_right (by omega), hls, List.eraseIdx_map]
      · have := (left_at at_ a x).1
        rw [hls, ← acc, ← ass]
        by_cases k : t.account.val = a ∧ t.asset.val = x <;> simp only [k, and_self, ite_true, ite_false] at this ⊢ <;> omega
    · obtain rfl := Option.some.inj (at_.symm.trans at')
      refine this _ ?_ (fun l mem => ?_) fun a x => ?_
      · rw [lots_, ite_eq_left (by omega), alloc.vec.Vec.set_val_eq, List.map_set]; rfl
      · rcases List.mem_or_eq_of_mem_set (by simpa using mem) with mem | rfl
        · exact is.shares l mem
        · exact share
      · have := (left_at at_ a x).2 left_
        rw [alloc.vec.Vec.set_val_eq, ← acc, ← ass]
        by_cases k : t.account.val = a ∧ t.asset.val = x <;> simp only [k, and_self, ite_true, ite_false] at this ⊢ <;> omega
  intro ls lots shares there
  exact {
    same := ⟨rfl, rfl, rfl, rfl, rfl⟩
    lots, shares, pools, years
    sold := fun j h => by rw [word] at h; cases h; exact before
    owner := fun a p hp => by rw [owner_next, ite_eq_right (alive _)]; exact is.owner a p hp
    died := fun p m hm => by rw [List.filter_append, List.filter_singleton]; simpa [alive] using is.died p m hm
    bought := fun x => by simp [buys, cost]
    there := fun a x hx => by rw [one.moves hx, there] }

/-! ## A death -/

theorem steps_up_is {who : Usize} {b : Bool} (run : act.steps_up g who = .ok b) : b = true := by
  revert run; unfold act.steps_up; back; rintro ⟨_, -, _, -, _, -, run⟩
  rw [USA.at_death run]; rfl

theorem die_is {who : Usize} {n : Usize} (is : Is f r h) (told : Told g f) (word : e.word = .died who.val) (now : e.month = r.month.val)
    (prices : Prices r.market.sell e.market.sell) (all : e.changes = changes cs) (none : act.shares cs = .ok n) (zero : n.val = 0)
    (run : act.die r g who = .ok r') : Reads f h e r r' := by
  have cost : f.cost e = Option.none := by simp [Facts.cost, word]
  have plain : Plain f h.history e := ⟨by simp [Facts.sale, word], cost, by simp [word], by simp [word], by simp [word]⟩
  revert run; unfold act.die; back; simp only [replace_eq]; back
  rintro ⟨alive, halive, _, isnone, to_, hto, _, _, ⟨-, rfl⟩, b, hb, ls, ds, hls, run⟩
  obtain rfl := steps_up_is hb
  obtain ⟨ls', step, rfl, rfl⟩ : ∃ a, act.stepped r.lots r.market r.owner who = .ok a ∧ a = ls ∧ r.died.set who (some r.month) = ds := by simpa using hls
  have next := heir_is is told hto
  have each := stepped_is prices step
  have lots_ : ls'.val.map lot = lots f (h.history ++ [e]) := by
    rw [lots_next is.sold (by simp [word]), ← is.lots, Proof.bought, cost]
    have : (r.lots.val.map lot).filterMap (kept f h.history e) = (r.lots.val.map lot).map fun l =>
        if f.owner h.history l.account = who.val then { l with cost := cents e (some ⟨l.account, l.asset, l.bought⟩), inherited := true } else l := by
      refine (List.filterMap_congr fun l mem => ?_).trans (congrFun List.filterMap_eq_map _)
      have := lots_left (is.lots ▸ mem)
      by_cases k : f.owner h.history l.account = who.val
      · simp [kept, word, this, k]
      · simp [kept, word, this, k, Ne.symm k]
    rw [this, List.map_map]
    simp only [Option.bind_eq_bind, Option.bind_none, Option.toList_none, List.append_nil]
    refine List.ext_getElem? fun i => ?_
    have := each i
    simp only [List.getElem?_map]
    revert this
    generalize r.lots.val[i]? = x, ls'.val[i]? = y
    rintro (⟨⟨p, hp, eq⟩, -⟩ | _)
    · have := is.owner _ _ hp
      simp only [Option.map_some, eq, Function.comp_apply, Option.some.injEq]
      rw [show f.owner h.history (lot _).account = p.val from this]
      by_cases k : p = who
      · subst k; simp [lot]
      · rw [ite_eq_right k, ite_eq_right (fun h => k (UScalar.eq_of_val_eq h))]
    · rfl
  have kept_ (φ : household.Lot → ℕ × ℕ × ℕ) (hφ : φ = fun l => (l.account.val, l.asset.val, l.left.val)) : ls'.val.map φ = r.lots.val.map φ := by
    subst hφ
    refine List.ext_getElem? fun i => ?_
    have := each i
    simp only [List.getElem?_map]
    revert this
    generalize r.lots.val[i]? = x, ls'.val[i]? = y
    rintro (⟨-, a, b, c⟩ | _) <;> simp [*]
  have died : ∀ p m, (r.died.set who (some r.month)).val[p]? = some m →
      ((h.history ++ [e]).filter (·.word = .died p)).map (·.month) = (m.map (·.val)).toList := by
    intro p m hm
    rw [put _ halive] at hm
    rw [List.filter_append, List.map_append, List.filter_singleton]
    by_cases k : p = who.val
    · subst k
      rw [is.died _ _ halive]
      cases alive <;> simp [core.option.Option.is_none] at isnone hm
      subst hm; simp [word, now]
    · rw [ite_eq_right k] at hm; rw [is.died _ _ hm]; simp [word, Ne.symm k]
  suffices ∀ owner pools, (∀ a p, owner.val[a]? = some p → f.owner (h.history ++ [e]) a = p.val) →
      (∀ p x, 2 ≤ x → f.pools (asset x) (h.history ++ [e]) p = pool (entry pools.val p x)) →
      Reads f h e r { r with lots := ls', owner, pools, died := r.died.set who (some r.month) } by
    have goes (x : Asset) : f.pools x (h.history ++ [e]) = fun p => if to_.val = who.val then f.pools x h.history p else
        if p = to_.val then f.pools x h.history to_.val + f.pools x h.history who.val else if p = who.val then 0 else f.pools x h.history p := by
      rw [pools_next]; simp only [word, next]
    have owns (a : ℕ) : f.owner (h.history ++ [e]) a = if f.owner h.history a = who.val then to_.val else f.owner h.history a := by
      rw [owner_next, word]
      by_cases k : f.owner h.history a = who.val
      · simp [k, next]
      · simp [k, Ne.symm k]
    rcases run with ⟨ne, owner, howner, gone, _, ⟨hgone, rfl⟩, into, _, ⟨hinto, rfl⟩, both, hboth, _, _, ⟨hlast, rfl⟩, rfl⟩ | ⟨eq, rfl⟩
    · have ne : to_.val ≠ who.val := fun h => by simp [UScalar.eq_of_val_eq h] at ne
      refine this owner _ (fun a p hp => ?_) fun p x hx => ?_
      · rw [inherit_is howner, Option.map_eq_some_iff] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        rw [owns, is.owner _ _ hq]
        by_cases k : q = who
        · simp [k]
        · rw [ite_eq_right k, ite_eq_right (fun h => k (UScalar.eq_of_val_eq h))]
      · rw [put _ hgone, ite_eq_right ne] at hinto
        have joined := join_is hboth x
        have mine (p : ℕ) : entry (((r.pools.set who (alloc.vec.Vec.new _)).set to_ (alloc.vec.Vec.new _)).set to_ both).val p x =
            if p = to_.val then both.val[x]? else if p = who.val then Option.none else entry r.pools.val p x := by
          unfold entry; rw [put _ hlast, put _ (by rw [put _ hgone, ite_eq_right ne]; exact hinto), put _ hgone]
          split
          · rfl
          · split
            · simp
            · rfl
        rw [goes, mine]; simp only [ite_eq_right ne]
        by_cases a : p = to_.val
        · rw [ite_eq_left a, ite_eq_left a, is.pools _ _ hx, is.pools _ _ hx, row hinto, row hgone, joined]
        by_cases b : p = who.val
        · rw [ite_eq_right a, ite_eq_right a, ite_eq_left b, ite_eq_left b]; rfl
        · rw [ite_eq_right a, ite_eq_right a, ite_eq_right b, ite_eq_right b]; exact is.pools _ _ hx
    · obtain rfl : to_ = who := UScalar.eq_of_val_eq (by simpa using eq)
      exact this r.owner r.pools (fun a p hp => by rw [owns, is.owner _ _ hp]; split <;> simp_all) fun p x hx => by
        simp only [goes, ite_true]; exact is.pools _ _ hx
  intro owner pools owner_ pools_
  exact {
    same := ⟨rfl, rfl, rfl, rfl, rfl⟩
    lots := lots_
    sold := by simp [word]
    owner := owner_
    died := died
    pools := pools_
    bought := fun x => by simp [buys, cost]
    years := fun i => plain.follows (v := (yearAt r.years i).payments) (by simp [Facts.payment, word])
    shares := fun l mem => by
      have := List.mem_map_of_mem (f := fun l => (l.account.val, l.asset.val, l.left.val)) mem
      rw [kept_ _ rfl, List.mem_map] at this
      obtain ⟨l', mem, eq⟩ := this
      have := is.shares l' mem
      grind
    there := fun a x hx => by
      have (ls : List household.Lot) : left ls a x = ((ls.map fun l => (l.account.val, l.asset.val, l.left.val)).map fun (k : ℕ × ℕ × ℕ) =>
          if k.1 = a ∧ k.2.1 = x then k.2.2 else 0).sum := by simp [left, sum_filter, Function.comp_def]
      rw [this, this, kept_ _ rfl, all, moves_none none zero hx]; simp }

/-! ## Anything that happens -/

theorem read_is (is : Is f r h) (told : Told g f) (run : act.read r g w cs = .ok r') : Reads f h (event h w cs) r r' := by
  have now : (event h w cs).month = r.month.val := is.month
  have one {n : Usize} {c : household.Change} (hn : act.shares cs = .ok n) (is : n = 1#usize) (mem : c ∈ cs.val) (share : 1 < c.asset.val) :
      One (event h w cs) c := ⟨share, fun x hx => one_share hn (by rw [is]; rfl) mem share hx⟩
  revert run; unfold act.read; back; rintro ⟨n, hn, run⟩
  cases w with
  | Died who =>
    revert run; back; rintro ⟨_, zero, run⟩
    revert run; unfold act.note; back; rintro ⟨_, -, _, -, run⟩
    exact die_is is told rfl now is.sell rfl hn (by rw [zero]; rfl) run
  | Buy =>
    revert run; back; rintro ⟨_, zero, p, hp, us, hus, ca, hca, o, ho, c, hc, run⟩
    obtain _ | c' := o <;> simp [core.option.Option.unwrap] at hc
    subst hc
    have mem := List.mem_of_find?_eq_some (came_find ho).symm
    have share : 1 < c'.asset.val := by revert run; unfold act.buy; back; rintro ⟨_, share, -⟩; simpa [loonie] using share
    have cost := cents_is (e := event h .Buy cs) is.sell hus
    refine buy_is is told (one hn zero mem share) now (came_is rfl ho) ?_ run
    simp only [Facts.cost, word, went_is (e := event h .Buy cs) rfl hp, cost, canadian_is (e := event h .Buy cs) told is.sell hca]
  | Had us ca =>
    revert run; back; rintro ⟨_, zero, o, ho, c, hc, run⟩
    obtain _ | c' := o <;> simp [core.option.Option.unwrap] at hc
    subst hc
    have mem := List.mem_of_find?_eq_some (came_find ho).symm
    have share : 1 < c'.asset.val := by revert run; unfold act.buy; back; rintro ⟨_, share, -⟩; simpa [loonie] using share
    exact buy_is is told (one hn zero mem share) now (came_is rfl ho) (by simp [Facts.cost, word]) run
  | Sell p =>
    revert run; back; rintro ⟨_, zero, o, ho, c, hc, got, hgot, run⟩
    obtain _ | c' := o <;> simp [core.option.Option.unwrap] at hc
    subst hc
    have mem := List.mem_of_find?_eq_some (went_find ho).symm
    exact sell_is is told (one hn zero mem) rfl now is.sell (went_is rfl ho) (came_is rfl hgot) run
  | _ =>
    revert run; back; rintro ⟨_, zero, run⟩
    exact (note_is is told run (by simp) (by simp)).reads is hn (by rw [zero]; rfl) rfl rfl (by simp [word]) (by simp [word])

theorem moves_cons (c : Change) (l : List Change) (a x : ℕ) :
    moves (c :: l) a x = (if c.account = a ∧ c.asset = asset x then c.amount else 0) + moves l a x := by simp [moves]

theorem hold_is {v y : alloc.vec.Vec (alloc.vec.Vec U128)} (run : act.hold v cs = .ok y) (a x : ℕ) :
    (amount (entry y.val a x) : ℤ) = amount (entry v.val a x) + moves (changes cs) a x := by
  have := list_loop cs.val (·.2.val) (fun s l y => ∀ a x, (amount (entry y.val a x) : ℤ) = amount (entry s.1.val a x) + moves (l.map change) a x) (by
    rintro ⟨v, i⟩ o; unfold act.hold_loop.body; back
    rintro (⟨h, c, hc, t, ht, n, hn, z, hz, t', _, ⟨ht', rfl⟩, _, _, ⟨-, rfl⟩, j, hj, rfl⟩ | ⟨h, rfl⟩)
    · obtain rfl := Option.some.inj (ht.symm.trans ht')
      refine ⟨c, hc, hj, fun l y ih a x => ?_⟩
      have := plus hz
      rw [ih, List.map_cons, moves_cons, alloc.vec.Vec.set_val_eq, entry_set z ht hn]
      by_cases k : a = c.account.val ∧ x = c.asset.val
      · obtain ⟨rfl, rfl⟩ := k; simp [amount, row ht, hn, change]; omega
      · rw [ite_eq_right k, ite_eq_right (by simp only [change, asset_inj]; exact fun h => k ⟨h.1.symm, h.2.symm⟩)]; simp
    · exact ⟨by simpa using h, fun a x => by simp [moves]⟩) run a x
  exact this

/-- **Something happens**, and the household is what its history comes to. -/
theorem add_is (is : Is f r h) (told : Told g f) (run : act.add r g w cs = .ok r') : Is f r' (h.add (word w) (changes cs)) := by
  revert run; unfold act.add; back
  rintro ⟨r₁, hread, v, hv, n, hn, t, ht, run⟩
  have reads := read_is is told hread
  obtain ⟨month, market, events, owned, last⟩ := reads.same
  have owns := owned ▸ hold_is hv
  have ht : t.val = r₁.month.val / 12 := (div32_inv.mp ht).2
  have here : (event h w cs).month / 12 = r₁.month.val / 12 := by rw [month]; exact congrArg (· / 12) is.month
  have first := told.first
  suffices ∀ ys, r' = { r₁ with events := n, owns := v, years := ys } → (∀ i, if r₁.month.val / 12 = f.first + i then
      ∃ l, yearAt ys i = { yearAt r₁.years i with prices := some l } ∧ Prices l h.market.sell else yearAt ys i = yearAt r₁.years i) →
      Is f r' (h.add (word w) (changes cs)) by
    rcases run with ⟨start, y, hy, l, hl, o, _, ⟨ho, rfl⟩, rfl⟩ | ⟨early, rfl⟩
    · have here : g.first.val + y.val = r₁.month.val / 12 := this_year_is hy
      rw [copied fun _ => rfl, Result.ok.injEq] at hl; subst hl
      refine this _ rfl fun i => ?_
      rw [yearAt_set _ ho]
      by_cases k : i = y.val
      · rw [ite_eq_left (by omega), ite_eq_left k, k]
        exact ⟨_, by simp [yearAt, ho], market ▸ is.sell⟩
      · rw [ite_eq_right (by omega), ite_eq_right k]
    · exact this _ rfl fun i => by rw [ite_eq_right (by omega)]
  rintro ys rfl prices
  exact {
    month := month ▸ is.month
    buy := market ▸ is.buy
    sell := market ▸ is.sell
    past := fun e mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact is.past e mem
      · rw [List.mem_singleton.mp mem]; exact le_rfl
    events := by simp [Household.add, is.events, hn, events]
    owns := fun a x => by rw [Household.owns_add, is.owns, owns]; rfl
    lots := reads.lots
    sold := fun e mem i word => by
      simp only [Household.add, List.length_append, List.length_singleton]
      rcases List.mem_append.mp mem with mem | mem
      · exact Nat.lt_succ_of_lt (is.sold e mem i word)
      · rw [List.mem_singleton.mp mem] at word; exact Nat.lt_succ_of_lt (reads.sold i word)
    owner := reads.owner
    died := reads.died
    pools := reads.pools
    bought := fun x => by
      rw [reads.bought, ← is.bought]; simp [Household.add]; rfl
    boughtLast := fun x => by
      rw [last, ← is.boughtLast]; simp [Household.add]; rfl
    years := fun i => by
      have := reads.years i
      have same := prices i
      by_cases k : r₁.month.val / 12 = f.first + i
      · rw [ite_eq_left k] at same; obtain ⟨l, same, fetch⟩ := same
        rw [show ys.val[i]?.getD blank = _ from same]
        exact year_next rfl (is.years i) this.payments this.sales this.held this.premiums this.paid
          (by rw [ite_eq_left (by rw [here]; exact k)]; exact ⟨l, rfl, fetch⟩)
      · rw [ite_eq_right k] at same
        rw [show ys.val[i]?.getD blank = _ from same]
        exact year_next rfl (is.years i) this.payments this.sales this.held this.premiums this.paid
          (by rw [ite_eq_right (by rw [here]; exact k)]; exact this.prices)
    dollar := market ▸ is.dollar
    shares := reads.shares
    there := fun a x => by
      by_cases hx : 2 ≤ x
      · have := reads.there a x hx; have := is.there a x; have := owns a x
        simp only [left] at *; omega
      · rw [List.filter_eq_nil_iff.mpr]
        · simp
        · intro l mem; have := reads.shares l mem; simp; omega }

end Domain.Tax.Proof
