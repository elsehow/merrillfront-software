module

public import Merrillfront.Program.Proof.State

/-! # What one more event does

A page reads everything from the whole history. Each lemma here says how one reading changes when an event `e` is added to a history
`H`. That is all the Rust keeps up with. -/

@[expose] public section

namespace Domain.Tax.Proof
variable {f : Facts} {H : List Event} {e : Event}

/-! ## Lists -/

/-- Reading each event with what came before it: the new event is read last, and nothing before it changes. -/
theorem read_next {β : Type} (φ : List Event → Event → ℕ → Option β) :
    (H ++ [e]).zipIdx.filterMap (fun (x, i) => φ ((H ++ [e]).take i) x i) =
      H.zipIdx.filterMap (fun (x, i) => φ (H.take i) x i) ++ (φ H e H.length).toList := by
  rw [List.zipIdx_append, List.filterMap_append]
  congr 1
  · refine List.filterMap_congr fun ⟨x, i⟩ mem => ?_
    have := (List.mem_zipIdx mem).2.1
    simp only [List.take_append_of_le_length (by omega : i ≤ H.length)]
  · cases h : φ H e H.length <;> simp [h]

theorem fold_next {β : Type} (φ : List Event → β → Event → ℕ → β) (b : β) :
    (H ++ [e]).zipIdx.foldl (fun b (x, i) => φ ((H ++ [e]).take i) b x i) b =
      φ H (H.zipIdx.foldl (fun b (x, i) => φ (H.take i) b x i) b) e H.length := by
  rw [List.zipIdx_append, List.foldl_append]
  have : H.zipIdx.foldl (fun b (x, i) => φ ((H ++ [e]).take i) b x i) b = H.zipIdx.foldl (fun b (x, i) => φ (H.take i) b x i) b := by
    refine List.foldl_ext _ _ _ fun b ⟨x, i⟩ mem => ?_
    have := (List.mem_zipIdx mem).2.1
    simp only [List.take_append_of_le_length (by omega : i ≤ H.length)]
  simp [this]

theorem during_next (year : ℕ) : during (H ++ [e]) year = during H year ++ if e.month / 12 = year then [(H, e)] else [] := by
  have : ∀ L : List Event, during L year = L.zipIdx.filterMap fun (x, i) => if x.month / 12 = year then some (L.take i, x) else none := by
    intro L; simp only [during, ← List.filterMap_eq_filter, ← List.filterMap_eq_map, List.filterMap_filterMap]
    exact List.filterMap_congr fun ⟨x, i⟩ _ => by by_cases h : x.month / 12 = year <;> simp [h]
  rw [this, read_next (fun L x _ => if x.month / 12 = year then some (L, x) else none), ← this]
  split <;> simp

/-! ## Whose an account is, and what is owned -/

theorem owner_next (a : Account) : f.owner (H ++ [e]) a =
    if e.word = .died (f.owner H a) then f.heir H (f.owner H a) else f.owner H a :=
  fold_next (fun L who x _ => if x.word = .died who then f.heir L who else who) _

theorem walked {β : Type} (step : List Event × β → Event → List Event × β) (once : ∀ s e, (step s e).1 = s.1 ++ [e]) (b : β) :
    (H.foldl step ([], b)).1 = H := by
  have : ∀ (L : List Event) s, (L.foldl step s).1 = s.1 ++ L := fun L => by
    induction L with
    | nil => simp
    | cons a L ih => intro s; rw [List.foldl_cons, ih, once]; simp
  simpa using this H ([], b)

theorem pools_next (x : Asset) : f.pools x (H ++ [e]) = match e.word with
    | .died who => fun p => if f.heir H who = who then f.pools x H p else
        if p = f.heir H who then f.pools x H (f.heir H who) + f.pools x H who else if p = who then 0 else f.pools x H p
    | _ => e.changes.foldl (fun pool c =>
        if c.asset = x ∧ Merrillfront.Law.Canada.pools (f.wrapper c.account) then
          let who := f.owner H c.account
          Function.update pool who ((pool who).1 + c.amount,
            (pool who).2 + if 0 < c.amount then ((f.cost e).getD 0).2 else (pool who).2 * c.amount / (pool who).1)
        else pool) (f.pools x H) := by
  unfold Facts.pools
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases h : e.word <;> (dsimp only; rw [walked _ (by intros; rfl)])

/-- Only the changes of an asset touch its pools. -/
theorem pools_changes {x : Asset} (alive : ∀ p, e.word ≠ .died p) : f.pools x (H ++ [e]) =
    (e.changes.filter (·.asset = x)).foldl (fun pool c => if Merrillfront.Law.Canada.pools (f.wrapper c.account) then
      let who := f.owner H c.account
      Function.update pool who ((pool who).1 + c.amount,
        (pool who).2 + if 0 < c.amount then ((f.cost e).getD 0).2 else (pool who).2 * c.amount / (pool who).1)
      else pool) (f.pools x H) := by
  rw [pools_next, List.foldl_filter]
  split
  · exact absurd ‹_› (alive _)
  · congr 1; funext pool c; by_cases h : c.asset = x <;> simp [h]

/-- What an account holds is worth the same read by asset or by change. -/
theorem sum_by_asset (s : Finset ℕ) (a : Account) (p : Asset → ℚ) (L : List Change) (all : ∀ c ∈ L, ∃ x ∈ s, c.asset = asset x) :
    ((L.filter (·.account = a)).map fun c => c.amount * p c.asset).sum =
      ∑ x ∈ s, ((L.map fun c => if c.account = a ∧ c.asset = asset x then c.amount else 0).sum : ℤ) * p (asset x) := by
  have inj : ∀ x y, asset x = asset y → x = y := by rintro (_ | _) (_ | _) h <;> simp_all [asset]
  induction L with
  | nil => simp
  | cons c L ih =>
    have ih := ih fun c m => all c (List.mem_cons_of_mem _ m)
    obtain ⟨x, mem, hx⟩ := all c List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib, ← ih]
    by_cases h : c.account = a
    · simp only [List.filter_cons, h, decide_true, ite_true, List.map_cons, List.sum_cons, true_and, add_left_inj]
      rw [Finset.sum_eq_single x (fun y _ ne => by rw [ite_eq_right (fun h => ne (inj _ _ (h.symm.trans hx)))]; simp) (absurd mem), hx]
      simp
    · simp [h]

/-! ## Purchases -/

theorem basis_next {i : ℕ} (here : i < H.length) (b : Event) (c : Change) : f.basis (H ++ [e]) i b c =
    if e.word = .died (f.owner H c.account) then (cents e (some c), true) else f.basis H i b c := by
  have : ∀ L : List Event, (L.zipIdx.filter fun (x, j) => decide (let who := f.owner (L.take j) c.account
      i < j ∧ x.word = .died who ∧ Merrillfront.Law.US.atDeath (f.status who) ((f.spouse who).map f.status) = .stepUp)) =
      L.zipIdx.filterMap fun (x, j) => if i < j ∧ x.word = .died (f.owner (L.take j) c.account) then some (x, j) else none := fun L => by
    rw [← List.filterMap_eq_filter]; refine List.filterMap_congr fun ⟨x, j⟩ _ => ?_
    simp [Option.guard, Merrillfront.Law.US.atDeath]
  unfold Facts.basis; dsimp only
  rw [this, this, read_next (fun L x j => if i < j ∧ x.word = .died (f.owner L c.account) then some (x, j) else none)]
  by_cases h : e.word = .died (f.owner H c.account) <;> simp [here, h]

/-- What is left of a lot. -/
def kept (f : Facts) (H : List Event) (e : Event) (l : Lot) : Option Lot :=
  let l := { l with left := l.left + if e.word = .sell l.purchase then ((went e).map (·.amount)).getD 0 else 0 }
  if 0 < l.left then some (if e.word = .died (f.owner H l.account) then
    { l with cost := cents e (some ⟨l.account, l.asset, l.bought⟩), inherited := true } else l) else none

def bought (f : Facts) (H : List Event) (e : Event) : Option Lot := do
  let cost ← f.cost e
  let c ← came e
  some ⟨H.length, c.account, c.asset, c.amount, c.amount, cost.1, false, e.month⟩

theorem came_pos {c} (h : came e = some c) : 0 < c.amount := by simpa using List.find?_some h
theorem went_neg {c} (h : went e = some c) : c.amount < 0 := by simpa using List.find?_some h

theorem lots_next (sold : ∀ x ∈ H, ∀ i, x.word = .sell i → i < H.length) (now : ∀ i, e.word = .sell i → i < H.length) :
    lots f (H ++ [e]) = (lots f H).filterMap (kept f H e) ++ (bought f H e).toList := by
  have fell : ((went e).map (·.amount)).getD 0 ≤ 0 := by
    cases h : went e with
    | none => simp
    | some c => have := went_neg h; simp; omega
  unfold lots
  rw [List.zipIdx_append, List.filterMap_append, List.filterMap_filterMap]
  congr 1
  · refine List.filterMap_congr fun ⟨x, i⟩ mem => ?_
    have here := (List.mem_zipIdx mem).2.1
    simp only [basis_next (by omega : i < H.length), List.filter_append, List.map_append, List.sum_append]
    rcases f.cost x with _ | cost <;> rcases came x with _ | c <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
    generalize ((H.filter (·.word = .sell i)).map fun s => ((went s).map (·.amount)).getD 0).sum = gone
    by_cases some : 0 < c.amount + gone <;> by_cases s : e.word = .sell i <;>
      by_cases d : e.word = .died (f.owner H c.account) <;> simp [kept, some, s, d, add_assoc] <;> grind
  · have none : (H ++ [e]).filter (·.word = .sell H.length) = [] := List.filter_eq_nil_iff.mpr fun x mem => by
      rcases List.mem_append.mp mem with m | m
      · simpa using fun h => absurd (sold x m _ h) (by omega)
      · rw [List.mem_singleton.mp m]; simpa using fun h => absurd (now _ h) (by omega)
    have since : f.basis (H ++ [e]) H.length e = fun c => (((f.cost e).getD 0).1, false) := by
      funext c; unfold Facts.basis; dsimp only
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · rintro ⟨x, j⟩ mem; have := (List.mem_zipIdx mem).2.1; simp at this ⊢; omega
    simp only [Nat.zero_add, List.zipIdx_singleton, List.filterMap_cons, List.filterMap_nil, none, since, bought]
    rcases f.cost e with _ | cost <;> rcases k : came e with _ | c <;> simp
    simp [came_pos k]

/-- Where a lot comes from. -/
theorem lot_is {l : Lot} (mem : l ∈ lots f H) : ∃ x, H[l.purchase]? = some x ∧ (f.cost x).isSome ∧ came x = some ⟨l.account, l.asset, l.bought⟩ ∧
    x.month = l.month ∧ 0 < l.left ∧ f.basis H l.purchase x ⟨l.account, l.asset, l.bought⟩ = (l.cost, l.inherited) := by
  obtain ⟨⟨x, i⟩, at_, h⟩ := List.mem_filterMap.mp mem
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, cost, c, got, h⟩ := h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  subst h
  exact ⟨x, List.mem_zipIdx_iff_getElem?.mp at_, by simp [cost], got, rfl, ‹_›, rfl⟩

theorem lots_left {l : Lot} (mem : l ∈ lots f H) : 0 < l.left := by obtain ⟨_, _, _, _, _, h, _⟩ := lot_is mem; exact h

/-- An event that neither sells nor ends a life leaves the lots there are alone. -/
theorem kept_same (sale : ∀ i, e.word ≠ .sell i) (alive : ∀ p, e.word ≠ .died p) : (lots f H).filterMap (kept f H e) = lots f H := by
  conv_rhs => rw [← List.filterMap_some (l := lots f H)]
  exact List.filterMap_congr fun l mem => by simp [kept, sale, alive, lots_left mem]

/-! ## Sales -/

/-- The lots are in the order they were bought, and each is one purchase. -/
theorem lots_apart : (lots f H).Pairwise fun a b => a.purchase < b.purchase := by
  unfold lots
  rw [List.pairwise_filterMap]
  have : H.zipIdx.Pairwise fun a b => a.2 < b.2 := by
    rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]; exact List.pairwise_lt_range'
  refine this.imp fun {a b} lt x hx y hy => ?_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hx hy
  obtain ⟨_, _, _, _, hx⟩ := hx; obtain ⟨_, _, _, _, hy⟩ := hy
  split at hx <;> split at hy <;> simp at hx hy
  subst hx hy; exact lt

theorem sale_when {s : Facts.Sale} (h : f.sale H e = some s) : s.month = e.month ∧ s.purchase < H.length ∧ f.cost e = none := by
  unfold Facts.sale at h; split at h
  · rename_i p word
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, hb, _, _, _, _, h⟩ := h
    obtain rfl := Option.some.inj h
    exact ⟨rfl, (List.getElem?_eq_some_iff.mp hb).1, by simp [Facts.cost, word]⟩
  · simp at h

/-- A sale of what is left of a lot. -/
theorem sale_of {l : Lot} (mem : l ∈ lots f H) (word : e.word = .sell l.purchase) {gone : Change} (went : went e = some gone) :
    l.purchase < H.length ∧ f.sale H e =
      let who := f.owner H gone.account
      let (shares, pooled) := f.pools gone.asset H who
      some { who, month := e.month, purchase := l.purchase, asset := gone.asset, shares := -gone.amount, account := gone.account
             long := l.inherited ∨ Merrillfront.Law.US.classifyHoldingPeriod (day l.month) (day e.month) = Merrillfront.Law.US.GainCharacter.longTerm
             us := cents e (came e) + gone.amount * l.cost / l.bought
             canada := f.canadian e (cents e (came e)) + pooled * gone.amount / shares } := by
  obtain ⟨x, at_, -, got, m, -, basis⟩ := lot_is mem
  exact ⟨(List.getElem?_eq_some_iff.mp at_).1, by simp [Facts.sale, word, went, got, at_, basis, m]⟩

theorem sold_next : sold f (H ++ [e]) = sold f H ++ (f.sale H e).toList := read_next (fun L x _ => f.sale L x)

/-- How many shares an event replaces of a sale. -/
def replaces (f : Facts) (e : Event) (s : Facts.Sale) : ℤ := if e.month ≤ s.month + 1 ∧ s.month ≤ e.month + 1 then buys f s.asset e else 0

theorem replaced_is (h : Household) (s : Facts.Sale) :
    f.replaced h s = (h.history.zipIdx.map fun (e, i) => if i = s.purchase then 0 else replaces f e s).sum := by
  unfold Facts.replaced
  generalize h.history.zipIdx = L
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨x, i⟩ := a
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases c : (f.cost x).isSome <;> by_cases n : i = s.purchase <;> by_cases m : x.month ≤ s.month + 1 ∧ s.month ≤ x.month + 1 <;>
      simp [c, n, m, replaces, buys]

theorem replaced_next {h h' : Household} (now : h'.history = h.history ++ [e]) {s : Facts.Sale} (before : s.purchase < h.history.length) :
    f.replaced h' s = f.replaced h s + replaces f e s := by
  simp [replaced_is, now, List.zipIdx_append, before.ne']

theorem sum_but {α : Type} (g : α → ℤ) {l : List α} {k : ℕ} {a : α} (at_ : l[k]? = some a) :
    (l.zipIdx.map fun (x, i) => if i = k then 0 else g x).sum = (l.map g).sum - g a := by
  suffices ∀ n, ((l.zipIdx n).map fun (x, i) => if i = n + k then 0 else g x).sum = (l.map g).sum - g a by simpa using this 0
  induction l generalizing k with
  | nil => simp at at_
  | cons b l ih =>
    intro n
    cases k with
    | zero =>
      obtain rfl : b = a := by simpa using at_
      have : (l.zipIdx (n + 1)).map (fun (x, i) => if i = n + 0 then 0 else g x) = l.map g := by
        conv_rhs => rw [← List.zipIdx_map_fst (n + 1) l, List.map_map]
        exact List.map_congr_left fun ⟨x, i⟩ mem => by have := (List.mem_zipIdx mem).1; simp; omega
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, this]; simp
    | succ k =>
      have := ih (k := k) (by simpa using at_) (n + 1)
      simp only [show n + (k + 1) = n + 1 + k by omega, List.zipIdx_cons, List.map_cons, List.sum_cons, this, ite_eq_right (show ¬ n = n + 1 + k by omega)]
      ring

theorem sold_before {s : Facts.Sale} (mem : s ∈ sold f H) : s.purchase < H.length := by
  obtain ⟨⟨x, i⟩, at_, h⟩ := List.mem_filterMap.mp mem
  have := (sale_when h).2.1; simp at this; omega

/-! ## A year -/

theorem year_next {h h' : Household} (now : h'.history = h.history ++ [e]) {year : ℕ} {a b : household.Year} (was : YearIs f h year a)
    (payments : b.payments.val.map payment = a.payments.val.map payment ++ if e.month / 12 = year then (f.payment h.history e).toList else [])
    (sales : b.sales.val.map (fun s => (sale s, (s.replaced.val : ℤ))) = (a.sales.val.map fun s => (sale s, (s.replaced.val : ℤ) + replaces f e (sale s))) ++
      if e.month / 12 = year then ((f.sale h.history e).map fun s => (s, f.replaced h s)).toList else [])
    (held : ∀ c p, amount (entry b.held.val (slot c) p) =
      amount (entry a.held.val (slot c) p) + if e.word = .withheld c year p then (cents e (went e)).toNat else 0)
    (premiums : ∀ p, amount b.premiums.val[p]? = amount a.premiums.val[p]? + if e.word = .premiums year p then (cents e (went e)).toNat else 0)
    (paid : ∀ c, (b.paid.val[slot c]!.val : ℤ) = a.paid.val[slot c]!.val -
      if e.word = .tax c year then (e.changes.map fun x => if x.asset = unit f c then x.amount else 0).sum else 0)
    (prices : if e.month / 12 = year then ∃ l, b.prices = some l ∧ Prices l e.market.sell else b.prices = a.prices) :
    YearIs f h' year b where
  payments := by
    rw [payments, now, during_next, was.payments]; split <;> cases k : f.payment h.history e <;> simp [k]
  sales := by
    have grown := congrArg (List.map fun p : Facts.Sale × ℤ => (p.1, p.2 + replaces f e p.1)) was.sales
    simp only [List.map_map, Function.comp_def] at grown
    rw [sales, grown, now, sold_next, List.filter_append, List.map_append]
    congr 1
    · exact List.map_congr_left fun s mem => by rw [replaced_next now (sold_before (List.mem_of_mem_filter mem))]
    · rcases k : f.sale h.history e with _ | s
      · simp
      · obtain ⟨m, p, c⟩ := sale_when k
        by_cases y : e.month / 12 = year <;> simp [y, m, replaced_next now p, replaces, buys, c]
  held c p := by rw [held, ← was.held, Facts.held, Facts.held, now]; split <;> simp [*]
  premiums p := by rw [premiums, ← was.premiums, Facts.held, Facts.held, now]; split <;> simp [*]
  paid c := by
    rw [paid, ← was.paid, Domain.Household.paid, Domain.Household.paid, now]; split
    · simp [*]; ring
    · simp [*]
  prices := by
    rw [now, List.filter_append]
    split at prices
    · obtain ⟨l, h, p⟩ := prices; simp [*]
    · simpa [*] using was.prices

end Domain.Tax.Proof
