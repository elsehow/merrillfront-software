module

public import Merrillfront.Simulator.Ledger.LotsPassSpec
public import Merrillfront.Simulator.Ledger.Month

/-!
# The household's books reading the sleeves' shards

The household has one security per Canadian pool and one slot of its taxable account per slot of
a shard's three holdings, so every operation the death's scripts do on a shard is the same
operation on the household with its keys renamed. This file proves that, for the four kinds of
operation the scripts consist of (a deemed sale of a pool, a pass to a sole heir, a step-up in the
lot-keyed country, a retitle).
-/

@[expose] public section

namespace Merrillfront

/-! ## Records read under a renaming of keys -/

section Cov

variable {K K' : Type} [DecidableEq K] [DecidableEq K']

/-- The record `r'` holds, under `Φ k`, what `r` holds under `k`, for every key of `S`. -/
def Record.Cov (S : K → Prop) (Φ : K → K') (r : Record K) (r' : Record K') : Prop :=
  ∀ k, S k → r.get k = r'.get (Φ k)

variable {S : K → Prop} {Φ : K → K'}

theorem Record.Cov.set {r : Record K} {r' : Record K'} (c : Record.Cov S Φ r r') {κ : K} (hκ : S κ)
    (inj : ∀ k, S k → Φ k = Φ κ → k = κ) (x : Option Lot) :
    Record.Cov S Φ (r.set κ x) (r'.set (Φ κ) x) := by
  intro k hk
  rw [Record.get_set, Record.get_set]
  by_cases e : k = κ
  · subst e; simp
  · have : Φ k ≠ Φ κ := fun h => e (inj k hk h)
    simp [e, this, c k hk]

theorem Record.Cov.set_far {r : Record K} {r' : Record K'} (c : Record.Cov S Φ r r') {κ' : K'}
    (far : ∀ k, S k → Φ k ≠ κ') (x : Option Lot) : Record.Cov S Φ r (r'.set κ' x) := by
  intro k hk
  rw [Record.get_set]
  simp [far k hk, c k hk]

theorem Record.Cov.put {r : Record K} {r' : Record K'} (c : Record.Cov S Φ r r') {κ : K} (hκ : S κ)
    (inj : ∀ k, S k → Φ k = Φ κ → k = κ) (lot : Lot) :
    Record.Cov S Φ (r.put κ lot) (r'.put (Φ κ) lot) := by
  unfold Record.put
  rw [← c κ hκ]
  exact c.set hκ inj _

theorem Record.Cov.take {r' : Record K'} {r0 : Record K} (c : Record.Cov S Φ r0 r') {κ : K} (hκ : S κ)
    (inj : ∀ k, S k → Φ k = Φ κ → k = κ) (n : ℕ) :
    (r0.take κ n).isSome = (r'.take (Φ κ) n).isSome ∧
    ∀ r2 cst, r0.take κ n = some (r2, cst) → ∃ r2', r'.take (Φ κ) n = some (r2', cst) ∧ Record.Cov S Φ r2 r2' := by
  have h := c κ hκ
  unfold Record.take
  rw [← h]
  cases hg : r0.get κ with
  | none => simp
  | some held =>
    by_cases ok : 0 < n ∧ n ≤ held.shares
    · simp only [ok, and_self, ↓reduceIte, Option.isSome_some, true_and]
      intro r2 cst e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨_, rfl, c.set hκ inj _⟩
    · simp [ok]

theorem Record.Cov.rebase {r' : Record K'} {r0 : Record K} (c : Record.Cov S Φ r0 r') {κ : K} (hκ : S κ)
    (inj : ∀ k, S k → Φ k = Φ κ → k = κ) (n v : ℕ) :
    (r0.rebase κ n v).isSome = (r'.rebase (Φ κ) n v).isSome ∧
    ∀ r2 cst, r0.rebase κ n v = some (r2, cst) → ∃ r2', r'.rebase (Φ κ) n v = some (r2', cst) ∧
      Record.Cov S Φ r2 r2' := by
  obtain ⟨t1, t2⟩ := c.take hκ inj n
  unfold Record.rebase
  by_cases pos : 0 < n
  · simp only [pos, ↓reduceDIte, Option.isSome_map]
    refine ⟨t1, ?_⟩
    intro r2 cst e
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at e
    obtain ⟨tk, c0, ht, rfl, rfl⟩ := e
    obtain ⟨r2', ht', cv⟩ := t2 tk c0 ht
    refine ⟨r2'.put (Φ κ) ⟨n, v, pos⟩, ?_, cv.put hκ inj _⟩
    simp [ht']
  · simp [pos]

theorem Record.Cov.congr_phi {Φ' : K → K'} {r : Record K} {r' : Record K'} (c : Record.Cov S Φ r r')
    (h : ∀ k, S k → Φ k = Φ' k) : Record.Cov S Φ' r r' := by
  intro k hk
  rw [← h k hk]
  exact c k hk

theorem Record.Cov.grow {S' : K → Prop} {r : Record K} {r' : Record K'} (c : Record.Cov S Φ r r')
    (h : ∀ k, S' k → S k ∨ (r.get k = none ∧ r'.get (Φ k) = none)) : Record.Cov S' Φ r r' := by
  intro k hk
  rcases h k hk with h | ⟨h1, h2⟩
  · exact c k h
  · rw [h1, h2]

theorem Record.Cov.put_far {r : Record K} {r' : Record K'} (c : Record.Cov S Φ r r') {κ' : K'}
    (far : ∀ k, S k → Φ k ≠ κ') (lot : Lot) : Record.Cov S Φ r (r'.put κ' lot) := by
  unfold Record.put
  exact c.set_far far _

theorem Record.Cov.put_new {S' : K → Prop} {r : Record K} {r' : Record K'} (c : Record.Cov S' Φ r r') {κ : K}
    (hκ : S' κ) (inj : ∀ k, S' k → Φ k = Φ κ → k = κ) (lot : Lot) :
    Record.Cov S' Φ (r.put κ lot) (r'.put (Φ κ) lot) := c.put hκ inj lot

end Cov

section BooksGen

variable {J P A S W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq A] [DecidableEq S] [Fintype A]

/-- A rebase changes one record and nothing else. -/
theorem Books.rebase_eq {b c : Books J P A S W} {j : J} {m : P} {key : Key A S} {s v cost : ℕ}
    (h : b.rebase j m key s v = some (c, cost)) :
    ∃ r, (b.records j m).rebase key s v = some (r, cost) ∧ c.holdings = b.holdings ∧ c.pools = b.pools ∧
      c.records = Function.update b.records j (Function.update (b.records j) m r) := by
  unfold Books.rebase at h
  split at h
  · cases h
  · rename_i r cost' hr
    cases h
    exact ⟨r, hr, rfl, rfl, rfl⟩

/-- A rebase that its record accepts is accepted. -/
theorem Books.rebase_of {b : Books J P A S W} {j : J} {m : P} {key : Key A S} {s v cost : ℕ}
    {r : Record (Key A S)} (h : (b.records j m).rebase key s v = some (r, cost)) :
    ∃ b', b.rebase j m key s v = some (b', cost) ∧ b'.holdings = b.holdings ∧ b'.pools = b.pools ∧
      b'.records = Function.update b.records j (Function.update (b.records j) m r) := by
  unfold Books.rebase
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i r' cost' hr'
    rw [h] at hr'
    cases hr'
    exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem Record.take_zero {K : Type} [DecidableEq K] (r : Record K) (κ : K) : r.take κ 0 = none := by
  unfold Record.take
  split <;> simp

omit [DecidableEq P] in
/-- Dividing among one owner gives that owner everything. -/
theorem Ownership.divide_single' (o : Ownership P) (h : P) (x : ℕ) (e : o.owners = [(h, x)]) (amount : ℕ) :
    o.divide amount = [(h, amount)] := by
  obtain ⟨h1, -, h3⟩ := o.divide_whole amount
  have hm : o.members = [h] := by simp [Ownership.members, e]
  rw [hm] at h1
  rcases hL : o.divide amount with _ | ⟨⟨a, y⟩, rest⟩
  · simp [hL] at h1
  · rw [hL] at h1 h3
    cases rest with
    | nil => simp at h1 h3; simp [h1, h3]
    | cons r rest' => simp at h1

/-- A sole owner's part of anything is all of it, and nobody else's is any. -/
theorem Ownership.partOf_single' (o : Ownership P) (h : P) (he : o.owners = [(h, 1)]) (w : ℕ) (n : P) :
    o.partOf w n = if n = h then w else 0 := by
  have := Ownership.divide_single' o h 1 he w
  by_cases e : n = h
  · subst e; simp [Ownership.partOf, this, Ownership.amountOf]
  · simp [Ownership.partOf, this, Ownership.amountOf, e, Ne.symm e]

theorem Ownership.partOf_apportion_single (o : Ownership P) (h : P) (he : o.owners = [(h, 1)]) (w c : ℕ)
    (pos : 0 < w) : (o.apportion w pos).partOf c h = c := by
  have e : (o.apportion w pos).owners = [(h, w)] := by
    simp [Ownership.apportion, Ownership.divide_single' o h 1 he]
  simp [Ownership.partOf, Ownership.divide_single' _ h w e, Ownership.amountOf]

section OwnerMaps

variable {P : Type} [DecidableEq P] (f : ℕ → P)

/-- The ownership `o'` is the ownership `o` with its owners named by `f`. -/
def Ownership.MapsTo (o' : Ownership P) (o : Ownership ℕ) : Prop :=
  o'.owners = o.owners.map fun e => (f e.1, e.2)

variable {f}

theorem Ownership.amountOf_map (hf : ∀ m m', m < 2 → m' < 2 → f m = f m' → m = m')
    (l : List (ℕ × ℕ)) (small : ∀ e ∈ l, e.1 < 2) (m : ℕ) (hm : m < 2) :
    Ownership.amountOf (f m) (l.map fun e => (f e.1, e.2)) = Ownership.amountOf m l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    have he := small e (by simp)
    have := ih (fun x hx => small x (by simp [hx]))
    simp only [List.map_cons, Ownership.amountOf_cons, this]
    by_cases h : e.1 = m
    · simp [h]
    · have : f e.1 ≠ f m := fun h' => h (hf _ _ he hm h')
      simp [h, this]

theorem Ownership.MapsTo.weightOf {o' : Ownership P} {o : Ownership ℕ} (r : Ownership.MapsTo f o' o)
    (hf : ∀ m m', m < 2 → m' < 2 → f m = f m' → m = m') (small : ∀ e ∈ o.owners, e.1 < 2) {m : ℕ}
    (hm : m < 2) : o'.weightOf (f m) = o.weightOf m := by
  have r' : o'.owners = o.owners.map fun e => (f e.1, e.2) := r
  simp only [Ownership.weightOf, r']
  exact Ownership.amountOf_map hf _ small m hm

omit [DecidableEq P] in
theorem Ownership.MapsTo.total {o' : Ownership P} {o : Ownership ℕ} (r : Ownership.MapsTo f o' o) :
    o'.total = o.total := by
  have r' : o'.owners = o.owners.map fun e => (f e.1, e.2) := r
  simp [Ownership.total, r', Function.comp_def]

omit [DecidableEq P] in
theorem Ownership.MapsTo.divide {o' : Ownership P} {o : Ownership ℕ} (r : Ownership.MapsTo f o' o) (a : ℕ) :
    o'.divide a = (o.divide a).map fun e => (f e.1, e.2) := by
  have r' : o'.owners = o.owners.map fun e => (f e.1, e.2) := r
  have hm : o'.members = o.members.map f := by simp [Ownership.members, r', Function.comp_def]
  have hs : o'.shares = o.shares := by
    simp only [Ownership.shares, r', List.map_map, Function.comp_def]
  simp only [Ownership.divide, hm, hs]
  rw [List.zip_map_left]
  rfl

theorem Ownership.MapsTo.partOf {o' : Ownership P} {o : Ownership ℕ} (r : Ownership.MapsTo f o' o)
    (hf : ∀ m m', m < 2 → m' < 2 → f m = f m' → m = m') (small : ∀ e ∈ o.owners, e.1 < 2) (a : ℕ) {m : ℕ}
    (hm : m < 2) : o'.partOf a (f m) = o.partOf a m := by
  have sm : ∀ e ∈ o.divide a, e.1 < 2 := by
    intro e he
    have : e.1 ∈ (o.divide a).map (·.1) := List.mem_map_of_mem he
    rw [(o.divide_whole a).1] at this
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp this
    rw [← hxe]; exact small x hx
  simp only [Ownership.partOf, r.divide a]
  exact Ownership.amountOf_map hf _ sm m hm

omit [DecidableEq P] in
theorem Ownership.MapsTo.apportion {o' : Ownership P} {o : Ownership ℕ} (r : Ownership.MapsTo f o' o) (a : ℕ)
    (pos : 0 < a) : Ownership.MapsTo f (o'.apportion a pos) (o.apportion a pos) :=
  r.divide a

/-- What `o'` apportions is what `o` apportions with its owners named by `f`: all a purchase reads of a holding. -/
def Ownership.MapsParts (f : ℕ → P) (o' : Ownership P) (o : Ownership ℕ) : Prop :=
  ∀ (a : ℕ) (pos : 0 < a), Ownership.MapsTo f (o'.apportion a pos) (o.apportion a pos)

omit [DecidableEq P] in
theorem Ownership.MapsTo.parts {o' : Ownership P} {o : Ownership ℕ} (r : Ownership.MapsTo f o' o) :
    Ownership.MapsParts f o' o := fun a pos => r.apportion a pos

/-- The two ownerships left after taking `a` out are named alike (or both are gone). -/
def Ownership.OptMaps (f : ℕ → P) : Option (Ownership P) → Option (Ownership ℕ) → Prop
  | none, none => True
  | some o', some o => Ownership.MapsTo f o' o
  | _, _ => False

omit [DecidableEq P] in
theorem Ownership.takeEach_map (l : List (ℕ × ℕ)) (parts : List ℕ) :
    Ownership.takeEach (l.map fun e => (f e.1, e.2)) parts =
      (Ownership.takeEach l parts).map fun e => (f e.1, e.2) := by
  induction l generalizing parts with
  | nil => simp [Ownership.takeEach]
  | cons e rest ih =>
    cases parts with
    | nil => simp [Ownership.takeEach]
    | cons p ps =>
      have := ih ps
      simp only [Ownership.takeEach, List.map_cons, List.zip_cons_cons] at this ⊢
      rw [this]

omit [DecidableEq P] in
theorem Ownership.MapsTo.less {o' : Ownership P} {o : Ownership ℕ} (r : Ownership.MapsTo f o' o) (a : ℕ) :
    Ownership.OptMaps f (o'.less a) (o.less a) := by
  have r' : o'.owners = o.owners.map fun e => (f e.1, e.2) := r
  have ht : o'.total = o.total := r.total
  have hs : o'.shares = o.shares := by
    simp only [Ownership.shares, r', List.map_map, Function.comp_def]
  unfold Ownership.less
  by_cases left : a < o.total
  · have left' : a < o'.total := by rw [ht]; exact left
    simp only [left, left', ↓reduceDIte, Ownership.OptMaps]
    show Ownership.takeEach o'.owners (o'.shares.parts a) =
      (Ownership.takeEach o.owners (o.shares.parts a)).map _
    rw [hs, r', Ownership.takeEach_map]
  · have left' : ¬ a < o'.total := by rw [ht]; exact left
    simp only [left, left', ↓reduceDIte, Ownership.OptMaps]

theorem Ownership.addTo_map (hf : ∀ m m', m < 2 → m' < 2 → f m = f m' → m = m') (h : ℕ) (hh : h < 2) (w : ℕ)
    (l : List (ℕ × ℕ)) (small : ∀ e ∈ l, e.1 < 2) :
    Ownership.addTo (f h) w (l.map fun e => (f e.1, e.2)) =
      (Ownership.addTo h w l).map fun e => (f e.1, e.2) := by
  induction l with
  | nil => simp [Ownership.addTo]
  | cons e rest ih =>
    have he := small e (by simp)
    have := ih (fun x hx => small x (by simp [hx]))
    by_cases eh : e.1 = h
    · have : f e.1 = f h := by rw [eh]
      simp [Ownership.addTo, eh]
    · have : f e.1 ≠ f h := fun h' => eh (hf _ _ he hh h')
      simp [Ownership.addTo, eh, this, ‹Ownership.addTo (f h) w _ = _›]

theorem Ownership.filter_map' (hf : ∀ m m', m < 2 → m' < 2 → f m = f m' → m = m') (d : ℕ) (hd : d < 2)
    (l : List (ℕ × ℕ)) (small : ∀ e ∈ l, e.1 < 2) :
    (l.map fun e => (f e.1, e.2)).filter (fun e => e.1 ≠ f d) =
      (l.filter fun e => e.1 ≠ d).map fun e => (f e.1, e.2) := by
  induction l with
  | nil => simp
  | cons e rest ih =>
    have he := small e (by simp)
    have ih' := ih (fun x hx => small x (by simp [hx]))
    by_cases ed : e.1 = d
    · simp [ed]; simpa using ih'
    · have hne : f e.1 ≠ f d := fun h' => ed (hf _ _ he hd h')
      simp [ed, hne]; simpa using ih'

theorem Ownership.MapsTo.passShares {o' : Ownership P} {o : Ownership ℕ} (r : Ownership.MapsTo f o' o)
    (hf : ∀ m m', m < 2 → m' < 2 → f m = f m' → m = m') (small : ∀ e ∈ o.owners, e.1 < 2) {d heir : ℕ}
    (hd : d < 2) (hh : heir < 2) {so : Ownership ℕ} (hso : so.owners = [(heir, 1)])
    {so' : Ownership P} (hso' : so'.owners = [(f heir, 1)]) :
    Ownership.MapsTo f (o'.passShares (f d) so') (o.passShares d so) := by
  have r' : o'.owners = o.owners.map fun e => (f e.1, e.2) := r
  have w := r.weightOf hf small hd
  unfold Ownership.MapsTo Ownership.passShares
  simp only [w]
  have d1 : ∀ {Q : Type} [DecidableEq Q] (q : Ownership Q) (x : Q) (hq : q.owners = [(x, 1)]) (a : ℕ),
      q.divide a = [(x, a)] := fun q x hq a => Ownership.divide_single' q x 1 hq a
  rw [d1 so heir hso, d1 so' (f heir) hso', r', Ownership.filter_map' hf d hd _ small]
  simp only [Ownership.addAll, List.foldl_cons, List.foldl_nil]
  exact Ownership.addTo_map hf heir hh _ _ (fun e he => small e (List.mem_of_mem_filter he))

theorem Ownership.small_passShares {o : Ownership ℕ} (small : ∀ e ∈ o.owners, e.1 < 2) {d heir : ℕ} (hh : heir < 2)
    {so : Ownership ℕ} (hso : so.owners = [(heir, 1)]) : ∀ e ∈ (o.passShares d so).owners, e.1 < 2 := by
  have key : ∀ (w : ℕ) (l : List (ℕ × ℕ)), (∀ e ∈ l, e.1 < 2) → ∀ e ∈ Ownership.addTo heir w l, e.1 < 2 := by
    intro w l
    induction l with
    | nil => intro _ e he; simp [Ownership.addTo] at he; subst he; exact hh
    | cons x rest ih =>
      intro hs e he
      by_cases hx : x.1 = heir
      · simp only [Ownership.addTo, hx, ↓reduceIte, List.mem_cons] at he
        rcases he with rfl | he
        · exact hh
        · exact hs e (by simp [he])
      · simp only [Ownership.addTo, hx, ↓reduceIte, List.mem_cons] at he
        rcases he with rfl | he
        · exact hs _ (by simp)
        · exact ih (fun y hy => hs y (by simp [hy])) e he
  intro e he
  unfold Ownership.passShares at he
  simp only [Ownership.divide_single' so heir 1 hso, Ownership.addAll, List.foldl_cons, List.foldl_nil] at he
  exact key _ _ (fun x hx => small x (List.mem_of_mem_filter hx)) e he

theorem Ownership.small_divide {o : Ownership ℕ} (small : ∀ e ∈ o.owners, e.1 < 2) (a : ℕ) :
    ∀ e ∈ o.divide a, e.1 < 2 := by
  intro e he
  have : e.1 ∈ (o.divide a).map (·.1) := List.mem_map_of_mem he
  rw [(o.divide_whole a).1] at this
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp this
  rw [← hxe]; exact small x hx

omit [DecidableEq P] in
theorem Ownership.small_less {o o2 : Ownership ℕ} (small : ∀ e ∈ o.owners, e.1 < 2) {a : ℕ}
    (h : o.less a = some o2) : ∀ e ∈ o2.owners, e.1 < 2 := by
  unfold Ownership.less at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    intro e he
    simp only [Ownership.takeEach, List.mem_map] at he
    obtain ⟨⟨x, p⟩, hx, rfl⟩ := he
    exact small x (List.of_mem_zip hx).1
  · cases h

end OwnerMaps

/-- The two records of a pass of `w` shares from `rd` to `rh` under `κ`. -/
def passRec {K : Type} [DecidableEq K] (rd rh : Record K) (κ : K) (w : ℕ) : Record K × Record K :=
  if pos : 0 < w then
    match rd.take κ w with
    | some (after, c) => (after, rh.put κ ⟨w, c, pos⟩)
    | none => (rd, rh.put κ ⟨w, 0, pos⟩)
  else (rd, rh)

omit [DecidableEq J] in
/-- **What a pass to a sole heir does to the records**: the dead owner's record and the heir's are
`passRec` at the block's key; nobody else's changes. -/
theorem Books.pass_records_sole (b : Books J P A S W) (a : A) (slot : ℕ) (d h : P) (o : Ownership P)
    (he : o.owners = [(h, 1)]) (hne : h ≠ d)
    (held : Block P S) (found : (b.holdings.lots a)[slot]? = some (some held)) (j : J) (m : P) :
    (b.pass a slot d o (fun _ => none)).1.records j m =
      if m = h then (passRec (b.records j d) (b.records j h) (b.keyOf a slot held.security j)
        (held.owners.weightOf d)).2
      else if m = d then (passRec (b.records j d) (b.records j h) (b.keyOf a slot held.security j)
        (held.owners.weightOf d)).1
      else b.records j m := by
  unfold Books.pass
  split
  · rename_i held' found'
    rw [found] at found'
    cases found'
    simp only [Books.enter, Books.leave, Books.dying, Books.passCost, Valued.carry, Ownership.partOf_single' o h he]
    by_cases w0 : held.owners.weightOf d = 0
    · simp only [w0, passRec, lt_irrefl, ↓reduceDIte]
      split_ifs <;> first | (exfalso; omega) | simp_all [Record.take_zero]
    · have wpos : 0 < held.owners.weightOf d := Nat.pos_of_ne_zero w0
      by_cases e : m = h
      · subst e
        simp only [hne, wpos, passRec, ↓reduceDIte, ite_true, ite_false]
        cases ht : (b.records j d).take (b.keyOf a slot held.security j) (held.owners.weightOf d) with
        | none => simp [Record.take_zero, Ownership.partOf_apportion_single o m he]
        | some t =>
          obtain ⟨after, c⟩ := t
          simp [Record.take_zero, Ownership.partOf_apportion_single o m he]
      · by_cases md : m = d
        · subst md
          simp only [e, wpos, passRec, ↓reduceDIte, ite_true, ite_false]
          cases ht : (b.records j m).take (b.keyOf a slot held.security j) (held.owners.weightOf m) <;>
            simp
        · simp [e, md, Record.take_zero]
  · rename_i hn
    exact absurd found (hn held)

theorem Record.get_rebase_ne {K : Type} [DecidableEq K] {r r2 : Record K} {κ : K} {n v cost : ℕ}
    (h : r.rebase κ n v = some (r2, cost)) (k : K) (hk : k ≠ κ) : r2.get k = r.get k := by
  unfold Record.rebase at h
  by_cases pos : 0 < n
  · simp only [pos, ↓reduceDIte, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨tk, c0, ht, rfl, -⟩ := h
    unfold Record.take at ht
    split at ht
    · rename_i held hg
      split at ht
      · simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, -⟩ := ht
        simp [Record.put, Record.get_set, hk]
      · cases ht
    · cases ht
  · simp [pos] at h

theorem Record.take_get {K : Type} [DecidableEq K] {r : Record K} {κ : K} {n : ℕ} {r2 : Record K} {cost : ℕ}
    (h : r.take κ n = some (r2, cost)) : ∃ held, r.get κ = some held := by
  unfold Record.take at h
  split at h
  · rename_i held hg; exact ⟨held, hg⟩
  · cases h

theorem Record.rebase_get {K : Type} [DecidableEq K] {r : Record K} {κ : K} {n v : ℕ} {r2 : Record K} {cost : ℕ}
    (h : r.rebase κ n v = some (r2, cost)) : ∃ held, r.get κ = some held := by
  unfold Record.rebase at h
  by_cases pos : 0 < n
  · simp only [pos, ↓reduceDIte, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨tk, c0, ht, -, -⟩ := h
    exact Record.take_get ht
  · simp [pos] at h

theorem Record.passRec_far {K : Type} [DecidableEq K] (rd rh : Record K) (κ : K) (w : ℕ) (k : K) (hk : k ≠ κ) :
    (passRec rd rh κ w).1.get k = rd.get k ∧ (passRec rd rh κ w).2.get k = rh.get k := by
  unfold passRec
  by_cases pos : 0 < w
  · simp only [pos, ↓reduceDIte]
    cases ht : rd.take κ w with
    | none => simp [Record.put, Record.get_set, hk]
    | some t =>
      obtain ⟨after, c⟩ := t
      unfold Record.take at ht
      split at ht
      · split at ht
        · simp only [Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, -⟩ := ht
          simp [Record.put, Record.get_set, hk]
        · cases ht
      · cases ht
  · simp [pos]

theorem Record.Cov.of_passRec {K K' : Type} [DecidableEq K] [DecidableEq K'] {S : K → Prop} {Φ : K → K'}
    {rd rh : Record K} {rd' rh' : Record K'} (cd : Record.Cov S Φ rd rd') (ch : Record.Cov S Φ rh rh')
    {κ : K} (hκ : S κ) (inj : ∀ k, S k → Φ k = Φ κ → k = κ) (w : ℕ) :
    Record.Cov S Φ (passRec rd rh κ w).1 (passRec rd' rh' (Φ κ) w).1 ∧
      Record.Cov S Φ (passRec rd rh κ w).2 (passRec rd' rh' (Φ κ) w).2 := by
  unfold passRec
  by_cases pos : 0 < w
  · simp only [pos, ↓reduceDIte]
    obtain ⟨t1, t2⟩ := cd.take hκ inj w
    cases ht : rd.take κ w with
    | none =>
      have : rd'.take (Φ κ) w = none := by
        rw [ht] at t1
        simpa using t1.symm
      simp only [this]
      exact ⟨cd, ch.put hκ inj _⟩
    | some t =>
      obtain ⟨after, c⟩ := t
      obtain ⟨r2', e', cv⟩ := t2 after c ht
      simp only [e']
      exact ⟨cv, ch.put hκ inj _⟩
  · simp only [pos, ↓reduceDIte]
    exact ⟨cd, ch⟩

theorem Record.get_take_ne {K : Type} [DecidableEq K] {r r2 : Record K} {κ : K} {n cost : ℕ}
    (h : r.take κ n = some (r2, cost)) (k : K) (hk : k ≠ κ) : r2.get k = r.get k := by
  unfold Record.take at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [Record.get_set, hk]
    · cases h
  · cases h

theorem Record.Cov.leave {K K' : Type} [DecidableEq K] [DecidableEq K'] {S : K → Prop} {Φ : K → K'}
    {r : Record K} {r' : Record K'} (c : Record.Cov S Φ r r') {κ : K} (hκ : S κ)
    (inj : ∀ k, S k → Φ k = Φ κ → k = κ) (n : ℕ) :
    Record.Cov S Φ ((r.take κ n).getD (r, 0)).1 ((r'.take (Φ κ) n).getD (r', 0)).1 ∧
      ((r.take κ n).getD (r, 0)).2 = ((r'.take (Φ κ) n).getD (r', 0)).2 := by
  obtain ⟨t1, t2⟩ := c.take hκ inj n
  cases ht : r.take κ n with
  | none =>
    have : r'.take (Φ κ) n = none := by
      rw [ht] at t1; simpa using t1.symm
    simp [this, c]
  | some t =>
    obtain ⟨r2, cst⟩ := t
    obtain ⟨r2', e', cv⟩ := t2 r2 cst ht
    simp [e', cv]

theorem Record.Cov.leave_far {K K' : Type} [DecidableEq K] [DecidableEq K'] {S : K → Prop} {Φ : K → K'}
    {r : Record K} {r' : Record K'} (c : Record.Cov S Φ r r') {κ' : K'} (far : ∀ k, S k → Φ k ≠ κ') (n : ℕ) :
    Record.Cov S Φ r ((r'.take κ' n).getD (r', 0)).1 := by
  cases ht : r'.take κ' n with
  | none => simpa [ht] using c
  | some t =>
    obtain ⟨r2, cst⟩ := t
    intro k hk
    simp only [Option.getD_some]
    rw [Record.get_take_ne ht _ (far k hk)]
    exact c k hk

/-- What a sale realizes for one owner in one country: their part of the cash, counted in the
country, less the cost that left their record, that part counted as what left it, and the part
less what it was counted at. -/
def sellChange {P : Type} [DecidableEq P] (owners : Ownership P) (proceeds : ℕ → ℕ) (paid cost : ℕ) (m : P) :
    Change :=
  { gain := (proceeds (owners.partOf paid m) : ℤ) - cost, left := proceeds (owners.partOf paid m),
    translated := (owners.partOf paid m : ℤ) - proceeds (owners.partOf paid m) }

omit [DecidableEq J] in
/-- **What an accepted sale did**. -/
theorem Books.sell_inv {b b' : Books J P A S W} {account : A} {slot shares paid : ℕ} {proceeds : J → ℕ → ℕ}
    {k : J → P → Change} (h : b.sell account slot shares paid proceeds = some (b', k)) :
    ∃ (held : Block P S) (pos : 0 < shares), (b.holdings.lots account)[slot]? = some (some held) ∧
      shares ≤ held.shares ∧
      b'.holdings.lots = Function.update b.holdings.lots account
        ((b.holdings.lots account).set slot (held.less shares)) ∧
      b'.holdings.cash = Function.update b.holdings.cash account (b.holdings.cash account + paid) ∧
      b'.holdings.wrapper = b.holdings.wrapper ∧ b'.holdings.holding = b.holdings.holding ∧
      b'.pools = b.pools ∧
      (∀ j m, b'.records j m =
        (((b.records j m).take (b.keyOf account slot held.security j)
          ((held.taken shares pos).owners.weightOf m)).getD (b.records j m, 0)).1) ∧
      (∀ j m, k j m = sellChange (held.taken shares pos).owners (proceeds j) paid
        (((b.records j m).take (b.keyOf account slot held.security j)
          ((held.taken shares pos).owners.weightOf m)).getD (b.records j m, 0)).2 m) := by
  unfold Books.sell at h
  split at h
  · cases h
  · rename_i after taken sold
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨taking, took, rfl⟩ := Holdings.sell_accepted _ _ _ _ _ _ _ sold
    obtain ⟨held, pos, found, enough, rfl, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
    exact ⟨held, pos, found, enough, rfl, rfl, rfl, rfl, rfl, fun j m => rfl, fun j m => rfl⟩

omit [DecidableEq J] in
theorem Books.sell_of (b : Books J P A S W) (account : A) (slot shares paid : ℕ) (proceeds : J → ℕ → ℕ)
    (held : Block P S) (found : (b.holdings.lots account)[slot]? = some (some held)) (pos : 0 < shares)
    (enough : shares ≤ held.shares) : ∃ b' k, b.sell account slot shares paid proceeds = some (b', k) := by
  have sold : b.holdings.sell account slot shares paid ≠ none := by
    simp [Holdings.sell, Holdings.takeOut, found, pos, enough]
  unfold Books.sell
  split
  · rename_i hn; exact absurd hn sold
  · exact ⟨_, _, rfl⟩

omit [DecidableEq J] in
/-- A pass changes the owners of one block and nothing else of the holdings. -/
theorem Books.pass_frame_gen (b : Books J P A S W) (a : A) (slot : ℕ) (d : P) (o : Ownership P)
    (valued : J → Option Valued) (held : Block P S) (found : (b.holdings.lots a)[slot]? = some (some held)) :
    let b' := (b.pass a slot d o valued).1
    b'.holdings.cash = b.holdings.cash ∧ b'.holdings.wrapper = b.holdings.wrapper ∧
      b'.holdings.holding = b.holdings.holding ∧ b'.pools = b.pools ∧
      b'.holdings.lots = Function.update b.holdings.lots a
        ((b.holdings.lots a).set slot (some (held.pass d o))) := by
  unfold Books.pass
  split
  · rename_i held' found'
    rw [found] at found'
    cases found'
    simp [Holdings.passBlock, found]
  · rename_i hn
    exact absurd found (hn held)

omit [DecidableEq J] in
/-- A pass without a valuation realizes nothing. -/
theorem Books.pass_gain_zero_gen (b : Books J P A S W) (a : A) (slot : ℕ) (d : P) (o : Ownership P)
    (j : J) (m : P) : ((b.pass a slot d o (fun _ => none)).2 j m).gain = 0 := by
  unfold Books.pass
  split <;> simp [Valued.report, Valued.carry]

theorem slotsSum_pos_exists' {P S : Type} (f : ℕ → Block P S → ℕ) :
    ∀ (first : ℕ) (slots : List (Option (Block P S))), 0 < Holdings.slotsSum f first slots →
      ∃ i blk, slots[i]? = some (some blk) ∧ 0 < f (first + i) blk
  | _, [], h => by simp [Holdings.slotsSum] at h
  | first, slot :: rest, h => by
    cases slot with
    | none =>
      simp only [Holdings.slotsSum, Option.elim_none, zero_add] at h
      obtain ⟨i, blk, hf, hp⟩ := slotsSum_pos_exists' f (first + 1) rest h
      exact ⟨i + 1, blk, by simpa using hf, by rw [show first + (i + 1) = first + 1 + i by omega]; exact hp⟩
    | some b =>
      simp only [Holdings.slotsSum, Option.elim_some] at h
      by_cases hb : 0 < f first b
      · exact ⟨0, b, rfl, by simpa using hb⟩
      · have : Holdings.slotsSum f (first + 1) rest > 0 := by omega
        obtain ⟨i, blk, hf, hp⟩ := slotsSum_pos_exists' f (first + 1) rest this
        exact ⟨i + 1, blk, by simpa using hf, by rw [show first + (i + 1) = first + 1 + i by omega]; exact hp⟩

omit [DecidableEq J] in
/-- An entry of a record is some block's (any books). -/
theorem Books.lot_opened_gen (b : Books J P A S W) (j : J) (m : P) (a : A) (n : ℕ) (lot : Lot)
    (h : (b.records j m).get (.lot a n) = some lot) : n < (b.holdings.lots a).length := by
  have ag := b.agrees j m (.lot a n)
  have pos : 0 < (b.records j m).sharesAt (.lot a n) := by simp [Record.sharesAt, h, sharesIn, lot.held]
  rw [ag] at pos
  simp only [Holdings.sharesUnder, Holdings.sum] at pos
  have : ∃ a' : A, 0 < Holdings.slotsSum (Holdings.under (b.pools j) b.holdings.wrapper m (.lot a n) a') 0
      (b.holdings.lots a') := by
    by_contra hn
    simp only [not_exists, not_lt] at hn
    have : ∑ a', Holdings.slotsSum (Holdings.under (b.pools j) b.holdings.wrapper m (.lot a n) a') 0
        (b.holdings.lots a') = 0 := Finset.sum_eq_zero fun a' _ => Nat.le_zero.mp (hn a')
    omega
  obtain ⟨a', ha⟩ := this
  obtain ⟨i, blk, hf, hp⟩ := slotsSum_pos_exists' _ 0 _ ha
  simp only [Nat.zero_add, Holdings.under_eq] at hp
  split at hp
  · rename_i e
    unfold Key.of at e
    split at e
    · cases e
    · simp only [Key.lot.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact (List.getElem?_eq_some_iff.mp hf).1
  · omega

omit [DecidableEq J] in
/-- **What an accepted purchase did.** -/
theorem Books.acquire_inv {b b' : Books J P A S W} {account : A} {sec : S} {acquired : Date} {shares paid : ℕ}
    {cost : J → ℕ} {k : J → P → Change} (h : b.acquire account sec acquired shares paid cost = some (b', k)) :
    ∃ (pos : 0 < shares) (paidFor : Holdings P A S W),
      b.holdings.withdraw account paid = some paidFor ∧
      b'.holdings = paidFor.addBlock account (b.holdings.block account sec acquired shares pos) ∧
      b'.pools = b.pools ∧
      b'.records = enter b.records (b.keyOf account (b.holdings.lots account).length sec)
        (b.holdings.block account sec acquired shares pos).owners.weightOf
        (fun j member => (b.holdings.block account sec acquired shares pos).owners.partOf (cost j) member) ∧
      k = fun j member => { entered := (b.holdings.block account sec acquired shares pos).owners.partOf (cost j) member } := by
  unfold Books.acquire at h
  split at h
  · rename_i pos
    split at h
    · cases h
    · rename_i after bought
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨pos', paidFor, wd, rfl⟩ := Holdings.acquire_accepted _ _ _ _ _ _ _ bought
      exact ⟨pos, paidFor, wd, rfl, rfl, rfl, rfl⟩
  · cases h

omit [DecidableEq J] in
theorem Books.acquire_of (b : Books J P A S W) (account : A) (sec : S) (acquired : Date) (shares paid : ℕ)
    (cost : J → ℕ) (pos : 0 < shares) (enough : paid ≤ b.holdings.cash account) :
    ∃ b' k, b.acquire account sec acquired shares paid cost = some (b', k) := by
  have bought : b.holdings.acquire account sec acquired shares paid ≠ none := by
    simp [Holdings.acquire, Holdings.withdraw, pos, enough]
  unfold Books.acquire
  simp only [pos, ↓reduceDIte]
  split
  · rename_i hn; exact absurd hn bought
  · exact ⟨_, _, rfl⟩

end BooksGen

end Merrillfront

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled

/-- **How the household's books name what the sleeves' shards name.** The household's taxable account
holds the blocks of every sleeve's shards; its US record is lot-keyed and its Canadian record is
pooled. Each shard operation is the same operation on the household with the names below. -/
structure Reading (J P Sec : Type) (N : ℕ) where
  /-- The country that keys by lot, which the shards' country `0` stands for. -/
  us : J
  /-- The country that pools, which the shards' country `1` stands for. -/
  canada : J
  /-- The household's account that holds every shard's three holdings. -/
  taxable : Fin N
  /-- The household's two persons, which the shards' owners `0` and `1` stand for. -/
  person : Fin 2 → P
  /-- The household's security of a sleeve's Canadian pool: one security per pool. -/
  secOf : Fin 2 → ℕ → Sec
  /-- The household's security a sheltered account holds of each sleeve: the account's own stock
  fund and bond fund. -/
  held : Fin N → Fin 2 → Sec
  /-- The household's two countries are two. -/
  us_ne_canada : us ≠ canada
  /-- The two owners are two persons. -/
  person_inj : Function.Injective person
  /-- Two pools, of one sleeve or of two, are two securities. -/
  secOf_inj : ∀ s p s' p', secOf s p = secOf s' p' → s = s' ∧ p = p'

namespace Reading

variable {J P Sec : Type} {N : ℕ} (R : Reading J P Sec N)

/-- The household's country for a shard's. -/
def country (j : Fin 2) : J := if j = 0 then R.us else R.canada

theorem country_zero : R.country 0 = R.us := by simp [country]
theorem country_one : R.country 1 = R.canada := by simp [country]

theorem country_inj {j j' : Fin 2} (h : R.country j = R.country j') : j = j' := by
  fin_cases j <;> fin_cases j' <;> simp_all [country, R.us_ne_canada, Ne.symm R.us_ne_canada]

/-- The household's person for a shard's owner (the two owners are `0` and `1`). -/
def who (m : ℕ) : P := R.person ⟨m % 2, Nat.mod_lt _ (by omega)⟩

theorem who_eq {m : ℕ} (hm : m < 2) : R.who m = R.person ⟨m, hm⟩ := by
  simp [who, Nat.mod_eq_of_lt hm]

theorem who_inj {m m' : ℕ} (hm : m < 2) (hm' : m' < 2) (h : R.who m = R.who m') : m = m' := by
  rw [R.who_eq hm, R.who_eq hm'] at h
  have := R.person_inj h
  simpa using this

/-- The household's key for a shard's key, in shard `i` of sleeve `s`. -/
def key (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (s : Fin 2) (i : ℕ) : Key Acct ℕ → Key (Fin N) Sec
  | .lot a n => .lot R.taxable (slotOf s i a n)
  | .pool p => .pool (R.secOf s p)

/-- The keys of shard `i`, in the country `j`, the household's records are read at: the lot-keyed
country's keys of the slots opened, the pooling country's keys of the shard's pools. -/
def Dom (j : Fin 2) (i : ℕ) (lots : Acct → List (Option (Block ℕ ℕ))) : Key Acct ℕ → Prop
  | .lot a n => j = 0 ∧ n < (lots a).length
  | .pool p => j = 1 ∧ p / 8 = i

theorem Dom_congr {j : Fin 2} {i : ℕ} {lots lots' : Acct → List (Option (Block ℕ ℕ))}
    (h : ∀ a, (lots a).length = (lots' a).length) : Dom j i lots = Dom j i lots' := by
  funext k
  cases k <;> simp [Dom, h]

variable [DecidableEq P] [DecidableEq Sec]

/-- A shard's slot and the household's slot that stands for it: the same block of the same pool's
security, with the same owners, named by the household's persons, in the same order and weights. Nothing at a slot is
nothing at the other. -/
def BlkRel (s : Fin 2) : Option (Option (Block ℕ ℕ)) → Option (Option (Block P Sec)) → Prop
  | some (some x), y => ∃ y', y = some (some y') ∧ y'.security = R.secOf s x.security ∧
      Ownership.MapsTo R.who y'.owners x.owners
  | _, y => ∀ y', y ≠ some (some y')

variable {Z W : Type}

/-- **The household's books read the shards' books**: `bs s i` is shard `i` of sleeve `s` (of the
`cnt s` it has), whose slot `n` of holding `a` the household's taxable account holds in its slot
`slotOf s i a n`. -/
structure Agree (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (cnt : Fin 2 → ℕ)
    (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (b : Books J P (Fin N) Sec W) : Prop where
  /-- The household's US record keys the taxable account's blocks by lot. -/
  us_lot : b.pools R.us (b.holdings.wrapper R.taxable) = false
  /-- The household's Canadian record pools the taxable account's blocks by security. -/
  ca_pool : b.pools R.canada (b.holdings.wrapper R.taxable) = true
  /-- Two slots of the shards are two slots of the household. -/
  slot_inj : ∀ (s : Fin 2) (i : ℕ) (a : Acct) (n : ℕ) (s' : Fin 2) (i' : ℕ) (a' : Acct) (n' : ℕ), i < cnt s → i' < cnt s' → n < ((bs s i).holdings.lots a).length →
    n' < ((bs s' i').holdings.lots a').length → slotOf s i a n = slotOf s' i' a' n' →
    s = s' ∧ i = i' ∧ a = a' ∧ n = n'
  /-- A block of a shard sits in an account the shard keys by lot in the US and by pool in Canada. -/
  shape : ∀ (s : Fin 2) (i : ℕ) (a : Acct) (n : ℕ) (blk : Block ℕ ℕ), i < cnt s → ((bs s i).holdings.lots a)[n]? = some (some blk) →
    (bs s i).pools 0 ((bs s i).holdings.wrapper a) = false ∧ (bs s i).pools 1 ((bs s i).holdings.wrapper a) = true
  /-- A block of a shard is of a pool the shard holds. -/
  sec8 : ∀ (s : Fin 2) (i : ℕ) (a : Acct) (n : ℕ) (blk : Block ℕ ℕ), i < cnt s → ((bs s i).holdings.lots a)[n]? = some (some blk) → blk.security / 8 = i
  /-- A block of a shard is owned by the two owners only. -/
  owned : ∀ (s : Fin 2) (i : ℕ) (a : Acct) (n : ℕ) (blk : Block ℕ ℕ), i < cnt s →
    ((bs s i).holdings.lots a)[n]? = some (some blk) → ∀ x ∈ blk.owners.owners, x.1 < 2
  /-- The household's slot for an opened slot of a shard is a slot the household's account has. -/
  slot_lt : ∀ (s : Fin 2) (i : ℕ) (a : Acct) (n : ℕ), i < cnt s → n < ((bs s i).holdings.lots a).length →
    slotOf s i a n < (b.holdings.lots R.taxable).length
  /-- The household's slot is the shard's. -/
  blocks : ∀ (s : Fin 2) (i : ℕ) (a : Acct) (n : ℕ), i < cnt s → n < ((bs s i).holdings.lots a).length →
    R.BlkRel s (((bs s i).holdings.lots a)[n]?) ((b.holdings.lots R.taxable)[slotOf s i a n]?)
  /-- The household's records hold under the household's keys what the shards' hold under theirs. -/
  recs : ∀ (j : Fin 2) (s : Fin 2) (i : ℕ) (m : Fin 2), i < cnt s →
    Record.Cov (Dom j i (bs s i).holdings.lots) (R.key slotOf s i) ((bs s i).records j m.val)
      (b.records (R.country j) (R.person m))

/-- The shards, with shard `i` of sleeve `s` replaced. -/
def setShard (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (s : Fin 2) (i : ℕ) (c : RustSpecBooks 2 Z) :
    Fin 2 → ℕ → RustSpecBooks 2 Z :=
  Function.update bs s (Function.update (bs s) i c)

theorem setShard_apply (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (s : Fin 2) (i : ℕ) (c : RustSpecBooks 2 Z)
    (s' : Fin 2) (i' : ℕ) : setShard bs s i c s' i' = if s' = s ∧ i' = i then c else bs s' i' := by
  unfold setShard
  by_cases hs : s' = s
  · subst hs
    by_cases hi : i' = i
    · subst hi; simp
    · simp [hi]
  · simp [hs]

variable {R} {slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ} {cnt : Fin 2 → ℕ} {bs : Fin 2 → ℕ → RustSpecBooks 2 Z}
  {b : Books J P (Fin N) Sec W}

/-- Two keys the household reads at, of the shards in `Agree`, are one only if they are one key of one
shard. -/
theorem key_eq (ag : R.Agree slotOf cnt bs b) {s s' : Fin 2} {i i' : ℕ} (hi : i < cnt s) (hi' : i' < cnt s')
    {j j' : Fin 2} {k k' : Key Acct ℕ} (hk : Dom j i (bs s i).holdings.lots k)
    (hk' : Dom j' i' (bs s' i').holdings.lots k') (h : R.key slotOf s' i' k' = R.key slotOf s i k) :
    s' = s ∧ i' = i ∧ k' = k := by
  cases k <;> cases k' <;> simp only [key, Key.lot.injEq, Key.pool.injEq, reduceCtorEq, Dom] at h hk hk' ⊢
  · obtain ⟨h1, h2, h3, h4⟩ := ag.slot_inj s' i' _ _ s i _ _ hi' hi hk'.2 hk.2 h.2
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, h2⟩ := R.secOf_inj _ _ _ _ h
    refine ⟨h1, ?_, h2⟩
    rw [← hk'.2, ← hk.2, h2]

variable [DecidableEq J] in
/-- **A rebase of the shard is the same rebase of the household**, under the renamed key: the household
reads the shards after it. -/
theorem Agree.rebase (ag : R.Agree slotOf cnt bs b) {s : Fin 2} {i : ℕ} (hi : i < cnt s) {j : Fin 2} {m : ℕ}
    (hm : m < 2) {κ : Key Acct ℕ} (hκ : Dom j i (bs s i).holdings.lots κ) {n v cost : ℕ}
    {c : RustSpecBooks 2 Z} (hr : (bs s i).rebase j m κ n v = some (c, cost)) :
    ∃ b', b.rebase (R.country j) (R.who m) (R.key slotOf s i κ) n v = some (b', cost) ∧
      b'.holdings = b.holdings ∧ R.Agree slotOf cnt (setShard bs s i c) b' := by
  obtain ⟨r, hr0, hch, hcp, hcr⟩ := Books.rebase_eq hr
  have cv := ag.recs j s i ⟨m, hm⟩ hi
  rw [R.who_eq hm]
  have inj : ∀ k, Dom j i (bs s i).holdings.lots k → R.key slotOf s i k = R.key slotOf s i κ → k = κ :=
    fun k hk e => (key_eq ag hi hi hκ hk e).2.2
  obtain ⟨-, t2⟩ := cv.rebase hκ inj n v
  obtain ⟨r', hr', cvr⟩ := t2 r cost hr0
  obtain ⟨b', hb', hbh, hbp, hbr⟩ := Books.rebase_of hr'
  refine ⟨b', hb', hbh, ?_⟩
  have hH : ∀ s' i', (setShard bs s i c s' i').holdings = (bs s' i').holdings ∧
      (setShard bs s i c s' i').pools = (bs s' i').pools := by
    intro s' i'
    rw [setShard_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e; exact ⟨hch, hcp⟩
    · exact ⟨rfl, rfl⟩
  have hb'r : ∀ jj mm, b'.records jj mm =
      if jj = R.country j ∧ mm = R.person ⟨m, hm⟩ then r' else b.records jj mm := by
    intro jj mm
    rw [hbr]
    by_cases e1 : jj = R.country j
    · subst e1
      by_cases e2 : mm = R.person ⟨m, hm⟩
      · subst e2; simp
      · simp [e2]
    · simp [e1]
  have hcr' : ∀ jj mm, c.records jj mm = if jj = j ∧ mm = m then r else (bs s i).records jj mm := by
    intro jj mm
    rw [hcr]
    by_cases e1 : jj = j
    · subst e1
      by_cases e2 : mm = m
      · subst e2; simp
      · simp [e2]
    · simp [e1]
  refine
    { us_lot := by rw [hbp, hbh]; exact ag.us_lot
      ca_pool := by rw [hbp, hbh]; exact ag.ca_pool
      slot_inj := ?_
      shape := ?_
      sec8 := ?_
      owned := ?_
      slot_lt := ?_
      blocks := ?_
      recs := ?_ }
  · intro s1 i1 a1 n1 s2 i2 a2 n2 h1 h2 l1 l2 e
    simp only [(hH _ _).1] at l1 l2
    exact ag.slot_inj s1 i1 a1 n1 s2 i2 a2 n2 h1 h2 l1 l2 e
  · intro s1 i1 a1 n1 blk h1 f
    simp only [(hH _ _).1, (hH _ _).2] at f ⊢
    exact ag.shape s1 i1 a1 n1 blk h1 f
  · intro s1 i1 a1 n1 blk h1 f
    simp only [(hH _ _).1] at f
    exact ag.sec8 s1 i1 a1 n1 blk h1 f
  · intro s1 i1 a1 n1 blk h1 f
    simp only [(hH _ _).1] at f
    exact ag.owned s1 i1 a1 n1 blk h1 f
  · intro s1 i1 a1 n1 h1 l1
    simp only [(hH _ _).1] at l1
    rw [hbh]
    exact ag.slot_lt s1 i1 a1 n1 h1 l1
  · intro s1 i1 a1 n1 h1 l1
    simp only [(hH _ _).1] at l1 ⊢
    rw [hbh]
    exact ag.blocks s1 i1 a1 n1 h1 l1
  · intro j' s' i' m' hi'
    rw [setShard_apply, hb'r]
    by_cases e : s' = s ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      simp only [and_self, ↓reduceIte, hcr', hch]
      by_cases ej : j' = j
      · subst ej
        by_cases em : m'.val = m
        · have : m' = ⟨m, hm⟩ := Fin.ext em
          subst this
          simpa using cvr
        · have : R.person m' ≠ R.person ⟨m, hm⟩ := fun h => em (by rw [R.person_inj h])
          simp only [em, and_false, ↓reduceIte, this]
          exact ag.recs _ s' i' m' hi'
      · have : R.country j' ≠ R.country j := fun h => ej (R.country_inj h)
        simp only [ej, this, false_and, ↓reduceIte]
        exact ag.recs _ s' i' m' hi'
    · simp only [e, ↓reduceIte]
      by_cases hc : R.country j' = R.country j ∧ R.person m' = R.person ⟨m, hm⟩
      · simp only [hc, and_self, ↓reduceIte]
        intro k hk
        have ne : R.key slotOf s' i' k ≠ R.key slotOf s i κ := fun h => e (by
          obtain ⟨h1, h2, -⟩ := key_eq ag hi hi' hκ hk h
          exact ⟨h1, h2⟩)
        rw [Record.get_rebase_ne hr' _ ne]
        have hj : j' = j := R.country_inj hc.1
        subst hj
        have hmm : m' = ⟨m, hm⟩ := R.person_inj hc.2
        subst hmm
        exact ag.recs _ s' i' _ hi' k hk
      · simp only [hc, ↓reduceIte]
        exact ag.recs _ s' i' m' hi'

theorem lots_set_apply {A α : Type} [DecidableEq A] (L : A → List α) (a : A) (slot : ℕ) (x : α)
    (hs : slot < (L a).length) (a' : A) (n' : ℕ) :
    ((Function.update L a ((L a).set slot x)) a')[n']? = if a' = a ∧ n' = slot then some x else (L a')[n']? := by
  by_cases e : a' = a
  · subst e
    by_cases en : n' = slot
    · subst en; simp [hs]
    · simp [en, Ne.symm en]
  · simp [e]

theorem lots_set_len {A α : Type} [DecidableEq A] (L : A → List α) (a : A) (slot : ℕ) (x : α) (a' : A) :
    ((Function.update L a ((L a).set slot x)) a').length = (L a').length := by
  by_cases e : a' = a
  · subst e; simp
  · simp [e]

theorem lots_app_apply {A α : Type} [DecidableEq A] (L : A → List α) (a : A) (x : α) (a' : A) (n' : ℕ) :
    ((Function.update L a (L a ++ [x])) a')[n']? =
      if a' = a ∧ n' = (L a).length then some x else (L a')[n']? := by
  by_cases e : a' = a
  · subst e
    by_cases en : n' = (L a').length
    · subst en; simp
    · by_cases hl : n' < (L a').length
      · simp [en, List.getElem?_append_left hl]
      · have : (L a').length < n' := by omega
        simp [en, List.getElem?_append_right (by omega : (L a').length ≤ n'),
          List.getElem?_eq_none (by omega : (L a').length ≤ n'), show n' - (L a').length ≠ 0 by omega]
  · simp [e]

theorem lots_app_len {A α : Type} [DecidableEq A] (L : A → List α) (a : A) (x : α) (a' : A) :
    ((Function.update L a (L a ++ [x])) a').length = (L a').length + if a' = a then 1 else 0 := by
  by_cases e : a' = a
  · subst e; simp
  · simp [e]

/-- The slot function after a purchase into slot `n` of account `a` of shard `i` of sleeve `s`, which
stands for the household slot `v`. -/
def extendSlot (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (s : Fin 2) (i : ℕ) (a : Acct) (n v : ℕ) :
    Fin 2 → ℕ → Acct → ℕ → ℕ :=
  fun s' i' a' n' => if s' = s ∧ i' = i ∧ a' = a ∧ n' = n then v else slotOf s' i' a' n'

/-- **A pass of a block to the other owner is the same pass in the household**, of the household's
slot for it: the household reads the shards after it, and its cash is as it was. -/
theorem Agree.pass (ag : R.Agree slotOf cnt bs b) {s : Fin 2} {i : ℕ} (hi : i < cnt s) {a : Acct}
    {slot d heir : ℕ} (hd : d < 2) (hh : heir < 2) (hne : heir ≠ d) (o : Ownership ℕ)
    (ho : o.owners = [(heir, 1)]) {held : Block ℕ ℕ}
    (found : ((bs s i).holdings.lots a)[slot]? = some (some held)) :
    (b.pass R.taxable (slotOf s i a slot) (R.who d) (Ownership.sole (R.who heir)) (fun _ => none)).1.holdings.cash
        = b.holdings.cash ∧
      R.Agree slotOf cnt (setShard bs s i ((bs s i).pass a slot d o (fun _ => none)).1)
        (b.pass R.taxable (slotOf s i a slot) (R.who d) (Ownership.sole (R.who heir)) (fun _ => none)).1 := by
  have hlt : slot < ((bs s i).holdings.lots a).length := (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨y, hy, hysec, hyM⟩ : ∃ y, (b.holdings.lots R.taxable)[slotOf s i a slot]? = some (some y) ∧
      y.security = R.secOf s held.security ∧ Ownership.MapsTo R.who y.owners held.owners := by
    have := ag.blocks s i a slot hi hlt
    rw [found] at this
    obtain ⟨y, hy, h1, h2⟩ := this
    exact ⟨y, hy, h1, h2⟩
  have hf : ∀ m m', m < 2 → m' < 2 → R.who m = R.who m' → m = m' := fun m m' hm hm' h => R.who_inj hm hm' h
  have hsmall := ag.owned s i a slot held hi found
  have wd : y.owners.weightOf (R.who d) = held.owners.weightOf d := hyM.weightOf hf hsmall hd
  have hwne : R.who heir ≠ R.who d := fun h => hne (R.who_inj hh hd h)
  obtain ⟨-, -, -, -, hhl⟩ := Books.pass_frame_gen b R.taxable (slotOf s i a slot) (R.who d)
    (Ownership.sole (R.who heir)) (fun _ => none) y hy
  obtain ⟨hhc, hhw, -, hhp, -⟩ := Books.pass_frame_gen b R.taxable (slotOf s i a slot) (R.who d)
    (Ownership.sole (R.who heir)) (fun _ => none) y hy
  obtain ⟨-, hcw, -, hcp, hcl⟩ := Books.pass_frame_gen (bs s i) a slot d o (fun _ => none) held found
  refine ⟨hhc, ?_⟩
  set c := ((bs s i).pass a slot d o (fun _ => none)).1 with hc
  set b' := (b.pass R.taxable (slotOf s i a slot) (R.who d) (Ownership.sole (R.who heir))
    (fun _ => none)).1 with hb'
  have hsh := ag.shape s i a slot held hi found
  have hs8 := ag.sec8 s i a slot held hi found
  have hkey : ∀ j : Fin 2, b.keyOf R.taxable (slotOf s i a slot) y.security (R.country j) =
      R.key slotOf s i ((bs s i).keyOf a slot held.security j) ∧
      Dom j i (bs s i).holdings.lots ((bs s i).keyOf a slot held.security j) := by
    intro j
    fin_cases j
    · simp [Books.keyOf, Key.of, R.country_zero, ag.us_lot, hsh.1, key, Dom, hlt]
    · simp [Books.keyOf, Key.of, R.country_one, ag.ca_pool, hsh.2, key, Dom, hysec, hs8]
  have hlen : ∀ s' i' a', (((setShard bs s i c) s' i').holdings.lots a').length =
      ((bs s' i').holdings.lots a').length := by
    intro s' i' a'
    rw [setShard_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rw [hcl, lots_set_len]
    · rfl
  have hL : ∀ s' i' a' n', (((setShard bs s i c) s' i').holdings.lots a')[n']? =
      if s' = s ∧ i' = i ∧ a' = a ∧ n' = slot then some (some (held.pass d o))
      else ((bs s' i').holdings.lots a')[n']? := by
    intro s' i' a' n'
    rw [setShard_apply]
    by_cases e : s' = s ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      simp only [and_self, ↓reduceIte, hcl, true_and]
      rw [lots_set_apply _ a slot _ hlt]
    · have e' : ¬(s' = s ∧ i' = i ∧ a' = a ∧ n' = slot) := fun h => e ⟨h.1, h.2.1⟩
      simp only [e, e', ↓reduceIte]
  have hP : ∀ s' i', (setShard bs s i c s' i').pools = (bs s' i').pools ∧
      (setShard bs s i c s' i').holdings.wrapper = (bs s' i').holdings.wrapper := by
    intro s' i'
    rw [setShard_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e; exact ⟨hcp, hcw⟩
    · exact ⟨rfl, rfl⟩
  have hhlen : slotOf s i a slot < (b.holdings.lots R.taxable).length := (List.getElem?_eq_some_iff.mp hy).1
  have hhL : ∀ n', (b'.holdings.lots R.taxable)[n']? =
      if n' = slotOf s i a slot then some (some (y.pass (R.who d) (Ownership.sole (R.who heir))))
      else (b.holdings.lots R.taxable)[n']? := by
    intro n'
    rw [hhl, lots_set_apply _ R.taxable _ _ hhlen]
    simp
  have hcrec : ∀ (j' : Fin 2) mm, c.records j' mm =
      if mm = heir then (passRec ((bs s i).records j' d) ((bs s i).records j' heir)
        ((bs s i).keyOf a slot held.security j') (held.owners.weightOf d)).2
      else if mm = d then (passRec ((bs s i).records j' d) ((bs s i).records j' heir)
        ((bs s i).keyOf a slot held.security j') (held.owners.weightOf d)).1
      else (bs s i).records j' mm := fun j' mm =>
    Books.pass_records_sole (bs s i) a slot d heir o ho hne held found j' mm
  have hhrec : ∀ (j' : Fin 2) (m' : Fin 2), b'.records (R.country j') (R.person m') =
      if m'.val = heir then (passRec (b.records (R.country j') (R.who d)) (b.records (R.country j') (R.who heir))
        (R.key slotOf s i ((bs s i).keyOf a slot held.security j')) (held.owners.weightOf d)).2
      else if m'.val = d then (passRec (b.records (R.country j') (R.who d)) (b.records (R.country j') (R.who heir))
        (R.key slotOf s i ((bs s i).keyOf a slot held.security j')) (held.owners.weightOf d)).1
      else b.records (R.country j') (R.person m') := by
    intro j' m'
    have := Books.pass_records_sole b R.taxable (slotOf s i a slot) (R.who d) (R.who heir)
      (Ownership.sole (R.who heir)) rfl hwne y hy (R.country j') (R.person m')
    rw [(hkey j').1, wd] at this
    rw [hb']
    rw [this]
    have e1 : R.person m' = R.who heir ↔ m'.val = heir := by
      rw [R.who_eq hh]
      constructor
      · intro h; have := R.person_inj h; simpa using congrArg Fin.val this
      · intro h; congr 1; exact Fin.ext h
    have e2 : R.person m' = R.who d ↔ m'.val = d := by
      rw [R.who_eq hd]
      constructor
      · intro h; have := R.person_inj h; simpa using congrArg Fin.val this
      · intro h; congr 1; exact Fin.ext h
    simp only [e1, e2]
  have inj1 : ∀ j' : Fin 2, ∀ k, Dom j' i (bs s i).holdings.lots k →
      R.key slotOf s i k = R.key slotOf s i ((bs s i).keyOf a slot held.security j') →
      k = (bs s i).keyOf a slot held.security j' :=
    fun j' k hk e => (key_eq ag hi hi (hkey j').2 hk e).2.2
  refine
    { us_lot := by rw [hhp, hhw]; exact ag.us_lot
      ca_pool := by rw [hhp, hhw]; exact ag.ca_pool
      slot_inj := ?_
      shape := ?_
      sec8 := ?_
      owned := ?_
      slot_lt := ?_
      blocks := ?_
      recs := ?_ }
  · intro s1 i1 a1 n1 s2 i2 a2 n2 h1 h2 l1 l2 e
    simp only [hlen] at l1 l2
    exact ag.slot_inj s1 i1 a1 n1 s2 i2 a2 n2 h1 h2 l1 l2 e
  · intro s1 i1 a1 n1 blk h1 f
    rw [hL] at f
    rw [(hP _ _).1, (hP _ _).2]
    split_ifs at f with e
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ag.shape s1 i1 a1 n1 held h1 found
    · exact ag.shape s1 i1 a1 n1 blk h1 f
  · intro s1 i1 a1 n1 blk h1 f
    rw [hL] at f
    split_ifs at f with e
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      simp only [Option.some.injEq] at f
      subst f
      exact ag.sec8 _ _ _ _ held h1 found
    · exact ag.sec8 s1 i1 a1 n1 blk h1 f
  · intro s1 i1 a1 n1 blk h1 f
    rw [hL] at f
    split_ifs at f with e
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      simp only [Option.some.injEq] at f
      subst f
      exact Ownership.small_passShares (ag.owned _ _ _ _ held hi found) hh ho
    · exact ag.owned s1 i1 a1 n1 blk h1 f
  · intro s1 i1 a1 n1 h1 l1
    simp only [hlen] at l1
    have : (b'.holdings.lots R.taxable).length = (b.holdings.lots R.taxable).length := by
      rw [hhl, lots_set_len]
    rw [this]
    exact ag.slot_lt s1 i1 a1 n1 h1 l1
  · intro s1 i1 a1 n1 h1 l1
    simp only [hlen] at l1
    rw [hL, hhL]
    by_cases e : s1 = s ∧ i1 = i ∧ a1 = a ∧ n1 = slot
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      simp only [and_self, ↓reduceIte]
      refine ⟨_, rfl, by simp [Block.pass, hysec], ?_⟩
      exact hyM.passShares hf hsmall hd hh ho (so' := Ownership.sole (R.who heir)) rfl
    · have ne : slotOf s1 i1 a1 n1 ≠ slotOf s i a slot := fun h => e (by
        obtain ⟨h1', h2', h3', h4'⟩ := ag.slot_inj s1 i1 a1 n1 s i a slot h1 hi l1 hlt h
        exact ⟨h1', h2', h3', h4'⟩)
      simp only [e, ne, ↓reduceIte]
      exact ag.blocks s1 i1 a1 n1 h1 l1
  · intro j' s' i' m' hi'
    rw [hhrec]
    by_cases e : s' = s ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      rw [setShard_apply]
      simp only [and_self, ↓reduceIte]
      have hD : Dom j' i' c.holdings.lots = Dom j' i' (bs s' i').holdings.lots :=
        Dom_congr (fun a'' => by rw [hcl, lots_set_len])
      rw [hcrec, hD]
      have cd := ag.recs j' s' i' ⟨d, hd⟩ hi'
      have ch := ag.recs j' s' i' ⟨heir, hh⟩ hi'
      rw [← R.who_eq hd] at cd
      rw [← R.who_eq hh] at ch
      obtain ⟨c1, c2⟩ := Record.Cov.of_passRec cd ch (hkey j').2 (inj1 j') (held.owners.weightOf d)
      rw [← (hkey j').1] at c1 c2 ⊢
      split_ifs with h1 h2
      · exact c2
      · exact c1
      · exact ag.recs j' s' i' m' hi'
    · rw [setShard_apply]
      simp only [e, ↓reduceIte]
      have far : ∀ k, Dom j' i' (bs s' i').holdings.lots k →
          R.key slotOf s' i' k ≠ R.key slotOf s i ((bs s i).keyOf a slot held.security j') := fun k hk h =>
        e (by obtain ⟨h1, h2, -⟩ := key_eq ag hi hi' (hkey j').2 hk h; exact ⟨h1, h2⟩)
      split_ifs with h1 h2
      · have hm' : m' = ⟨heir, hh⟩ := Fin.ext h1
        subst hm'
        intro k hk
        rw [(Record.passRec_far _ _ _ _ _ (far k hk)).2, R.who_eq hh]
        exact ag.recs j' s' i' _ hi' k hk
      · have hm' : m' = ⟨d, hd⟩ := Fin.ext h2
        subst hm'
        intro k hk
        rw [(Record.passRec_far _ _ _ _ _ (far k hk)).1, R.who_eq hd]
        exact ag.recs j' s' i' _ hi' k hk
      · exact ag.recs j' s' i' m' hi'

/-- Nothing about the shards' lots, wrappers, pools or records changes, and none of the household's:
the household still reads them. -/
theorem Agree.congr (ag : R.Agree slotOf cnt bs b) {bs' : Fin 2 → ℕ → RustSpecBooks 2 Z}
    {b' : Books J P (Fin N) Sec W}
    (hl : ∀ s i, i < cnt s → (bs' s i).holdings.lots = (bs s i).holdings.lots)
    (hw : ∀ s i, i < cnt s → (bs' s i).holdings.wrapper = (bs s i).holdings.wrapper)
    (hp : ∀ s i, i < cnt s → (bs' s i).pools = (bs s i).pools)
    (hr : ∀ s i, i < cnt s → (bs' s i).records = (bs s i).records)
    (hbl : b'.holdings.lots = b.holdings.lots) (hbw : b'.holdings.wrapper = b.holdings.wrapper)
    (hbp : b'.pools = b.pools) (hbr : b'.records = b.records) : R.Agree slotOf cnt bs' b' where
  us_lot := by rw [hbp, hbw]; exact ag.us_lot
  ca_pool := by rw [hbp, hbw]; exact ag.ca_pool
  slot_inj := by
    intro s i a n s' i' a' n' h1 h2 l1 l2 e
    rw [hl s i h1] at l1
    rw [hl s' i' h2] at l2
    exact ag.slot_inj s i a n s' i' a' n' h1 h2 l1 l2 e
  shape := by
    intro s i a n blk h1 f
    rw [hl s i h1] at f
    rw [hp s i h1, hw s i h1]
    exact ag.shape s i a n blk h1 f
  sec8 := by
    intro s i a n blk h1 f
    rw [hl s i h1] at f
    exact ag.sec8 s i a n blk h1 f
  owned := by
    intro s i a n blk h1 f
    rw [hl s i h1] at f
    exact ag.owned s i a n blk h1 f
  slot_lt := by
    intro s i a n h1 l1
    rw [hl s i h1] at l1
    rw [hbl]
    exact ag.slot_lt s i a n h1 l1
  blocks := by
    intro s i a n h1 l1
    rw [hl s i h1] at l1 ⊢
    rw [hbl]
    exact ag.blocks s i a n h1 l1
  recs := by
    intro j s i m h1
    rw [hl s i h1, hr s i h1, hbr]
    exact ag.recs j s i m h1

/-- **The shards agree with books that keep what they read**: the taxable account's blocks, the
wrappers, the pooling and the records under every key that is not another account's lot. -/
theorem Agree.frame (ag : R.Agree slotOf cnt bs b) {b' : Books J P (Fin N) Sec W}
    (hbl : b'.holdings.lots R.taxable = b.holdings.lots R.taxable)
    (hbw : b'.holdings.wrapper = b.holdings.wrapper) (hbp : b'.pools = b.pools)
    (hbr : ∀ (c : J) (m : P) (k : Key (Fin N) Sec), (∀ a n, k = .lot a n → a = R.taxable) →
      (b'.records c m).get k = (b.records c m).get k) : R.Agree slotOf cnt bs b' where
  us_lot := by rw [hbp, hbw]; exact ag.us_lot
  ca_pool := by rw [hbp, hbw]; exact ag.ca_pool
  slot_inj := ag.slot_inj
  shape := ag.shape
  sec8 := ag.sec8
  owned := ag.owned
  slot_lt := by
    intro s i a n h1 l1
    rw [hbl]
    exact ag.slot_lt s i a n h1 l1
  blocks := by
    intro s i a n h1 l1
    rw [hbl]
    exact ag.blocks s i a n h1 l1
  recs := by
    intro j s i m h1 k hk
    rw [ag.recs j s i m h1 k hk, hbr]
    intro a n e
    cases k with
    | lot a' n' => simp only [Reading.key, Key.lot.injEq] at e; exact e.1.symm
    | pool p => simp [Reading.key] at e

theorem pass_none_gen {J P A S W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq A] [DecidableEq S]
    [Fintype A] (b : Books J P A S W) (a : A) (slot : ℕ) (d : P) (o : Ownership P)
    (v : J → Option Valued) (none : ∀ held, (b.holdings.lots a)[slot]? ≠ some (some held)) :
    b.pass a slot d o v = (b, 0) := by
  unfold Books.pass
  split
  · rename_i held found; exact absurd found (none held)
  · rfl

/-- An entry of a lot-keyed record is of an opened slot. -/
theorem lot_opened (b : RustSpecBooks 2 Z) (j : Fin 2) (m : ℕ) (a : Acct) (n : ℕ) (lot : Lot)
    (h : (b.records j m).get (.lot a n) = some lot) :
    n < (b.holdings.lots a).length := by
  obtain ⟨a', s', blk, hf, hk, -⟩ := entry_block b j m _ lot h
  have : (b.holdings.lots a')[s']? = some (some blk) := hf
  unfold Key.of at hk
  split at hk
  · cases hk
  · simp only [Key.lot.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact (List.getElem?_eq_some_iff.mp hf).1

omit [DecidableEq P] in
theorem Block.less_some {held blk : Block ℕ ℕ} {shares : ℕ} (h : held.less shares = some blk) :
    ∃ o2, held.owners.less shares = some o2 ∧ blk = { held with owners := o2 } := by
  unfold Block.less at h
  cases e : held.owners.less shares with
  | none => simp [e] at h
  | some o2 => simp only [e, Option.map_some, Option.some.injEq] at h; exact ⟨o2, rfl, h.symm⟩

variable [DecidableEq J] in
/-- The household's proceeds, country by country, for a shard sale's. -/
def proceeds {α : Type} (pr : Fin 2 → α) : J → α :=
  fun j => if j = R.canada then pr 1 else pr 0

omit [DecidableEq P] [DecidableEq Sec] in
variable [DecidableEq J] in
theorem proceeds_country {α : Type} (pr : Fin 2 → α) (j : Fin 2) : R.proceeds pr (R.country j) = pr j := by
  fin_cases j
  · simp [proceeds, country, R.us_ne_canada]
  · simp [proceeds, country]

/-- The household's keys, for the block a shard operation names. -/
theorem Agree.keys (ag : R.Agree slotOf cnt bs b) {s : Fin 2} {i : ℕ} (hi : i < cnt s) {a : Acct} {slot : ℕ}
    {held : Block ℕ ℕ} (found : ((bs s i).holdings.lots a)[slot]? = some (some held)) {y : Block P Sec}
    (hysec : y.security = R.secOf s held.security) (j : Fin 2) :
    b.keyOf R.taxable (slotOf s i a slot) y.security (R.country j) =
      R.key slotOf s i ((bs s i).keyOf a slot held.security j) ∧
      Dom j i (bs s i).holdings.lots ((bs s i).keyOf a slot held.security j) := by
  have hlt : slot < ((bs s i).holdings.lots a).length := (List.getElem?_eq_some_iff.mp found).1
  have hsh := ag.shape s i a slot held hi found
  have hs8 := ag.sec8 s i a slot held hi found
  fin_cases j
  · simp [Books.keyOf, Key.of, R.country_zero, ag.us_lot, hsh.1, key, Dom, hlt]
  · simp [Books.keyOf, Key.of, R.country_one, ag.ca_pool, hsh.2, key, Dom, hysec, hs8]

variable [DecidableEq J] in
/-- **A sale of a block of a shard is the sale of the household's slot for it**, in the taxable account,
of the same shares, for the same cash and the proceeds country by country. Each owner realizes in each
country in the household exactly what they realized in the shard (the gain and what left their record).
The cash: a shard's sale deposits what it paid into the shard's own account `a` (the shard books keep
no cash but this, and sweep it out with a `withdraw`), and the household's sale deposits the same
into the taxable account; `Agree` does not read cash. -/
theorem Agree.sell (ag : R.Agree slotOf cnt bs b) {s : Fin 2} {i : ℕ} (hi : i < cnt s) {a : Acct}
    {slot shares paid : ℕ} {pr : Fin 2 → ℕ → ℕ} {c : RustSpecBooks 2 Z} {ch : Fin 2 → ℕ → Change}
    (hst : (bs s i).step (.sell a slot shares paid pr) = some (c, ch)) :
    ∃ (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
      b.step (.sell R.taxable (slotOf s i a slot) shares paid (R.proceeds pr)) = some (b', k') ∧
      R.Agree slotOf cnt (setShard bs s i c) b' ∧
      c.holdings.cash = Function.update (bs s i).holdings.cash a ((bs s i).holdings.cash a + paid) ∧
      b'.holdings.cash = Function.update b.holdings.cash R.taxable (b.holdings.cash R.taxable + paid) ∧
      (∀ (j : Fin 2) d, d < 2 → k' (R.country j) (R.who d) = ch j d) ∧
      b'.holdings.holding = b.holdings.holding ∧ c.holdings.holding = (bs s i).holdings.holding := by
  have hst' : (bs s i).sell a slot shares paid pr = some (c, ch) := hst
  obtain ⟨held, pos, found, enough, hcl, hcc, hcw, hch, hcp, hcrec, hcchg⟩ := Books.sell_inv hst'
  have hlt : slot < ((bs s i).holdings.lots a).length := (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨y, hy, hysec, hyM⟩ : ∃ y, (b.holdings.lots R.taxable)[slotOf s i a slot]? = some (some y) ∧
      y.security = R.secOf s held.security ∧ Ownership.MapsTo R.who y.owners held.owners := by
    have := ag.blocks s i a slot hi hlt
    rw [found] at this
    obtain ⟨y, hy, h1, h2⟩ := this
    exact ⟨y, hy, h1, h2⟩
  have hf : ∀ m m', m < 2 → m' < 2 → R.who m = R.who m' → m = m' := fun m m' hm hm' h => R.who_inj hm hm' h
  have hsmall := ag.owned s i a slot held hi found
  have enough' : shares ≤ y.shares := by
    show shares ≤ y.owners.total
    rw [hyM.total]; exact enough
  obtain ⟨b', k', hb'⟩ := Books.sell_of b R.taxable (slotOf s i a slot) shares paid (R.proceeds pr) y hy pos enough'
  obtain ⟨y2, pos2, hy2, -, hbl, hbc, hbw, hbh, hbp, hbrec, hbchg⟩ := Books.sell_inv hb'
  rw [hy] at hy2
  have e2 : y = y2 := Option.some.inj (Option.some.inj hy2)
  subst e2
  have tM : Ownership.MapsTo R.who (y.taken shares pos2).owners (held.taken shares pos).owners :=
    hyM.apportion shares pos
  have tsmall : ∀ e ∈ (held.taken shares pos).owners.owners, e.1 < 2 := Ownership.small_divide hsmall shares
  have hw : ∀ m : Fin 2, (y.taken shares pos2).owners.weightOf (R.person m) =
      (held.taken shares pos).owners.weightOf m.val := fun m => by
    have := tM.weightOf hf tsmall m.2
    rwa [R.who_eq m.2] at this
  have hpart : ∀ (m : Fin 2) (n : ℕ), (y.taken shares pos2).owners.partOf n (R.person m) =
      (held.taken shares pos).owners.partOf n m.val := fun m n => by
    have := tM.partOf hf tsmall n m.2
    rwa [R.who_eq m.2] at this
  have hk := fun j => ag.keys hi found hysec j
  have inj1 : ∀ j' : Fin 2, ∀ k, Dom j' i (bs s i).holdings.lots k →
      R.key slotOf s i k = R.key slotOf s i ((bs s i).keyOf a slot held.security j') →
      k = (bs s i).keyOf a slot held.security j' :=
    fun j' k hk' e => (key_eq ag hi hi (hk j').2 hk' e).2.2
  have hbrec' : ∀ (j' : Fin 2) mm, b'.records (R.country j') mm =
      (((b.records (R.country j') mm).take (R.key slotOf s i ((bs s i).keyOf a slot held.security j'))
        ((y.taken shares pos2).owners.weightOf mm)).getD (b.records (R.country j') mm, 0)).1 := by
    intro j' mm
    rw [hbrec, (hk j').1]
  refine ⟨b', k', hb', ?_, hcc, hbc, ?_, hbh, hch⟩
  swap
  · intro j d hd
    have h1 := hbchg (R.country j) (R.who d)
    have w1 := hw ⟨d, hd⟩
    have p1 : (y.taken shares pos2).owners.partOf paid (R.person ⟨d, hd⟩) =
        (held.taken shares pos).owners.partOf paid d := hpart ⟨d, hd⟩ paid
    rw [R.who_eq hd] at h1 ⊢
    rw [h1, hcchg j d, R.proceeds_country]
    simp only [sellChange]
    rw [(hk j).1, w1, p1]
    have cv := Record.Cov.leave (ag.recs j s i ⟨d, hd⟩ hi) (κ := (bs s i).keyOf a slot held.security j)
      (hk j).2 (inj1 j) ((held.taken shares pos).owners.weightOf d)
    rw [← cv.2]
  have hlen : ∀ s' i' a', (((setShard bs s i c) s' i').holdings.lots a').length =
      ((bs s' i').holdings.lots a').length := by
    intro s' i' a'
    rw [setShard_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rw [hcl, lots_set_len]
    · rfl
  have hL : ∀ s' i' a' n', (((setShard bs s i c) s' i').holdings.lots a')[n']? =
      if s' = s ∧ i' = i ∧ a' = a ∧ n' = slot then some (held.less shares)
      else ((bs s' i').holdings.lots a')[n']? := by
    intro s' i' a' n'
    rw [setShard_apply]
    by_cases e : s' = s ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      simp only [and_self, ↓reduceIte, hcl, true_and]
      rw [lots_set_apply _ a slot _ hlt]
    · have e' : ¬(s' = s ∧ i' = i ∧ a' = a ∧ n' = slot) := fun h => e ⟨h.1, h.2.1⟩
      simp only [e, e', ↓reduceIte]
  have hP : ∀ s' i', (setShard bs s i c s' i').pools = (bs s' i').pools ∧
      (setShard bs s i c s' i').holdings.wrapper = (bs s' i').holdings.wrapper := by
    intro s' i'
    rw [setShard_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e; exact ⟨hcp, hcw⟩
    · exact ⟨rfl, rfl⟩
  have hhlen : slotOf s i a slot < (b.holdings.lots R.taxable).length := (List.getElem?_eq_some_iff.mp hy).1
  have hhL : ∀ n', (b'.holdings.lots R.taxable)[n']? =
      if n' = slotOf s i a slot then some (y.less shares)
      else (b.holdings.lots R.taxable)[n']? := by
    intro n'
    rw [hbl, lots_set_apply _ R.taxable _ _ hhlen]
    simp
  have hlessM := hyM.less shares
  -- the block left of the sold one
  have hless_none : held.less shares = none → y.less shares = none := by
    intro h
    have h1 : held.owners.less shares = none := by
      unfold Block.less at h
      cases e : held.owners.less shares with
      | none => rfl
      | some _ => simp [e] at h
    rw [h1] at hlessM
    unfold Block.less
    cases e : y.owners.less shares with
    | none => rfl
    | some _ => rw [e] at hlessM; exact hlessM.elim
  have hless_some : ∀ blk, held.less shares = some blk → ∃ y2, y.less shares = some y2 ∧
      y2.security = R.secOf s blk.security ∧ Ownership.MapsTo R.who y2.owners blk.owners := by
    intro blk h
    obtain ⟨o2, ho2, rfl⟩ := Block.less_some h
    rw [ho2] at hlessM
    cases e : y.owners.less shares with
    | none => rw [e] at hlessM; exact hlessM.elim
    | some o2' =>
      rw [e] at hlessM
      exact ⟨{ y with owners := o2' }, by simp [Block.less, e], hysec, hlessM⟩
  have hbrec'' : ∀ (j' : Fin 2) mm, b'.records (R.country j') mm =
      (((b.records (R.country j') mm).take (R.key slotOf s i ((bs s i).keyOf a slot held.security j'))
        ((y.taken shares pos2).owners.weightOf mm)).getD (b.records (R.country j') mm, 0)).1 := by
    intro j' mm
    rw [hbrec, (hk j').1]
  refine
    { us_lot := by rw [hbp, hbw]; exact ag.us_lot
      ca_pool := by rw [hbp, hbw]; exact ag.ca_pool
      slot_inj := ?_
      shape := ?_
      sec8 := ?_
      owned := ?_
      slot_lt := ?_
      blocks := ?_
      recs := ?_ }
  · intro s1 i1 a1 n1 s2 i2 a2 n2 h1 h2 l1 l2 e
    simp only [hlen] at l1 l2
    exact ag.slot_inj s1 i1 a1 n1 s2 i2 a2 n2 h1 h2 l1 l2 e
  · intro s1 i1 a1 n1 blk h1 f
    rw [hL] at f
    rw [(hP _ _).1, (hP _ _).2]
    split_ifs at f with e
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ag.shape s1 i1 a1 n1 held h1 found
    · exact ag.shape s1 i1 a1 n1 blk h1 f
  · intro s1 i1 a1 n1 blk h1 f
    rw [hL] at f
    split_ifs at f with e
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨o2, -, rfl⟩ := Block.less_some (Option.some.inj f)
      exact ag.sec8 _ _ _ _ held h1 found
    · exact ag.sec8 s1 i1 a1 n1 blk h1 f
  · intro s1 i1 a1 n1 blk h1 f
    rw [hL] at f
    split_ifs at f with e
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨o2, ho2, rfl⟩ := Block.less_some (Option.some.inj f)
      exact Ownership.small_less (ag.owned _ _ _ _ held hi found) ho2
    · exact ag.owned s1 i1 a1 n1 blk h1 f
  · intro s1 i1 a1 n1 h1 l1
    simp only [hlen] at l1
    have : (b'.holdings.lots R.taxable).length = (b.holdings.lots R.taxable).length := by
      rw [hbl, lots_set_len]
    rw [this]
    exact ag.slot_lt s1 i1 a1 n1 h1 l1
  · intro s1 i1 a1 n1 h1 l1
    simp only [hlen] at l1
    rw [hL, hhL]
    by_cases e : s1 = s ∧ i1 = i ∧ a1 = a ∧ n1 = slot
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      simp only [and_self, ↓reduceIte]
      cases hl : held.less shares with
      | none => rw [hless_none hl]; intro y' h; cases h
      | some blk =>
        obtain ⟨y2, hy2', h1', h2'⟩ := hless_some blk hl
        rw [hy2']
        exact ⟨y2, rfl, h1', h2'⟩
    · have ne : slotOf s1 i1 a1 n1 ≠ slotOf s i a slot := fun h => e (by
        obtain ⟨h1', h2', h3', h4'⟩ := ag.slot_inj s1 i1 a1 n1 s i a slot h1 hi l1 hlt h
        exact ⟨h1', h2', h3', h4'⟩)
      simp only [e, ne, ↓reduceIte]
      exact ag.blocks s1 i1 a1 n1 h1 l1
  · intro j' s' i' m' hi'
    rw [hbrec'']
    have hwm : (y.taken shares pos2).owners.weightOf (R.person m') =
        (held.taken shares pos).owners.weightOf m'.val := hw m'
    by_cases e : s' = s ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      rw [setShard_apply]
      simp only [and_self, ↓reduceIte]
      have hD : Dom j' i' c.holdings.lots = Dom j' i' (bs s' i').holdings.lots :=
        Dom_congr (fun a'' => by rw [hcl, lots_set_len])
      rw [hcrec, hD, hwm]
      exact (Record.Cov.leave (ag.recs j' s' i' m' hi') (hk j').2 (inj1 j') _).1
    · rw [setShard_apply]
      simp only [e, ↓reduceIte]
      have far : ∀ k, Dom j' i' (bs s' i').holdings.lots k →
          R.key slotOf s' i' k ≠ R.key slotOf s i ((bs s i).keyOf a slot held.security j') := fun k hk' h =>
        e (by obtain ⟨h1, h2, -⟩ := key_eq ag hi hi' (hk j').2 hk' h; exact ⟨h1, h2⟩)
      exact (ag.recs j' s' i' m' hi').leave_far far _

variable [DecidableEq J] in
/-- **Every operation of the death's scripts is the same operation on the household**, with its keys
renamed: the household runs a script that reads the shards after it, moves none of its cash, and
realizes in Canada on each owner what the shard realized there. -/
theorem Agree.step (ag : R.Agree slotOf cnt bs b) {s : Fin 2} {i : ℕ} (hi : i < cnt s)
    {op : Books.Op (Fin 2) ℕ Acct ℕ} (hk : Kind i op) {c : RustSpecBooks 2 Z} {ch : Fin 2 → ℕ → Change}
    (hst : (bs s i).step op = some (c, ch)) :
    ∃ (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
      b.run e' = some (b', k') ∧ R.Agree slotOf cnt (setShard bs s i c) b' ∧
        b'.holdings.cash = b.holdings.cash ∧ ∀ d, d < 2 → (k' R.canada (R.who d)).gain = (ch 1 d).gain := by
  cases op with
  | deposit _ _ => exact hk.elim
  | withdraw _ _ => exact hk.elim
  | transfer _ _ _ => exact hk.elim
  | acquire _ _ _ _ _ _ => exact hk.elim
  | sell _ _ _ _ _ => exact hk.elim
  | split _ _ _ => exact hk.elim
  | defer _ _ _ _ _ => exact hk.elim
  | hold _ _ _ => exact hk.elim
  | deny _ _ _ => exact hk.elim
  | pass a slot d h v =>
    obtain ⟨heir, hd, hh, hne, rfl, rfl⟩ := hk
    simp only [Books.step, Option.some.injEq] at hst
    have hc : c = ((bs s i).pass a slot d (sole heir) (fun _ => none)).1 := (congrArg Prod.fst hst).symm
    have hch : ch = ((bs s i).pass a slot d (sole heir) (fun _ => none)).2 := (congrArg Prod.snd hst).symm
    by_cases hex : ∃ held, ((bs s i).holdings.lots a)[slot]? = some (some held)
    · obtain ⟨held, hf⟩ := hex
      obtain ⟨hcash, ag'⟩ := ag.pass hi hd hh hne (sole heir) rfl hf
      refine ⟨[.pass R.taxable (slotOf s i a slot) (R.who d) (Ownership.sole (R.who heir)) (fun _ => none)],
        (b.pass R.taxable (slotOf s i a slot) (R.who d) (Ownership.sole (R.who heir)) (fun _ => none)).1,
        (b.pass R.taxable (slotOf s i a slot) (R.who d) (Ownership.sole (R.who heir)) (fun _ => none)).2,
        ?_, by rw [hc]; exact ag', hcash, fun d' _ => ?_⟩
      · simp [Books.run, Books.step, change_add_zero]
      · rw [hch, Books.pass_gain_zero_gen, Books.pass_gain_zero_gen]
    · have hnone : ∀ held, ((bs s i).holdings.lots a)[slot]? ≠ some (some held) := fun held h => hex ⟨held, h⟩
      rw [pass_none_gen _ _ _ _ _ _ hnone] at hc hch
      subst hc hch
      refine ⟨[], b, 0, rfl, ?_, rfl, fun d _ => rfl⟩
      simpa [setShard] using ag
  | deemSale j m key q v =>
    cases key with
    | lot a n => exact hk.elim
    | pool p =>
      obtain ⟨hj, hm, hp⟩ := hk
      simp only [Books.step, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hst
      obtain ⟨c0, cost, hr, rfl, rfl⟩ := hst
      subst hj
      obtain ⟨b', hb', hbh, ag'⟩ := ag.rebase hi hm (κ := .pool p) ⟨rfl, hp⟩ hr
      refine ⟨[.deemSale (R.country 1) (R.who m) (R.key slotOf s i (.pool p)) q v], b',
        Books.only (R.country 1) (R.who m) { gain := (v : ℤ) - cost } + 0, ?_, ag', by rw [hbh], fun d hd => ?_⟩
      · simp [Books.run, Books.step, hb']
      · have : R.who d = R.who m ↔ d = m := ⟨fun h => R.who_inj hd hm h, fun h => by rw [h]⟩
        rw [change_add_zero]
        simp [Books.gain_only, R.country_one, this]
  | stepUp j m key q v =>
    cases key with
    | pool p => exact hk.elim
    | lot a n =>
      obtain ⟨hj, hm⟩ := hk
      simp only [Books.step, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hst
      obtain ⟨c0, cost, hr, rfl, rfl⟩ := hst
      subst hj
      obtain ⟨r0, hr0, -, -, -⟩ := Books.rebase_eq hr
      obtain ⟨held, hg⟩ := Record.rebase_get hr0
      have hopen := lot_opened (bs s i) 0 m a n held hg
      obtain ⟨b', hb', hbh, ag'⟩ := ag.rebase hi hm (κ := .lot a n) ⟨rfl, hopen⟩ hr
      refine ⟨[.stepUp (R.country 0) (R.who m) (R.key slotOf s i (.lot a n)) q v], b',
        Books.only (R.country 0) (R.who m) { stepped := (v : ℤ) - cost } + 0, ?_, ag', by rw [hbh], fun d hd => ?_⟩
      · simp [Books.run, Books.step, hb']
      · rw [change_add_zero]
        have : R.canada ≠ R.country 0 := by rw [R.country_zero]; exact Ne.symm R.us_ne_canada
        simp [Books.gain_only, this]
  | retitle h =>
    obtain ⟨h0, a, heir, hh, rfl⟩ := hk
    simp only [Books.step, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    refine ⟨[.retitle (Function.update b.holdings.holding R.taxable
      (Holding.inCommon (Ownership.sole (R.who heir))))],
      b.retitle (Function.update b.holdings.holding R.taxable
        (Holding.inCommon (Ownership.sole (R.who heir)))), 0 + 0, ?_, ?_, rfl, fun d _ => by simp⟩
    · simp [Books.run, Books.step]
    · refine ag.congr ?_ ?_ ?_ ?_ rfl rfl rfl rfl
      · intro s' i' _; rw [setShard_apply]; split_ifs with e
        · obtain ⟨rfl, rfl⟩ := e; rfl
        · rfl
      · intro s' i' _; rw [setShard_apply]; split_ifs with e
        · obtain ⟨rfl, rfl⟩ := e; rfl
        · rfl
      · intro s' i' _; rw [setShard_apply]; split_ifs with e
        · obtain ⟨rfl, rfl⟩ := e; rfl
        · rfl
      · intro s' i' _; rw [setShard_apply]; split_ifs with e
        · obtain ⟨rfl, rfl⟩ := e; rfl
        · rfl

theorem setShard_setShard (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (s : Fin 2) (i : ℕ) (c1 c : RustSpecBooks 2 Z) :
    setShard (setShard bs s i c1) s i c = setShard bs s i c := by
  funext s' i'
  simp only [setShard_apply]
  split_ifs <;> rfl

/-- The household reads only the shards that there are. -/
theorem Agree.of_eq (ag : R.Agree slotOf cnt bs b) {bs' : Fin 2 → ℕ → RustSpecBooks 2 Z}
    (h : ∀ s i, i < cnt s → bs' s i = bs s i) : R.Agree slotOf cnt bs' b :=
  ag.congr (fun s i hi => by rw [h s i hi]) (fun s i hi => by rw [h s i hi]) (fun s i hi => by rw [h s i hi])
    (fun s i hi => by rw [h s i hi]) rfl rfl rfl rfl

/-- What a step of a shard's script must come to in the household, for a family of operations `K`:
a household script that the household reads the shard after, whose cash in the taxable account
rises by `δ op` and whose changes are related (`Q`) to the shard's. -/
def StepReads (R : Reading J P Sec N) [DecidableEq J] (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ)
    (cnt : Fin 2 → ℕ) (K : ℕ → Books.Op (Fin 2) ℕ Acct ℕ → Prop) (δ : Books.Op (Fin 2) ℕ Acct ℕ → ℕ)
    (Q : (Fin 2 → ℕ → Change) → (J → P → Change) → Prop) : Prop :=
  ∀ (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (b : Books J P (Fin N) Sec W), R.Agree slotOf cnt bs b →
    ∀ (s : Fin 2) (i : ℕ), i < cnt s → ∀ op, K i op → ∀ (c : RustSpecBooks 2 Z) (ch : Fin 2 → ℕ → Change),
      (bs s i).step op = some (c, ch) →
      ∃ (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
        b.run e' = some (b', k') ∧ R.Agree slotOf cnt (setShard bs s i c) b' ∧
          b'.holdings.cash = Function.update b.holdings.cash R.taxable (b.holdings.cash R.taxable + δ op) ∧
          Q ch k'

theorem cash_add {α : Type} [DecidableEq α] (f : α → ℕ) (t : α) (x y : ℕ) :
    Function.update (Function.update f t (f t + x)) t (f t + x + y) =
      Function.update f t (f t + (x + y)) := by
  rw [Function.update_idem, add_assoc]

/-- The first `n` of a family, added up in order. -/
def sumUpTo {β : Type} [Zero β] [Add β] (k : ℕ → β) : ℕ → β
  | 0 => 0
  | n + 1 => sumUpTo k n + k n

theorem sumUpTo_gain (k : ℕ → Fin 2 → ℕ → Change) (n : ℕ) (j : Fin 2) (d : ℕ) :
    (sumUpTo k n j d).gain = ∑ i ∈ Finset.range n, (k i j d).gain := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih =>
    simp only [sumUpTo, Pi.add_apply, Change.gain_add, ih, Finset.sum_range_succ]

variable [DecidableEq J] in
/-- **A script of one shard is a script of the household**, for any family of operations whose steps
read (`StepReads`): the household's script is the shard's, each operation translated in turn. -/
theorem Agree.runG {K : ℕ → Books.Op (Fin 2) ℕ Acct ℕ → Prop} {δ : Books.Op (Fin 2) ℕ Acct ℕ → ℕ}
    {Q : (Fin 2 → ℕ → Change) → (J → P → Change) → Prop} (hQ0 : Q 0 0)
    (hQ : ∀ ch k ch' k', Q ch k → Q ch' k' → Q (ch + ch') (k + k'))
    (hS : StepReads R slotOf cnt K δ Q (Z := Z) (W := W)) {s : Fin 2} {i : ℕ} (hi : i < cnt s) :
    ∀ (l : List (Books.Op (Fin 2) ℕ Acct ℕ)) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z)
      (b : Books J P (Fin N) Sec W), R.Agree slotOf cnt bs b → (∀ op ∈ l, K i op) →
      ∀ (c : RustSpecBooks 2 Z) (ch : Fin 2 → ℕ → Change), (bs s i).run l = some (c, ch) →
      ∃ (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
        b.run e' = some (b', k') ∧ R.Agree slotOf cnt (setShard bs s i c) b' ∧
          b'.holdings.cash = Function.update b.holdings.cash R.taxable
            (b.holdings.cash R.taxable + (l.map δ).sum) ∧ Q ch k'
  | [], bs, b, ag, _, c, ch, hrun => by
    simp only [Books.run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨[], b, 0, rfl, ?_, by simp, hQ0⟩
    simpa [setShard] using ag
  | op :: rest, bs, b, ag, hk, c, ch, hrun => by
    obtain ⟨⟨c1, ch1⟩, hst, hrest⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨⟨c2, ch2⟩, hr2, he⟩ := Option.map_eq_some_iff.mp hrest
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨e1, b1, k1, he1, ag1, hc1, hg1⟩ := hS bs b ag s i hi op (hk op (by simp)) c1 ch1 hst
    have hsh : (setShard bs s i c1) s i = c1 := by simp [setShard_apply]
    rw [← hsh] at hr2
    obtain ⟨e2, b2, k2, he2, ag2, hc2, hg2⟩ :=
      Agree.runG hQ0 hQ hS hi rest (setShard bs s i c1) b1 ag1 (fun o ho => hk o (by simp [ho])) c2 ch2 hr2
    rw [setShard_setShard] at ag2
    refine ⟨e1 ++ e2, b2, k1 + k2, ?_, ag2, ?_, hQ _ _ _ _ hg1 hg2⟩
    · rw [Books.run_append, he1]
      simp [he2]
    · rw [hc2, hc1]
      simp only [List.map_cons, List.sum_cons, Function.update_self]
      rw [cash_add]

variable [DecidableEq J] in
/-- **The scripts of the first `n` shards of a sleeve are a script of the household**: the shards' scripts
one after another, shard 0 first and each shard's own script in its order, translated operation by
operation. Cash in the taxable account rises by the sum of the shards' `δ`; the changes are related by
`Q` to the sum of the shards'. -/
theorem Agree.composeG {K : ℕ → Books.Op (Fin 2) ℕ Acct ℕ → Prop} {δ : Books.Op (Fin 2) ℕ Acct ℕ → ℕ}
    {Q : (Fin 2 → ℕ → Change) → (J → P → Change) → Prop} (hQ0 : Q 0 0)
    (hQ : ∀ ch k ch' k', Q ch k → Q ch' k' → Q (ch + ch') (k + k'))
    (hS : StepReads R slotOf cnt K δ Q (Z := Z) (W := W)) (ag : R.Agree slotOf cnt bs b) (s : Fin 2)
    (bm : ℕ → RustSpecBooks 2 Z) (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)) (k : ℕ → Fin 2 → ℕ → Change)
    (hrun : ∀ i, i < cnt s → (bs s i).run (e i) = some (bm i, k i)) (hk : Kinds K e) :
    ∃ (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
      b.run e' = some (b', k') ∧ R.Agree slotOf cnt (Function.update bs s bm) b' ∧
        b'.holdings.cash = Function.update b.holdings.cash R.taxable
          (b.holdings.cash R.taxable + ∑ i ∈ Finset.range (cnt s), ((e i).map δ).sum) ∧
        Q (sumUpTo k (cnt s)) k' := by
  have key : ∀ n, n ≤ cnt s → ∃ (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W)
      (k' : J → P → Change), b.run e' = some (b', k') ∧
        R.Agree slotOf cnt (fun s' i' => if s' = s ∧ i' < n then bm i' else bs s' i') b' ∧
        b'.holdings.cash = Function.update b.holdings.cash R.taxable
          (b.holdings.cash R.taxable + ∑ i ∈ Finset.range n, ((e i).map δ).sum) ∧
        Q (sumUpTo k n) k' := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨[], b, 0, rfl, ?_, by simp, hQ0⟩
      simpa using ag
    | succ n ih =>
      intro hn
      obtain ⟨e1, b1, k1, he1, ag1, hc1, hg1⟩ := ih (by omega)
      obtain ⟨e2, b2, k2, he2, ag2, hc2, hg2⟩ := Agree.runG (R := R) hQ0 hQ hS (by omega : n < cnt s) (e n)
        (fun s' i' => if s' = s ∧ i' < n then bm i' else bs s' i') b1 ag1 (hk n) (bm n) (k n)
        (by simpa using hrun n (by omega))
      have heq : setShard (fun s' i' => if s' = s ∧ i' < n then bm i' else bs s' i') s n (bm n) =
          fun s' i' => if s' = s ∧ i' < n + 1 then bm i' else bs s' i' := by
        funext s' i'
        simp only [setShard_apply]
        by_cases h1 : s' = s
        · by_cases h2 : i' = n
          · subst h1 h2; simp
          · by_cases h3 : i' < n
            · simp [h1, h3, show i' < n + 1 by omega]
              intro h; omega
            · simp [h1, h3, show ¬ i' < n + 1 by omega, h2]
        · simp [h1]
      rw [heq] at ag2
      refine ⟨e1 ++ e2, b2, k1 + k2, ?_, ag2, ?_, ?_⟩
      · rw [Books.run_append, he1]
        simp [he2]
      · rw [hc2, hc1]
        simp only [Function.update_self]
        rw [cash_add, Finset.sum_range_succ]
      · exact hQ _ _ _ _ hg1 hg2
  obtain ⟨e', b', k', h1, h2, h3, h4⟩ := key (cnt s) le_rfl
  refine ⟨e', b', k', h1, h2.of_eq (fun s' i' hi' => ?_), h3, h4⟩
  by_cases h : s' = s
  · subst h; simp [hi']
  · simp [h]

/-- What the death needs of a household script, as a relation on the changes. -/
def DeathQ (R : Reading J P Sec N) (ch : Fin 2 → ℕ → Change) (k : J → P → Change) : Prop :=
  ∀ d, d < 2 → (k R.canada (R.who d)).gain = (ch 1 d).gain

variable [DecidableEq J] in
theorem deathReads : StepReads R slotOf cnt (fun i op => Kind i op) (fun _ => 0) (DeathQ R) (Z := Z) (W := W) := by
  intro bs b ag s i hi op hk c ch hst
  obtain ⟨e', b', k', he, ag', hc, hg⟩ := ag.step hi hk hst
  exact ⟨e', b', k', he, ag', by simp [hc], hg⟩

variable [DecidableEq J] in
/-- **A script of one shard is a script of the household.** -/
theorem Agree.run {s : Fin 2} {i : ℕ} (hi : i < cnt s) :
    ∀ (l : List (Books.Op (Fin 2) ℕ Acct ℕ)) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z)
      (b : Books J P (Fin N) Sec W), R.Agree slotOf cnt bs b → (∀ op ∈ l, Kind i op) →
      ∀ (c : RustSpecBooks 2 Z) (ch : Fin 2 → ℕ → Change), (bs s i).run l = some (c, ch) →
      ∃ (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
        b.run e' = some (b', k') ∧ R.Agree slotOf cnt (setShard bs s i c) b' ∧
          b'.holdings.cash = b.holdings.cash ∧ ∀ d, d < 2 → (k' R.canada (R.who d)).gain = (ch 1 d).gain := by
  intro l bs b ag hk c ch hrun
  obtain ⟨e', b', k', he, ag', hc, hq⟩ :=
    Agree.runG (R := R) (K := fun i op => Kind i op) (Q := DeathQ R)
      (fun d _ => by simp) (fun ch k ch' k' h h' d hd => by simp [h d hd, h' d hd]) deathReads hi l bs b ag hk c ch hrun
  refine ⟨e', b', k', he, ag', ?_, hq⟩
  rw [hc]; simp

variable [DecidableEq J] in
/-- **The scripts of the first `n` shards of a sleeve are a script of the household**, which realizes in
Canada on each owner the sum of what the shards realized there. -/
theorem Agree.compose (ag : R.Agree slotOf cnt bs b) (s : Fin 2) (bm : ℕ → RustSpecBooks 2 Z)
    (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)) (k : ℕ → Fin 2 → ℕ → Change)
    (hrun : ∀ i, i < cnt s → (bs s i).run (e i) = some (bm i, k i)) (hk : Kinds Kind e) :
    ∃ (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
      b.run e' = some (b', k') ∧ R.Agree slotOf cnt (Function.update bs s bm) b' ∧
        b'.holdings.cash = b.holdings.cash ∧
        ∀ d, d < 2 → (k' R.canada (R.who d)).gain = ∑ i ∈ Finset.range (cnt s), (k i 1 d).gain := by
  obtain ⟨e', b', k', he, ag', hc, hq⟩ :=
    Agree.composeG (R := R) (K := fun i op => Kind i op) (Q := DeathQ R)
      (fun d _ => by simp) (fun ch k ch' k' h h' d hd => by simp [h d hd, h' d hd]) deathReads ag s bm e k hrun hk
  refine ⟨e', b', k', he, ag', ?_, fun d hd => ?_⟩
  · rw [hc]; simp
  · rw [hq d hd, sumUpTo_gain]

theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

variable [DecidableEq J] in
/-- **A purchase into a new slot of a shard is the purchase of the household's taxable account** of the
renamed security, into a new household slot. `slotOf` is extended by the one new pair, the shard's new slot
`n` (the length of its account's slots) standing for the household's new slot (the length of the taxable
account's); every old slot keeps its household slot. The shard's account `a` is the purchase account:
its holding apportions as the taxable account's does, named alike (`hown`), and it keys the US by lot and
Canada by pool (`hshape`). The shard pays `paid` from its account's cash (none, in the real code) and the household pays `paidH`, which
is the purchase's cents: the household's cash falls by `paidH`. -/
theorem Agree.acquire (ag : R.Agree slotOf cnt bs b) {s : Fin 2} {i : ℕ} (hi : i < cnt s) {a : Acct}
    {sec : ℕ} {date : Date} {shares paid paidH : ℕ} {cost : Fin 2 → ℕ} {c : RustSpecBooks 2 Z}
    {ch : Fin 2 → ℕ → Change}
    (hst : (bs s i).step (.acquire a sec date shares paid cost) = some (c, ch)) (hsec : sec / 8 = i)
    (hshape : (bs s i).pools 0 ((bs s i).holdings.wrapper a) = false ∧
      (bs s i).pools 1 ((bs s i).holdings.wrapper a) = true)
    (hsmall : ∀ x ∈ ((bs s i).holdings.holding a).ownership.owners, x.1 < 2)
    (hown : Ownership.MapsParts R.who (b.holdings.holding R.taxable).ownership
      ((bs s i).holdings.holding a).ownership)
    (hpaid : paidH ≤ b.holdings.cash R.taxable) :
    ∃ (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
      (b.step (.acquire R.taxable (R.secOf s sec) date shares paidH (R.proceeds cost)) = some (b', k') ∧
      R.Agree (extendSlot slotOf s i a ((bs s i).holdings.lots a).length
        (b.holdings.lots R.taxable).length) cnt (setShard bs s i c) b' ∧
      c.holdings.cash = Function.update (bs s i).holdings.cash a ((bs s i).holdings.cash a - paid) ∧
      b'.holdings.cash = Function.update b.holdings.cash R.taxable (b.holdings.cash R.taxable - paidH) ∧
      ∀ (j : Fin 2) d, d < 2 → k' (R.country j) (R.who d) = ch j d) ∧
      b'.holdings.holding = b.holdings.holding ∧ c.holdings.holding = (bs s i).holdings.holding := by
  have hst' : (bs s i).acquire a sec date shares paid cost = some (c, ch) := hst
  obtain ⟨pos, pf, wd, hch, hcp, hcr, hck⟩ := Books.acquire_inv hst'
  obtain ⟨-, rfl⟩ := Holdings.withdraw_accepted _ _ _ _ wd
  obtain ⟨b', k', hb'⟩ := Books.acquire_of b R.taxable (R.secOf s sec) date shares paidH (R.proceeds cost) pos hpaid
  obtain ⟨pos2, pf2, wd2, hbh, hbp, hbr, hbk⟩ := Books.acquire_inv hb'
  obtain ⟨-, rfl⟩ := Holdings.withdraw_accepted _ _ _ _ wd2
  have hcl : c.holdings.lots = Function.update (bs s i).holdings.lots a
      ((bs s i).holdings.lots a ++ [some ((bs s i).holdings.block a sec date shares pos)]) := by rw [hch]; rfl
  have hbl : b'.holdings.lots = Function.update b.holdings.lots R.taxable
      (b.holdings.lots R.taxable ++ [some (b.holdings.block R.taxable (R.secOf s sec) date shares pos2)]) := by
    rw [hbh]; rfl
  have hcc : c.holdings.cash = Function.update (bs s i).holdings.cash a ((bs s i).holdings.cash a - paid) := by
    rw [hch]; rfl
  have hbc : b'.holdings.cash = Function.update b.holdings.cash R.taxable (b.holdings.cash R.taxable - paidH) := by
    rw [hbh]; rfl
  have hcw : c.holdings.wrapper = (bs s i).holdings.wrapper := by rw [hch]; rfl
  have hbw : b'.holdings.wrapper = b.holdings.wrapper := by rw [hbh]; rfl
  have tM : Ownership.MapsTo R.who (b.holdings.block R.taxable (R.secOf s sec) date shares pos2).owners
      ((bs s i).holdings.block a sec date shares pos).owners := hown shares pos
  have tsmall : ∀ e ∈ ((bs s i).holdings.block a sec date shares pos).owners.owners, e.1 < 2 :=
    Ownership.small_divide hsmall shares
  have hf : ∀ m m', m < 2 → m' < 2 → R.who m = R.who m' → m = m' := fun m m' hm hm' h => R.who_inj hm hm' h
  have hw : ∀ m : Fin 2, (b.holdings.block R.taxable (R.secOf s sec) date shares pos2).owners.weightOf (R.person m) =
      ((bs s i).holdings.block a sec date shares pos).owners.weightOf m.val := fun m => by
    have := tM.weightOf hf tsmall m.2
    rwa [R.who_eq m.2] at this
  have hpart : ∀ (m : Fin 2) (n : ℕ), (b.holdings.block R.taxable (R.secOf s sec) date shares pos2).owners.partOf n (R.person m) =
      ((bs s i).holdings.block a sec date shares pos).owners.partOf n m.val := fun m n => by
    have := tM.partOf hf tsmall n m.2
    rwa [R.who_eq m.2] at this
  refine ⟨b', k', ⟨by simpa [Books.step] using hb', ?_, hcc, hbc, ?_⟩, by rw [hbh]; rfl, by rw [hch]; rfl⟩
  swap
  · intro j d hd
    rw [hbk, hck]
    simp only [R.who_eq hd, R.proceeds_country]
    rw [hpart ⟨d, hd⟩]
  have hcp' : c.pools = (bs s i).pools := hcp
  have hbp' : b'.pools = b.pools := hbp
  set blkS := (bs s i).holdings.block a sec date shares pos with hblkS
  set blkH := b.holdings.block R.taxable (R.secOf s sec) date shares pos2 with hblkH
  set lenS := ((bs s i).holdings.lots a).length with hlenS
  set lenH := (b.holdings.lots R.taxable).length with hlenH
  have hkS0 : (bs s i).keyOf a lenS sec 0 = .lot a lenS := by simp [Books.keyOf, Key.of, hshape.1]
  have hkS1 : (bs s i).keyOf a lenS sec 1 = .pool sec := by simp [Books.keyOf, Key.of, hshape.2]
  have hkH0 : b.keyOf R.taxable lenH (R.secOf s sec) (R.country 0) = .lot R.taxable lenH := by
    simp [Books.keyOf, Key.of, R.country_zero, ag.us_lot]
  have hkH1 : b.keyOf R.taxable lenH (R.secOf s sec) (R.country 1) = .pool (R.secOf s sec) := by
    simp [Books.keyOf, Key.of, R.country_one, ag.ca_pool]
  have hhk : ∀ j : Fin 2, b.keyOf R.taxable lenH (R.secOf s sec) (R.country j) =
      R.key (extendSlot slotOf s i a lenS lenH) s i ((bs s i).keyOf a lenS sec j) := by
    intro j
    fin_cases j
    · simp [hkH0, hkS0, Reading.key, extendSlot]
    · simp [hkH1, hkS1, Reading.key]
  have hlen : ∀ s' i' a', (((setShard bs s i c) s' i').holdings.lots a').length =
      ((bs s' i').holdings.lots a').length + if s' = s ∧ i' = i ∧ a' = a then 1 else 0 := by
    intro s' i' a'
    rw [setShard_apply]
    by_cases e : s' = s ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      simp only [and_self, ↓reduceIte, true_and, hcl, lots_app_len]
    · have e' : ¬(s' = s ∧ i' = i ∧ a' = a) := fun h => e ⟨h.1, h.2.1⟩
      simp [e, e']
  have hL : ∀ s' i' a' n', (((setShard bs s i c) s' i').holdings.lots a')[n']? =
      if s' = s ∧ i' = i ∧ a' = a ∧ n' = lenS then some (some blkS)
      else ((bs s' i').holdings.lots a')[n']? := by
    intro s' i' a' n'
    rw [setShard_apply]
    by_cases e : s' = s ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      simp only [and_self, ↓reduceIte, hcl, true_and, lots_app_apply]
      rfl
    · have e' : ¬(s' = s ∧ i' = i ∧ a' = a ∧ n' = lenS) := fun h => e ⟨h.1, h.2.1⟩
      simp only [e, e', ↓reduceIte]
  have hP : ∀ s' i', (setShard bs s i c s' i').pools = (bs s' i').pools ∧
      (setShard bs s i c s' i').holdings.wrapper = (bs s' i').holdings.wrapper := by
    intro s' i'
    rw [setShard_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e; exact ⟨hcp', hcw⟩
    · exact ⟨rfl, rfl⟩
  have hbllen : (b'.holdings.lots R.taxable).length = lenH + 1 := by
    rw [hbl, lots_app_len]; simp; rfl
  have hhL : ∀ n', (b'.holdings.lots R.taxable)[n']? =
      if n' = lenH then some (some blkH) else (b.holdings.lots R.taxable)[n']? := by
    intro n'
    rw [hbl, lots_app_apply]
    simp
    rfl
  have hold : ∀ s' i' a' n', i' < cnt s' → n' < (((setShard bs s i c) s' i').holdings.lots a').length →
      ¬(s' = s ∧ i' = i ∧ a' = a ∧ n' = lenS) → n' < ((bs s' i').holdings.lots a').length := by
    intro s' i' a' n' _ l e
    rw [hlen] at l
    by_cases h : s' = s ∧ i' = i ∧ a' = a
    · simp only [h, and_self, ↓reduceIte] at l
      have : s' = s ∧ i' = i ∧ a' = a ∧ n' = lenS ↔ n' = lenS := by simp [h]
      rw [this] at e
      obtain ⟨rfl, rfl, rfl⟩ := h
      omega
    · simp only [h, ↓reduceIte] at l; omega
  have hsl : ∀ s' i' a' n', i' < cnt s' → n' < ((bs s' i').holdings.lots a').length →
      slotOf s' i' a' n' < lenH := fun s' i' a' n' h1 l => ag.slot_lt s' i' a' n' h1 l
  have hsx : ∀ s' i' a' n', ¬(s' = s ∧ i' = i ∧ a' = a ∧ n' = lenS) →
      extendSlot slotOf s i a lenS lenH s' i' a' n' = slotOf s' i' a' n' := by
    intro s' i' a' n' e
    simp [extendSlot, e]
  have hsn : extendSlot slotOf s i a lenS lenH s i a lenS = lenH := by simp [extendSlot]
  refine
    { us_lot := by rw [hbp', hbw]; exact ag.us_lot
      ca_pool := by rw [hbp', hbw]; exact ag.ca_pool
      slot_inj := ?_
      shape := ?_
      sec8 := ?_
      owned := ?_
      slot_lt := ?_
      blocks := ?_
      recs := ?_ }
  · intro s1 i1 a1 n1 s2 i2 a2 n2 h1 h2 l1 l2 e
    by_cases e1 : s1 = s ∧ i1 = i ∧ a1 = a ∧ n1 = lenS
    · by_cases e2 : s2 = s ∧ i2 = i ∧ a2 = a ∧ n2 = lenS
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := e1
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e2
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have := hsl s2 i2 a2 n2 h2 (hold s2 i2 a2 n2 h2 l2 e2)
        rw [hsx s2 i2 a2 n2 e2] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e1
        rw [hsn] at e
        omega
    · by_cases e2 : s2 = s ∧ i2 = i ∧ a2 = a ∧ n2 = lenS
      · have := hsl s1 i1 a1 n1 h1 (hold s1 i1 a1 n1 h1 l1 e1)
        rw [hsx s1 i1 a1 n1 e1] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e2
        rw [hsn] at e
        omega
      · rw [hsx _ _ _ _ e1, hsx _ _ _ _ e2] at e
        exact ag.slot_inj s1 i1 a1 n1 s2 i2 a2 n2 h1 h2 (hold _ _ _ _ h1 l1 e1) (hold _ _ _ _ h2 l2 e2) e
  · intro s1 i1 a1 n1 blk h1 f
    rw [hL] at f
    rw [(hP _ _).1, (hP _ _).2]
    split_ifs at f with e
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact hshape
    · exact ag.shape s1 i1 a1 n1 blk h1 f
  · intro s1 i1 a1 n1 blk h1 f
    rw [hL] at f
    split_ifs at f with e
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      simp only [Option.some.injEq] at f
      subst f
      exact hsec
    · exact ag.sec8 s1 i1 a1 n1 blk h1 f
  · intro s1 i1 a1 n1 blk h1 f
    rw [hL] at f
    split_ifs at f with e
    · simp only [Option.some.injEq] at f
      subst f
      exact tsmall
    · exact ag.owned s1 i1 a1 n1 blk h1 f
  · intro s1 i1 a1 n1 h1 l1
    rw [hbllen]
    by_cases e1 : s1 = s ∧ i1 = i ∧ a1 = a ∧ n1 = lenS
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e1
      rw [hsn]; omega
    · rw [hsx _ _ _ _ e1]
      have := hsl s1 i1 a1 n1 h1 (hold _ _ _ _ h1 l1 e1)
      omega
  · intro s1 i1 a1 n1 h1 l1
    rw [hL, hhL]
    by_cases e1 : s1 = s ∧ i1 = i ∧ a1 = a ∧ n1 = lenS
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e1
      simp only [and_self, ↓reduceIte, hsn]
      exact ⟨blkH, rfl, rfl, tM⟩
    · have lt := hsl s1 i1 a1 n1 h1 (hold _ _ _ _ h1 l1 e1)
      have ne : extendSlot slotOf s i a lenS lenH s1 i1 a1 n1 ≠ lenH := by
        rw [hsx _ _ _ _ e1]; omega
      simp only [e1, ne, ↓reduceIte]
      rw [hsx _ _ _ _ e1]
      exact ag.blocks s1 i1 a1 n1 h1 (hold _ _ _ _ h1 l1 e1)
  · have hDomNew : ∀ (j' : Fin 2) k, Dom j' i c.holdings.lots k →
        Dom j' i (bs s i).holdings.lots k ∨ k = (bs s i).keyOf a lenS sec j' := by
      intro j' k hk
      cases k with
      | pool p => left; simpa [Dom] using hk
      | lot a'' n'' =>
        simp only [Dom, hcl, lots_app_len] at hk
        obtain ⟨hj, hn⟩ := hk
        by_cases ha : a'' = a
        · subst ha
          simp only [↓reduceIte] at hn
          by_cases hnl : n'' < lenS
          · left; exact ⟨hj, hnl⟩
          · right
            have : n'' = lenS := by omega
            subst hj; rw [hkS0, this]
        · left; simp only [ha, ↓reduceIte, add_zero] at hn; exact ⟨hj, hn⟩
    have hκdom : ∀ j' : Fin 2, Dom j' i c.holdings.lots ((bs s i).keyOf a lenS sec j') := by
      intro j'
      rcases fin2_cases j' with rfl | rfl
      · rw [hkS0]; simp only [Dom, hcl, lots_app_len, ↓reduceIte, true_and]; omega
      · simp [hkS1, Dom, hsec]
    have hinj : ∀ (j' : Fin 2) k, Dom j' i c.holdings.lots k →
        R.key (extendSlot slotOf s i a lenS lenH) s i k =
          R.key (extendSlot slotOf s i a lenS lenH) s i ((bs s i).keyOf a lenS sec j') →
        k = (bs s i).keyOf a lenS sec j' := by
      intro j' k hk e
      rcases fin2_cases j' with rfl | rfl
      · rw [hkS0] at e ⊢
        cases k with
        | pool p => simp [Dom] at hk
        | lot a'' n'' =>
          simp only [Reading.key, Key.lot.injEq, true_and] at e
          by_contra ne
          have ne' : ¬(s = s ∧ i = i ∧ a'' = a ∧ n'' = lenS) := fun h => ne (by
            obtain ⟨-, -, rfl, rfl⟩ := h; rfl)
          rw [hsx _ _ _ _ ne'] at e
          have hlt : n'' < ((bs s i).holdings.lots a'').length := by
            have := hold s i a'' n'' hi (by
              simp only [Dom, hcl, lots_app_len] at hk
              rw [hlen]; simpa using hk.2) ne'
            exact this
          have := hsl s i a'' n'' hi hlt
          omega
      · rw [hkS1] at e ⊢
        cases k with
        | lot a'' n'' => simp [Dom] at hk
        | pool p =>
          simp only [Reading.key, Key.pool.injEq] at e
          obtain ⟨-, h2⟩ := R.secOf_inj _ _ _ _ e
          rw [h2]
    have hphi : ∀ (j' : Fin 2) k, Dom j' i (bs s i).holdings.lots k →
        R.key slotOf s i k = R.key (extendSlot slotOf s i a lenS lenH) s i k := by
      intro j' k hk
      cases k with
      | pool p => rfl
      | lot a'' n'' =>
        simp only [Dom] at hk
        have ne' : ¬(s = s ∧ i = i ∧ a'' = a ∧ n'' = lenS) := fun h => by
          obtain ⟨-, -, rfl, rfl⟩ := h; exact absurd hk.2 (lt_irrefl _)
        simp only [Reading.key, hsx _ _ _ _ ne']
    have hnone : ∀ (j' : Fin 2) k, Dom j' i c.holdings.lots k → ¬ Dom j' i (bs s i).holdings.lots k →
        (∀ mS, ((bs s i).records j' mS).get k = none) ∧
        ∀ pm, (b.records (R.country j') pm).get (R.key (extendSlot slotOf s i a lenS lenH) s i k) = none := by
      intro j' k hk hn
      rcases hDomNew j' k hk with h | h
      · exact absurd h hn
      · subst h
        rcases fin2_cases j' with rfl | rfl
        · rw [hkS0]
          refine ⟨fun mS => ?_, fun pm => ?_⟩
          · cases hg : ((bs s i).records 0 mS).get (.lot a lenS) with
            | none => rfl
            | some lot => exact absurd (lot_opened (bs s i) 0 mS a lenS lot hg) (lt_irrefl _)
          · simp only [Reading.key, hsn]
            cases hg : (b.records (R.country 0) pm).get (.lot R.taxable lenH) with
            | none => rfl
            | some lot => exact absurd (Books.lot_opened_gen b _ pm _ _ lot hg) (lt_irrefl _)
        · rw [hkS1] at hn; exact absurd ⟨rfl, hsec⟩ hn
    intro j' s' i' m' hi'
    have hbrec : b'.records (R.country j') (R.person m') =
        if pp : 0 < blkH.owners.weightOf (R.person m') then
          (b.records (R.country j') (R.person m')).put (b.keyOf R.taxable lenH (R.secOf s sec) (R.country j'))
            ⟨blkH.owners.weightOf (R.person m'), blkH.owners.partOf (R.proceeds cost (R.country j')) (R.person m'), pp⟩
        else b.records (R.country j') (R.person m') := by
      rw [hbr]; rfl
    have hcrec : c.records j' m'.val =
        if pp : 0 < blkS.owners.weightOf m'.val then
          ((bs s i).records j' m'.val).put ((bs s i).keyOf a lenS sec j')
            ⟨blkS.owners.weightOf m'.val, blkS.owners.partOf (cost j') m'.val, pp⟩
        else (bs s i).records j' m'.val := by
      rw [hcr]; rfl
    by_cases e : s' = s ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      rw [setShard_apply]
      simp only [and_self, ↓reduceIte]
      have cvS := (ag.recs j' s' i' m' hi').congr_phi (hphi j')
      have cvN := cvS.grow (S' := Dom j' i' c.holdings.lots) (fun k hk => by
        by_cases ho : Dom j' i' (bs s' i').holdings.lots k
        · exact Or.inl ho
        · exact Or.inr ⟨(hnone j' k hk ho).1 _, (hnone j' k hk ho).2 _⟩)
      rw [hcrec, hbrec]
      simp only [R.proceeds_country, hw m', hpart m']
      by_cases pp : 0 < blkS.owners.weightOf m'.val
      · simp only [pp, ↓reduceDIte]
        rw [hhk j']
        exact cvN.put_new (hκdom j') (hinj j') _
      · simp only [pp, ↓reduceDIte]
        exact cvN
    · rw [setShard_apply]
      simp only [e, ↓reduceIte]
      have cvO := (ag.recs j' s' i' m' hi').congr_phi (S := Dom j' i' (bs s' i').holdings.lots)
        (Φ' := R.key (extendSlot slotOf s i a lenS lenH) s' i') (fun k hk => by
          cases k with
          | pool p => rfl
          | lot a'' n'' =>
            have ne' : ¬(s' = s ∧ i' = i ∧ a'' = a ∧ n'' = lenS) := fun h => e ⟨h.1, h.2.1⟩
            simp only [Reading.key, hsx _ _ _ _ ne'])
      rw [hbrec]
      by_cases pp : 0 < blkH.owners.weightOf (R.person m')
      · simp only [pp, ↓reduceDIte]
        refine cvO.put_far (fun k hk => ?_) _
        rcases fin2_cases j' with rfl | rfl
        · rw [hkH0]
          cases k with
          | pool p => simp [Dom] at hk
          | lot a'' n'' =>
            have ne' : ¬(s' = s ∧ i' = i ∧ a'' = a ∧ n'' = lenS) := fun h => e ⟨h.1, h.2.1⟩
            simp only [Reading.key, hsx _ _ _ _ ne', ne_eq, Key.lot.injEq, true_and]
            have := hsl s' i' a'' n'' hi' hk.2
            omega
        · rw [hkH1]
          cases k with
          | lot a'' n'' => simp [Dom] at hk
          | pool p =>
            simp only [Reading.key, ne_eq, Key.pool.injEq]
            intro h
            obtain ⟨h1, h2⟩ := R.secOf_inj _ _ _ _ h
            apply e
            refine ⟨h1, ?_⟩
            have := hk.2
            rw [h2] at this
            omega
      · simp only [pp, ↓reduceDIte]
        exact cvO

/-- **A shard's withdrawal of cash is no operation of the household.** It changes the shard's cash and
nothing the household reads; the household keeps its books and its cash. -/
theorem Agree.withdraw (ag : R.Agree slotOf cnt bs b) {s : Fin 2} {i : ℕ} {a : Acct} {amt : ℕ}
    {c : RustSpecBooks 2 Z} {ch : Fin 2 → ℕ → Change}
    (hst : (bs s i).step (.withdraw a amt) = some (c, ch)) :
    R.Agree slotOf cnt (setShard bs s i c) b ∧ ch = 0 ∧
      c.holdings.cash = Function.update (bs s i).holdings.cash a ((bs s i).holdings.cash a - amt) ∧
      c.holdings.holding = (bs s i).holdings.holding := by
  have h : ((bs s i).withdraw a amt).map (·, (0 : Fin 2 → ℕ → Change)) = some (c, ch) := hst
  obtain ⟨c0, h0, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨hw, hp, hr⟩ := Books.withdraw_accepted _ _ _ _ h0
  obtain ⟨-, hc⟩ := Holdings.withdraw_accepted _ _ _ _ hw
  have hsame : ∀ s' i', (setShard bs s i c0 s' i').holdings.lots = (bs s' i').holdings.lots ∧
      (setShard bs s i c0 s' i').holdings.wrapper = (bs s' i').holdings.wrapper ∧
      (setShard bs s i c0 s' i').pools = (bs s' i').pools ∧
      (setShard bs s i c0 s' i').records = (bs s' i').records := by
    intro s' i'
    rw [setShard_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rw [hc] at *
      exact ⟨by rw [hc], by rw [hc], hp, hr⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨ag.congr (fun s' i' _ => (hsame s' i').1) (fun s' i' _ => (hsame s' i').2.1)
    (fun s' i' _ => (hsame s' i').2.2.1) (fun s' i' _ => (hsame s' i').2.2.2) rfl rfl rfl rfl, rfl, ?_, ?_⟩
  · rw [hc]
  · rw [hc]

/-- The operations of a sale's scripts on a shard: sells, and withdrawals that sweep the cash the sells
leave in the shard. -/
def SaleKind : ℕ → Books.Op (Fin 2) ℕ Acct ℕ → Prop
  | _, .sell _ _ _ _ _ => True
  | _, .withdraw _ _ => True
  | _, _ => False

/-- Cash a shard's operation brings into the household: what a sale pays. -/
def saleCash : Books.Op (Fin 2) ℕ Acct ℕ → ℕ
  | .sell _ _ _ paid _ => paid
  | _ => 0

/-- A sale's household script realizes what the shards' realized: for each country and each owner,
the whole change (gain and what left their record). -/
def SaleQ (R : Reading J P Sec N) (ch : Fin 2 → ℕ → Change) (k : J → P → Change) : Prop :=
  ∀ (j : Fin 2) d, d < 2 → k (R.country j) (R.who d) = ch j d

theorem Change.fun_add_zero {α β : Type} (k : α → β → Change) : k + 0 = k := by
  funext x y
  ext <;> simp [Pi.add_apply]

variable [DecidableEq J] in
theorem saleReads : StepReads R slotOf cnt SaleKind saleCash (SaleQ R) (Z := Z) (W := W) := by
  intro bs b ag s i hi op hk c ch hst
  cases op with
  | sell a slot shares paid pr =>
    obtain ⟨b', k', hb', ag', -, hbc, hq, -, -⟩ := ag.sell hi hst
    exact ⟨[.sell R.taxable (slotOf s i a slot) shares paid (R.proceeds pr)], b', k',
      by simp [Books.run, hb', Change.fun_add_zero], ag', hbc, hq⟩
  | withdraw a amt =>
    obtain ⟨ag', rfl, -, -⟩ := ag.withdraw hst
    exact ⟨[], b, 0, rfl, ag', by simp [saleCash], fun j d _ => rfl⟩
  | deposit _ _ => exact hk.elim
  | transfer _ _ _ => exact hk.elim
  | acquire _ _ _ _ _ _ => exact hk.elim
  | split _ _ _ => exact hk.elim
  | pass _ _ _ _ _ => exact hk.elim
  | defer _ _ _ _ _ => exact hk.elim
  | deny _ _ _ => exact hk.elim
  | stepUp _ _ _ _ _ => exact hk.elim
  | deemSale _ _ _ _ _ => exact hk.elim
  | retitle _ => exact hk.elim
  | hold _ _ _ => exact hk.elim

theorem sumUpTo_left (k : ℕ → Fin 2 → ℕ → Change) (n : ℕ) (j : Fin 2) (d : ℕ) :
    (sumUpTo k n j d).left = ∑ i ∈ Finset.range n, (k i j d).left := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih =>
    simp only [sumUpTo, Pi.add_apply, Change.left_add, Finset.sum_range_succ, ih]

variable [DecidableEq J] in
/-- **A sale's scripts on the first shards of a sleeve are a script of the household.** The household's
script is the shards' scripts one after another (shard 0's first, each in the order it was sold),
each sell renamed to the taxable account's slot and each sweep dropped. Each owner realizes in each
country, in the household, the sum of what the shards realized for them there: gain and what left
their record, both countries. The taxable account's cash rises by what the sales paid; the
shards' cash is not read. -/
theorem Agree.composeSale (ag : R.Agree slotOf cnt bs b) (s : Fin 2) (bm : ℕ → RustSpecBooks 2 Z)
    (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)) (k : ℕ → Fin 2 → ℕ → Change)
    (hrun : ∀ i, i < cnt s → (bs s i).run (e i) = some (bm i, k i)) (hk : Kinds SaleKind e) :
    ∃ (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
      b.run e' = some (b', k') ∧ R.Agree slotOf cnt (Function.update bs s bm) b' ∧
        b'.holdings.cash = Function.update b.holdings.cash R.taxable
          (b.holdings.cash R.taxable + ∑ i ∈ Finset.range (cnt s), ((e i).map saleCash).sum) ∧
        ∀ (j : Fin 2) d, d < 2 →
          (k' (R.country j) (R.who d)).gain = ∑ i ∈ Finset.range (cnt s), (k i j d).gain ∧
          (k' (R.country j) (R.who d)).left = ∑ i ∈ Finset.range (cnt s), (k i j d).left := by
  obtain ⟨e', b', k', he, ag', hc, hq⟩ :=
    Agree.composeG (R := R) (K := SaleKind) (Q := SaleQ R)
      (fun j d _ => rfl) (fun ch k ch' k' h h' j d hd => by simp [h j d hd, h' j d hd]) saleReads ag s bm e k hrun hk
  refine ⟨e', b', k', he, ag', hc, fun j d hd => ?_⟩
  rw [hq j d hd, sumUpTo_gain, sumUpTo_left]
  exact ⟨rfl, rfl⟩


omit [DecidableEq P] [DecidableEq Sec] in
variable [DecidableEq J] in
theorem proceeds_const {α : Type} (p : α) : R.proceeds (fun _ => p) = fun _ => p := by
  funext j; simp [proceeds]

/-- One sale of a shard, as its script has it: a sell of `shares` of the block at `slot` of the account
`a`, paying `paid`, which both countries count as it is, then the withdrawal of what it paid. -/
structure SalePair where
  a : Acct
  slot : ℕ
  shares : ℕ
  paid : ℕ

/-- The operations of one sale of a shard. -/
def SalePair.ops (x : SalePair) : List (Books.Op (Fin 2) ℕ Acct ℕ) :=
  [.sell x.a x.slot x.shares x.paid (fun _ x => x), .withdraw x.a x.paid]

/-- A shard's script of sales, one after another. -/
def pairsOps (xs : List SalePair) : List (Books.Op (Fin 2) ℕ Acct ℕ) := xs.flatMap SalePair.ops

/-- The household's piece for a shard's sale: the household's slot for the shard's, the same shares and
cents. -/
def SalePair.piece (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (s : Fin 2) (i : ℕ) (x : SalePair) : Month.Piece :=
  ⟨slotOf s i x.a x.slot, x.shares, x.paid⟩

variable [DecidableEq J] in
/-- **A shard's script of sales is the household's `sellOps`.** The household's script is literally
`sellOps R.taxable` of one piece per sale, in the order sold, each sell as the household's slot for the
shard's, the same shares and the same cents in both countries; the withdrawals are no household operation. -/
theorem Agree.runPairs {s : Fin 2} {i : ℕ} (hi : i < cnt s) :
    ∀ (xs : List SalePair) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (b : Books J P (Fin N) Sec W),
      R.Agree slotOf cnt bs b → ∀ (c : RustSpecBooks 2 Z) (ch : Fin 2 → ℕ → Change),
      (bs s i).run (pairsOps xs) = some (c, ch) →
      ∃ (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
        b.run (Month.sellOps R.taxable (fun _ x => x) (xs.map (SalePair.piece slotOf s i))) = some (b', k') ∧
        R.Agree slotOf cnt (setShard bs s i c) b' ∧
        b'.holdings.cash = Function.update b.holdings.cash R.taxable
          (b.holdings.cash R.taxable + (xs.map (·.paid)).sum) ∧
        SaleQ R ch k' ∧ b'.holdings.holding = b.holdings.holding ∧
        c.holdings.holding = (bs s i).holdings.holding
  | [], bs, b, ag, c, ch, hrun => by
    simp only [pairsOps, List.flatMap_nil, Books.run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨b, 0, by simp [Month.sellOps, Books.run], ?_, by simp, fun j d _ => rfl, rfl, rfl⟩
    simpa [setShard] using ag
  | x :: xs, bs, b, ag, c, ch, hrun => by
    have hrun' : (bs s i).run (.sell x.a x.slot x.shares x.paid (fun _ x => x) :: .withdraw x.a x.paid ::
        pairsOps xs) = some (c, ch) := by simpa [pairsOps, SalePair.ops] using hrun
    obtain ⟨⟨c1, ch1⟩, hst1, hr1⟩ := Option.bind_eq_some_iff.mp hrun'
    obtain ⟨⟨c2, l2⟩, hr2, he2⟩ := Option.map_eq_some_iff.mp hr1
    simp only [Prod.mk.injEq] at he2
    obtain ⟨rfl, rfl⟩ := he2
    obtain ⟨⟨c3, ch3⟩, hst3, hr3⟩ := Option.bind_eq_some_iff.mp hr2
    obtain ⟨⟨c4, l4⟩, hr4, he4⟩ := Option.map_eq_some_iff.mp hr3
    simp only [Prod.mk.injEq] at he4
    obtain ⟨rfl, rfl⟩ := he4
    obtain ⟨b1, k1, hb1, ag1, -, hbc1, hq1, hbh1, hch1⟩ := ag.sell hi hst1
    have hsh : (setShard bs s i c1) s i = c1 := by simp [setShard_apply]
    have hst3' : ((setShard bs s i c1) s i).step (.withdraw x.a x.paid) = some (c3, ch3) := by
      rw [hsh]; exact hst3
    obtain ⟨ag3, rfl, -, hch3⟩ := ag1.withdraw hst3'
    have hsh2 : (setShard (setShard bs s i c1) s i c3) s i = c3 := by simp [setShard_apply]
    have hr4' : ((setShard (setShard bs s i c1) s i c3) s i).run (pairsOps xs) = some (c4, l4) := by
      rw [hsh2]; exact hr4
    obtain ⟨b2, k2, he2', ag2, hc2, hq2, hh2, hch2⟩ :=
      Agree.runPairs hi xs _ b1 ag3 c4 l4 hr4'
    rw [setShard_setShard, setShard_setShard] at ag2
    refine ⟨b2, k1 + k2, ?_, ag2, ?_, ?_, ?_, ?_⟩
    · have hb1' : b.step (Books.Op.sell R.taxable (slotOf s i x.a x.slot) x.shares x.paid (fun _ x => x)) =
          some (b1, k1) := by
        rw [← R.proceeds_const (fun x : ℕ => x)]; exact hb1
      have hsl : (Month.sellOps R.taxable (fun _ x => x) ((x :: xs).map (SalePair.piece slotOf s i)) :
          List (Books.Op J P (Fin N) Sec)) =
          Books.Op.sell R.taxable (slotOf s i x.a x.slot) x.shares x.paid (fun _ x => x) ::
            Month.sellOps R.taxable (fun _ x => x) (xs.map (SalePair.piece slotOf s i)) := rfl
      rw [hsl]
      simp only [Books.run]
      rw [hb1']
      simp only [Option.bind_some]
      rw [he2']
      rfl
    · rw [hc2, hbc1]
      simp only [List.map_cons, List.sum_cons, Function.update_self]
      rw [cash_add]
    · intro j d hd
      rw [Change.zero_add']
      simp [Pi.add_apply, hq1 j d hd, hq2 j d hd]
    · rw [hh2, hbh1]
    · rw [hch2, hsh2, hch3, hsh, hch1]

variable [DecidableEq J] in
/-- **The scripts of sales of the first shards of a sleeve are the household's `sellOps`.** The household's
script is literally `sellOps R.taxable` of the pieces of the shards' sales, shard 0's first, each shard's
in the order sold. The taxable account's cash rises by what the sales paid; each owner realizes in each
country the sum of what the shards realized; no holding's title changes, in the household or the shards. -/
theorem Agree.composePairs (ag : R.Agree slotOf cnt bs b) (s : Fin 2) (bm : ℕ → RustSpecBooks 2 Z)
    (sales : ℕ → List SalePair) (k : ℕ → Fin 2 → ℕ → Change)
    (hrun : ∀ i, i < cnt s → (bs s i).run (pairsOps (sales i)) = some (bm i, k i)) :
    ∃ (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
      b.run (Month.sellOps R.taxable (fun _ x => x) ((List.range (cnt s)).flatMap fun i =>
        (sales i).map (SalePair.piece slotOf s i))) = some (b', k') ∧
      R.Agree slotOf cnt (Function.update bs s bm) b' ∧
      b'.holdings.cash = Function.update b.holdings.cash R.taxable
        (b.holdings.cash R.taxable + ∑ i ∈ Finset.range (cnt s), ((sales i).map (·.paid)).sum) ∧
      (∀ (j : Fin 2) d, d < 2 →
        (k' (R.country j) (R.who d)).gain = ∑ i ∈ Finset.range (cnt s), (k i j d).gain ∧
        (k' (R.country j) (R.who d)).left = ∑ i ∈ Finset.range (cnt s), (k i j d).left) ∧
      b'.holdings.holding = b.holdings.holding ∧
      ∀ i, i < cnt s → (bm i).holdings.holding = (bs s i).holdings.holding := by
  have key : ∀ n, n ≤ cnt s → ∃ (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
      b.run (Month.sellOps R.taxable (fun _ x => x) ((List.range n).flatMap fun i =>
        (sales i).map (SalePair.piece slotOf s i))) = some (b', k') ∧
      R.Agree slotOf cnt (fun s' i' => if s' = s ∧ i' < n then bm i' else bs s' i') b' ∧
      b'.holdings.cash = Function.update b.holdings.cash R.taxable
        (b.holdings.cash R.taxable + ∑ i ∈ Finset.range n, ((sales i).map (·.paid)).sum) ∧
      SaleQ R (sumUpTo k n) k' ∧ b'.holdings.holding = b.holdings.holding ∧
      ∀ i, i < n → (bm i).holdings.holding = (bs s i).holdings.holding := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨b, 0, by simp [Month.sellOps, Books.run], ?_, by simp, fun j d _ => rfl, rfl, fun i hi => absurd hi (by omega)⟩
      simpa using ag
    | succ n ih =>
      intro hn
      obtain ⟨b1, k1, he1, ag1, hc1, hg1, hh1, hs1⟩ := ih (by omega)
      have hrn : ((fun s' i' => if s' = s ∧ i' < n then bm i' else bs s' i') s n).run (pairsOps (sales n)) =
          some (bm n, k n) := by simpa using hrun n (by omega)
      obtain ⟨b2, k2, he2, ag2, hc2, hg2, hh2, hs2⟩ := Agree.runPairs (R := R) (by omega : n < cnt s) (sales n)
        (fun s' i' => if s' = s ∧ i' < n then bm i' else bs s' i') b1 ag1 (bm n) (k n) hrn
      have heq : setShard (fun s' i' => if s' = s ∧ i' < n then bm i' else bs s' i') s n (bm n) =
          fun s' i' => if s' = s ∧ i' < n + 1 then bm i' else bs s' i' := by
        funext s' i'
        simp only [setShard_apply]
        by_cases h1 : s' = s
        · by_cases h2 : i' = n
          · subst h1 h2; simp
          · by_cases h3 : i' < n
            · simp [h1, h3, show i' < n + 1 by omega]
              intro h; omega
            · simp [h1, h3, show ¬ i' < n + 1 by omega, h2]
        · simp [h1]
      rw [heq] at ag2
      refine ⟨b2, k1 + k2, ?_, ag2, ?_, ?_, by rw [hh2, hh1], fun i hi => ?_⟩
      · have hsa : ∀ A B : List Month.Piece, (Month.sellOps R.taxable (fun _ x => x) (A ++ B) : List (Books.Op J P (Fin N) Sec)) =
            Month.sellOps R.taxable (fun _ x => x) A ++ Month.sellOps R.taxable (fun _ x => x) B := fun A B => by simp [Month.sellOps]
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hsa, Books.run_append, he1]
        simp only [Option.bind_some]
        rw [he2]
        rfl
      · rw [hc2, hc1]
        simp only [Function.update_self]
        rw [cash_add, Finset.sum_range_succ]
      · intro j d hd
        simp [sumUpTo, Pi.add_apply, hg1 j d hd, hg2 j d hd]
      · by_cases hin : i = n
        · subst hin
          rw [hs2]
          simp
        · exact hs1 i (by omega)
  obtain ⟨b', k', h1, h2, h3, h4, h5, h6⟩ := key (cnt s) le_rfl
  refine ⟨b', k', h1, h2.of_eq (fun s' i' hi' => ?_), h3, fun j d hd => ?_, h5, fun i hi => ?_⟩
  · by_cases h : s' = s
    · subst h; simp [hi']
    · simp [h]
  · rw [h4 j d hd, sumUpTo_gain, sumUpTo_left]
    exact ⟨rfl, rfl⟩
  · exact h6 i hi

end Reading

end Merrillfront.Simulator.Ledger.Lots
