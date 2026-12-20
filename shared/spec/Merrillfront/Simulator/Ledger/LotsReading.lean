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
security, and each of the two owners holding the same number of its shares. Nothing at a slot is
nothing at the other. -/
def BlkRel (s : Fin 2) : Option (Option (Block ℕ ℕ)) → Option (Option (Block P Sec)) → Prop
  | some (some x), y => ∃ y', y = some (some y') ∧ y'.security = R.secOf s x.security ∧
      ∀ m : Fin 2, y'.owners.weightOf (R.person m) = x.owners.weightOf m.val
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
  obtain ⟨y, hy, hysec, hyw⟩ : ∃ y, (b.holdings.lots R.taxable)[slotOf s i a slot]? = some (some y) ∧
      y.security = R.secOf s held.security ∧ ∀ m : Fin 2, y.owners.weightOf (R.person m) = held.owners.weightOf m.val := by
    have := ag.blocks s i a slot hi hlt
    rw [found] at this
    obtain ⟨y, hy, h1, h2⟩ := this
    exact ⟨y, hy, h1, h2⟩
  have wd : y.owners.weightOf (R.who d) = held.owners.weightOf d := by
    rw [R.who_eq hd]; exact hyw ⟨d, hd⟩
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
  · intro s1 i1 a1 n1 h1 l1
    simp only [hlen] at l1
    rw [hL, hhL]
    by_cases e : s1 = s ∧ i1 = i ∧ a1 = a ∧ n1 = slot
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      simp only [and_self, ↓reduceIte]
      refine ⟨_, rfl, ?_, ?_⟩
      · simp [Block.pass, hysec]
      · intro m
        have hm := m.2
        rw [Block.pass, Block.pass]
        simp only [Ownership.weightOf_passShares]
        rw [Ownership.partOf_single' _ (R.who heir) rfl, Ownership.partOf_single' o heir ho]
        rw [hyw m, wd]
        have e1 : R.person m = R.who heir ↔ m.val = heir := by
          rw [R.who_eq hh]
          constructor
          · intro h; have := R.person_inj h; simpa using congrArg Fin.val this
          · intro h; congr 1; exact Fin.ext h
        have e2 : R.person m = R.who d ↔ m.val = d := by
          rw [R.who_eq hd]
          constructor
          · intro h; have := R.person_inj h; simpa using congrArg Fin.val this
          · intro h; congr 1; exact Fin.ext h
        simp only [e1, e2]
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
  blocks := by
    intro s i a n h1 l1
    rw [hl s i h1] at l1 ⊢
    rw [hbl]
    exact ag.blocks s i a n h1 l1
  recs := by
    intro j s i m h1
    rw [hl s i h1, hr s i h1, hbr]
    exact ag.recs j s i m h1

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

variable [DecidableEq J] in
/-- **A script of one shard is a script of the household.** -/
theorem Agree.run {s : Fin 2} {i : ℕ} (hi : i < cnt s) :
    ∀ (l : List (Books.Op (Fin 2) ℕ Acct ℕ)) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z)
      (b : Books J P (Fin N) Sec W), R.Agree slotOf cnt bs b → (∀ op ∈ l, Kind i op) →
      ∀ (c : RustSpecBooks 2 Z) (ch : Fin 2 → ℕ → Change), (bs s i).run l = some (c, ch) →
      ∃ (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
        b.run e' = some (b', k') ∧ R.Agree slotOf cnt (setShard bs s i c) b' ∧
          b'.holdings.cash = b.holdings.cash ∧ ∀ d, d < 2 → (k' R.canada (R.who d)).gain = (ch 1 d).gain
  | [], bs, b, ag, _, c, ch, hrun => by
    simp only [Books.run, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨[], b, 0, rfl, ?_, rfl, fun d _ => rfl⟩
    simpa [setShard] using ag
  | op :: rest, bs, b, ag, hk, c, ch, hrun => by
    obtain ⟨⟨c1, ch1⟩, hst, hrest⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨⟨c2, ch2⟩, hr2, he⟩ := Option.map_eq_some_iff.mp hrest
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨e1, b1, k1, he1, ag1, hc1, hg1⟩ := ag.step hi (hk op (by simp)) hst
    have hsh : (setShard bs s i c1) s i = c1 := by simp [setShard_apply]
    rw [← hsh] at hr2
    obtain ⟨e2, b2, k2, he2, ag2, hc2, hg2⟩ :=
      Agree.run hi rest (setShard bs s i c1) b1 ag1 (fun o ho => hk o (by simp [ho])) c2 ch2 hr2
    rw [setShard_setShard] at ag2
    refine ⟨e1 ++ e2, b2, k1 + k2, ?_, ag2, by rw [hc2, hc1], fun d hd => ?_⟩
    · rw [Books.run_append, he1]
      simp [he2]
    · have a1 := hg1 d hd
      have a2 := hg2 d hd
      simp only [Pi.add_apply, Change.gain_add, a1, a2]

variable [DecidableEq J] in
/-- **The scripts of the first `n` shards of a sleeve are a script of the household**, which realizes in
Canada on each owner the sum of what the shards realized there. -/
theorem Agree.compose (ag : R.Agree slotOf cnt bs b) (s : Fin 2) (bm : ℕ → RustSpecBooks 2 Z)
    (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)) (k : ℕ → Fin 2 → ℕ → Change)
    (hrun : ∀ i, i < cnt s → (bs s i).run (e i) = some (bm i, k i)) (hk : Kinds e) :
    ∃ (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
      b.run e' = some (b', k') ∧ R.Agree slotOf cnt (Function.update bs s bm) b' ∧
        b'.holdings.cash = b.holdings.cash ∧
        ∀ d, d < 2 → (k' R.canada (R.who d)).gain = ∑ i ∈ Finset.range (cnt s), (k i 1 d).gain := by
  have key : ∀ n, n ≤ cnt s → ∃ (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W)
      (k' : J → P → Change), b.run e' = some (b', k') ∧
        R.Agree slotOf cnt (fun s' i' => if s' = s ∧ i' < n then bm i' else bs s' i') b' ∧
        b'.holdings.cash = b.holdings.cash ∧
        ∀ d, d < 2 → (k' R.canada (R.who d)).gain = ∑ i ∈ Finset.range n, (k i 1 d).gain := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨[], b, 0, rfl, ?_, rfl, fun d _ => by simp⟩
      simpa using ag
    | succ n ih =>
      intro hn
      obtain ⟨e1, b1, k1, he1, ag1, hc1, hg1⟩ := ih (by omega)
      obtain ⟨e2, b2, k2, he2, ag2, hc2, hg2⟩ := Agree.run (R := R) (by omega : n < cnt s) (e n)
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
      refine ⟨e1 ++ e2, b2, k1 + k2, ?_, ag2, by rw [hc2, hc1], fun d hd => ?_⟩
      · rw [Books.run_append, he1]
        simp [he2]
      · simp only [Pi.add_apply, Change.gain_add, hg1 d hd, hg2 d hd, Finset.sum_range_succ]
  obtain ⟨e', b', k', h1, h2, h3, h4⟩ := key (cnt s) le_rfl
  refine ⟨e', b', k', h1, h2.of_eq (fun s' i' hi' => ?_), h3, h4⟩
  by_cases h : s' = s
  · subst h; simp [hi']
  · simp [h]

end Reading

end Merrillfront.Simulator.Ledger.Lots
