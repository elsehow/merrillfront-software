module

public import Merrillfront.Simulator.Ledger.LotsPassSpec
public import Merrillfront.Simulator.Ledger.Month

/-!
# The death's passing of the real lots, at the household level

The shell's `Inherited` holds the two sleeves' lots; its `pass` is the sleeve's `lots::pass`. Here
that is the model `inheritingPass`, and `BequestJournal` is proved of it from `pass_spec`, under one
statement about how the household's books read the sleeves' shards (`Reading`): that a script run
on every shard of one sleeve, and the gain the shards realized in sum, is a script on the household
books with the same gain, cash and reading.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Lots

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly.Scheduled
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month

/-- One sleeve of the real lots: its index and its shards. -/
structure Sleeve where
  index : books.lots.Index
  shards : Slice books.Books

/-- The taxable lots at a death (`Inherited`): the two sleeves, what the US steps up in each holding,
and the exchange rate. -/
structure Inheriting where
  sleeves : Fin 2 → Sleeve
  steps : Array (Option books.lots.Step) 3#usize
  fx : U64

/-- The sleeve's passing, as the shell calls it. -/
def inheritingPass (lots : Inheriting) (sleeve died : Usize) (deemed : Bool) (quote : U64) :
    Result (I64 × Inheriting) :=
  if h : sleeve.val < 2 then do
    let (gain, index', shards') ←
      books.lots.pass inheritBook poolBook (lots.sleeves ⟨sleeve.val, h⟩).index
        (lots.sleeves ⟨sleeve.val, h⟩).shards died lots.steps deemed quote lots.fx
    Result.ok (gain, { lots with sleeves := Function.update lots.sleeves ⟨sleeve.val, h⟩ ⟨index', shards'⟩ })
  else Result.fail Error.panic

/-- The bequest of the real lots. -/
def inheritingBI : books.ledger.Bequest Inheriting := ⟨inheritingPass⟩

variable {W Z : Type}

/-- Both sleeves' lots stand for books. -/
def Inheriting.Stand (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) : Prop :=
  ∀ s, LotsInv (lots.sleeves s).index (lots.sleeves s).shards (bs s)

/-- **How the household's books read the sleeves' shards.** `Agree bs b`: the household books `b`
read the shard books `bs`. A script run on every shard of one sleeve that moves no cash gives a
script on the household books that moves none, reads the new shard books, and realizes on the
decedent in the pooling country the sum of the shards' gains there. -/
structure Reading (J P Sec Z W : Type) [DecidableEq J] [DecidableEq P] [DecidableEq Sec] (N : ℕ) (canada : J)
    (person : Fin 2 → P) where
  Agree : (Fin 2 → ℕ → RustSpecBooks 2 Z) → Books J P (Fin N) Sec W → Prop
  agree_cash : ∀ bs b c, Agree bs (withCash b c) ↔ Agree bs b
  compose : ∀ bs b, Agree bs b → ∀ (s : Fin 2) (n : ℕ) (d : Fin 2) (bm : ℕ → RustSpecBooks 2 Z)
    (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)) (k : ℕ → Fin 2 → ℕ → Change),
    (∀ i, i < n → (bs s i).run (e i) = some (bm i, k i)) →
    (∀ i, i < n → (bm i).holdings.cash = (bs s i).holdings.cash) →
    ∃ (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k' : J → P → Change),
      b.run e' = some (b', k') ∧ Agree (Function.update bs s bm) b' ∧
        b'.holdings.cash = b.holdings.cash ∧
        (k' canada (person d)).gain = ∑ i ∈ Finset.range n, (k i 1 d.val).gain

/-- The specification of the real lots at the household level. -/
def inheritingSpec {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {canada : J}
    {person : Fin 2 → P} (R : Reading J P Sec Z W N canada person) (taxable : Fin N)
    (sleeve : Fin 2 → Sec) : Spec J P Sec W N Inheriting where
  LInv lots := ∃ bs : Fin 2 → ℕ → RustSpecBooks 2 Z, lots.Stand bs
  Rep lots b := ∃ bs : Fin 2 → ℕ → RustSpecBooks 2 Z, lots.Stand bs ∧ R.Agree bs b
  rep_cash lots b c := by
    constructor
    · rintro ⟨bs, h, a⟩; exact ⟨bs, h, (R.agree_cash bs b c).mp a⟩
    · rintro ⟨bs, h, a⟩; exact ⟨bs, h, (R.agree_cash bs b c).mpr a⟩
  taxable := taxable
  sleeve := sleeve
  PassRange lots s died _ quote := ∀ bs : Fin 2 → ℕ → RustSpecBooks 2 Z, lots.Stand bs → ∀ h : s.val < 2,
    PassFits (lots.sleeves ⟨s.val, h⟩).index (bs ⟨s.val, h⟩) died.val quote.val lots.fx.val

/-- What the sleeve's passing does. -/
theorem inheritingPass_spec (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (st : lots.Stand bs)
    (sleeve died : Usize) (hs : sleeve.val < 2) (hd : died.val < 2) (deemed : Bool) (quote : U64)
    (fits : PassFits (lots.sleeves ⟨sleeve.val, hs⟩).index (bs ⟨sleeve.val, hs⟩) died.val quote.val lots.fx.val) :
    inheritingPass lots sleeve died deemed quote ⦃ out =>
      ∃ (bm : ℕ → RustSpecBooks 2 Z) (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)) (k : ℕ → Fin 2 → ℕ → Change),
        Walk (out.2.sleeves ⟨sleeve.val, hs⟩).shards (bs ⟨sleeve.val, hs⟩) bm e k ∧
        (∀ s, s ≠ (⟨sleeve.val, hs⟩ : Fin 2) → out.2.sleeves s = lots.sleeves s) ∧
        LotsInv (out.2.sleeves ⟨sleeve.val, hs⟩).index (out.2.sleeves ⟨sleeve.val, hs⟩).shards bm ∧
        out.1.val = ∑ i ∈ Finset.range (lots.sleeves ⟨sleeve.val, hs⟩).shards.length, (k i 1 died.val).gain ∧
        ((∀ i, (bm i).holdings.cash = (bs ⟨sleeve.val, hs⟩ i).holdings.cash) ∧
        out.2.fx = lots.fx ∧
        (out.2.sleeves ⟨sleeve.val, hs⟩).shards.length =
          (lots.sleeves ⟨sleeve.val, hs⟩).shards.length) ⦄ := by
  unfold inheritingPass
  simp only [hs, ↓reduceDIte]
  step with pass_spec (st ⟨sleeve.val, hs⟩) died hd lots.steps deemed quote lots.fx fits as
    ⟨gain, index', shards', bm, e, k, w, li, hg, hc, hlen⟩
  refine ⟨bm, e, k, ?_, ?_, ?_, hg, hc, ?_⟩
  · simpa using w
  · intro s hne; simp [Function.update_of_ne hne]
  · simpa using li
  · simpa using hlen

/-- **The bequest of the real lots meets its contract**, given how the household's books read the
shards. -/
theorem inheritingBequest {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    {canada : J} {person : Fin 2 → P} (R : Reading J P Sec Z W N canada person) (taxable : Fin N)
    (sleeve : Fin 2 → Sec) :
    BequestJournal inheritingBI (inheritingSpec R taxable sleeve) canada person := by
  constructor
  · intro lots ⟨bs, st⟩ sleeve' died deemed quote hs hd hr
    have fits := hr bs st hs
    obtain ⟨out, hout, bm, e, k, w, other, li, hg, hc⟩ :=
      spec_ok_val (inheritingPass_spec lots bs st sleeve' died hs hd deemed quote fits)
    obtain ⟨gain, lots'⟩ := out
    refine ⟨gain, lots', hout, Function.update bs ⟨sleeve'.val, hs⟩ bm, fun s' => ?_⟩
    by_cases h : s' = ⟨sleeve'.val, hs⟩
    · subst h; simpa using li
    · rw [Function.update_of_ne h, other s' h]; exact st s'
  · intro lots _ sleeve' died deemed quote hs hd hr gain lots' hpass b ⟨bs, st, ag⟩
    have fits := hr bs st hs
    obtain ⟨out, hout, bm, e, k, w, other, li, hg, hc⟩ :=
      spec_ok_val (inheritingPass_spec lots bs st sleeve' died hs hd deemed quote fits)
    obtain ⟨gain0, lots0⟩ := out
    have hpass' : inheritingPass lots sleeve' died deemed quote = Result.ok (gain, lots') := hpass
    rw [hout] at hpass'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpass')
    obtain ⟨e', b', k', hrun, ag', hcash, hgain⟩ := R.compose bs b ag ⟨sleeve'.val, hs⟩
      (lots.sleeves ⟨sleeve'.val, hs⟩).shards.length ⟨died.val, hd⟩ bm e k
      (fun i _ => w.2 i) (fun i _ => hc.1 i)
    refine ⟨e', b', k', hrun, ⟨Function.update bs ⟨sleeve'.val, hs⟩ bm, fun s' => ?_, ag'⟩, hcash, ?_⟩
    · by_cases h : s' = ⟨sleeve'.val, hs⟩
      · subst h; simpa using li
      · rw [Function.update_of_ne h, other s' h]; exact st s'
    · rw [hgain]; exact hg.symm

/-- **The range at a death, read at the state before**: each sleeve's passing is in range at the real
lots as they are when the death comes (the second sleeve's range does not depend on the first sleeve's
passing, which leaves it alone). -/
theorem deathPre_of {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    {canada : J} {person : Fin 2 → P} (R : Reading J P Sec Z W N canada person) (taxable : Fin N)
    (sleeve : Fin 2 → Sec) {S : Type} (s : MState (inheritingSpec R taxable sleeve) S) (a : DeathArgs)
    (h : ∀ ev, a.death = some ev → ev.decedent.val < 2 ∧ ∀ q0 q1, a.quote.val = [q0, q1] →
      (inheritingSpec R taxable sleeve).PassRange s.lots 0#usize ev.decedent ev.deemed q0 ∧
      (inheritingSpec R taxable sleeve).PassRange s.lots 1#usize ev.decedent ev.deemed q1) :
    DeathPre inheritingBI (inheritingSpec R taxable sleeve) s a := by
  intro ev hev
  obtain ⟨hd, hr⟩ := h ev hev
  refine ⟨hd, fun q0 q1 hq => ⟨(hr q0 q1 hq).1, fun g0 l1 h0 => ?_⟩⟩
  obtain ⟨bs0, st0⟩ := s.inv
  have z : (0#usize).val < 2 := by simp
  have fits0 := (hr q0 q1 hq).1 bs0 st0 z
  obtain ⟨out, hout, bm, e, k, w, other, li, hg, hc⟩ :=
    spec_ok_val (inheritingPass_spec s.lots bs0 st0 0#usize ev.decedent z hd ev.deemed q0 fits0)
  have h0' : inheritingPass s.lots 0#usize ev.decedent ev.deemed q0 = Result.ok (g0, l1) := h0
  rw [hout] at h0'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h0')
  intro bs' st' h1
  have sl1 : out.2.sleeves ⟨(1#usize).val, h1⟩ = s.lots.sleeves ⟨(1#usize).val, h1⟩ :=
    other _ (by simp)
  have stand : s.lots.Stand (Function.update bs' ⟨(0#usize).val, z⟩ (bs0 ⟨(0#usize).val, z⟩)) := by
    intro s'
    fin_cases s'
    · simpa using st0 ⟨0, by omega⟩
    · rw [Function.update_of_ne (by simp)]
      have := st' ⟨(1#usize).val, h1⟩
      rw [sl1] at this
      exact this
  have := (hr q0 q1 hq).2 _ stand h1
  rw [Function.update_of_ne (by simp)] at this
  rw [sl1, hc.2.1]
  exact this

end Merrillfront.Simulator.Ledger.Lots
