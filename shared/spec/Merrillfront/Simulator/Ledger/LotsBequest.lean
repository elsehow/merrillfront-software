module

public import Merrillfront.Simulator.Ledger.LotsReading
public import Merrillfront.Simulator.Ledger.Month

/-!
# The death's passing of the real lots, at the household level

The shell's `Inherited` holds the two sleeves' lots; its `pass` is the sleeve's `lots::pass`. Here
that is the model `inheritingPass`, and `BequestJournal` is proved of it from `pass_spec`, under the
layout of the household's books (`Reading`): every operation of the scripts the shards run is the
same operation on the household with its keys renamed (`Reading.Agree.compose`).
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
  /-- The month's date, as the day the lots' acquisitions are dated. -/
  day : U64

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

/-- The specification of the real lots at the household level. The security of sleeve `s` (what its
purchases buy) is the security of its purchase pool `pool s`, in the household's naming. The taxable
account's holding apportions a purchase as each sleeve's purchase holding does (`MapsParts`). A listed
sale sells each pick's units out of the household's slot that a reading of the lots puts the pick's lot
in (`Picked`), shard by shard; two slots alike in their security, owners and records can each be the
one a reading names, and either is right, since nothing the law or the household's books read can tell
them apart. -/
def inheritingSpec {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ) : Spec J P Sec W N Inheriting where
  LInv lots := ∃ bs : Fin 2 → ℕ → RustSpecBooks 2 Z, lots.Stand bs ∧
    ∀ s, (lots.sleeves s).index.purchase_pool.val = pool s
  Rep lots b := ∃ (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ),
    lots.Stand bs ∧ R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b ∧
    ∀ s, Ownership.MapsParts R.who (b.holdings.holding R.taxable).ownership
      ((bs s (pool s / 8)).holdings.holding (Acct.of books.lots.PURCHASE_HOLDING)).ownership
  rep_cash lots b c := by
    have h : ∀ (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z),
        R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs (withCash b c) ↔
        R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b := fun slotOf bs =>
      ⟨fun ag => ag.congr (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        rfl rfl rfl rfl, fun ag => ag.congr (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) rfl rfl rfl rfl⟩
    constructor
    · rintro ⟨bs, sl, h1, a, o⟩; exact ⟨bs, sl, h1, (h sl bs).mp a, o⟩
    · rintro ⟨bs, sl, h1, a, o⟩; exact ⟨bs, sl, h1, (h sl bs).mpr a, o⟩
  taxable := R.taxable
  rep_frame lots b b' hrep hl hh hw hp hr := by
    obtain ⟨bs, sl, h1, a, o⟩ := hrep
    exact ⟨bs, sl, h1, a.frame hl hw hp hr, fun s => by rw [hh]; exact o s⟩
  sleeve := fun s => R.secOf s (pool s)
  held := R.held
  InSleeve s sec := ∃ p, R.secOf s p = sec
  apart sec := by
    rintro ⟨p, rfl⟩ ⟨p', e⟩
    exact absurd (R.secOf_inj _ _ _ _ e).1 (by decide)
  Priced lots s picks q charge := ∃ hs : s < 2, ∀ p ∈ picks.val, ∀ t,
    (lots.sleeves ⟨s, hs⟩).index.lots.val[p.place.val]? = some t →
      p.charge.val = charge (R.secOf ⟨s, hs⟩ t.pool.val) ∧
      p.order.val = ((picks.val.filter fun p' =>
        ((lots.sleeves ⟨s, hs⟩).index.lots.val[p'.place.val]?).map (·.pool.val) = some t.pool.val).map
          (·.units.val)).sum ∧
      p.order.val * q ≤ Merrillfront.Simulator.Ledger.perCent * Merrillfront.Simulator.Ledger.top
  Picked lots s picks b slots := ∃ hs : s < 2, ∃ (bs : Fin 2 → ℕ → RustSpecBooks 2 Z)
      (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ), lots.Stand bs ∧
      R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b ∧
      ∃ tickets : List (books.lots.Ticket books.lots.Scheduling × ℕ),
        tickets.map (fun x => (some x.1, x.2)) =
          picks.val.map (fun p => ((lots.sleeves ⟨s, hs⟩).index.lots.val[p.place.val]?, p.units.val)) ∧
        slots = ((List.range (lots.sleeves ⟨s, hs⟩).shards.length).flatMap fun i =>
          tickets.filter fun x => x.1.pool.val / 8 = i).map
            fun x => (slotOf ⟨s, hs⟩ (x.1.pool.val / 8) (Acct.of x.1.holding) x.1.slot.val, x.2)
  day lots := lots.day.val
  counted lots x := R.proceeds fun i : Fin 2 =>
    if i = 0 then x else (Merrillfront.Simulator.Ledger.convertV x lots.fx.val).getD 0
  PassRange lots s died _ quote := ∀ bs : Fin 2 → ℕ → RustSpecBooks 2 Z, lots.Stand bs → ∀ h : s.val < 2,
    PassFits (lots.sleeves ⟨s.val, h⟩).index (bs ⟨s.val, h⟩) died.val quote.val lots.fx.val

/-- What the sleeve's passing does. -/
theorem inheritingPass_spec (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (st : lots.Stand bs)
    (sleeve died : Usize) (hs : sleeve.val < 2) (hd : died.val < 2) (deemed : Bool) (quote : U64)
    (fits : PassFits (lots.sleeves ⟨sleeve.val, hs⟩).index (bs ⟨sleeve.val, hs⟩) died.val quote.val lots.fx.val) :
    inheritingPass lots sleeve died deemed quote ⦃ out =>
      ∃ (bm : ℕ → RustSpecBooks 2 Z) (e : ℕ → List (Books.Op (Fin 2) ℕ Acct ℕ)) (k : ℕ → Fin 2 → ℕ → Change),
        Walk Kind (out.2.sleeves ⟨sleeve.val, hs⟩).shards (bs ⟨sleeve.val, hs⟩) bm e k ∧
        (∀ s, s ≠ (⟨sleeve.val, hs⟩ : Fin 2) → out.2.sleeves s = lots.sleeves s) ∧
        LotsInv (out.2.sleeves ⟨sleeve.val, hs⟩).index (out.2.sleeves ⟨sleeve.val, hs⟩).shards bm ∧
        out.1.val = ∑ i ∈ Finset.range (lots.sleeves ⟨sleeve.val, hs⟩).shards.length, (k i 1 died.val).gain ∧
        ((∀ i, (bm i).holdings.cash = (bs ⟨sleeve.val, hs⟩ i).holdings.cash) ∧
        out.2.fx = lots.fx ∧
        (out.2.sleeves ⟨sleeve.val, hs⟩).shards.length =
          (lots.sleeves ⟨sleeve.val, hs⟩).shards.length ∧
        (out.2.sleeves ⟨sleeve.val, hs⟩).index.purchase_pool = (lots.sleeves ⟨sleeve.val, hs⟩).index.purchase_pool ∧
        (bm ((lots.sleeves ⟨sleeve.val, hs⟩).index.purchase_pool.val / 8)).holdings.holding
          (Acct.of books.lots.PURCHASE_HOLDING) = Holding.inCommon (sole (1 - died.val)) ∧
        Passed (lots.sleeves ⟨sleeve.val, hs⟩).shards.length (bs ⟨sleeve.val, hs⟩) bm died.val (1 - died.val)
          (passTarget (lots.sleeves ⟨sleeve.val, hs⟩).index (bs ⟨sleeve.val, hs⟩) lots.steps deemed died.val
            (1 - died.val) quote.val lots.fx.val)) ⦄ := by
  unfold inheritingPass
  simp only [hs, ↓reduceDIte]
  step with pass_spec' (st ⟨sleeve.val, hs⟩) died hd lots.steps deemed quote lots.fx fits as
    ⟨gain, index', shards', bm, e, k, w, li, hg, hc, hlen, hp, hho, hpassed⟩
  refine ⟨bm, e, k, ?_, ?_, ?_, hg, hc, ?_⟩
  · simpa using w
  · intro s hne; simp [Function.update_of_ne hne]
  · simpa using li
  · exact ⟨by simpa using hlen, by simpa using hp, by simpa using hho, hpassed⟩

/-- One sleeve's passing, on the books `b` that agree with the lots: the household's script, the books
after it and the shards they read. -/
theorem inheritingPass_reads {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (R : Reading J P Sec N) (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (st : lots.Stand bs)
    (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (b : Books J P (Fin N) Sec W)
    (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs b)
    (sleeve died : Usize) (hs : sleeve.val < 2) (hd : died.val < 2) (deemed : Bool) (quote : U64)
    (fits : PassFits (lots.sleeves ⟨sleeve.val, hs⟩).index (bs ⟨sleeve.val, hs⟩) died.val quote.val lots.fx.val)
    (gain : I64) (lots' : Inheriting) (hpass : inheritingPass lots sleeve died deemed quote = Result.ok (gain, lots')) :
    ∃ (bm : ℕ → RustSpecBooks 2 Z) (e' : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W)
      (k' : J → P → Change),
      lots'.Stand (Function.update bs ⟨sleeve.val, hs⟩ bm) ∧
      R.Agree slotOf (fun s => (lots'.sleeves s).shards.length) (Function.update bs ⟨sleeve.val, hs⟩ bm) b' ∧
      b.run e' = some (b', k') ∧ b'.holdings.cash = b.holdings.cash ∧
      (∀ s, s ≠ (⟨sleeve.val, hs⟩ : Fin 2) → lots'.sleeves s = lots.sleeves s) ∧
      (lots'.sleeves ⟨sleeve.val, hs⟩).index.purchase_pool = (lots.sleeves ⟨sleeve.val, hs⟩).index.purchase_pool ∧
      (bm ((lots.sleeves ⟨sleeve.val, hs⟩).index.purchase_pool.val / 8)).holdings.holding
        (Acct.of books.lots.PURCHASE_HOLDING) = Holding.inCommon (sole (1 - died.val)) ∧
      (k' R.canada (R.who died.val)).gain = gain.val ∧
      Passed (lots.sleeves ⟨sleeve.val, hs⟩).shards.length (bs ⟨sleeve.val, hs⟩) bm died.val (1 - died.val)
        (passTarget (lots.sleeves ⟨sleeve.val, hs⟩).index (bs ⟨sleeve.val, hs⟩) lots.steps deemed died.val
          (1 - died.val) quote.val lots.fx.val) := by
  obtain ⟨out, hout, bm, e, k, w, other, li, hg, hc⟩ :=
    spec_ok_val (inheritingPass_spec lots bs st sleeve died hs hd deemed quote fits)
  obtain ⟨gain0, lots0⟩ := out
  rw [hout] at hpass
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpass)
  obtain ⟨e', b', k', hrun, ag', hcash, hgain⟩ := ag.compose ⟨sleeve.val, hs⟩ bm e k
    (fun i _ => w.2.1 i) w.2.2
  have hcnt : (fun s => (lots0.sleeves s).shards.length) = fun s => (lots.sleeves s).shards.length := by
    funext s'
    by_cases h : s' = ⟨sleeve.val, hs⟩
    · subst h; exact hc.2.2.1
    · rw [other s' h]
  refine ⟨bm, e', b', k', ?_, ?_, hrun, hcash, other, hc.2.2.2.1, hc.2.2.2.2.1, ?_, hc.2.2.2.2.2⟩
  · intro s'
    by_cases h : s' = ⟨sleeve.val, hs⟩
    · subst h; simpa using li
    · rw [Function.update_of_ne h, other s' h]; exact st s'
  · rw [hcnt]; exact ag'
  · rw [hgain died.val hd]; exact hg.symm

/-- **The bequest of the real lots meets its contract.** -/
theorem inheritingBequest {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ) :
    BequestJournal inheritingBI (inheritingSpec (W := W) (Z := Z) R pool) R.canada R.person := by
  constructor
  · intro lots ⟨bs, st, hpool⟩ sleeve' died deemed quote hs hd hr
    have fits := hr bs st hs
    obtain ⟨out, hout, bm, e, k, w, other, li, hg, hc⟩ :=
      spec_ok_val (inheritingPass_spec lots bs st sleeve' died hs hd deemed quote fits)
    obtain ⟨gain, lots'⟩ := out
    refine ⟨gain, lots', hout, Function.update bs ⟨sleeve'.val, hs⟩ bm, fun s' => ?_, fun s' => ?_⟩
    · by_cases h : s' = ⟨sleeve'.val, hs⟩
      · subst h; simpa using li
      · rw [Function.update_of_ne h, other s' h]; exact st s'
    · by_cases h : s' = ⟨sleeve'.val, hs⟩
      · subst h; rw [hc.2.2.2.1]; exact hpool _
      · rw [other s' h]; exact hpool s'
  · intro lots ⟨bs0, st0, hpool⟩ died deemed q0 q1 hd hr0 g0 l1 h0 hr1 g1 l2 h1 b ⟨bs, slotOf, st, ag, own⟩
    have z : (0#usize).val < 2 := by simp
    have o : (1#usize).val < 2 := by simp
    obtain ⟨bm0, e0, b1, k0, st1, ag1, run0, cash0, other0, pool0, hold0, gain0, -⟩ :=
      inheritingPass_reads R lots bs st slotOf b ag 0#usize died z hd deemed q0 (hr0 bs st z) g0 l1 h0
    obtain ⟨bm1, e1, b2, k1, st2, ag2, run1, cash1, other1, pool1, hold1, gain1, -⟩ :=
      inheritingPass_reads R l1 _ st1 slotOf b1 ag1 1#usize died o hd deemed q1 (hr1 _ st1 o) g1 l2 h1
    let heir : Holding P := Holding.inCommon (Ownership.sole (R.who (1 - died.val)))
    let rt : Books.Op J P (Fin N) Sec :=
      Books.Op.retitle (Function.update b2.holdings.holding R.taxable heir)
    let b3 := b2.retitle (Function.update b2.holdings.holding R.taxable heir)
    have run2 : b2.run [rt] = some (b3, 0 + 0) := by
      simp [Books.run, Books.step, b3, rt, change_add_zero]
    have hh3 : b3.holdings.holding R.taxable = heir := by simp [b3, Books.retitle]
    have ag3 : R.Agree slotOf (fun s => (l2.sleeves s).shards.length)
        (Function.update (Function.update bs ⟨(0#usize).val, z⟩ bm0) ⟨(1#usize).val, o⟩ bm1) b3 :=
      ag2.congr (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl rfl rfl rfl
    have mapsHeir : ∀ x : Holding ℕ, x = Holding.inCommon (sole (1 - died.val)) →
        Ownership.MapsParts R.who heir.ownership x.ownership := by
      intro x hx; subst hx; exact Ownership.MapsTo.parts rfl
    refine ⟨e0 ++ e1 ++ [rt], b3, (k0 + k1) + (0 + 0), ?_, ⟨_, slotOf, st2, ag3, ?_⟩, ?_, ?_⟩
    · rw [Books.run_append, Books.run_append, run0]
      simp [run1, run2]
    · have hp0 : (lots.sleeves ⟨(0#usize).val, z⟩).index.purchase_pool.val = pool ⟨(0#usize).val, z⟩ := hpool _
      have hp1 : (l1.sleeves ⟨(1#usize).val, o⟩).index.purchase_pool.val = pool ⟨(1#usize).val, o⟩ := by
        rw [other0 ⟨(1#usize).val, o⟩ (by simp)]; exact hpool _
      rw [hp0] at hold0
      rw [hp1] at hold1
      intro s'
      rcases Reading.fin2_cases s' with rfl | rfl
      · have e : (Function.update (Function.update bs ⟨(0#usize).val, z⟩ bm0) ⟨(1#usize).val, o⟩ bm1) 0 = bm0 := by
          rw [Function.update_of_ne (by simp)]
          exact Function.update_self ..
        rw [e, hh3]
        exact mapsHeir _ hold0
      · have e : (Function.update (Function.update bs ⟨(0#usize).val, z⟩ bm0) ⟨(1#usize).val, o⟩ bm1) 1 = bm1 :=
          Function.update_self ..
        rw [e, hh3]
        exact mapsHeir _ hold1
    · exact cash1.trans cash0
    · have := R.who_eq hd
      rw [← this]
      have g0' := gain0
      have g1' := gain1
      simp [g0', g1']

/-- **The range at a death, read at the state before**: each sleeve's passing is in range at the real
lots as they are when the death comes (the second sleeve's range does not depend on the first sleeve's
passing, which leaves it alone). -/
theorem deathPre_of {J P Sec : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
    (R : Reading J P Sec N) (pool : Fin 2 → ℕ) {S : Type}
    (s : MState (inheritingSpec (W := W) (Z := Z) R pool) S) (a : DeathArgs)
    (h : ∀ ev, a.death = some ev → ev.decedent.val < 2 ∧ ∀ q0 q1, a.quote.val = [q0, q1] →
      (inheritingSpec (W := W) (Z := Z) R pool).PassRange s.lots 0#usize ev.decedent ev.deemed q0 ∧
      (inheritingSpec (W := W) (Z := Z) R pool).PassRange s.lots 1#usize ev.decedent ev.deemed q1) :
    DeathPre inheritingBI (inheritingSpec (W := W) (Z := Z) R pool) s a := by
  intro ev hev
  obtain ⟨hd, hr⟩ := h ev hev
  refine ⟨hd, fun q0 q1 hq => ⟨(hr q0 q1 hq).1, fun g0 l1 h0 => ?_⟩⟩
  obtain ⟨bs0, st0, -⟩ := s.inv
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
