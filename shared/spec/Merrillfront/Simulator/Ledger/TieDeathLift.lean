module

public import Merrillfront.Simulator.Ledger.TieDeathMatch

/-!
# A death keeps the month's correspondence of the taxable lots

The month's correspondence reads the household's books by the real lots (`LotsCorr`, which for the real
sleeves is `inheritingSpec.Rep`). `death_keeps_lotsCorr` (in `TieDeathMatch.lean`) says a death keeps it,
for the shards and slots of one reading and what `DeathInput` says the two deaths are told alike. Here the
clauses of `DeathInput` that follow from the correspondence and from what the ledger's death accepts
(`DeathPre`) are discharged: the size each sleeve's passing is proved for (`fits`, from `DeathPre`), and
who takes the dead owner's share of a joint taxable account (`sole`, from the holding clause of the
correspondence). What is left is said of the current household and the death's inputs, or of the law.

The death is one with a survivor: the dead owner's share of the taxable account passes to the other
owner. The last death, which leaves no owner of the two, is not covered.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly Merrillfront.Monthly.Scheduled
  Merrillfront.Simulator.Ledger.Lots Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month

variable {J P Sec W Status Item Carry : Type} {Rates : J → Type} {year : TaxYear}
  [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] {N : ℕ} {Z : Type}

/-- **The share of each holding's lots the ledger is told the US steps up, on one reading**: for each
block of the shards `bs`, read by the household's books at the slots `slotOf`, the fraction of it the US law
counts as the dead owner's `m`'s is the step's share over the rate (`DeathInput.share`). -/
def StepShares (R : Lots.Reading J P Sec N) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (lots : Inheriting)
    (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (h : Household J P (Fin N) Sec W Status Item Carry)
    (law : Laws J P W Status Rates year) (m : Fin 2) : Prop :=
  ∀ (s : Fin 2) (i : ℕ) (a : Acct) (n : ℕ) (y : Block P Sec), i < (lots.sleeves s).shards.length →
    n < ((bs s i).holdings.lots a).length →
    (h.books.holdings.lots R.taxable)[slotOf s i a n]? = some (some y) →
    (stepReach h law (R.person m) R.us (R.person m) (.lot R.taxable (slotOf s i a n)) R.taxable
        (slotOf s i a n) y +
      stepReach h law (R.person m) R.us (R.person (1 - m)) (.lot R.taxable (slotOf s i a n)) R.taxable
        (slotOf s i a n) y) * rate =
      (stepShare lots.steps a).getD 0 * (y.shares * stepParts h law (R.person m) R.us)

/-- An amount that is `w` parts in `T` of `V` is `sh` parts in the rate of it, where the two fractions are one. -/
theorem share_of_total {S r w T V sh : ℕ} (pos : 0 < T) (whole : S * T = w * V) (frac : w * r = sh * T) :
    S * r = sh * V := by
  refine Nat.eq_of_mul_eq_mul_right pos ?_
  calc S * r * T = S * T * r := by ring
    _ = w * r * V := by rw [whole]; ring
    _ = sh * V * T := by rw [frac]; ring

omit [DecidableEq J] [FinEnum J] in
/-- **The step's share is the law's fraction, whatever the lots' sizes.** Where the US steps the taxable
account up at the death (`steps`), and counts the dead owner `m` a weight of each block that is, over all
the count's weights, the holding's step's share over the rate (`fraction`), the shares are as `StepShares`
asks. Nothing is asked of how many units a lot has: the specification steps up the law's fraction of its
value, not a number of whole units. For the joint account of spouses, the survivor a US citizen, the
fraction is a half for every lot (`Law.US.counts_half`). -/
theorem stepShares_of_fraction {Z : Type} (R : Lots.Reading J P Sec N) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ)
    (lots : Inheriting) (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (h : Household J P (Fin N) Sec W Status Item Carry)
    (law : Laws J P W Status Rates year) (m : Fin 2)
    (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs h.books)
    (steps : (law R.us).shelters (h.books.holdings.wrapper R.taxable) = false ∧
      (law R.us).passing (h.factsAt (R.person m) (law R.us).moment) (R.person m)
        (h.successorsAt (h.death (R.person m))) R.taxable = .stepUp)
    (fraction : ∀ (s : Fin 2) (i : ℕ) (a : Acct) (n : ℕ) (y : Block P Sec), i < (lots.sleeves s).shards.length →
      n < ((bs s i).holdings.lots a).length →
      (h.books.holdings.lots R.taxable)[slotOf s i a n]? = some (some y) →
      let count := (law R.us).counting h.books (h.factsAt (R.person m) (law R.us).moment) (R.person m) R.taxable
        y.owners
      count.weightOf (R.person m) * rate = (stepShare lots.steps a).getD 0 * count.total) :
    StepShares R slotOf lots bs h law m := by
  intro s i a n y hi hn hy
  have hne : R.person (1 - m) ≠ R.person m := fun e => other_ne m (R.person_inj e)
  obtain ⟨blk, hx⟩ : ∃ blk, ((bs s i).holdings.lots a)[n]? = some (some blk) := by
    by_contra no
    exact blkRel_none (ag.blocks s i a n hi hn) (fun blk e => no ⟨blk, e⟩) y hy
  obtain ⟨y', hy', -, two⟩ := two_owners ag hi hx m
  rw [hy] at hy'
  cases hy'
  have key : h.books.keyOf R.taxable (slotOf s i a n) y.security R.us = .lot R.taxable (slotOf s i a n) := by
    simp [Books.keyOf, Key.of, ag.us_lot]
  have frac := fraction s i a n y hi hn hy
  simp only at frac
  have reach : ∀ p, stepReach h law (R.person m) R.us p (.lot R.taxable (slotOf s i a n)) R.taxable
      (slotOf s i a n) y = Passing.countedParts y.owners
        ((law R.us).counting h.books (h.factsAt (R.person m) (law R.us).moment) (R.person m) R.taxable y.owners)
        (stepParts h law (R.person m) R.us) (R.person m) p := by
    intro p
    unfold stepReach TaxTreatment.steppedParts
    exact ite_eq_left ⟨steps.1, steps.2, key⟩
  have whole := Passing.sum_countedParts y.owners
    ((law R.us).counting h.books (h.factsAt (R.person m) (law R.us).moment) (R.person m) R.taxable y.owners)
    (R.person m) (TaxTreatment.total_dvd_parts (law R.us) h.books (h.factsAt (R.person m) (law R.us).moment)
      (R.person m) hy)
  rw [Finset.sum_eq_add (R.person m) (R.person (1 - m)) (Ne.symm hne)
    (fun p _ hp => Passing.countedParts_none _ _ _ _ _ (two p hp.1 hp.2)) (by simp) (by simp)] at whole
  rw [reach, reach]
  exact share_of_total (Ownership.someWeight _) whole frac

omit [DecidableEq J] [FinEnum J] [FinEnum P] in
/-- **Who takes the dead owner's share of the taxable account: the other owner alone.** The account's
purchases apportion as a shard holding's do, with the owners named by `R.who` (the holding clause of the
correspondence), so the two persons hold it. Held jointly, the other owner is the one surviving joint owner
and takes it by survivorship. Held in common, it passes to the dead owner's successors, which the
household's facts say (`common`). -/
theorem death_sole (R : Lots.Reading J P Sec N) {h : Household J P (Fin N) Sec W Status Item Carry} (m : Fin 2)
    {o : Ownership ℕ} (own : Ownership.MapsParts R.who (h.books.holdings.holding R.taxable).ownership o)
    (common : ∀ c, h.books.holdings.holding R.taxable = .inCommon c →
      (h.death (R.person m)).successors.owners = [(R.person (1 - m), 1)]) :
    (h.successorsAt (h.death (R.person m)) R.taxable).owners = [(R.person (1 - m), 1)] := by
  show ((h.death (R.person m)).successorsOf (h.books.holdings.holding R.taxable)).owners = _
  cases hh : h.books.holdings.holding R.taxable with
  | inCommon c => exact common c hh
  | joint c several =>
    have own' : Ownership.MapsParts R.who c o := by rw [hh] at own; exact own
    have hf : c.members.filter (· ≠ R.person m) = [R.person (1 - m)] := by
      apply list_eq_single (c.once.filter _)
      · intro e
        rw [List.filter_eq_nil_iff] at e
        have all : ∀ x ∈ c.members, x = R.person m := fun x hx => by simpa using e x hx
        have one : c.members = [R.person m] := list_eq_single c.once (Ownership.members_ne_nil c) all
        rw [one] at several
        simp at several
      · intro y hy
        rw [List.mem_filter] at hy
        obtain ⟨k, rfl⟩ := members_of_mapsParts R own' y hy.1
        rcases two_cases m k with rfl | rfl
        · simp at hy
        · rfl
    show ((c.members.filter (· ≠ R.person m)).map fun x => (x, 1)) = _
    rw [hf]
    rfl

/-- **A death keeps the month's correspondence of the taxable lots.** The household's books were read by
the real lots (`LotsCorr`); the ledger accepted a death (`DeathPre`) of the decedent `m` and its death phase
returned the state `s'`; the specification's death of the same person left the household `h'`. Then the
household's books after are read by the lots after.

Scope conditions on the current household and the death's inputs: in a taxable account held in common, the
dead owner's successors are the other owner alone (`common`: a death with a survivor); on every reading of
the lots, the step the ledger is told for each holding is the fraction the US law counts (`share`); the
ledger is told to deem the pools sold exactly when Canada's law deems the dead owner's share sold
(`deemed_iff`); the specification's prices of the pools are the ledger's quotes (`price`); the US counts
cents as they are and Canada at the lots' rate, which is not zero (`us_cents`, `fx_pos`, `ca_cents`). Facts
about the law: the US deems no sale at a death, Canada steps nothing up and counts a block as its owners hold
it (`nodeem`, `nostep`, `counts`), and the two are the only countries (`countries`). A holding's step that
gives the whole of a lot starts on the US inherited start of the death's date (`start`; proved of the
ledger's steps, `Lots.Held.deaths_start`). -/
theorem death_keeps_lotsCorr_month (R : Lots.Reading J P Sec N) (pool : Fin 2 → ℕ)
    {s s' : MState (inheritingSpec (W := W) (Z := Z) R pool)} {a : DeathArgs} {ev : books.ledger.Death}
    (hev : a.death = some ev) (hpre : DeathPre inheritingBI (inheritingSpec (W := W) (Z := Z) R pool) s a)
    {h h' : Household J P (Fin N) Sec W Status Item Carry}
    (hc : LotsCorr (inheritingSpec (W := W) (Z := Z) R pool) s h)
    (hs' : deathPhase inheritingBI s a = Result.ok s')
    {law : Laws J P W Status Rates year} {price : Sec → ℕ} {exchange : J → ℕ → ℕ} {date : Date}
    {ops : List (Books.Op J P (Fin N) Sec)} (m : Fin 2) (hm : ev.decedent.val = m.val)
    (hdie : h.die law price exchange date (R.person m) = some (h', ops))
    (common : ∀ c, h.books.holdings.holding R.taxable = .inCommon c →
      (h.death (R.person m)).successors.owners = [(R.person (1 - m), 1)])
    (share : ∀ (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ), s.lots.Stand bs →
      R.Agree slotOf (fun k => (s.lots.sleeves k).shards.length) bs h.books →
      StepShares R slotOf s.lots bs h law m)
    (deemed_iff : ev.deemed = true ↔ ((law R.canada).shelters (h.books.holdings.wrapper R.taxable) = false ∧
      (law R.canada).passing (h.factsAt (R.person m) (law R.canada).moment) (R.person m)
        (h.successorsAt (h.death (R.person m))) R.taxable = .deemSale))
    (hprice : ∀ k p, price (R.secOf k p) = quoteAt a.quote k.val)
    (us_cents : exchange R.us = id) (fx_pos : 0 < s.lots.fx.val)
    (ca_cents : exchange R.canada =
      Quote.count (Currency := Unit) (c := ()) (d := ()) ⟨rate, s.lots.fx.val, by simp [rate], fx_pos⟩)
    (nodeem : ∀ st sp, (law R.us).atDeath st sp ≠ .deemSale)
    (nostep : ∀ st sp, (law R.canada).atDeath st sp ≠ .stepUp)
    (counts : ∀ holding owners surv, (law R.canada).counts holding owners (R.person m) surv = owners)
    (countries : ∀ j, j = R.us ∨ j = R.canada)
    (start : ∀ (a : Acct) (stp : books.lots.Step), stepOf s.lots.steps a = some stp →
      books.postings.RATE.val ≤ stp.share.val →
      ∃ day, Law.US.inheritedHoldingStart date = some day ∧ stp.start_day.val = day.days) :
    LotsCorr (inheritingSpec (W := W) (Z := Z) R pool) s' h' := by
  obtain ⟨hd, hrange⟩ := hpre ev hev
  have e : m = ⟨ev.decedent.val, hd⟩ := Fin.ext hm.symm
  subst e
  have hlen : a.quote.val.length = 2 := by simp
  obtain ⟨q0, q1, hq⟩ : ∃ q0 q1, a.quote.val = [q0, q1] := by
    rcases hv : a.quote.val with _ | ⟨q0, _ | ⟨q1, _ | ⟨x, t⟩⟩⟩ <;> simp [hv] at hlen
    exact ⟨q0, q1, rfl⟩
  obtain ⟨hp0, hp1⟩ := hrange q0 q1 hq
  obtain ⟨bs, slotOf, st, ag, own, dt⟩ := hc
  obtain ⟨-, -, hpool⟩ := s.inv
  -- the two passings, as the ledger's death runs them
  have hb := inheritingBequest (W := W) (Z := Z) R pool
  obtain ⟨g0, l1, h0, i1⟩ := hb.pass s.lots s.inv 0#usize ev.decedent ev.deemed q0 (by simp) hd hp0
  obtain ⟨g1, l2, h1, -⟩ := hb.pass l1 i1 1#usize ev.decedent ev.deemed q1 (by simp) hd (hp1 g0 l1 h0)
  have h0' : inheritingPass s.lots 0#usize ev.decedent ev.deemed q0 = Result.ok (g0, l1) := h0
  have h1' : inheritingPass l1 1#usize ev.decedent ev.deemed q1 = Result.ok (g1, l2) := h1
  -- the state after holds the lots after both
  have hl : s'.lots = l2 := by
    unfold deathPhase at hs'
    obtain ⟨⟨who', gains', lots'⟩, hpass, h2⟩ := bind_returned hs'
    obtain ⟨out, hout, hpost⟩ := spec_ok_val (Closes.ledger_pass_death_spec inheritingBI s.g.who s.g.tallies.gains
      s.lots a.month ev a.quote hd q0 q1 hq g0 g1 l1 l2 h0 h1)
    rw [hev, hout] at hpass
    obtain ⟨-, -, -, -, hl2, -⟩ := hpost
    obtain ⟨-, -, -, -, hs'l⟩ := finish_spec h2
    rw [hs'l, ← hl2, Result.ok_injective hpass]
  -- the size each sleeve's passing is proved for, from `DeathPre`
  have z : (0#usize).val < 2 := by simp
  have o : (1#usize).val < 2 := by simp
  have e0 : (⟨(0#usize).val, z⟩ : Fin 2) = 0 := Fin.ext (by simp)
  have e1 : (⟨(1#usize).val, o⟩ : Fin 2) = 1 := Fin.ext (by simp)
  have ne10 : (⟨(1#usize).val, o⟩ : Fin 2) ≠ ⟨(0#usize).val, z⟩ := by rw [e0, e1]; decide
  have fits0 := hp0 bs st z
  obtain ⟨bm0, -, -, -, st1, -, -, -, other0, -, -, -, -⟩ :=
    inheritingPass_reads R s.lots bs st slotOf h.books ag 0#usize ev.decedent z hd ev.deemed q0 fits0 g0 l1 h0'
  obtain ⟨-, hfx1⟩ := inheritingPass_frame h0'
  have fits1 := hp1 g0 l1 h0 _ st1 o
  rw [other0 _ ne10, Function.update_of_ne ne10, hfx1] at fits1
  have fits : ∀ k, PassFits (s.lots.sleeves k).index (s.lots.sleeves k).shards.length (bs k)
      ev.decedent.val (quotes q0 q1 k) s.lots.fx.val := by
    intro k
    rcases Reading.fin2_cases k with rfl | rfl
    · rw [← e0]; exact fits0
    · rw [← e1]; exact fits1
  have inp : DeathInput R slotOf s.lots bs h law price exchange ⟨ev.decedent.val, hd⟩ ev.deemed (quotes q0 q1) :=
    { share := share bs slotOf st ag
      sole := death_sole R _ (own 0) common
      fits := fits
      deemed_iff := deemed_iff
      price := fun k p => by
        rw [hprice]
        rcases Reading.fin2_cases k with rfl | rfl <;> simp [quotes, quoteAt, hq]
      us_cents := us_cents
      fx_pos := fx_pos
      ca_cents := ca_cents
      nodeem := nodeem
      nostep := nostep
      counts := counts }
  show (inheritingSpec (W := W) (Z := Z) R pool).Rep s'.lots h'.books
  rw [hl]
  exact death_keeps_lotsCorr R pool st hpool ag own ev.decedent hd ev.deemed q0 q1 inp h0' h1' hdie dt countries
    start

end Merrillfront.Simulator.Ledger.Tie
