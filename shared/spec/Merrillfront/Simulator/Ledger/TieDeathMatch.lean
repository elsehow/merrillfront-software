module

public import Merrillfront.Simulator.Ledger.TieDeathHome

/-!
# The real lots after a death read the household after the death

The ledger's death passes each sleeve's lots (`inheritingPass`); the specification's death runs its
history on the household's books (`Household.die`). `DeathInput` names what the two are told alike: the
law's shape, the prices and the rates, the step each holding is given, and the size the ledger's passing
is proved for.
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Aeneas Aeneas.Std Merrillfront Merrillfront.RustBooks Merrillfront.Monthly Merrillfront.Monthly.Scheduled
  Merrillfront.Simulator.Ledger.Lots Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month

section Helpers

/-- Two slots that hold the same shares at the same cost are the same. -/
theorem slot_eq_of {x y : Option Lot} (hs : sharesIn x = sharesIn y) (hb : basisIn x = basisIn y) : x = y := by
  cases x with
  | none => exact (slot_none_of_shares hs.symm).symm
  | some a =>
    cases y with
    | none => exact slot_none_of_shares hs
    | some b => exact congrArg some (Lot.eq_of hs hb)

/-- A list read slot by slot as another, each slot changed, is as long. -/
theorem length_of_getElem?_map {α β : Type} {l : List α} {l' : List β} (f : α → β)
    (h : ∀ s : ℕ, l'[s]? = (l[s]?).map f) : l'.length = l.length := by
  have h1 := h l.length
  have h2 := h l'.length
  rw [List.getElem?_eq_none (Nat.le_refl _), Option.map_none, List.getElem?_eq_none_iff] at h1
  rw [List.getElem?_eq_none (Nat.le_refl _)] at h2
  have h3 : l[l'.length]? = none := by
    cases e : l[l'.length]? with
    | none => rfl
    | some v => rw [e] at h2; cases h2
  rw [List.getElem?_eq_none_iff] at h3
  omega

variable {Jc Pn Ac Sc Wr : Type} [DecidableEq Pn] [DecidableEq Ac] [DecidableEq Sc] [Fintype Ac]

/-- A record holds nothing under the key of a lot whose slot holds no block. -/
theorem lot_none (b : Books Jc Pn Ac Sc Wr) (j : Jc) (m : Pn) (a : Ac) (n : ℕ)
    (empty : ∀ blk, (b.holdings.lots a)[n]? ≠ some (some blk)) : (b.records j m).get (.lot a n) = none := by
  apply slot_none_of_shares
  by_contra hn
  obtain ⟨acc, s, blk, found, e, -⟩ := entry_block_gen b j m (.lot a n) (Nat.pos_of_ne_zero hn)
  obtain ⟨rfl, rfl⟩ := keyOf_lot e
  exact empty blk found

/-- The owners' weights add up to the whole. -/
theorem sum_weightOf [Fintype Pn] (o : Ownership Pn) : ∑ m, o.weightOf m = o.total := by
  have each : ∀ entries : List (Pn × ℕ),
      ∑ member, Ownership.amountOf member entries = (entries.map (·.2)).sum := by
    intro entries
    induction entries with
    | nil => simp [Ownership.amountOf_nil]
    | cons entry rest ih => simp [Ownership.amountOf_cons, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
  exact each o.owners

/-- **The two owners of a lot hold its shares between them**, in a country that keys it by lot. -/
theorem lot_pair_shares [Fintype Pn] (b : Books Jc Pn Ac Sc Wr) (j : Jc) (d h : Pn) (hne : h ≠ d) (t : Ac) (n : ℕ)
    (y : Block Pn Sc) (found : (b.holdings.lots t)[n]? = some (some y))
    (lot : b.pools j (b.holdings.wrapper t) = false)
    (two : ∀ m, m ≠ d → m ≠ h → y.owners.weightOf m = 0) : pairShares b j d h (.lot t n) = y.shares := by
  have at_ : ∀ m, sharesIn ((b.records j m).get (.lot t n)) = y.owners.weightOf m := by
    intro m
    have ag := b.agrees j m (.lot t n)
    unfold Holdings.sharesUnder at ag
    rw [sum_single b.holdings _ t n y found (fun acc s blk _ far => by
      rw [Holdings.under_eq]
      split
      · rename_i e
        exact absurd (keyOf_lot (b := b) (j := j) e) far
      · rfl)] at ag
    simpa [Record.sharesAt, Holdings.under_eq, Key.of, lot] using ag
  unfold pairShares
  rw [at_ d, at_ h]
  have s := sum_weightOf y.owners
  rw [Finset.sum_eq_add d h (Ne.symm hne) (fun c _ hc => two c hc.1 hc.2)
    (fun hn => absurd (Finset.mem_univ d) hn) (fun hn => absurd (Finset.mem_univ h) hn)] at s
  exact s

end Helpers

section Ledger

variable {Z : Type}

/-- The ledger's worth of units within the bound is the one rounding of their value. -/
theorem worth_of_fits {u q : ℕ} (fits : lotsWorth u q ≤ passBound) :
    (worthV u q).getD top = nearest (u * q) perCent := by
  have lt := top_gt_bound
  unfold lotsWorth at fits
  unfold worthV ratioV at fits ⊢
  have pc : perCent ≠ 0 := by simp [perCent]
  simp only [pc, ↓reduceIte] at fits ⊢
  split
  · rfl
  · rename_i no
    simp only [no, ↓reduceIte, Option.getD_none] at fits
    omega

/-- A quotient the ledger gives is the nearest, within its 64 bits. -/
theorem ratioV_some {n d v : ℕ} (h : ratioV n d = some v) : nearest n d ≤ top ∧ v = nearest n d := by
  unfold ratioV at h
  split at h
  · cases h
  · split at h
    · exact ⟨‹_›, (Option.some.inj h).symm⟩
    · cases h

/-- **The ledger's deemed value of a pool is the specification's**, whenever the ledger gives one. -/
theorem deemed_some_eq {u q fx v : ℕ} (hfx : 0 < fx) (h : Year.deemed u q fx = some v) :
    v = Quote.count (Currency := Unit) (c := ()) (d := ()) ⟨rate, fx, by simp [rate], hfx⟩
      (Share.cents (u * q)) := by
  obtain ⟨w, hworth, hconv⟩ := Option.bind_eq_some_iff.mp (show (worthV u q).bind (convertV · fx) = some v from h)
  obtain ⟨hw, rfl⟩ := ratioV_some (show ratioV (u * q) perCent = some w from hworth)
  obtain ⟨hc, -⟩ := ratioV_some (show ratioV (nearest (u * q) perCent * rate) fx = some v from hconv)
  have := ledger_deemed_eq_spec u q fx hfx hw hc
  rw [h] at this
  exact Option.some.inj this

/-- **No owner holds shares of a pool the sleeve does not cache**: every block has its ticket, whose pool
is cached. -/
theorem pool_out {index : books.lots.Index} {shards : Slice books.Books} {bs : ℕ → RustSpecBooks 2 Z}
    (inv : LotsInv index shards bs) {p : ℕ} (hp : p / 8 < shards.length) (o : ℕ)
    (pos : 0 < sharesIn (poolEntry bs p o)) : p < index.pools.val.length := by
  obtain ⟨a, s, blk, found, e, -⟩ := entry_block_gen (bs (p / 8)) 1 o (.pool p) pos
  have hsec : blk.security = p := keyOf_pool e
  have hraw : shards.val[p / 8]? = some shards.val[p / 8] := List.getElem?_eq_getElem hp
  have ok := inv.shard (p / 8) _ hraw
  have small : a.val < 3 := by
    by_contra nl
    have := ok.represents.1 a (by have o := ok.opened; simp at o ⊢; omega)
    rw [this.2] at found
    simp at found
  obtain ⟨t, ht, e1, e2, e3⟩ := inv.complete (p / 8) _ hraw a s blk small found
  obtain ⟨blk', found', hsec', hlt⟩ := inv.live t ht
  have ea : Acct.of t.holding = a := Fin.ext (by simpa [Acct.of] using e2)
  rw [e1, ea, e3, found] at found'
  obtain rfl : blk = blk' := by simpa using found'
  omega

/-- A sleeve's passing leaves the steps and the rate as they were. -/
theorem inheritingPass_frame {lots lots' : Inheriting} {sleeve died : Usize} {deemed : Bool} {quote : U64}
    {gain : I64} (h : inheritingPass lots sleeve died deemed quote = Result.ok (gain, lots')) :
    lots'.steps = lots.steps ∧ lots'.fx = lots.fx := by
  unfold inheritingPass books.lots.Held.Insts.BooksLedgerBequest.pass at h
  obtain ⟨⟨held, back⟩, -, h⟩ := bind_returned h
  obtain ⟨⟨s, back'⟩, -, h⟩ := bind_returned h
  obtain ⟨⟨g, index', shards'⟩, -, h⟩ := bind_returned h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

end Ledger

section Owners

variable {P : Type} [DecidableEq P]

omit [DecidableEq P] in
/-- A list with no repeats, not empty, all of whose members are `x`, is `[x]`. -/
theorem list_eq_single {l : List P} {x : P} (nd : l.Nodup) (ne : l ≠ []) (all : ∀ y ∈ l, y = x) :
    l = [x] := by
  match l, nd, ne, all with
  | [], _, ne, _ => exact absurd rfl ne
  | [a], _, _, all => rw [all a (by simp)]
  | a :: b :: t, nd, _, all =>
    exfalso
    have hab : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by rw [e]; exact List.mem_cons_self)
    exact hab ((all a (by simp)).trans (all b (by simp)).symm)

/-- **Who holds an account once a dead owner's share has passed**: an owner who held some and is not the
dead owner, or a successor. -/
theorem mem_passTo (o succ : Ownership P) (died x : P) (mem : x ∈ (o.passTo died succ).members) :
    (x ∈ o.members ∧ x ≠ died) ∨ x ∈ succ.members := by
  have filtered : x ∈ (o.owners.filter fun entry => entry.1 ≠ died).map (·.1) → x ∈ o.members ∧ x ≠ died := by
    intro hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_filter] at he
    exact ⟨List.mem_map.mpr ⟨e, he.1, rfl⟩, by simpa using he.2⟩
  unfold Ownership.passTo Ownership.members at mem
  split at mem
  · exact .inl (filtered mem)
  · rcases Ownership.mem_inherit _ _ _ _ mem with kept | succd
    · rw [Ownership.keys_scale] at kept
      exact .inl (filtered kept)
    · exact .inr succd

/-- **One successor, and no owner but the dead owner and that successor: after the pass the successor
holds the account alone**, whether the dead owner held a share of it (`passTo`'s inherit branch) or none. -/
theorem passTo_members_single (o succ : Ownership P) (died heir : P) (hs : succ.members = [heir])
    (sub : ∀ x ∈ o.members, x = died ∨ x = heir) : (o.passTo died succ).members = [heir] := by
  apply list_eq_single (o.passTo died succ).once (Ownership.members_ne_nil _)
  intro y hy
  rcases mem_passTo o succ died y hy with ⟨m, ne⟩ | m
  · rcases sub y m with e | e
    · exact absurd e ne
    · exact e
  · rw [hs] at m
    simpa using m

omit [DecidableEq P] in
/-- An ownership of one member lists that member once. -/
theorem owners_of_members {o : Ownership P} {x : P} (e : o.members = [x]) : ∃ w, o.owners = [(x, w)] := by
  have e' : o.owners.map (·.1) = [x] := e
  rcases hl : o.owners with _ | ⟨⟨a, w⟩, _ | ⟨b, t⟩⟩
  · rw [hl] at e'; simp at e'
  · rw [hl] at e'
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e'
    subst e'
    exact ⟨w, rfl⟩
  · rw [hl] at e'; simp at e'

end Owners

section Input

variable {J P Sec W Status Item Carry : Type} {Rates : J → Type} {year : TaxYear}
  [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] {N : ℕ} {Z : Type}

/-- **What the ledger's death and the specification's death are told alike**, at the death of the owner
`m` of a household `h` whose books read the shards `bs` of the real lots `lots`: the ledger is told to
deem the Canadian pools sold (`deemed`), each sleeve's quote (`quote`), the rate (`lots.fx`) and the
share of each holding's lots the US steps up (`lots.steps`); the specification is told the law, the price
of each security and how each country counts cents. -/
structure DeathInput (R : Reading J P Sec N) (slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ) (lots : Inheriting)
    (bs : Fin 2 → ℕ → RustSpecBooks 2 Z) (h : Household J P (Fin N) Sec W Status Item Carry)
    (law : Laws J P W Status Rates year) (price : Sec → ℕ) (exchange : J → ℕ → ℕ) (m : Fin 2)
    (deemed : Bool) (quote : Fin 2 → ℕ) : Prop where
  /-- The share of a holding's lots the ledger is told the US steps up is the fraction of each of its
  blocks the US law counts as the dead owner's (none, where the holding is given no step). -/
  share : ∀ (s : Fin 2) (i : ℕ) (a : Acct) (n : ℕ) (y : Block P Sec), i < (lots.sleeves s).shards.length →
    n < ((bs s i).holdings.lots a).length →
    (h.books.holdings.lots R.taxable)[slotOf s i a n]? = some (some y) →
    (stepReach h law (R.person m) R.us (R.person m) (.lot R.taxable (slotOf s i a n)) R.taxable
        (slotOf s i a n) y +
      stepReach h law (R.person m) R.us (R.person (1 - m)) (.lot R.taxable (slotOf s i a n)) R.taxable
        (slotOf s i a n) y) * rate =
      (stepShare lots.steps a).getD 0 * (y.shares * stepParts h law (R.person m) R.us)
  /-- The dead owner's share of the taxable account passes to the other owner alone. -/
  sole : (h.successorsAt (h.death (R.person m)) R.taxable).owners = [(R.person (1 - m), 1)]
  /-- Each sleeve is within the size its passing is proved for. -/
  fits : ∀ s, PassFits (lots.sleeves s).index (lots.sleeves s).shards.length (bs s) m.val (quote s) lots.fx.val
  /-- The ledger deems the pools sold exactly when Canada's law deems the dead owner's share of the
  taxable account sold. -/
  deemed_iff : deemed = true ↔ ((law R.canada).shelters (h.books.holdings.wrapper R.taxable) = false ∧
    (law R.canada).passing (h.factsAt (R.person m) (law R.canada).moment) (R.person m)
      (h.successorsAt (h.death (R.person m))) R.taxable = .deemSale)
  /-- Every pool of a sleeve is priced at the sleeve's quote. -/
  price : ∀ s p, price (R.secOf s p) = quote s
  /-- The US counts cents as they are. -/
  us_cents : exchange R.us = id
  /-- The rate is not zero. -/
  fx_pos : 0 < lots.fx.val
  /-- Canada counts cents at the ledger's rate. -/
  ca_cents : exchange R.canada =
    Quote.count (Currency := Unit) (c := ()) (d := ()) ⟨rate, lots.fx.val, by simp [rate], fx_pos⟩
  /-- The US never deems a sale at a death. -/
  nodeem : ∀ st sp, (law R.us).atDeath st sp ≠ .deemSale
  /-- Canada never steps up at a death. -/
  nostep : ∀ st sp, (law R.canada).atDeath st sp ≠ .stepUp
  /-- Canada counts a block as its owners hold it. -/
  counts : ∀ holding owners surv, (law R.canada).counts holding owners (R.person m) surv = owners

end Input

section Match

variable {J P Sec W Status Item Carry : Type} {Rates : J → Type} {year : TaxYear}
  [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] {N : ℕ} {Z : Type}
  {R : Reading J P Sec N} {slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ} {lots : Inheriting}
  {bs bs' : Fin 2 → ℕ → RustSpecBooks 2 Z} {h h' : Household J P (Fin N) Sec W Status Item Carry}
  {law : Laws J P W Status Rates year} {price : Sec → ℕ} {exchange : J → ℕ → ℕ} {m : Fin 2}
  {deemed : Bool} {quote : Fin 2 → ℕ}

theorem other_val (m : Fin 2) : (1 - m).val = 1 - m.val := by fin_cases m <;> rfl

theorem other_ne (m : Fin 2) : 1 - m ≠ m := by fin_cases m <;> decide

theorem two_cases (m x : Fin 2) : x = m ∨ x = 1 - m := by fin_cases m <;> fin_cases x <;> decide

theorem pair_fin (f : ℕ → ℕ) (m : Fin 2) : f 0 + f 1 = f (1 - m.val) + f m.val := by
  fin_cases m
  · exact Nat.add_comm _ _
  · rfl

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] in
/-- A slot of a shard that holds no block stands for a household slot that holds none. -/
theorem blkRel_none {s : Fin 2} {x : Option (Option (Block ℕ ℕ))} {y : Option (Option (Block P Sec))}
    (rel : R.BlkRel s x y) (empty : ∀ blk, x ≠ some (some blk)) : ∀ y', y ≠ some (some y') := by
  match x, rel, empty with
  | some (some blk), _, empty => exact absurd rfl (empty blk)
  | some none, rel, _ => exact rel
  | none, rel, _ => exact rel

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] in
/-- Two slots that hold no block stand for each other. -/
theorem blkRel_of_none {s : Fin 2} {x : Option (Option (Block ℕ ℕ))} {y : Option (Option (Block P Sec))}
    (empty : ∀ blk, x ≠ some (some blk)) (hy : ∀ y', y ≠ some (some y')) : R.BlkRel s x y := by
  match x, empty with
  | some (some blk), empty => exact absurd rfl (empty blk)
  | some none, _ => exact hy
  | none, _ => exact hy

/-- **The survivor's US record of a lot after the death**, the ledger's and the specification's. -/
theorem death_lot_rec (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs h.books)
    (inp : DeathInput R slotOf lots bs h law price exchange m deemed quote)
    {date : Date} {ops : List (Books.Op J P (Fin N) Sec)}
    (hdie : h.die law price exchange date (R.person m) = some (h', ops))
    (passed : ∀ s, Passed (lots.sleeves s).shards.length (bs s) (bs' s) m.val (1 - m.val)
      (passTarget (lots.sleeves s).index (bs s) lots.steps deemed m.val (1 - m.val) (quote s) lots.fx.val))
    (s : Fin 2) (i : ℕ) (hi : i < (lots.sleeves s).shards.length) (a : Acct) (n : ℕ)
    (hn : n < ((bs s i).holdings.lots a).length) :
    ((bs' s i).records 0 (1 - m).val).get (.lot a n) =
      (h'.books.records R.us (R.person (1 - m))).get (.lot R.taxable (slotOf s i a n)) := by
  have hne : R.person (1 - m) ≠ R.person m := fun e => other_ne m (R.person_inj e)
  have hv := other_val m
  have rel := ag.blocks s i a n hi hn
  have db := die_blocks h law price exchange date (R.person m) hdie
  by_cases ex : ∃ blk, ((bs s i).holdings.lots a)[n]? = some (some blk)
  · obtain ⟨blk, hx⟩ := ex
    rw [hx] at rel
    obtain ⟨y, hy, hsec, maps⟩ := rel
    have small := ag.owned s i a n blk hi hx
    have two : ∀ x, x ≠ R.person m → x ≠ R.person (1 - m) → y.owners.weightOf x = 0 := by
      intro x h1 h2
      apply Ownership.amountOf_eq_zero
      have maps' : y.owners.owners = blk.owners.owners.map fun e => (R.who e.1, e.2) := maps
      rw [maps']
      intro mem
      simp only [List.map_map, List.mem_map, Function.comp_apply] at mem
      obtain ⟨e, he, rfl⟩ := mem
      have lt := small e he
      rw [R.who_eq lt] at h1 h2
      rcases two_cases m ⟨e.1, lt⟩ with c | c
      · exact h1 (by rw [c])
      · exact h2 (by rw [c])
    obtain ⟨lS, lB⟩ := (passed s).us i hi a n blk hx
    obtain ⟨rS, rB⟩ := die_lot h law price exchange date (R.person m) hdie R.us (R.person (1 - m)) hne
      R.taxable (slotOf s i a n) y hy ag.us_lot inp.sole two inp.nodeem
    have old : ∀ x : Fin 2, ((bs s i).records 0 x.val).get (.lot a n) =
        (h.books.records R.us (R.person x)).get (.lot R.taxable (slotOf s i a n)) := fun x => by
      have := ag.recs 0 s i x hi (.lot a n) ⟨rfl, hn⟩
      rwa [R.country_zero] at this
    have eS : pairS (bs s i) 0 (1 - m.val) m.val (.lot a n) =
        pairShares h.books R.us (R.person m) (R.person (1 - m)) (.lot R.taxable (slotOf s i a n)) := by
      unfold pairS pairShares
      rw [← hv, old m, old (1 - m)]
      omega
    have eC : pairC (bs s i) 0 (1 - m.val) m.val (.lot a n) =
        pairBasis h.books R.us (R.person m) (R.person (1 - m)) (.lot R.taxable (slotOf s i a n)) := by
      unfold pairC pairBasis
      rw [← hv, old m, old (1 - m)]
      omega
    have whole := lot_pair_shares h.books R.us (R.person m) (R.person (1 - m)) hne R.taxable (slotOf s i a n) y hy
      ag.us_lot two
    apply slot_eq_of
    · rw [hv, lS, rS, eS]
    · rw [hv, lB, rB]
      have fitsW := (inp.fits s).worth i hi (.lot a n)
      rw [pair_fin (fun o => sharesIn (((bs s i).records 0 o).get (.lot a n))) m] at fitsW
      have fitsW' : lotsWorth (pairS (bs s i) 0 (1 - m.val) m.val (.lot a n)) (quote s) ≤ passBound := fitsW
      have hworth : (worthV (pairS (bs s i) 0 (1 - m.val) m.val (.lot a n)) (quote s)).getD top =
          exchange R.us (Share.cents (y.shares * price y.security)) := by
        rw [inp.us_cents, hsec, inp.price, ← whole, ← eS, worth_of_fits fitsW']
        rfl
      have cross := inp.share s i a n y hi hn hy
      have wholePos : 0 < y.shares * stepParts h law (R.person m) R.us :=
        Nat.mul_pos y.shares_pos (TaxTreatment.parts_pos _ _ _ _)
      show lotCost (bs s i) (1 - m.val) m.val (quote s) a n (stepShare lots.steps a) = _
      cases hsh : stepShare lots.steps a with
      | none =>
        rw [hsh] at cross
        simp only [Option.getD_none, Nat.zero_mul, Nat.mul_eq_zero] at cross
        have z : stepReach h law (R.person m) R.us (R.person m) (.lot R.taxable (slotOf s i a n)) R.taxable
              (slotOf s i a n) y +
            stepReach h law (R.person m) R.us (R.person (1 - m)) (.lot R.taxable (slotOf s i a n)) R.taxable
              (slotOf s i a n) y = 0 := by
          rcases cross with c | c
          · exact c
          · simp [rate] at c
        simp only [lotCost]
        rw [z, Passing.stepped_none _ _ _ wholePos, eC]
      | some sh =>
        rw [hsh] at cross
        simp only [Option.getD_some] at cross
        simp only [lotCost]
        rw [stepped_eq_stepUp_of_fraction _ _ _ _ sh wholePos cross, eC, hworth]
  · have empty : ∀ blk, ((bs s i).holdings.lots a)[n]? ≠ some (some blk) := fun blk e => ex ⟨blk, e⟩
    rw [lot_none (bs' s i) 0 _ a n (fun blk e => by
        rw [(passed s).lots i hi a n] at e
        simp only [Option.map_eq_some_iff] at e
        obtain ⟨o, ho, x, rfl, -⟩ := e
        exact empty x ho),
      lot_none h'.books R.us _ R.taxable _ (fun blk e => by
        obtain ⟨dated, ed⟩ := db.2.2 R.taxable (slotOf s i a n)
        rw [ed] at e
        simp only [Option.map_eq_some_iff] at e
        obtain ⟨o, ho, x, rfl, -⟩ := e
        exact blkRel_none rel empty x ho)]

/-- **The survivor's Canadian record of a pool after the death**, the ledger's and the specification's. -/
theorem death_pool_rec (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs h.books)
    (st : lots.Stand bs) (inp : DeathInput R slotOf lots bs h law price exchange m deemed quote)
    {date : Date} {ops : List (Books.Op J P (Fin N) Sec)}
    (hdie : h.die law price exchange date (R.person m) = some (h', ops))
    (passed : ∀ s, Passed (lots.sleeves s).shards.length (bs s) (bs' s) m.val (1 - m.val)
      (passTarget (lots.sleeves s).index (bs s) lots.steps deemed m.val (1 - m.val) (quote s) lots.fx.val))
    (s : Fin 2) (p : ℕ) (hi : p / 8 < (lots.sleeves s).shards.length) :
    ((bs' s (p / 8)).records 1 (1 - m).val).get (.pool p) =
      (h'.books.records R.canada (R.person (1 - m))).get (.pool (R.secOf s p)) := by
  have hne : R.person (1 - m) ≠ R.person m := fun e => other_ne m (R.person_inj e)
  have hv := other_val m
  obtain ⟨lS, lB⟩ := (passed s).canada (p / 8) hi p rfl
  obtain ⟨rS, rD, rN⟩ := die_pool h law price exchange date (R.person m) hdie R.canada (R.person (1 - m)) hne
    R.taxable (R.secOf s p) (pool_home ag hi m) inp.sole inp.counts inp.nostep
  have old : ∀ x : Fin 2, ((bs s (p / 8)).records 1 x.val).get (.pool p) =
      (h.books.records R.canada (R.person x)).get (.pool (R.secOf s p)) := fun x => by
    have := ag.recs 1 s (p / 8) x hi (.pool p) ⟨rfl, rfl⟩
    rwa [R.country_one] at this
  have eS : pairS (bs s (p / 8)) 1 (1 - m.val) m.val (.pool p) =
      pairShares h.books R.canada (R.person m) (R.person (1 - m)) (.pool (R.secOf s p)) := by
    unfold pairS pairShares
    rw [← hv, old m, old (1 - m)]
    omega
  have eC : pairC (bs s (p / 8)) 1 (1 - m.val) m.val (.pool p) =
      pairBasis h.books R.canada (R.person m) (R.person (1 - m)) (.pool (R.secOf s p)) := by
    unfold pairC pairBasis
    rw [← hv, old m, old (1 - m)]
    omega
  apply slot_eq_of
  · rw [hv, lS, rS, eS]
  · rw [hv, lB]
    simp only [passTarget]
    by_cases hds : deemed = true
    · have ds := inp.deemed_iff.mp hds
      simp only [hds, ↓reduceIte]
      have inv := st s
      have hd : m.val < 2 := m.isLt
      have qe : (h.books.records R.canada (R.person m)).sharesAt (.pool (R.secOf s p)) =
          sharesIn (poolEntry (bs s) p m.val) := by
        show sharesIn _ = sharesIn _
        rw [← old m]
        rfl
      have eH : basisIn (poolEntry (bs s) p (1 - m.val)) =
          basisIn ((h.books.records R.canada (R.person (1 - m))).get (.pool (R.secOf s p))) := by
        rw [← old (1 - m), hv]
        rfl
      unfold deemedCost
      by_cases qpos : 0 < sharesIn (poolEntry (bs s) p m.val)
      · have hp := pool_out inv hi m.val qpos
        have hcq : cacheQ (lots.sleeves s).index p m.val = sharesIn (poolEntry (bs s) p m.val) :=
          (inv.cache.entries p m.val hp hd).1
        have cpos : 0 < cacheQ (lots.sleeves s).index p m.val := by rw [hcq]; exact qpos
        obtain ⟨hV, -, -, -⟩ := PassFits.deem inv hd (inp.fits s)
        have hv2 := deemed_some_eq inp.fx_pos (hV p hp cpos)
        rw [rD ⟨ds, by rw [qe]; exact qpos⟩]
        simp only [hp, cpos, and_self, ↓reduceIte]
        rw [hv2, inp.ca_cents, inp.price, qe, hcq, eH, Nat.add_comm]
      · have ncond : ¬(p < (lots.sleeves s).index.pools.val.length ∧ 0 < cacheQ (lots.sleeves s).index p m.val) :=
          fun c => qpos (by
            have hcq : cacheQ (lots.sleeves s).index p m.val = sharesIn (poolEntry (bs s) p m.val) :=
              (inv.cache.entries p m.val c.1 hd).1
            rw [← hcq]
            exact c.2)
        rw [rN (fun c => qpos (by rw [← qe]; exact c.2))]
        simp only [ncond, ↓reduceIte]
        exact eC
    · have hf : deemed = false := by simpa using hds
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [rN (fun c => hds (inp.deemed_iff.mpr c.1)), eC]

/-- **The shards after the ledger's passing are read by the household after the specification's death.**
The books `bs'` are what each sleeve's passing leaves of `bs` (`Passed`, to the costs of `passTarget`), and
some books read them (`ag2`, which says the shards' own shape: the ledger's script replayed on the
household). Then the household's books after `Household.die` read them, under the same slots. -/
theorem agree_after_death (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs h.books)
    (st : lots.Stand bs) (inp : DeathInput R slotOf lots bs h law price exchange m deemed quote)
    {date : Date} {ops : List (Books.Op J P (Fin N) Sec)}
    (hdie : h.die law price exchange date (R.person m) = some (h', ops))
    (passed : ∀ s, Passed (lots.sleeves s).shards.length (bs s) (bs' s) m.val (1 - m.val)
      (passTarget (lots.sleeves s).index (bs s) lots.steps deemed m.val (1 - m.val) (quote s) lots.fx.val))
    {b2 : Books J P (Fin N) Sec W} (ag2 : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs' b2) :
    R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs' h'.books := by
  obtain ⟨dp, dw, dl⟩ := die_blocks h law price exchange date (R.person m) hdie
  have lenS : ∀ s i a, i < (lots.sleeves s).shards.length →
      ((bs' s i).holdings.lots a).length = ((bs s i).holdings.lots a).length :=
    fun s i a hi => length_of_getElem?_map _ ((passed s).lots i hi a)
  have lenH : (h'.books.holdings.lots R.taxable).length = (h.books.holdings.lots R.taxable).length := by
    have key : ∀ n, n < (h'.books.holdings.lots R.taxable).length ↔ n < (h.books.holdings.lots R.taxable).length :=
      fun n => by
        obtain ⟨dated, ed⟩ := dl R.taxable n
        rw [← not_le, ← not_le, ← List.getElem?_eq_none_iff, ← List.getElem?_eq_none_iff, ed]
        cases (h.books.holdings.lots R.taxable)[n]? <;> simp
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact Nat.lt_irrefl _ ((key _).mpr lt)
    · exact Nat.lt_irrefl _ ((key _).mp lt)
  refine ⟨?_, ?_, ag2.slot_inj, ag2.shape, ag2.sec8, ag2.owned, ?_, ?_, ?_⟩
  · rw [dp, dw]
    exact ag.us_lot
  · rw [dp, dw]
    exact ag.ca_pool
  · intro s i a n hi hn
    rw [lenH]
    exact ag.slot_lt s i a n hi (by rw [← lenS s i a hi]; exact hn)
  · intro s i a n hi hn
    have hn' : n < ((bs s i).holdings.lots a).length := by rw [← lenS s i a hi]; exact hn
    have rel := ag.blocks s i a n hi hn'
    obtain ⟨dated, ed⟩ := dl R.taxable (slotOf s i a n)
    rw [(passed s).lots i hi a n, ed]
    by_cases ex : ∃ blk, ((bs s i).holdings.lots a)[n]? = some (some blk)
    · obtain ⟨blk, hx⟩ := ex
      rw [hx] at rel ⊢
      obtain ⟨y, hy, hsec, maps⟩ := rel
      rw [hy]
      have pm := maps.passShares (fun _ _ => R.who_inj) (ag.owned s i a n blk hi hx) m.isLt
        (show 1 - m.val < 2 by omega) (so := Lots.sole (1 - m.val)) rfl
        (so' := h.successorsAt (h.death (R.person m)) R.taxable)
        (by rw [inp.sole, ← other_val m, R.who_eq (1 - m).isLt])
      rw [R.who_eq m.isLt] at pm
      exact ⟨{ y.pass (R.person m) (h.successorsAt (h.death (R.person m)) R.taxable) with
        acquired := dated y.acquired }, rfl, hsec, pm⟩
    · have empty : ∀ blk, ((bs s i).holdings.lots a)[n]? ≠ some (some blk) := fun blk e => ex ⟨blk, e⟩
      refine blkRel_of_none (fun blk e => ?_) (fun y' e => ?_)
      · simp only [Option.map_eq_some_iff] at e
        obtain ⟨o, ho, x, rfl, -⟩ := e
        exact empty x ho
      · simp only [Option.map_eq_some_iff] at e
        obtain ⟨o, ho, x, rfl, -⟩ := e
        exact blkRel_none rel empty x ho
  · intro j s i x hi k hk
    rcases two_cases m x with rfl | rfl
    · show ((bs' s i).records j x.val).get k = (h'.books.records (R.country j) (R.person x)).get _
      rw [(passed s).gone i hi j k, die_gone h law price exchange date (R.person x) hdie]
    · cases k with
      | lot a n =>
        obtain ⟨rfl, hn⟩ := hk
        show ((bs' s i).records 0 (1 - m).val).get (.lot a n) =
          (h'.books.records (R.country 0) (R.person (1 - m))).get (.lot R.taxable (slotOf s i a n))
        rw [R.country_zero]
        exact death_lot_rec ag inp hdie passed s i hi a n (by rw [← lenS s i a hi]; exact hn)
      | pool p =>
        obtain ⟨rfl, rfl⟩ := hk
        show ((bs' s (p / 8)).records 1 (1 - m).val).get (.pool p) =
          (h'.books.records (R.country 1) (R.person (1 - m))).get (.pool (R.secOf s p))
        rw [R.country_one]
        exact death_pool_rec ag st inp hdie passed s p hi

omit [DecidableEq J] [FinEnum J] [FinEnum P] in
/-- A block of a shard is a block of the household owned by the two persons only. -/
theorem two_owners (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs h.books) {s : Fin 2} {i : ℕ}
    {a : Acct} {n : ℕ} (hi : i < (lots.sleeves s).shards.length) {blk : Block ℕ ℕ}
    (hx : ((bs s i).holdings.lots a)[n]? = some (some blk)) (m : Fin 2) :
    ∃ y : Block P Sec, (h.books.holdings.lots R.taxable)[slotOf s i a n]? = some (some y) ∧
      y.security = R.secOf s blk.security ∧
      ∀ x, x ≠ R.person m → x ≠ R.person (1 - m) → y.owners.weightOf x = 0 := by
  have rel := ag.blocks s i a n hi (List.getElem?_eq_some_iff.mp hx).1
  rw [hx] at rel
  obtain ⟨y, hy, hsec, maps⟩ := rel
  refine ⟨y, hy, hsec, fun x h1 h2 => ?_⟩
  have small := ag.owned s i a n blk hi hx
  apply Ownership.amountOf_eq_zero
  have maps' : y.owners.owners = blk.owners.owners.map fun e => (R.who e.1, e.2) := maps
  rw [maps']
  intro mem
  simp only [List.map_map, List.mem_map, Function.comp_apply] at mem
  obtain ⟨e, he, rfl⟩ := mem
  have lt := small e he
  rw [R.who_eq lt] at h1 h2
  rcases two_cases m ⟨e.1, lt⟩ with c | c
  · exact h1 (by rw [c])
  · exact h2 (by rw [c])

theorem stepShare_eq (steps : Array (Option books.lots.Step) 3#usize) (a : Acct) :
    stepShare steps a = (stepOf steps a).map (·.share.val) := by
  unfold stepShare stepOf
  rcases steps.val[a.val]? with _ | _ | _ <;> rfl

omit [DecidableEq J] in
/-- **A death holds a household block from the inherited start exactly when the ledger restarts its
lot**: some country steps the block up whole (`Household.holds`) exactly when its holding's step gives the
whole of it (`DeathInput.share`), the US being the one country that steps up. -/
theorem stepsWhole_iff (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs h.books)
    (inp : DeathInput R slotOf lots bs h law price exchange m deemed quote)
    (countries : ∀ j, j = R.us ∨ j = R.canada) {s : Fin 2} {i : ℕ} {a : Acct} {n : ℕ}
    (hi : i < (lots.sleeves s).shards.length) {blk : Block ℕ ℕ}
    (hx : ((bs s i).holdings.lots a)[n]? = some (some blk)) {y : Block P Sec}
    (hy : (h.books.holdings.lots R.taxable)[slotOf s i a n]? = some (some y)) :
    (FinEnum.toList J).any (fun j => (law j).stepsWhole h.books j
      (h.factsAt (h.death (R.person m)).died (law j).moment) (h.death (R.person m)).died
      (h.successorsAt (h.death (R.person m))) R.taxable (slotOf s i a n) y) = true ↔
    ∃ st, stepOf lots.steps a = some st ∧ books.postings.RATE.val ≤ st.share.val := by
  have hne : R.person (1 - m) ≠ R.person m := fun e => other_ne m (R.person_inj e)
  obtain ⟨y', hy', -, two⟩ := two_owners ag hi hx m
  rw [hy] at hy'
  cases hy'
  have dd : (h.death (R.person m)).died = R.person m := rfl
  rw [dd]
  -- Canada steps nothing up
  have ca : (law R.canada).stepsWhole h.books R.canada (h.factsAt (R.person m) (law R.canada).moment)
      (R.person m) (h.successorsAt (h.death (R.person m))) R.taxable (slotOf s i a n) y = false := by
    unfold TaxTreatment.stepsWhole
    have z : ∀ p, (law R.canada).steppedParts h.books R.canada (h.factsAt (R.person m) (law R.canada).moment)
        (R.person m) (h.successorsAt (h.death (R.person m))) p
        (h.books.keyOf R.taxable (slotOf s i a n) y.security R.canada) R.taxable
        (slotOf s i a n) y = 0 := by
      intro p
      unfold TaxTreatment.steppedParts
      split_ifs with c
      · exact absurd c.2.1 (inp.nostep _ _)
      · rfl
    simp only [z, List.map_const', List.sum_replicate, smul_eq_mul, mul_zero, decide_eq_false_iff_not]
    have := Nat.mul_pos y.shares_pos ((law R.canada).parts_pos h.books
      (h.factsAt (R.person m) (law R.canada).moment) (R.person m))
    omega
  -- the US counts the two owners' shares it reaches
  have keyUS : h.books.keyOf R.taxable (slotOf s i a n) y.security R.us = .lot R.taxable (slotOf s i a n) := by
    simp [Books.keyOf, Key.of, ag.us_lot]
  have sumUS : ((FinEnum.toList P).map fun p => (law R.us).steppedParts h.books R.us
      (h.factsAt (R.person m) (law R.us).moment) (R.person m) (h.successorsAt (h.death (R.person m))) p
      (h.books.keyOf R.taxable (slotOf s i a n) y.security R.us) R.taxable (slotOf s i a n) y).sum =
      stepReach h law (R.person m) R.us (R.person m) (.lot R.taxable (slotOf s i a n)) R.taxable (slotOf s i a n) y +
      stepReach h law (R.person m) R.us (R.person (1 - m)) (.lot R.taxable (slotOf s i a n)) R.taxable
        (slotOf s i a n) y := by
    rw [keyUS]
    exact list_sum_two (fun p => stepReach h law (R.person m) R.us p (.lot R.taxable (slotOf s i a n)) R.taxable
      (slotOf s i a n) y) _ _ (Ne.symm hne) _ FinEnum.nodup_toList (FinEnum.mem_toList _) (FinEnum.mem_toList _)
      (fun p _ h1 h2 => stepReach_none h law _ _ p _ _ _ y (two p h1 h2))
  have us : (law R.us).stepsWhole h.books R.us (h.factsAt (R.person m) (law R.us).moment)
      (R.person m) (h.successorsAt (h.death (R.person m))) R.taxable (slotOf s i a n) y = true ↔
      y.shares * stepParts h law (R.person m) R.us ≤ stepReach h law (R.person m) R.us (R.person m) (.lot R.taxable (slotOf s i a n)) R.taxable
        (slotOf s i a n) y + stepReach h law (R.person m) R.us (R.person (1 - m)) (.lot R.taxable (slotOf s i a n))
          R.taxable (slotOf s i a n) y := by
    unfold TaxTreatment.stepsWhole
    rw [sumUS, decide_eq_true_iff]
    exact ⟨fun c => c.2, fun c => ⟨y.shares_pos, c⟩⟩
  have cross := inp.share s i a n y hi (List.getElem?_eq_some_iff.mp hx).1 hy
  rw [stepShare_eq] at cross
  have hrate : books.postings.RATE.val = rate := by simp [books.postings.RATE, rate]
  have rpos : 0 < rate := by simp [rate]
  have any_iff : (FinEnum.toList J).any (fun j => (law j).stepsWhole h.books j (h.factsAt (R.person m) (law j).moment)
      (R.person m) (h.successorsAt (h.death (R.person m))) R.taxable (slotOf s i a n) y) = true ↔
      (law R.us).stepsWhole h.books R.us (h.factsAt (R.person m) (law R.us).moment)
        (R.person m) (h.successorsAt (h.death (R.person m))) R.taxable (slotOf s i a n) y = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨j, -, hj⟩
      rcases countries j with rfl | rfl
      · exact hj
      · rw [ca] at hj; cases hj
    · exact fun hj => ⟨R.us, FinEnum.mem_toList _, hj⟩
  rw [any_iff, us]
  generalize stepReach h law (R.person m) R.us (R.person m) (.lot R.taxable (slotOf s i a n)) R.taxable
    (slotOf s i a n) y + stepReach h law (R.person m) R.us (R.person (1 - m)) (.lot R.taxable (slotOf s i a n))
      R.taxable (slotOf s i a n) y = Rs at cross ⊢
  have ys : 0 < y.shares * stepParts h law (R.person m) R.us := Nat.mul_pos y.shares_pos (TaxTreatment.parts_pos _ _ _ _)
  generalize y.shares * stepParts h law (R.person m) R.us = W at cross ys ⊢
  cases hst : stepOf lots.steps a with
  | none =>
    rw [hst] at cross
    simp only [Option.map_none, Option.getD_none, Nat.zero_mul] at cross
    constructor
    · intro le
      exfalso
      rcases Nat.mul_eq_zero.mp cross with c | c
      · omega
      · omega
    · rintro ⟨_, e, -⟩
      cases e
  | some st =>
    rw [hst] at cross
    simp only [Option.map_some, Option.getD_some] at cross
    rw [hrate]
    constructor
    · intro le
      refine ⟨st, rfl, ?_⟩
      by_contra lt
      have h1 : st.share.val * W < rate * W := Nat.mul_lt_mul_of_pos_right (by omega) ys
      have h2 : W * rate ≤ Rs * rate := Nat.mul_le_mul_right rate le
      rw [cross, Nat.mul_comm W rate] at h2
      omega
    · rintro ⟨st', e, le⟩
      cases e
      by_contra lt
      have h1 : Rs * rate < W * rate := Nat.mul_lt_mul_of_pos_right (by omega) rpos
      have h2 : rate * W ≤ st.share.val * W := Nat.mul_le_mul_right _ le
      rw [cross, Nat.mul_comm W rate] at h1
      omega

/-- **After a death each lot is dated as its block**: the ledger restarts a lot's day at its step's start
when the step gives the whole lot and the start is earlier (`restarted`); the death holds the household's
block from the inherited start when some country steps it up whole and that is earlier
(`Household.holds`). The two are told one start (`start`). -/
theorem death_dated (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs h.books)
    (st : lots.Stand bs) (inp : DeathInput R slotOf lots bs h law price exchange m deemed quote)
    {date : Date} {ops : List (Books.Op J P (Fin N) Sec)}
    (hdie : h.die law price exchange date (R.person m) = some (h', ops)) (dt : Dated R lots slotOf h.books)
    (countries : ∀ j, j = R.us ∨ j = R.canada)
    (start : ∀ (a : Acct) (stp : books.lots.Step), stepOf lots.steps a = some stp →
      books.postings.RATE.val ≤ stp.share.val →
      ∃ day, Law.US.inheritedHoldingStart date = some day ∧ stp.start_day.val = day.days)
    {l2 : Inheriting} (origin : ∀ s, Restarted lots.steps (lots.sleeves s) (l2.sleeves s)) :
    Dated R l2 slotOf h'.books := by
  intro s t' mem y' hy'
  obtain ⟨t, tmem, eh, esl, ep, eday⟩ := origin s t' mem
  rw [eh, esl, ep] at hy'
  rw [eday]
  obtain ⟨blk, hx, -, -⟩ := (st s).live t tmem
  have hi := ((st s).ticketShard t tmem).1
  obtain ⟨y, hy, -, -⟩ := two_owners ag hi hx m
  have dy := dt s t tmem y hy
  obtain ⟨a, b, c, e, ch1, ch2, ch3, ch4, -, -, -, -, after, -, -, ⟨-, -, -, lc⟩, ⟨he, -⟩⟩ :=
    die_trace h law price exchange date (R.person m) hdie
  rw [after.lots, he, lc, hy] at hy'
  simp only [Option.map_some, Option.some.injEq] at hy'
  subst hy'
  have whole := stepsWhole_iff ag inp countries hi hx hy
  change (heldDate h law (R.person m) date R.taxable _ y.acquired).days = _
  have le := restarted_le (stepOf lots.steps (Acct.of t.holding)) t.metadata.day.val
  unfold heldDate restarted
  cases hst : stepOf lots.steps (Acct.of t.holding) with
  | none =>
    have nw : ¬ (∃ st, stepOf lots.steps (Acct.of t.holding) = some st ∧
        books.postings.RATE.val ≤ st.share.val) := by
      rintro ⟨_, e, -⟩; rw [hst] at e; cases e
    split
    · split_ifs with c
      · obtain ⟨mem', -⟩ := c
        exfalso
        obtain ⟨_, _, _, _, -, eq, found, w⟩ := (mem_holds h law _ date _).mp mem'
        simp only [Books.Op.hold.injEq] at eq
        obtain ⟨rfl, rfl, rfl⟩ := eq
        rw [hy] at found
        cases found
        exact nw (whole.mp w)
      · exact dy
    · exact dy
  | some stp =>
    by_cases w : books.postings.RATE.val ≤ stp.share.val
    · obtain ⟨day, hday, hsd⟩ := start _ stp hst w
      rw [hday]
      simp only
      have mem' : Books.Op.hold R.taxable (slotOf s (t.pool.val / 8) (Acct.of t.holding) t.slot.val) day ∈
          h.holds law (h.death (R.person m)) date :=
        (mem_holds h law _ date _).mpr ⟨day, _, _, y, hday, rfl, hy, whole.mpr ⟨stp, hst, w⟩⟩
      by_cases lt : day.days < y.acquired.days
      · simp only [mem', lt, and_self, ↓reduceIte, w, show stp.start_day.val < t.metadata.day.val by omega]
        exact hsd.symm
      · simp only [mem', lt, and_false, ↓reduceIte, w,
          show ¬ stp.start_day.val < t.metadata.day.val by omega]
        exact dy
    · simp only [w, false_and, ↓reduceIte]
      split
      · split_ifs with c
        · obtain ⟨mem', -⟩ := c
          exfalso
          obtain ⟨_, _, _, _, -, eq, found, wh⟩ := (mem_holds h law _ date _).mp mem'
          simp only [Books.Op.hold.injEq] at eq
          obtain ⟨rfl, rfl, rfl⟩ := eq
          rw [hy] at found
          cases found
          obtain ⟨_, e, w'⟩ := whole.mp wh
          rw [hst] at e
          cases e
          exact w w'
        · exact dy
      · exact dy

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] in
/-- An account whose purchases apportion as a shard holding's do, with the owners named by `R.who`, is
held by the two persons only. -/
theorem members_of_mapsParts (R : Reading J P Sec N) {o' : Ownership P} {o : Ownership ℕ}
    (own : Ownership.MapsParts R.who o' o) (x : P) (hx : x ∈ o'.members) : ∃ k : Fin 2, x = R.person k := by
  have r : (o'.apportion 1 Nat.one_pos).owners =
      (o.apportion 1 Nat.one_pos).owners.map fun e => (R.who e.1, e.2) := own 1 Nat.one_pos
  have hm : (o'.apportion 1 Nat.one_pos).owners.map (·.1) = o'.members := (o'.divide_whole 1).1
  rw [← hm, r, List.map_map] at hx
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨⟨e.1 % 2, Nat.mod_lt _ (by omega)⟩, rfl⟩

/-- **The holding clause after the death.** The taxable account's purchases apportioned as some shard
holding's did, with the owners named by `R.who` (so the two persons held it); the specification's death
retitles it (`Death.passHolding`), the dead owner's share passing to the other owner alone
(`DeathInput.sole`). Then the survivor holds it alone, and it apportions as the ledger's purchase holding
after the death does (`sole (1 - m)`, what `inheritingPass_reads` returns). -/
theorem death_holding (inp : DeathInput R slotOf lots bs h law price exchange m deemed quote)
    {date : Date} {ops : List (Books.Op J P (Fin N) Sec)}
    (hdie : h.die law price exchange date (R.person m) = some (h', ops)) {o : Ownership ℕ}
    (own : Ownership.MapsParts R.who (h.books.holdings.holding R.taxable).ownership o) :
    Ownership.MapsParts R.who (h'.books.holdings.holding R.taxable).ownership (Lots.sole (1 - m.val)) := by
  obtain ⟨a, b, c, e, ch1, ch2, ch3, ch4, -, -, -, -, after⟩ :=
    die_runs h law price exchange date (R.person m) hdie
  have hh : h'.books.holdings.holding R.taxable =
      (h.death (R.person m)).passHolding (h.books.holdings.holding R.taxable) := by
    rw [after.holding]
  have hs : (h.successorsAt (h.death (R.person m)) R.taxable).members = [R.person (1 - m)] := by
    simp [Ownership.members, inp.sole]
  have sub : ∀ x ∈ (h.books.holdings.holding R.taxable).ownership.members,
      x = R.person m ∨ x = R.person (1 - m) := by
    intro x hx
    obtain ⟨k, rfl⟩ := members_of_mapsParts R own x hx
    rcases two_cases m k with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨w, hw⟩ := owners_of_members (passTo_members_single _ _ _ _ hs sub)
  rw [hh, Death.ownership_passHolding]
  change Ownership.MapsParts R.who ((h.books.holdings.holding R.taxable).ownership.passTo (R.person m)
    (h.successorsAt (h.death (R.person m)) R.taxable)) _
  intro amt pos
  show Ownership.divide _ amt = (Ownership.divide _ amt).map _
  rw [Ownership.divide_single' _ _ _ hw, Ownership.divide_single' (Lots.sole (1 - m.val)) (1 - m.val) 1 rfl]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
  rw [← other_val m, R.who_eq (1 - m).isLt]

end Match

section Top

variable {J P Sec W Status Item Carry : Type} {Rates : J → Type} {year : TaxYear}
  [DecidableEq J] [DecidableEq P] [DecidableEq Sec] [FinEnum J] [FinEnum P] {N : ℕ} {Z : Type}

/-- The two sleeves' quotes, as the ledger's death is told them. -/
def quotes (q0 q1 : U64) : Fin 2 → ℕ := fun s => if s = 0 then q0.val else q1.val

/-- A sleeve's passing keeps the number of its shards. -/
theorem inheritingPass_len {lots lots' : Inheriting} {bs : Fin 2 → ℕ → RustSpecBooks 2 Z} (st : lots.Stand bs)
    {sleeve died : Usize} (hs : sleeve.val < 2) (hd : died.val < 2) {deemed : Bool} {quote : U64}
    (fits : PassFits (lots.sleeves ⟨sleeve.val, hs⟩).index (lots.sleeves ⟨sleeve.val, hs⟩).shards.length (bs ⟨sleeve.val, hs⟩) died.val quote.val lots.fx.val)
    {gain : I64} (h : inheritingPass lots sleeve died deemed quote = Result.ok (gain, lots')) :
    (lots'.sleeves ⟨sleeve.val, hs⟩).shards.length = (lots.sleeves ⟨sleeve.val, hs⟩).shards.length := by
  obtain ⟨out, hout, bm, e, k, w, other, li, hg, hc⟩ :=
    spec_ok_val (inheritingPass_spec lots bs st sleeve died hs hd deemed quote fits)
  obtain ⟨gain0, lots0⟩ := out
  rw [hout] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact hc.2.2.1

/-- **The real lots after a death read the household after the death.** The real lots stood for the
shards `bs`, the household's books read them (`ag`) and its taxable account's purchases apportioned as
each sleeve's purchase holding's (`own`, at the purchase pools `pool` the lots keep, `hpool`): the
household's books were read by the lots (`inheritingSpec.Rep`). The ledger's death passed the two sleeves
in turn (`h0`, `h1`), told what the specification's death is told (`DeathInput`); the specification's
death left the household `h'`. Then the household's books after are read by the lots after. -/
theorem death_keeps_lotsCorr (R : Reading J P Sec N) (pool : Fin 2 → ℕ) {lots l1 l2 : Inheriting}
    {bs : Fin 2 → ℕ → RustSpecBooks 2 Z} (st : lots.Stand bs)
    (hpool : ∀ s, (lots.sleeves s).index.purchase_pool.val = pool s) {slotOf : Fin 2 → ℕ → Acct → ℕ → ℕ}
    {h h' : Household J P (Fin N) Sec W Status Item Carry}
    (ag : R.Agree slotOf (fun s => (lots.sleeves s).shards.length) bs h.books)
    (own : ∀ s, Ownership.MapsParts R.who (h.books.holdings.holding R.taxable).ownership
      ((bs s (pool s / 8)).holdings.holding (Acct.of books.lots.PURCHASE_HOLDING)).ownership)
    {law : Laws J P W Status Rates year} {price : Sec → ℕ} {exchange : J → ℕ → ℕ}
    (died : Usize) (hd : died.val < 2) (deemed : Bool) (q0 q1 : U64)
    (inp : DeathInput R slotOf lots bs h law price exchange ⟨died.val, hd⟩ deemed (quotes q0 q1))
    {g0 g1 : I64} (h0 : inheritingPass lots 0#usize died deemed q0 = Result.ok (g0, l1))
    (h1 : inheritingPass l1 1#usize died deemed q1 = Result.ok (g1, l2))
    {date : Date} {ops : List (Books.Op J P (Fin N) Sec)}
    (hdie : h.die law price exchange date (R.person ⟨died.val, hd⟩) = some (h', ops))
    (dt : Dated R lots slotOf h.books) (countries : ∀ j, j = R.us ∨ j = R.canada)
    (start : ∀ (a : Acct) (stp : books.lots.Step), stepOf lots.steps a = some stp →
      books.postings.RATE.val ≤ stp.share.val →
      ∃ day, Law.US.inheritedHoldingStart date = some day ∧ stp.start_day.val = day.days) :
    (inheritingSpec (W := W) (Z := Z) R pool).Rep l2 h'.books := by
  have z : (0#usize).val < 2 := by simp
  have o : (1#usize).val < 2 := by simp
  have e0 : (⟨(0#usize).val, z⟩ : Fin 2) = 0 := Fin.ext (by simp)
  have e1 : (⟨(1#usize).val, o⟩ : Fin 2) = 1 := Fin.ext (by simp)
  have ne10 : (⟨(1#usize).val, o⟩ : Fin 2) ≠ ⟨(0#usize).val, z⟩ := by rw [e0, e1]; decide
  have hq0 : quotes q0 q1 ⟨(0#usize).val, z⟩ = q0.val := by rw [e0]; rfl
  have hq1 : quotes q0 q1 ⟨(1#usize).val, o⟩ = q1.val := by rw [e1]; rfl
  have fits0 : PassFits (lots.sleeves ⟨(0#usize).val, z⟩).index
      (lots.sleeves ⟨(0#usize).val, z⟩).shards.length (bs ⟨(0#usize).val, z⟩) died.val q0.val lots.fx.val := by
    have := inp.fits ⟨(0#usize).val, z⟩
    rwa [hq0] at this
  obtain ⟨bm0, ex0, b1, k0, st1, ag1, -, -, other0, -, hold0, -, passed0, -, steps0, rs0⟩ :=
    inheritingPass_reads R lots bs st slotOf h.books ag 0#usize died z hd deemed q0 fits0 g0 l1 h0
  obtain ⟨hsteps1, hfx1⟩ := inheritingPass_frame h0
  have sl1 : l1.sleeves ⟨(1#usize).val, o⟩ = lots.sleeves ⟨(1#usize).val, o⟩ := other0 _ ne10
  have fits1 : PassFits (l1.sleeves ⟨(1#usize).val, o⟩).index (l1.sleeves ⟨(1#usize).val, o⟩).shards.length
      (Function.update bs ⟨(0#usize).val, z⟩ bm0 ⟨(1#usize).val, o⟩) died.val q1.val l1.fx.val := by
    rw [sl1, Function.update_of_ne ne10, hfx1]
    have := inp.fits ⟨(1#usize).val, o⟩
    rwa [hq1] at this
  obtain ⟨bm1, ex1, b2, k1, st2, ag2, -, -, other1, -, hold1, -, passed1, -, -, rs1⟩ :=
    inheritingPass_reads R l1 _ st1 slotOf b1 ag1 1#usize died o hd deemed q1 fits1 g1 l2 h1
  have len0 := inheritingPass_len st z hd fits0 h0
  have len1 := inheritingPass_len st1 o hd fits1 h1
  have split : ∀ s : Fin 2, s = ⟨(0#usize).val, z⟩ ∨ s = ⟨(1#usize).val, o⟩ := fun s => by
    rw [e0, e1]
    exact Reading.fin2_cases s
  have hcnt : (fun s => (l2.sleeves s).shards.length) = fun s => (lots.sleeves s).shards.length := by
    funext s
    rcases split s with rfl | rfl
    · show (l2.sleeves _).shards.length = _
      rw [other1 _ (Ne.symm ne10)]
      exact len0
    · show (l2.sleeves _).shards.length = _
      rw [len1, sl1]
  rw [sl1, Function.update_of_ne ne10, hsteps1, hfx1] at passed1
  rw [hpool] at hold0
  rw [sl1, hpool] at hold1
  have held := death_holding inp hdie (own 0)
  have origin : ∀ s, Restarted lots.steps (lots.sleeves s) (l2.sleeves s) := by
    intro s
    rcases split s with rfl | rfl
    · rw [other1 _ (Ne.symm ne10)]; exact rs0
    · have := rs1
      rw [steps0, sl1] at this
      exact this
  refine ⟨Function.update (Function.update bs ⟨(0#usize).val, z⟩ bm0) ⟨(1#usize).val, o⟩ bm1, slotOf, st2,
    ?_, fun s => ?_, death_dated ag st inp hdie dt countries start origin⟩
  · rw [hcnt] at ag2 ⊢
    refine agree_after_death ag st inp hdie (fun s => ?_) ag2
    rcases split s with rfl | rfl
    · rw [Function.update_of_ne (Ne.symm ne10), Function.update_self, hq0]
      exact passed0
    · rw [Function.update_self, hq1]
      exact passed1
  · rcases split s with rfl | rfl
    · rw [Function.update_of_ne (Ne.symm ne10), Function.update_self, hold0]
      exact held
    · rw [Function.update_self, hold1]
      exact held

end Top

end Merrillfront.Simulator.Ledger.Tie
