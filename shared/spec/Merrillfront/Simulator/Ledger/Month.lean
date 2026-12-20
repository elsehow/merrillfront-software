module

public import Merrillfront.Simulator.Ledger.Closes
public import Merrillfront.Simulator.Ledger.Draw
public import Merrillfront.Simulator.Ledger.Trade
public import Merrillfront.Simulator.Run.Scheduled

/-!
# The model book

The real `impl Book for Ledger` (`crates/sim/src/runner/accounts.rs`) is shell code with floats.
Each method does conversions (floats, dates, decimals), at most one call of an integer function of
`books::ledger`, and float reporting. The model book is the composition of the proved integer
functions for ARBITRARY conversion and reporting functions (`Conv`). What is trusted is then one
sentence per method: the shell method is the model method for the real conversions.

## How the journal is kept

A phase that moves the real lots (review, payment, death) takes its new ghost by `Classical.choose`
from an existence theorem: it returns only when entries exist that replay on the books before to
books that read the new real lots (`Landed`). So every returned state appends to the journal, and
the substance is the other direction, proved per phase: under the lots contracts the model
phase returns whenever the integer function does. A model phase that failed where the shell
does not would make `BookOperations` empty for it, so `model_operations` is to be read together
with these: `keep_returns` with `recordPay_keeps`, `recordIncome_keeps`, `grow_keeps` and
`close_keeps` for wages, income, growth and the year close, `deathPhase_returns` for the death,
and `reviewPhase_returns` (in `Posts.lean`) for the review. NOT YET PROVED for the payment: until
`payPhase` has the same theorem, `model_operations` says nothing about that phase.

The state keeps, next to the invariant of the real lots, two agreements with the ghost books: the
books' taxable account reads the real lots (`Spec.Rep`), and the blocks of each sheltered account
and sleeve sum to the account's `units` (`Sheltered`).

## Known gap: the acquisition date of a sheltered block

`Books.run` never reads a block's `acquired` date. But the wash-sale and holding-period layers
do (`Simulator/Register/Replacement.lean`, `Law/US/HoldingPeriod.lean`). Here the date of a
sheltered block is left existential (not chosen). The stage that adds wash sales must tie the
date of a sheltered purchase to the month. A sheltered sale takes its blocks in list order: a
modelling convention with no tax meaning, as a sheltered wrapper's gains are not taxed.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Month

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Closes Merrillfront.Monthly.Scheduled monthly.scheduled

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L S : Type}

/-! ## 1. The state -/

/-- What ties the real lots to the books: the invariant the real lots keep, the relation `Rep`
("these books' taxable account is these lots"; it does not read cash), the taxable account, and
the securities of the two sleeves. -/
structure Spec (J P Sec W : Type) [DecidableEq P] [DecidableEq Sec] (N : ℕ) (L : Type) where
  LInv : L → Prop
  Rep : L → Books J P (Fin N) Sec W → Prop
  rep_cash : ∀ lots b c, Rep lots (withCash b c) ↔ Rep lots b
  taxable : Fin N
  sleeve : Fin 2 → Sec

/-- The shares of `sec` in the blocks of account `a`. -/
def shelteredUnits (b : Books J P (Fin N) Sec W) (a : Fin N) (sec : Sec) : ℕ :=
  ((b.holdings.lots a).map fun o => match o with
    | some blk => if blk.security = sec then blk.shares else 0
    | none => 0).sum

/-- The blocks of each sheltered account and sleeve sum to the account's units. -/
def Sheltered (M : Spec J P Sec W N L) (b : Books J P (Fin N) Sec W) (units : ℕ → ℕ → ℕ) : Prop :=
  ∀ a : Fin N, a ≠ M.taxable → ∀ i : Fin 2, shelteredUnits b a (M.sleeve i) = units a.val i.val

/-- The ledger's ghost state (cash, tallies, who, pay, annual, the lots book and the entries), the
real lots `lots` the review, the payment and the death thread through, the agreements of the
ghost with them, and the shell's own state `shell` (prices, price level, float totals, the
deaths' calendar): everything the integer functions never see. -/
structure MState (M : Spec J P Sec W N L) (S : Type) where
  g : Ghost J P Sec W N
  lots : L
  inv : M.LInv lots
  rep : M.Rep lots (journal.books g)
  shelter : Sheltered M (journal.books g) (unitsOf g.cash.accounts.val)
  shell : S

variable {M : Spec J P Sec W N L}

/-- The journal of the model book is the ghost's. -/
def mjournal : BookJournal (MState M S) J P (Fin N) Sec W where
  books s := journal.books s.g
  entries s := journal.entries s.g

theorem mjournal_appends {s s' : MState M S} :
    mjournal.appends s s' ↔ journal.appends s.g s'.g := Iff.rfl

theorem mjournal_unchanged {s s' : MState M S}
    (h : journal.unchanged s.g s'.g) : mjournal.appends s s' :=
  mjournal_appends.mpr (journal.appends_of_unchanged h)

omit [DecidableEq J] in
theorem books_lots (g : Ghost J P Sec W N) : (journal.books g).holdings.lots = g.lots.holdings.lots :=
  rfl

omit [DecidableEq J] in
theorem withCash_eq_self (b : Books J P (Fin N) Sec W) (c : Fin N → ℕ) (h : b.holdings.cash = c) :
    withCash b c = b := by subst h; exact withCash_self b

/-! ## 2. Phases that keep the real lots -/

open Classical in
/-- The state after a phase that left the lots and every account's units as they were (wages,
income, the year close, growth): the ghost `g'`, with the agreements carried over. Refuses (a
model failure) otherwise: the theorems below show it never does. -/
noncomputable def keep (s : MState M S) (g' : Ghost J P Sec W N) (sh : S) : Result (MState M S) :=
  if h : g'.lots = s.g.lots ∧ unitsOf g'.cash.accounts.val = unitsOf s.g.cash.accounts.val then
    Result.ok
      { g := g', lots := s.lots, inv := s.inv
        rep := by
          have hb : journal.books g' = withCash (journal.books s.g)
              (fun a => cashOf g'.cash.accounts.val a.val) := by
            simp [journal, h.1, withCash_withCash]
          rw [hb, M.rep_cash]
          exact s.rep
        shelter := by
          intro a ha i
          have := s.shelter a ha i
          simp only [shelteredUnits, books_lots, h.1, h.2] at this ⊢
          exact this
        shell := sh }
  else Result.fail Error.panic

omit [DecidableEq J] in
theorem keep_spec {s s' : MState M S} {g' : Ghost J P Sec W N} {sh : S}
    (h : keep s g' sh = Result.ok s') :
    s'.g = g' ∧ g'.lots = s.g.lots ∧ unitsOf g'.cash.accounts.val = unitsOf s.g.cash.accounts.val := by
  unfold keep at h
  by_cases hc : g'.lots = s.g.lots ∧ unitsOf g'.cash.accounts.val = unitsOf s.g.cash.accounts.val
  · simp only [hc] at h
    have := Result.ok_injective h
    subst this
    exact ⟨rfl, hc⟩
  · simp only [hc] at h; simp at h

omit [DecidableEq J] in
theorem keep_returns (s : MState M S) (g' : Ghost J P Sec W N) (sh : S)
    (h1 : g'.lots = s.g.lots) (h2 : unitsOf g'.cash.accounts.val = unitsOf s.g.cash.accounts.val) :
    ∃ s', keep s g' sh = Result.ok s' := by
  unfold keep
  simp only [h1, h2, and_self, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-! ## 3. Phases that move the real lots -/

/-- What lands when the integer function returned the ghost `g1` (the cash, who, ... after, the
lots book and the entries still those before) and the real lots `lots'`: entries that replay on
the books before to books `p.2` whose cash is the ledger's and that read the new real lots and
the sheltered units. -/
def Landed (M : Spec J P Sec W N L) (s : MState M S) (g1 : Ghost J P Sec W N) (lots' : L)
    (p : List (Books.Op J P (Fin N) Sec) × Books J P (Fin N) Sec W) : Prop :=
  (∃ k, (journal.books s.g).run p.1 = some (p.2, k)) ∧
  withCash p.2 (fun a => cashOf g1.cash.accounts.val a.val) = p.2 ∧
  M.Rep lots' p.2 ∧ Sheltered M p.2 (unitsOf g1.cash.accounts.val)

open Classical in
/-- The state after a phase that moved the lots: the new ghost lots book and entries are chosen
among those that land; none landing is a model failure, which the contracts exclude. -/
noncomputable def finish (s : MState M S) (g1 : Ghost J P Sec W N) (lots' : L) :
    Result (MState M S) :=
  if h : M.LInv lots' ∧ ∃ p, Landed M s g1 lots' p then
    let p := Classical.choose h.2
    have hp := Classical.choose_spec h.2
    Result.ok
      { g := { g1 with lots := p.2, posted := s.g.posted ++ p.1 }, lots := lots', inv := h.1
        rep := by
          have : journal.books { g1 with lots := p.2, posted := s.g.posted ++ p.1 } = p.2 := hp.2.1
          rw [this]; exact hp.2.2.1
        shelter := by
          have : journal.books { g1 with lots := p.2, posted := s.g.posted ++ p.1 } = p.2 := hp.2.1
          rw [this]; exact hp.2.2.2
        shell := s.shell }
  else Result.fail Error.panic

theorem finish_spec {s s' : MState M S} {g1 : Ghost J P Sec W N} {lots' : L}
    (h : finish s g1 lots' = Result.ok s') :
    M.LInv lots' ∧ ∃ p, Landed M s g1 lots' p ∧
      s'.g = { g1 with lots := p.2, posted := s.g.posted ++ p.1 } ∧ s'.lots = lots' ∧
      s'.shell = s.shell := by
  unfold finish at h
  by_cases hc : M.LInv lots' ∧ ∃ p, Landed M s g1 lots' p
  · simp only [hc] at h
    have := Result.ok_injective h
    subst this
    exact ⟨hc.1, _, Classical.choose_spec hc.2, rfl, rfl, rfl⟩
  · simp only [hc] at h; simp at h

theorem finish_appends {s s' : MState M S} {g1 : Ghost J P Sec W N} {lots' : L}
    (h : finish s g1 lots' = Result.ok s') : mjournal.appends s s' := by
  obtain ⟨-, p, ⟨⟨k, hrun⟩, hc, -, -⟩, hg, -⟩ := finish_spec h
  refine ⟨p.1, k, ?_, ?_⟩
  · simp [mjournal, journal, hg]
  · have : (mjournal (M := M) (S := S)).books s' = p.2 := by
      show journal.books s'.g = p.2
      rw [hg]; exact hc
    rw [this]; exact hrun

theorem finish_returns (s : MState M S) (g1 : Ghost J P Sec W N) (lots' : L)
    (hI : M.LInv lots') (p : List (Books.Op J P (Fin N) Sec) × Books J P (Fin N) Sec W)
    (hp : Landed M s g1 lots' p) : ∃ s', finish s g1 lots' = Result.ok s' := by
  unfold finish
  have hc : M.LInv lots' ∧ ∃ p, Landed M s g1 lots' p := ⟨hI, p, hp⟩
  simp only [hc]
  exact ⟨_, rfl⟩
/-! ## 2. The arguments of the integer functions -/

structure ReviewArgs where
  taxable : Usize
  month : Usize
  quote : Array U64 2#usize
  floor : U64
  shift : I64
  buy : alloc.vec.Vec Usize
  sell : alloc.vec.Vec Usize
  fee : U64

structure PayArgs where
  taxable : Usize
  month : Usize
  income : I64
  asked : Array U64 3#usize
  order : alloc.vec.Vec Usize
  pretax : alloc.vec.Vec Bool
  withhold : U64
  quote : Array U64 2#usize
  level : U64
  people : alloc.vec.Vec (Option Usize)
  fee : U64

structure GrowArgs where
  taxable : Usize
  units : Array U64 2#usize
  quote : Array U64 2#usize
  rates : books.postings.Rates
  weights : books.year.Weights
  before : U64
  after : U64

structure DeathArgs where
  month : Usize
  death : Option books.ledger.Death
  quote : Array U64 2#usize

structure CloseArgs where
  level : U64
  fx : U64
  includeSales : Bool
  marks : Option (Array I64 2#usize)

/-- What the integer functions return, for the ghost entries to be computed from. -/
abbrev ReviewOut (L : Type) :=
  core.result.Result U64 books.postings.Fault × books.ledger.Cash × books.ledger.Who × L

abbrev PayOut (L : Type) :=
  core.result.Result books.ledger.Payment books.ledger.Failure × books.ledger.Cash ×
    books.ledger.Who × books.ledger.Annual × L

abbrev DeathOut (L : Type) :=
  books.ledger.Who × Array (Array I64 3#usize) 2#usize × L

/-- The month's review: `ledger.review` on the real lots. -/
noncomputable def reviewPhase (I : books.postings.Lots L) (s : MState M S) (a : ReviewArgs) :
    Result (core.result.Result U64 books.postings.Fault × MState M S) := do
  let out ← books.ledger.review I s.g.cash s.g.who s.lots a.taxable a.month a.quote a.floor
    a.shift a.buy a.sell a.fee
  let (r, cash', who', lots') := out
  let s' ← finish s { s.g with cash := cash', who := who' } lots'
  Result.ok (r, s')

/-- The month's payment: `ledger.pay` on the real lots. -/
noncomputable def payPhase (I : books.postings.Lots L) (s : MState M S) (a : PayArgs) :
    Result (core.result.Result books.ledger.Payment books.ledger.Failure × MState M S) := do
  let out ← books.ledger.pay I s.g.cash s.g.who s.g.annual s.lots a.taxable a.month a.income
    a.asked a.order a.pretax a.withhold a.quote a.level a.people a.fee
  let (r, cash', who', annual', lots') := out
  let s' ← finish s { s.g with cash := cash', who := who', annual := annual' } lots'
  Result.ok (r, s')

/-- The death: `ledger.pass` on the real lots. -/
noncomputable def deathPhase (BI : books.ledger.Bequest L) (s : MState M S) (a : DeathArgs) :
    Result (MState M S) := do
  let out ← books.ledger.pass BI s.g.who s.g.tallies.gains s.lots a.month a.death a.quote
  let (who', gains', lots') := out
  finish s { s.g with who := who', tallies := { s.g.tallies with gains := gains' } } lots'

/-! ## 4. The conversions -/

/-- The shell's conversions and reports, arbitrary: floats to the integers the core takes, the
decisions that skip or refuse a core call (`Result` is a panic), the float totals it keeps. -/
structure Conv (M : Spec J P Sec W N L) (S : Type) (Level Spending Market Paid Receipt E A : Type) where
  reviews : MState M S → Usize → Bool
  reviewArgs : MState M S → Usize → Level → Level → ReviewArgs
  refuse : books.postings.Fault → E
  afterReview : MState M S → U64 → S
  wages : MState M S → Usize → Level → Spending →
    Result (Option (Array (Array U64 2#usize) 2#usize × U64))
  income : MState M S → Level → Spending →
    Result (Option (Array books.ledger.Facts 2#usize × U64))
  afterIncome : MState M S → Array U64 2#usize → S
  payArgs : MState M S → Usize → Level → Spending → PayArgs
  afterPay : MState M S → books.ledger.Payment → S
  report : MState M S → books.ledger.Payment → Paid
  growArgs : MState M S → Spending → Market → GrowArgs
  growShell : MState M S → Spending → Market → S
  receipt : MState M S → Paid → Receipt
  death : MState M S → Usize → Level → Result (Option DeathArgs)
  afterDeath : MState M S → S
  closes : MState M S → Usize → Bool
  assessor : MState M S → Usize → Level → A
  closeArgs : MState M S → Usize → Level → Bool → CloseArgs
  afterClose : MState M S → books.ledger.Closed → S
  estate : MState M S → books.ledger.Closed → Receipt → Receipt
  terminal : MState M S → Receipt → Receipt

/-! ## 5. The model book -/

variable {Level Spending Market Paid Receipt E A : Type}

/-- The model book: each method is its conversions, the integer function, the ghost update that
posts the phase's entries, and the report. -/
noncomputable def modelBook (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A) :
    settlement.Book (MState M S) Level Spending Market Paid Receipt E where
  reviews s m := Result.ok (C.reviews s m)
  rebalance s m lv tg := do
    let (r, s') ← reviewPhase I s (C.reviewArgs s m lv tg)
    match r with
    | core.result.Result.Ok fee => Result.ok (core.result.Result.Ok (),
        { s' with shell := C.afterReview s fee })
    | core.result.Result.Err f => Result.ok (core.result.Result.Err (C.refuse f), s')
  record_wages s m lv sp := do
    let w ← C.wages s m lv sp
    match w with
    | none => Result.ok s
    | some (cents, fx) =>
      let (r, g') ← Ghost.recordPay s.g cents fx
      match r with
      | core.result.Result.Ok _ => keep s g' s.shell
      | core.result.Result.Err _ => Result.fail Error.panic
  record_income s lv sp := do
    let w ← C.income s lv sp
    match w with
    | none => Result.ok s
    | some (facts, fx) =>
      let (r, g') ← Ghost.recordIncome s.g facts fx
      match r with
      | core.result.Result.Ok credits => keep s g' (C.afterIncome s credits)
      | core.result.Result.Err _ => Result.fail Error.panic
  pay s m lv sp := do
    let (r, s') ← payPhase I s (C.payArgs s m lv sp)
    match r with
    | core.result.Result.Ok p => Result.ok (core.result.Result.Ok (C.report s p),
        { s' with shell := C.afterPay s p })
    | core.result.Result.Err (books.ledger.Failure.Refused f) =>
        Result.ok (core.result.Result.Err (C.refuse f), s')
    | core.result.Result.Err books.ledger.Failure.Unfit => Result.fail Error.panic
  grow s sp mk := do
    let a := C.growArgs s sp mk
    let (r, g') ← Ghost.grow s.g a.taxable a.units a.quote a.rates a.weights a.before a.after
    match r with
    | core.result.Result.Ok _ => keep s g' (C.growShell s sp mk)
    | core.result.Result.Err _ => Result.fail Error.panic
  mark s paid := Result.ok (C.receipt s paid)
  pass_at_death s m lv := do
    let d ← C.death s m lv
    match d with
    | none => Result.ok s
    | some a =>
      let s' ← deathPhase BI s a
      Result.ok { s' with shell := C.afterDeath s }
  closes_tax_year s m := Result.ok (C.closes s m)
  assess s m lv last receipt := do
    let a := C.closeArgs s m lv last
    let (r, g') ← Ghost.close AI s.g (C.assessor s m lv) m a.level a.fx a.includeSales a.marks
    match r with
    | core.result.Result.Ok closed =>
      let s' ← keep s g' (C.afterClose s closed)
      Result.ok (s', C.estate s closed receipt)
    | core.result.Result.Err _ => Result.fail Error.panic
  mark_terminal s r := Result.ok (C.terminal s r)

/-! ## 6. The seven journal obligations -/

/-- The model book keeps every obligation of `BookOperations`, for every conversion and report.
Every returned state appends: the phases that move the real lots return only states whose entries
land (`finish`), and the others post nothing. The content is that the model does not fail where
the shell would not: `deathPhase_returns` (and, next, the review's and the payment's). -/
theorem model_operations (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (C : Conv M S Level Spending Market Paid Receipt E A) :
    BookOperations (mjournal (J := J) (P := P) (Sec := Sec) (W := W) (N := N) (L := L) (S := S)
      (M := M)) (modelBook I BI AI C) := by
  have self : ∀ b : MState M S, mjournal.appends b b := fun b =>
    mjournal_unchanged ⟨rfl, rfl⟩
  constructor
  · intro b month level target v c h
    simp only [modelBook] at h
    obtain ⟨⟨r, s'⟩, hrun, rest⟩ := bind_returned h
    have ap : mjournal.appends b s' := by
      unfold reviewPhase at hrun
      obtain ⟨out, -, hrun⟩ := bind_returned hrun
      obtain ⟨r0, cash', who', lots'⟩ := out
      obtain ⟨s2, hfin, hh⟩ := bind_returned hrun
      have := (Prod.mk.inj (Result.ok_injective hh)).2
      subst this
      exact finish_appends hfin
    cases r with
    | Ok fee =>
      have := (Prod.mk.inj (Result.ok_injective rest)).2
      subst this; exact ap
    | Err f =>
      have := (Prod.mk.inj (Result.ok_injective rest)).2
      subst this; exact ap
  · intro b after month level spending h
    simp only [modelBook] at h
    obtain ⟨w, -, h⟩ := bind_returned h
    rcases w with _ | ⟨cents, fx⟩
    · exact (Result.ok_injective h) ▸ self b
    · obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
      cases r with
      | Ok u =>
        have hg := (keep_spec h).1
        exact mjournal_appends.mpr (by rw [hg]; exact Ghost.recordPay_preserves b.g cents fx _ _ hrun)
      | Err f => simp at h
  · intro b after level spending h
    simp only [modelBook] at h
    obtain ⟨w, -, h⟩ := bind_returned h
    rcases w with _ | ⟨facts, fx⟩
    · exact (Result.ok_injective h) ▸ self b
    · obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
      cases r with
      | Ok credits =>
        have hg := (keep_spec h).1
        exact mjournal_appends.mpr (by rw [hg]; exact Ghost.recordIncome_preserves b.g facts fx _ _ hrun)
      | Err f => simp at h
  · intro b month level spending v c h
    simp only [modelBook] at h
    obtain ⟨⟨r, s'⟩, hrun, rest⟩ := bind_returned h
    have ap : mjournal.appends b s' := by
      unfold payPhase at hrun
      obtain ⟨out, -, hrun⟩ := bind_returned hrun
      obtain ⟨r0, cash', who', annual', lots'⟩ := out
      obtain ⟨s2, hfin, hh⟩ := bind_returned hrun
      have := (Prod.mk.inj (Result.ok_injective hh)).2
      subst this
      exact finish_appends hfin
    cases r with
    | Ok p =>
      have := (Prod.mk.inj (Result.ok_injective rest)).2
      subst this; exact ap
    | Err f =>
      cases f with
      | Refused f =>
        have := (Prod.mk.inj (Result.ok_injective rest)).2
        subst this; exact ap
      | Unfit => simp at rest
  · intro b after spending market h
    simp only [modelBook] at h
    obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
    cases r with
    | Ok u =>
      have hg := (keep_spec h).1
      exact mjournal_appends.mpr (by rw [hg]; exact Ghost.grow_appends b.g g' _ _ _ _ _ _ _ hrun)
    | Err f => simp at h
  · intro b after month level h
    simp only [modelBook] at h
    obtain ⟨d, hd, h⟩ := bind_returned h
    rcases d with _ | a
    · exact (Result.ok_injective h) ▸ self b
    · obtain ⟨s', hrun, h⟩ := bind_returned h
      have := Result.ok_injective h
      subst this
      unfold deathPhase at hrun
      obtain ⟨out, -, hrun⟩ := bind_returned hrun
      obtain ⟨who', gains', lots'⟩ := out
      change finish b _ _ = _ at hrun
      have ap : mjournal.appends b s' := finish_appends hrun
      exact ap
  · intro b after month level last receipt report h
    simp only [modelBook] at h
    obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
    cases r with
    | Ok closed =>
      obtain ⟨s', hk, h⟩ := bind_returned h
      have := (Prod.mk.inj (Result.ok_injective h)).1
      subst this
      have hg := (keep_spec hk).1
      exact mjournal_appends.mpr (by rw [hg]; exact Ghost.close_preserves AI b.g _ _ _ _ _ _ _ _ hrun)
    | Err f => simp at h

/-! ## 7. The phases that keep the real lots never fail

`keep` fails when the lots or an account's units moved. They do not: wages, income and the year
close move neither cash nor lots, and a growth that returns changes only cash. -/

omit [DecidableEq J] in
theorem recordPay_keeps (s : Ghost J P Sec W N) (cents : Array (Array U64 2#usize) 2#usize)
    (fx : U64) (r : core.result.Result Unit books.postings.Fault) (g' : Ghost J P Sec W N)
    (h : s.recordPay cents fx = Result.ok (r, g')) :
    g'.lots = s.lots ∧ unitsOf g'.cash.accounts.val = unitsOf s.cash.accounts.val := by
  obtain ⟨⟨hc, -, hl, -⟩, -⟩ := Ghost.recordPay_figures s cents fx r g' h
  exact ⟨hl, by rw [hc]⟩

omit [DecidableEq J] in
theorem recordIncome_keeps (s : Ghost J P Sec W N) (facts : Array books.ledger.Facts 2#usize)
    (fx : U64) (r : core.result.Result (Array U64 2#usize) books.postings.Fault)
    (g' : Ghost J P Sec W N) (h : s.recordIncome facts fx = Result.ok (r, g')) :
    g'.lots = s.lots ∧ unitsOf g'.cash.accounts.val = unitsOf s.cash.accounts.val := by
  obtain ⟨⟨hc, -, hl, -⟩, -⟩ := Ghost.recordIncome_figures s facts fx r g' h
  exact ⟨hl, by rw [hc]⟩

omit [DecidableEq J] in
theorem close_keeps {A : Type} (AI : books.ledger.Assessor A) (s : Ghost J P Sec W N) (a : A)
    (month : Usize) (level fx : U64) (include_sales : Bool)
    (estate_marks : Option (Array I64 2#usize))
    (r : core.result.Result books.ledger.Closed books.postings.Fault) (g' : Ghost J P Sec W N)
    (h : s.close AI a month level fx include_sales estate_marks = Result.ok (r, g')) :
    g'.lots = s.lots ∧ unitsOf g'.cash.accounts.val = unitsOf s.cash.accounts.val := by
  unfold Journal.Ghost.close at h
  obtain ⟨⟨r', st'⟩, hc, hh⟩ := bind_returned h
  have hcl := (Prod.mk.inj (Result.ok_injective hh)).2
  subst hcl
  have hacc := ledger_close_accounts AI _ a month level fx include_sales estate_marks r' st' hc
  exact ⟨rfl, by simp only [hacc]⟩

omit [DecidableEq J] in
/-- A growth that returns leaves the lots and every account's units as they were. -/
theorem grow_keeps (s : Ghost J P Sec W N) (taxable : Usize) (units quote : Array U64 2#usize)
    (rates : books.postings.Rates) (weights : books.year.Weights) (before after : U64)
    (u : Unit) (g' : Ghost J P Sec W N)
    (h : s.grow taxable units quote rates weights before after =
      Result.ok (core.result.Result.Ok u, g')) :
    g'.lots = s.lots ∧ unitsOf g'.cash.accounts.val = unitsOf s.cash.accounts.val := by
  unfold Ghost.grow at h
  obtain ⟨⟨r, c2, t2⟩, hlg, hh⟩ := bind_returned h
  have hr := (Prod.mk.inj (Result.ok_injective hh)).1
  have hcl := (Prod.mk.inj (Result.ok_injective hh)).2
  subst hcl
  refine ⟨rfl, ?_⟩
  unfold books.ledger.grow at hlg
  obtain ⟨⟨r0, v⟩, hg, hrest⟩ := bind_returned hlg
  have sp := grow_books (N := N) s.cash.accounts taxable units quote rates
  rw [hg] at sp
  obtain ⟨k, hk, hOk, -⟩ := (WP.spec_ok _).mp sp
  cases r0 with
  | Ok got =>
    obtain ⟨-, hlen, hu, -⟩ := hOk got rfl
    simp only at hlen
    have hv : c2.accounts = v := by
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hrest
      obtain ⟨r1, -, hrest⟩ := bind_returned hrest
      obtain ⟨cf1, -, hrest⟩ := bind_returned hrest
      cases cf1 with
      | Continue val1 =>
        obtain ⟨⟨r2, a⟩, -, hrest⟩ := bind_returned hrest
        have := (Prod.mk.inj (Result.ok_injective hrest)).2
        have h2 := (Prod.mk.inj this).1
        rw [← h2]
      | Break residual =>
        obtain ⟨r2, -, hrest⟩ := bind_returned hrest
        have := (Prod.mk.inj (Result.ok_injective hrest)).2
        have h2 := (Prod.mk.inj this).1
        rw [← h2]
    rw [hv]
    funext j t
    by_cases hj : j < s.cash.accounts.val.length
    · obtain ⟨a, b, ha, hb, hab⟩ := hu j hj
      simp only at hb
      simp [unitsOf, ha, hb, unitsAt, hab]
    · have h1 : s.cash.accounts.val[j]? = none := List.getElem?_eq_none (by omega)
      have h2 : v.val[j]? = none := List.getElem?_eq_none (by omega)
      simp [unitsOf, h1, h2]
  | Err f =>
    exfalso
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hrest
    rw [hr] at hrest
    exact absurd hrest.1 (by simp)

/-! ## 8. The death

At a death the lots' decedent shares pass: the title changes (`retitle`), and with `deemed` the
US cost is stepped up (`stepUp`) and the Canadian disposition is a deemed sale (`deemSale`)
first. The contract is relational: for books `b` that read the lots, the entries replay on `b` to
books that read the lots after, no cash moves, the taxable account's neighbours are untouched,
and the gain the bequest returns is the Canadian gain the entries realize on the decedent. -/

/-- What the death needs of its arguments: a decedent is one of the two owners. The shell's
`decedent` is `filers.index(event.died)` among two filers (`owners.rs`), and `1 - decedent`
would otherwise panic in its own code. -/
def DeathPre (a : DeathArgs) : Prop :=
  ∀ ev, a.death = some ev → ev.decedent.val < 2

/-- The contract of the lots at a death. For lots in the invariant, a sleeve and a decedent among
the two owners, the bequest returns and keeps the invariant (`pass`); and whenever it returns
`(gain, lots')`, every books `b` reading the lots has entries that replay on it to books `b'`
reading `lots'` (`entries`), moving no cash and leaving the sheltered accounts' blocks as they
were, and the gain is the realized Canadian gain of those entries on the decedent. A bequest
that returns another gain, or loses a unit the books keep, violates it. -/
structure BequestJournal (BI : books.ledger.Bequest L) (M : Spec J P Sec W N L) (canada : J)
    (person : Fin 2 → P) : Prop where
  pass : ∀ lots, M.LInv lots → ∀ (sleeve died : Usize) (deemed : Bool) (quote : U64),
    sleeve.val < 2 → died.val < 2 →
    ∃ (gain : I64) (lots' : L), BI.pass lots sleeve died deemed quote = Result.ok (gain, lots') ∧
      M.LInv lots'
  entries : ∀ lots, M.LInv lots → ∀ (sleeve died : Usize) (deemed : Bool) (quote : U64)
    (_hs : sleeve.val < 2) (hd : died.val < 2) (gain : I64) (lots' : L),
    BI.pass lots sleeve died deemed quote = Result.ok (gain, lots') →
    ∀ b : Books J P (Fin N) Sec W, M.Rep lots b →
      ∃ (e : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k : _),
        b.run e = some (b', k) ∧ M.Rep lots' b' ∧ b'.holdings.cash = b.holdings.cash ∧
        (∀ a, a ≠ M.taxable → b'.holdings.lots a = b.holdings.lots a) ∧
        (k canada (person ⟨died.val, hd⟩)).gain = gain.val

omit [DecidableEq J] in
theorem shelteredUnits_congr {b b' : Books J P (Fin N) Sec W} {a : Fin N}
    (h : b'.holdings.lots a = b.holdings.lots a) (sec : Sec) :
    shelteredUnits b' a sec = shelteredUnits b a sec := by
  simp only [shelteredUnits, h]

omit [DecidableEq J] in
theorem sheltered_congr {b b' : Books J P (Fin N) Sec W} {u : ℕ → ℕ → ℕ}
    (hs : Sheltered M b u) (h : ∀ a, a ≠ M.taxable → b'.holdings.lots a = b.holdings.lots a) :
    Sheltered M b' u := fun a ha i => by rw [shelteredUnits_congr (h a ha)]; exact hs a ha i

/-- The death returns whenever the bequest does, and under its contract it does: the new real
lots keep the invariant and the entries of the two sleeves land. -/
theorem deathPhase_returns {canada : J} {person : Fin 2 → P} (BI : books.ledger.Bequest L)
    (hb : BequestJournal BI M canada person) (s : MState M S) (a : DeathArgs) (hpre : DeathPre a) :
    ∃ s', deathPhase BI s a = Result.ok s' := by
  unfold deathPhase
  cases hd : a.death with
  | none =>
    obtain ⟨out, hout, hpost⟩ := spec_ok_val (ledger_pass_spec BI s.g.who s.g.tallies.gains s.lots
      a.month a.quote)
    rw [hout]
    obtain ⟨who', gains', lots'⟩ := out
    simp only [Prod.mk.injEq] at hpost
    obtain ⟨-, -, hl⟩ := hpost
    subst hl
    simp only [bind_ok]
    exact finish_returns s _ _ s.inv (([] : List (Books.Op J P (Fin N) Sec)), journal.books s.g)
      ⟨⟨0, rfl⟩, rfl, s.rep, s.shelter⟩
  | some ev =>
    have hdl : ev.decedent.val < 2 := hpre ev hd
    have hlen : a.quote.val.length = 2 := by simp
    obtain ⟨q0, q1, hq⟩ : ∃ q0 q1, a.quote.val = [q0, q1] := by
      rcases hv : a.quote.val with _ | ⟨q0, _ | ⟨q1, _ | ⟨x, t⟩⟩⟩ <;> simp [hv] at hlen
      exact ⟨q0, q1, rfl⟩
    obtain ⟨g0, l1, h0, i1⟩ := hb.pass s.lots s.inv 0#usize ev.decedent ev.deemed q0 (by simp) hdl
    obtain ⟨g1, l2, h1, i2⟩ := hb.pass l1 i1 1#usize ev.decedent ev.deemed q1 (by simp) hdl
    obtain ⟨out, hout, hpost⟩ := spec_ok_val (ledger_pass_death_spec BI s.g.who s.g.tallies.gains
      s.lots a.month ev a.quote hdl q0 q1 hq g0 g1 l1 l2 h0 h1)
    rw [hout]
    obtain ⟨who', gains', lots'⟩ := out
    obtain ⟨-, -, -, hl, -⟩ := hpost
    simp only at hl
    subst hl
    simp only [bind_ok]
    obtain ⟨e1, b1, k1, hr1, rep1, cash1, out1, -⟩ := hb.entries s.lots s.inv 0#usize
      ev.decedent ev.deemed q0 (by simp) hdl g0 l1 h0 (journal.books s.g) s.rep
    obtain ⟨e2, b2, k2, hr2, rep2, cash2, out2, -⟩ := hb.entries l1 i1 1#usize ev.decedent
      ev.deemed q1 (by simp) hdl g1 lots' h1 b1 rep1
    exact finish_returns s _ _ i2 (e1 ++ e2, b2)
      ⟨⟨k1 + k2, by rw [Books.run_append, hr1]; simp [hr2]⟩,
        withCash_eq_self _ _ (by rw [cash2, cash1]; rfl), rep2,
        sheltered_congr (sheltered_congr s.shelter out1) out2⟩

/-! ## 9. The taxable lots at the journal level (definitions)

`LotsContract` says what a sale and a purchase do to the share units. The journal needs the
entries they post. The contract is relational and for every books `b` that reads the lots. -/

/-- One piece of a sale: the block's slot, the shares taken from it, and the proceeds booked. -/
structure Piece where
  slot : ℕ
  shares : ℕ
  proceeds : ℕ

/-- The entries of a sale in the account `account`: one `sell` per piece, then what the call paid
over (a deposit) or under (a withdrawal) the pieces' proceeds. -/
def sellOps (account : Fin N) (pieces : List Piece) (paid : ℕ) :
    List (Books.Op J P (Fin N) Sec) :=
  pieces.map (fun p => Books.Op.sell account p.slot p.shares p.proceeds) ++
    (if (pieces.map (·.proceeds)).sum ≤ paid then
      [Books.Op.deposit account (paid - (pieces.map (·.proceeds)).sum)]
    else [Books.Op.withdraw account ((pieces.map (·.proceeds)).sum - paid)])

/-- The residual between a sale's pieces and what the call paid is at most half a cent per
piece. -/
def SmallResidual (pieces : List Piece) (paid : ℕ) : Prop :=
  2 * (((paid : ℤ) - ((pieces.map (·.proceeds)).sum : ℕ)).natAbs) ≤ pieces.length

/-- The contract of the taxable lots at the journal level. For lots in the invariant and any
books `b` reading them:
* if the sale returns `(paid, lots')`, there are pieces whose shares sum to the units sold, with a
  small residual, whose entries (one `sell` per piece, then the explicit deposit or withdrawal)
  replay on `b` to books `b'` reading `lots'`, the taxable account's cash exactly `paid` more,
  the other accounts' cash and blocks as they were;
* if the purchase returns `(r, lots')`: a refusal or no cents leaves `b' = b`, otherwise it is one
  `acquire` of exactly the units added, paying exactly the cents, with the taxable account's cash
  that much less and the other accounts as they were.
A lots implementation that pays a cent too much or loses a unit violates it. -/
structure LotsJournal (I : books.postings.Lots L) (U : L → ℕ → ℕ) (M : Spec J P Sec W N L) :
    Prop extends LotsContract I U M.LInv where
  sell_entries : ∀ lots, M.LInv lots → ∀ (s : Usize) (cents q : U64) (full : Bool),
    s.val < 2 → ∀ (paid : U64) (lots' : L),
    I.sell lots s cents q full = Result.ok (paid, lots') →
    ∀ b : Books J P (Fin N) Sec W, M.Rep lots b →
      ∃ (pieces : List Piece) (b' : Books J P (Fin N) Sec W) (k : _),
        (pieces.map (·.shares)).sum = U lots s.val - U lots' s.val ∧
        SmallResidual pieces paid.val ∧
        b.run (sellOps M.taxable pieces paid.val) = some (b', k) ∧ M.Rep lots' b' ∧
        b'.holdings.cash M.taxable = b.holdings.cash M.taxable + paid.val ∧
        ∀ a, a ≠ M.taxable → b'.holdings.cash a = b.holdings.cash a ∧
          b'.holdings.lots a = b.holdings.lots a
  buy_entries : ∀ lots, M.LInv lots → ∀ (s : Usize) (cents q : U64) (hs : s.val < 2)
    (r : core.result.Result Unit Str) (lots' : L),
    I.buy lots s cents q = Result.ok (r, lots') →
    ∀ b : Books J P (Fin N) Sec W, M.Rep lots b →
      (∀ why, r = core.result.Result.Err why → M.Rep lots' b) ∧
      (r = core.result.Result.Ok () → cents.val = 0 → M.Rep lots' b) ∧
      (r = core.result.Result.Ok () → 0 < cents.val →
        ∃ (date : _) (cost : _) (b' : Books J P (Fin N) Sec W) (k : _),
          b.run [Books.Op.acquire M.taxable (M.sleeve ⟨s.val, hs⟩) date
              (U lots' s.val - U lots s.val) cents.val cost] = some (b', k) ∧
          M.Rep lots' b' ∧ b'.holdings.cash M.taxable + cents.val = b.holdings.cash M.taxable ∧
          ∀ a, a ≠ M.taxable → b'.holdings.cash a = b.holdings.cash a ∧
            b'.holdings.lots a = b.holdings.lots a)

/-! ## 10. Sheltered blocks

A sheltered sale takes the account's blocks in list order, a modelling convention with no tax
meaning (a sheltered wrapper's gains are not taxed). -/

/-- A sale of `need` shares from blocks `(slot, shares)` taken in list order: the pieces
`(slot, shares taken)`. -/
def takePieces : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | (slot, sh) :: rest, need =>
    if need = 0 then [] else if sh = 0 then takePieces rest need
    else (slot, min sh need) :: takePieces rest (need - min sh need)

/-- Taken in list order, the pieces sum to the shares asked whenever the blocks hold them. -/
theorem takePieces_sum : ∀ (blocks : List (ℕ × ℕ)) (need : ℕ),
    need ≤ (blocks.map (·.2)).sum → ((takePieces blocks need).map (·.2)).sum = need
  | [], need, h => by simp at h; simp [takePieces, h]
  | (slot, sh) :: rest, need, h => by
    simp only [takePieces]
    split_ifs with h0 h1
    · simp [h0]
    · simpa using takePieces_sum rest need (by simpa [h1] using h)
    · have := takePieces_sum rest (need - min sh need) (by simp at h; omega)
      simp only [List.map_cons, List.sum_cons, this]
      omega

/-- Every piece takes a positive number of shares from a block that has them. -/
theorem takePieces_pos : ∀ (blocks : List (ℕ × ℕ)) (need : ℕ),
    ∀ p ∈ takePieces blocks need, 0 < p.2
  | [], need => by simp [takePieces]
  | (slot, sh) :: rest, need => by
    intro p hp
    simp only [takePieces] at hp
    split_ifs at hp with h0 h1
    · simp at hp
    · exact takePieces_pos rest need p hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · simp; omega
      · exact takePieces_pos rest _ p hp

end Merrillfront.Simulator.Ledger.Month
