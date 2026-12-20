module

public import Merrillfront.Simulator.Ledger.Closes
public import Merrillfront.Simulator.Ledger.Draw
public import Merrillfront.Simulator.Run.Scheduled

/-!
# The model book

The real `impl Book for Ledger` (`crates/sim/src/runner/accounts.rs`) is shell code with floats.
Each method does conversions (floats, dates, decimals), at most one call of an integer function of
`books::ledger`, and float reporting. The model book is the composition of the proved integer
functions for ARBITRARY conversion and reporting functions (`Conv`). What is trusted is then one
sentence per method: the shell method is the model method for the real conversions.
See `/home/agent/.cache/prove-scratch/model-book.md` for the shell reading behind each field.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Month

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Closes Merrillfront.Monthly.Scheduled monthly.scheduled

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L S : Type}

/-! ## 1. The state -/

/-- The ledger's ghost state (cash, tallies, who, pay, annual, the lots book and the entries), the
real lots `lots` the review, the payment and the death thread through, with the invariant `LInv`
that the real lots keep (the lots contract holds on it), and the shell's own state `shell`
(prices, price level, float totals, the deaths' calendar): everything the integer functions never
see. -/
structure MState (J P Sec W : Type) [DecidableEq P] [DecidableEq Sec] (N : ℕ) (L S : Type)
    (LInv : L → Prop) where
  g : Ghost J P Sec W N
  lots : L
  inv : LInv lots
  shell : S

variable {LInv : L → Prop}

/-- The journal of the model book is the ghost's. -/
def mjournal : BookJournal (MState J P Sec W N L S LInv) J P (Fin N) Sec W where
  books s := journal.books s.g
  entries s := journal.entries s.g

theorem mjournal_appends {s s' : MState J P Sec W N L S LInv} :
    mjournal.appends s s' ↔ journal.appends s.g s'.g := Iff.rfl

theorem mjournal_unchanged {s s' : MState J P Sec W N L S LInv}
    (h : journal.unchanged s.g s'.g) : mjournal.appends s s' :=
  mjournal_appends.mpr (journal.appends_of_unchanged h)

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

/-- The entries each lots-moving phase posts, as a function of the state before, the arguments
and what the integer function returned. Arbitrary here: the contracts below say what they must
satisfy, and the next jobs define them. -/
structure Posts (J P Sec W : Type) [DecidableEq P] [DecidableEq Sec] (N : ℕ) (L S : Type)
    (LInv : L → Prop) where
  review : MState J P Sec W N L S LInv → ReviewArgs → ReviewOut L →
    List (Books.Op J P (Fin N) Sec)
  pay : MState J P Sec W N L S LInv → PayArgs → PayOut L → List (Books.Op J P (Fin N) Sec)
  death : MState J P Sec W N L S LInv → DeathArgs → DeathOut L →
    List (Books.Op J P (Fin N) Sec)

/-! ## 3. The three phases that move the lots -/

open Classical in
/-- Post `added` after the integer function ran: the entries join the list, and the lots book is
what they produce on the books before. If they cannot be replayed the lots book stays, which the
contract then excludes. -/
noncomputable def posted (s : Ghost J P Sec W N) (g1 : Ghost J P Sec W N)
    (added : List (Books.Op J P (Fin N) Sec)) : Ghost J P Sec W N :=
  match (journal.books s).run added with
  | some (b, _) => { g1 with lots := b, posted := s.posted ++ added }
  | none => { g1 with posted := s.posted ++ added }

open Classical in
/-- The state after a phase: the new ghost, and the new real lots if they keep the invariant (a
violation is a failure of the model, never of the shell). -/
noncomputable def commit (s : MState J P Sec W N L S LInv) (g : Ghost J P Sec W N) (lots : L) :
    Result (MState J P Sec W N L S LInv) :=
  if h : LInv lots then Result.ok { s with g := g, lots := lots, inv := h }
  else Result.fail Error.panic

/-- The month's review: `ledger.review` on the real lots. -/
noncomputable def reviewPhase (I : books.postings.Lots L) (posts : Posts J P Sec W N L S LInv)
    (s : MState J P Sec W N L S LInv) (a : ReviewArgs) :
    Result (core.result.Result U64 books.postings.Fault × MState J P Sec W N L S LInv) := do
  let out ← books.ledger.review I s.g.cash s.g.who s.lots a.taxable a.month a.quote a.floor
    a.shift a.buy a.sell a.fee
  let (r, cash', who', lots') := out
  let s' ← commit s (posted s.g { s.g with cash := cash', who := who' }
    (posts.review s a out)) lots'
  Result.ok (r, s')

/-- The month's payment: `ledger.pay` on the real lots. -/
noncomputable def payPhase (I : books.postings.Lots L) (posts : Posts J P Sec W N L S LInv)
    (s : MState J P Sec W N L S LInv) (a : PayArgs) :
    Result (core.result.Result books.ledger.Payment books.ledger.Failure ×
      MState J P Sec W N L S LInv) := do
  let out ← books.ledger.pay I s.g.cash s.g.who s.g.annual s.lots a.taxable a.month a.income
    a.asked a.order a.pretax a.withhold a.quote a.level a.people a.fee
  let (r, cash', who', annual', lots') := out
  let s' ← commit s (posted s.g { s.g with cash := cash', who := who', annual := annual' }
    (posts.pay s a out)) lots'
  Result.ok (r, s')

/-- The death: `ledger.pass` on the real lots. -/
noncomputable def deathPhase (BI : books.ledger.Bequest L) (posts : Posts J P Sec W N L S LInv)
    (s : MState J P Sec W N L S LInv) (a : DeathArgs) : Result (MState J P Sec W N L S LInv) := do
  let out ← books.ledger.pass BI s.g.who s.g.tallies.gains s.lots a.month a.death a.quote
  let (who', gains', lots') := out
  commit s (posted s.g { s.g with who := who', tallies := { s.g.tallies with gains := gains' } }
    (posts.death s a out)) lots'

/-! ## 4. The conversions -/

/-- The shell's conversions and reports, arbitrary: floats to the integers the core takes, the
decisions that skip or refuse a core call (`Result` is a panic), the float totals it keeps.
`reviewPre`, `payPre` and `deathPre` are what the core call is promised for the arguments the
shell builds (the orders valid, ...): the trusted sentence of the method includes its proof. -/
structure Conv (J P Sec W : Type) [DecidableEq P] [DecidableEq Sec] (N : ℕ) (L S : Type)
    (LInv : L → Prop) (Level Spending Market Paid Receipt E A : Type) where
  reviews : MState J P Sec W N L S LInv → Usize → Bool
  reviewArgs : MState J P Sec W N L S LInv → Usize → Level → Level → ReviewArgs
  refuse : books.postings.Fault → E
  afterReview : MState J P Sec W N L S LInv → U64 → S
  reviewPre : MState J P Sec W N L S LInv → ReviewArgs → Prop
  reviewPre_ok : ∀ s m l t, reviewPre s (reviewArgs s m l t)
  wages : MState J P Sec W N L S LInv → Usize → Level → Spending →
    Result (Option (Array (Array U64 2#usize) 2#usize × U64))
  income : MState J P Sec W N L S LInv → Level → Spending →
    Result (Option (Array books.ledger.Facts 2#usize × U64))
  afterIncome : MState J P Sec W N L S LInv → Array U64 2#usize → S
  payArgs : MState J P Sec W N L S LInv → Usize → Level → Spending → PayArgs
  afterPay : MState J P Sec W N L S LInv → books.ledger.Payment → S
  report : MState J P Sec W N L S LInv → books.ledger.Payment → Paid
  payPre : MState J P Sec W N L S LInv → PayArgs → Prop
  payPre_ok : ∀ s m l sp, payPre s (payArgs s m l sp)
  growArgs : MState J P Sec W N L S LInv → Spending → Market → GrowArgs
  growShell : MState J P Sec W N L S LInv → Spending → Market → S
  receipt : MState J P Sec W N L S LInv → Paid → Receipt
  death : MState J P Sec W N L S LInv → Usize → Level → Result (Option DeathArgs)
  afterDeath : MState J P Sec W N L S LInv → S
  deathPre : MState J P Sec W N L S LInv → DeathArgs → Prop
  deathPre_ok : ∀ s m l a, death s m l = Result.ok (some a) → deathPre s a
  closes : MState J P Sec W N L S LInv → Usize → Bool
  assessor : MState J P Sec W N L S LInv → Usize → Level → A
  closeArgs : MState J P Sec W N L S LInv → Usize → Level → Bool → CloseArgs
  afterClose : MState J P Sec W N L S LInv → books.ledger.Closed → S
  estate : MState J P Sec W N L S LInv → books.ledger.Closed → Receipt → Receipt
  terminal : MState J P Sec W N L S LInv → Receipt → Receipt

/-! ## 5. The model book -/

variable {Level Spending Market Paid Receipt E A : Type}

/-- The model book: each method is its conversions, the integer function, the ghost update that
posts the phase's entries, and the report. -/
noncomputable def modelBook (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (posts : Posts J P Sec W N L S LInv)
    (C : Conv J P Sec W N L S LInv Level Spending Market Paid Receipt E A) :
    settlement.Book (MState J P Sec W N L S LInv) Level Spending Market Paid Receipt E where
  reviews s m := Result.ok (C.reviews s m)
  rebalance s m lv tg := do
    let (r, s') ← reviewPhase I posts s (C.reviewArgs s m lv tg)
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
      | core.result.Result.Ok _ => Result.ok { s with g := g' }
      | core.result.Result.Err _ => Result.fail Error.panic
  record_income s lv sp := do
    let w ← C.income s lv sp
    match w with
    | none => Result.ok s
    | some (facts, fx) =>
      let (r, g') ← Ghost.recordIncome s.g facts fx
      match r with
      | core.result.Result.Ok credits => Result.ok { s with g := g', shell := C.afterIncome s credits }
      | core.result.Result.Err _ => Result.fail Error.panic
  pay s m lv sp := do
    let (r, s') ← payPhase I posts s (C.payArgs s m lv sp)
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
    | core.result.Result.Ok _ => Result.ok { s with g := g', shell := C.growShell s sp mk }
    | core.result.Result.Err _ => Result.fail Error.panic
  mark s paid := Result.ok (C.receipt s paid)
  pass_at_death s m lv := do
    let d ← C.death s m lv
    match d with
    | none => Result.ok s
    | some a =>
      let s' ← deathPhase BI posts s a
      Result.ok { s' with shell := C.afterDeath s }
  closes_tax_year s m := Result.ok (C.closes s m)
  assess s m lv last receipt := do
    let a := C.closeArgs s m lv last
    let (r, g') ← Ghost.close AI s.g (C.assessor s m lv) m a.level a.fx a.includeSales a.marks
    match r with
    | core.result.Result.Ok closed =>
      Result.ok ({ s with g := g', shell := C.afterClose s closed }, C.estate s closed receipt)
    | core.result.Result.Err _ => Result.fail Error.panic
  mark_terminal s r := Result.ok (C.terminal s r)

/-! ## 6. The seven journal obligations -/

/-- The model book keeps every obligation of `BookOperations`, for every conversion and report.
Wages, income, growth and the year close come from the proved ledger theorems alone. Three
hypotheses remain, each the journal contract of a phase that moves the real lots, for the
arguments the shell builds (`Conv.reviewPre`, `Conv.payPre`, `Conv.deathPre`):
* `hreview`: every returned state of the review, a refusal included, appends to the journal;
* `hpay`: the same for the payment;
* `hdeath`: the same for the death.
They cannot be smaller yet: what they say is the lots contract at the journal level (which
entries a sale, a purchase, a death post, item 4), and the preconditions are not known until the
review, payment and death contracts are proved. -/
theorem model_operations (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Assessor A) (posts : Posts J P Sec W N L S LInv)
    (C : Conv J P Sec W N L S LInv Level Spending Market Paid Receipt E A)
    (hreview : ∀ s a, C.reviewPre s a → Preserves mjournal.appends s (reviewPhase I posts s a))
    (hpay : ∀ s a, C.payPre s a → Preserves mjournal.appends s (payPhase I posts s a))
    (hdeath : ∀ s a, C.deathPre s a → ∀ s', deathPhase BI posts s a = Result.ok s' →
      mjournal.appends s s') :
    BookOperations (mjournal (J := J) (P := P) (Sec := Sec) (W := W) (N := N) (L := L) (S := S)
      (LInv := LInv)) (modelBook I BI AI posts C) := by
  have self : ∀ b : MState J P Sec W N L S LInv, mjournal.appends b b := fun b =>
    mjournal_unchanged ⟨rfl, rfl⟩
  constructor
  · intro b month level target v c h
    simp only [modelBook] at h
    obtain ⟨⟨r, s'⟩, hrun, rest⟩ := bind_returned h
    have ap := hreview b _ (C.reviewPre_ok b month level target) _ _ hrun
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
        have := Result.ok_injective h
        subst this
        exact mjournal_appends.mpr (Ghost.recordPay_preserves b.g cents fx _ _ hrun)
      | Err f => simp at h
  · intro b after level spending h
    simp only [modelBook] at h
    obtain ⟨w, -, h⟩ := bind_returned h
    rcases w with _ | ⟨facts, fx⟩
    · exact (Result.ok_injective h) ▸ self b
    · obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
      cases r with
      | Ok credits =>
        have := Result.ok_injective h
        subst this
        exact mjournal_appends.mpr (Ghost.recordIncome_preserves b.g facts fx _ _ hrun)
      | Err f => simp at h
  · intro b month level spending v c h
    simp only [modelBook] at h
    obtain ⟨⟨r, s'⟩, hrun, rest⟩ := bind_returned h
    have ap := hpay b _ (C.payPre_ok b month level spending) _ _ hrun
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
      have := Result.ok_injective h
      subst this
      exact mjournal_appends.mpr (Ghost.grow_appends b.g g' _ _ _ _ _ _ _ hrun)
    | Err f => simp at h
  · intro b after month level h
    simp only [modelBook] at h
    obtain ⟨d, hd, h⟩ := bind_returned h
    rcases d with _ | a
    · exact (Result.ok_injective h) ▸ self b
    · obtain ⟨s', hrun, h⟩ := bind_returned h
      have := Result.ok_injective h
      subst this
      exact hdeath b a (C.deathPre_ok b month level a hd) s' hrun
  · intro b after month level last receipt report h
    simp only [modelBook] at h
    obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
    cases r with
    | Ok closed =>
      have := (Prod.mk.inj (Result.ok_injective h)).1
      subst this
      exact mjournal_appends.mpr (Ghost.close_preserves AI b.g _ _ _ _ _ _ _ _ hrun)
    | Err f => simp at h

/-! ## 7. The lots contract at the journal level (definitions only)

`LotsContract` says what a sale and a purchase do to the share units. The journal needs more: the
entries they post. `LotsJournal` reads the real lots as a lots book (`book`, which makes the ghost
lots field a reading, not a second copy) and says, for a sale, the list of `Books.Op.sell` entries
it is (the shares of the pieces sum to the units sold; the piece proceeds, each a rounded value
of its own shares, differ from what the call paid by an explicit deposit or withdrawal of at
most half a cent per piece), for a purchase one `acquire`, for a refusal nothing. The units the
sheltered accounts hold outside the lots (the ghost blocks of the sheltered accounts) are NOT
here yet: they need the ledger's `Account.units` read as blocks, and a decision on their
acquisition date. Nothing in this section is proved or used by `model_operations`. -/

/-- The entries of a sale in the taxable account: one `sell` per piece, then what the call paid
over (a deposit) or under (a withdrawal) the pieces' proceeds. -/
def sellOps (taxable : Fin N) (pieces : List (ℕ × ℕ × ℕ)) (paid : ℕ) :
    List (Books.Op J P (Fin N) Sec) :=
  pieces.map (fun x => Books.Op.sell taxable x.1 x.2.1 x.2.2) ++
    (if (pieces.map (·.2.2)).sum ≤ paid then
      [Books.Op.deposit taxable (paid - (pieces.map (·.2.2)).sum)]
    else [Books.Op.withdraw taxable ((pieces.map (·.2.2)).sum - paid)])

/-- A pair `(slot, shares, proceeds)` is one piece of a sale. The lots contract at the journal
level, for the taxable account `taxable` whose two sleeves hold the securities `sleeve`. -/
structure LotsJournal (I : books.postings.Lots L) (U : L → ℕ → ℕ) (LInv : L → Prop)
    (taxable : Fin N) (sleeve : Fin 2 → Sec) extends LotsContract I U LInv where
  book : L → Books J P (Fin N) Sec W
  sell_entries : ∀ lots, LInv lots → ∀ (s : Usize) (cents q : U64) (full : Bool), s.val < 2 →
    ∀ (paid : U64) (lots' : L), I.sell lots s cents q full = Result.ok (paid, lots') →
      ∃ (pieces : List (ℕ × ℕ × ℕ)) (k : _),
        (pieces.map (·.2.1)).sum = U lots s.val - U lots' s.val ∧
        2 * (((paid.val : ℤ) - ((pieces.map (·.2.2)).sum : ℕ)).natAbs) ≤ pieces.length ∧
        (book lots).run (sellOps taxable pieces paid.val) = some (book lots', k)
  buy_entries : ∀ lots, LInv lots → ∀ (s : Usize) (cents q : U64) (hs : s.val < 2),
    ∀ (r : core.result.Result Unit Str) (lots' : L), I.buy lots s cents q = Result.ok (r, lots') →
      (r = core.result.Result.Ok () →
        (cents.val = 0 ∧ book lots' = book lots) ∨
        ∃ (date : _) (cost : _) (k : _), (book lots).run [Books.Op.acquire taxable (sleeve ⟨s.val, by omega⟩) date
          (U lots' s.val - U lots s.val) cents.val cost] = some (book lots', k)) ∧
      (∀ why, r = core.result.Result.Err why → book lots' = book lots)

end Merrillfront.Simulator.Ledger.Month
