module

public import Merrillfront.Simulator.Ledger.BeginMonth
public import Merrillfront.Simulator.Ledger.Sleeves
public import Merrillfront.Simulator.Ledger.Trade
public import Merrillfront.Simulator.Run.Scheduled

/-!
# The model book

The real `impl Book for Ledger` (`crates/sim/src/runner/accounts.rs`) is shell code with floats.
Each method does conversions (floats, dates, decimals), at most one call of an integer function of
`books::ledger` (the death phase one `ledger::pass` for each of the month's deaths, in turn), and
float reporting. The model book is the composition of the proved integer
functions for ARBITRARY conversion and reporting functions (`Conv`). What is trusted is then one
sentence per method: the shell method is the model method for the real conversions.

## How the journal is kept

A phase that moves cash or the real lots (the order's execution and withdrawals, the payment, the
death) takes its new ghost by `Classical.choose` from an existence theorem: it returns only when
entries exist that replay on the books before to books that read the new real lots and cash
(`Landed`). So every returned state appends to the journal, and the substance is the other
direction, proved per phase: under the lots contracts the model phase returns whenever the integer
function does. A model phase that failed where the shell does not would make `BookOperations`
empty for it, so `model_operations` is to be read together with these. Every phase has its returns
theorem: `keep_returns` with `recordPay_keeps`, `recordIncome_keeps`, `grow_keeps` and `close_keeps`
for wages, income, growth and the year close (here), `deathPhase_returns` for the death (here),
`executePhase_returns` for the order (in `Execute.lean`), `withdrawPhase_returns` for each of its
withdrawals (in `Withdraw.lean`) and `payCashPhase_returns` for the payment (in `PayCash.lean`).
`model_total` (in `Total.lean`) states them together, method by method, for the model book.

The month's order is decided by the household's rebalancing rule, shell code outside the proved
crate: `Conv.order` is arbitrary, `none` when the rule is not asked or refuses.

The state keeps, next to the invariant of the real lots, one agreement with the ghost books: the
books' taxable account reads the real lots (`Spec.Rep`).

## What the books hold

The journal's books hold the taxable account's lots and every account's cash, nothing else. A
sheltered account's sleeve units are ledger state outside the books, exactly as the bill, the
tallies and the year's figures are; what happens to them is stated by the laws of the phases
(`trade_laws`, `withdraw_laws`: units against cash at the quote), not by the journal. A sheltered sale
posts one deposit of what it paid, a sheltered purchase one withdrawal of its cents. A later
stage that needs dated sheltered purchases (wash sales) will have to record them as real ledger
state.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Month

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Closes Merrillfront.Monthly.Scheduled monthly.scheduled

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L S : Type}

/-! ## 1. The state -/

/-- What ties the real lots to the books: the invariant the real lots keep, the relation `Rep`
("these books' taxable account is these lots"; it does not read cash, so a deposit or a
withdrawal in any account keeps it), the taxable account, and the securities of the two
sleeves (the taxable purchases are of these). -/
structure Spec (J P Sec W : Type) [DecidableEq P] [DecidableEq Sec] (N : ℕ) (L : Type) where
  LInv : L → Prop
  Rep : L → Books J P (Fin N) Sec W → Prop
  rep_cash : ∀ lots b c, Rep lots (withCash b c) ↔ Rep lots b
  taxable : Fin N
  /-- The lots read the books only through the taxable account's blocks and holding, the wrappers,
  the pooling and the records under keys that are not another account's lot: books that keep those
  are read as before, whatever the other accounts hold. -/
  rep_frame : ∀ lots (b b' : Books J P (Fin N) Sec W), Rep lots b →
    b'.holdings.lots taxable = b.holdings.lots taxable →
    b'.holdings.holding taxable = b.holdings.holding taxable →
    b'.holdings.wrapper = b.holdings.wrapper → b'.pools = b.pools →
    (∀ (c : J) (m : P) (k : Key (Fin N) Sec), (∀ a n, k = .lot a n → a = taxable) →
      (b'.records c m).get k = (b.records c m).get k) →
    Rep lots b'
  sleeve : Fin 2 → Sec
  /-- The security a sheltered account holds of each sleeve: its own stock fund and bond fund. -/
  held : Fin N → Fin 2 → Sec
  /-- The securities of a sleeve's lots: what its listed sale sells. -/
  InSleeve : Fin 2 → Sec → Prop
  /-- No security is of both sleeves. -/
  apart : ∀ sec, InSleeve 0 sec → InSleeve 1 sec → False
  /-- What a sleeve's listed sale is told of its prices: `Priced lots s picks q charge` says that the
  picks of sleeve `s`, at the quote `q`, bear for each security the charge `charge` puts on it, that
  each pick's order is all the units the list sells of its lot's security, and that it is worth what
  fits a whole number of cents. -/
  Priced : L → ℕ → Slice books.lots.Pick → ℕ → (Sec → ℕ) → Prop
  /-- Which slots a sleeve's listed sale sells out of: `Picked lots s picks b slots` says that
  `slots`, each a slot of the taxable account in the books `b` with the shares sold out of it, are the
  picks of sleeve `s`, each pick's units out of the slot that holds its lot. -/
  Picked : L → ℕ → Slice books.lots.Pick → Books J P (Fin N) Sec W → List (ℕ × ℕ) → Prop
  /-- The day the lots date their acquisitions on. -/
  day : L → ℕ
  /-- What each country counts a purchase's cents as, at the lots' exchange rate. -/
  counted : L → ℕ → J → ℕ
  /-- The household bound a sleeve's passing at a death is proved for: the real lots `lots`, passing
  the sleeve `sleeve` from the decedent `died`, with a deemed sale when `deemed`, at `quote`. -/
  PassRange : L → Usize → Usize → Bool → U64 → Prop
  /-- The lots the shell lends the year's tallies for a trade: it hands the lots its sale gains and rows
  (`Taxable`'s borrow of `tallies.gains` and `tallies.rows`). -/
  lend : L → books.ledger.Tallies → L
  /-- The tallies the shell keeps of the lots after the trade: what the lots realized into them. -/
  kept : L → books.ledger.Tallies → books.ledger.Tallies
  /-- Lending the tallies changes nothing the specification reads of the lots. -/
  lend_inv : ∀ lots t, LInv lots → LInv (lend lots t)
  lend_rep : ∀ lots t b, Rep lots b → Rep (lend lots t) b
  /-- The shell keeps only the gains and rows of the lots: the other tallies are its own. -/
  kept_other : ∀ lots t, ∃ gains rows, kept lots t = { t with gains := gains, rows := rows }
  /-- What each country counts a sale's cents as in the rows the lots record of it. -/
  rowsExchange : L → J → ℕ → ℕ
  /-- **The lots' rows grow by parts of sales**: `SoldRows lots lots' parts` says that the rows of
  sales `lots'` hold are those `lots` held and a row for each of `parts`, each person's parts of
  sales, in some order, and that their gain tallies took those rows' gains. -/
  SoldRows : L → L → (P → List (Books.Sold J (Fin N))) → Prop
  sold_refl : ∀ lots, SoldRows lots lots fun _ => []
  sold_trans : ∀ a b c p q, SoldRows a b p → SoldRows b c q → SoldRows a c fun m => p m ++ q m
  /-- The lots the shell hands the ledger for a trade: at the exchange rate and on the day it is told
  (the `fx` and `date` of its `Taxable`). -/
  dated : L → U64 → U64 → L
  /-- The lots the shell hands the ledger for a death: at the exchange rate and with the US step-up of
  each holding it is told (the `fx` and `steps` of its `Inherited`). -/
  stepped : L → U64 → Array (Option books.lots.Step) 3#usize → L
  /-- Neither changes what the invariant or the books read of the lots. -/
  dated_inv : ∀ lots fx day, LInv lots → LInv (dated lots fx day)
  dated_rep : ∀ lots fx day b, Rep lots b → Rep (dated lots fx day) b
  stepped_inv : ∀ lots fx steps, LInv lots → LInv (stepped lots fx steps)
  stepped_rep : ∀ lots fx steps b, Rep lots b → Rep (stepped lots fx steps) b

/-- The ledger's ghost state (cash, tallies, who, pay, annual, the lots book and the entries), the
real lots `lots` the review, the payment and the death thread through, the agreements of the
ghost with them, and the shell's own state `shell` (prices, price level, float totals, the
deaths' calendar): everything the integer functions never see. -/
structure MState (M : Spec J P Sec W N L) (S : Type) where
  g : Ghost J P Sec W N
  lots : L
  inv : M.LInv lots
  rep : M.Rep lots (journal.books g)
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
theorem withCash_eq_self (b : Books J P (Fin N) Sec W) (c : Fin N → ℕ) (h : b.holdings.cash = c) :
    withCash b c = b := by subst h; exact withCash_self b

/-! ## 2. Phases that keep the real lots -/

open Classical in
/-- The state after a phase that left the lots as they were (wages, income, the year close,
growth): the ghost `g'`, with the agreements carried over (`Rep` does not read cash). Refuses (a
model failure) otherwise: the theorems below show it never does. -/
noncomputable def keep (s : MState M S) (g' : Ghost J P Sec W N) (sh : S) : Result (MState M S) :=
  if h : g'.lots = s.g.lots then
    Result.ok
      { g := g', lots := s.lots, inv := s.inv
        rep := by
          have hb : journal.books g' = withCash (journal.books s.g)
              (fun a => cashOf g'.cash.accounts.val a.val) := by
            simp [journal, h, withCash_withCash]
          rw [hb, M.rep_cash]
          exact s.rep
        shell := sh }
  else Result.fail Error.panic

omit [DecidableEq J] in
theorem keep_spec {s s' : MState M S} {g' : Ghost J P Sec W N} {sh : S}
    (h : keep s g' sh = Result.ok s') :
    s'.g = g' ∧ g'.lots = s.g.lots := by
  unfold keep at h
  by_cases hc : g'.lots = s.g.lots
  · simp only [hc] at h
    have := Result.ok_injective h
    subst this
    exact ⟨rfl, hc⟩
  · simp only [hc] at h; simp at h

omit [DecidableEq J] in
theorem keep_returns (s : MState M S) (g' : Ghost J P Sec W N) (sh : S)
    (h1 : g'.lots = s.g.lots) : ∃ s', keep s g' sh = Result.ok s' := by
  unfold keep
  simp only [h1, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-! ## 3. Phases that move the real lots -/

/-- What lands when the integer function returned the ghost `g1` (the cash, who, ... after, the
lots book and the entries still those before) and the real lots `lots'`: entries that replay on
the books before to books `p.2` whose cash is the ledger's and that read the new real lots. -/
def Landed (M : Spec J P Sec W N L) (s : MState M S) (g1 : Ghost J P Sec W N) (lots' : L)
    (p : List (Books.Op J P (Fin N) Sec) × Books J P (Fin N) Sec W) : Prop :=
  (∃ k, (journal.books s.g).run p.1 = some (p.2, k)) ∧
  withCash p.2 (fun a => cashOf g1.cash.accounts.val a.val) = p.2 ∧
  M.Rep lots' p.2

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
          rw [this]; exact hp.2.2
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
  obtain ⟨-, p, ⟨⟨k, hrun⟩, hc, -⟩, hg, -⟩ := finish_spec h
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

/-- One withdrawal of the rule's order: `ledger.withdraw` of `gross` from the account `plan` into
the taxable account. -/
structure DrawArgs where
  taxable : Usize
  plan : Usize
  gross : U64
  pretax : alloc.vec.Vec Bool
  withhold : U64
  people : alloc.vec.Vec (Option Usize)
  /-- The country the withholding is toward: 0 the US, 1 Canada. -/
  toward : Usize

structure GrowArgs where
  taxable : Usize
  units : Array U64 2#usize
  quote : Array U64 2#usize
  rates : books.postings.Rates
  weights : books.year.Weights

/-- A death's arguments, with what the shell sets on the lots for it: the exchange rate of the month
and, for each holding, what the US steps up at this death. -/
structure DeathArgs where
  month : Usize
  death : Option books.ledger.Death
  quote : Array U64 2#usize
  fx : U64
  steps : Array (Option books.lots.Step) 3#usize

structure CloseArgs where
  level : U64
  fx : U64
  marks : Option (Array I64 2#usize)

/-- The month's order as the ledger carries it out: the taxable account, the month and the quote it
is executed at, the order itself, `none` when it trades nothing (then it is not executed), the
rule's withdrawals, made after it in turn, and what the shell sets on the lots for it: the month's
exchange rate and day. -/
structure OrderArgs where
  taxable : Usize
  month : Usize
  quote : Array U64 2#usize
  order : Option books.ledger.Order
  draws : List DrawArgs
  fx : U64
  day : U64

/-- The state an order is carried out from: the lots at the order's rate, on its day. -/
def MState.dated (s : MState M S) (a : OrderArgs) : MState M S :=
  { s with lots := M.dated s.lots a.fx a.day, inv := M.dated_inv _ _ _ s.inv, rep := M.dated_rep _ _ _ _ s.rep }

/-- The state a death passes from: the lots at the death's rate, with its steps. -/
def MState.stepped (s : MState M S) (a : DeathArgs) : MState M S :=
  { s with lots := M.stepped s.lots a.fx a.steps, inv := M.stepped_inv _ _ _ s.inv
           rep := M.stepped_rep _ _ _ _ s.rep }

/-- The arguments of the payment from cash. -/
structure PayCashArgs where
  taxable : Usize
  month : Usize
  income : I64
  asked : Array U64 3#usize
  order : alloc.vec.Vec Usize
  pretax : alloc.vec.Vec Bool

/-- The month's order carried out: `ledger.execute` on the real lots. -/
noncomputable def executePhase (I : books.postings.Lots L) (s : MState M S) (taxable month : Usize)
    (quote : Array U64 2#usize) (order : books.ledger.Order) :
    Result (core.result.Result books.ledger.Executed books.postings.Fault × MState M S) := do
  let out ← books.ledger.execute I s.g.cash s.g.who (M.lend s.lots s.g.tallies) taxable month quote order
  let (r, cash', who', lots') := out
  let s' ← finish s { s.g with cash := cash', who := who', tallies := M.kept lots' s.g.tallies } lots'
  Result.ok (r, s')

/-- One of the order's withdrawals: `ledger.withdraw`; the lots are not touched. -/
noncomputable def withdrawPhase (s : MState M S) (a : DrawArgs) :
    Result (core.result.Result (Option U64) books.ledger.Failure × MState M S) := do
  let out ← books.ledger.withdraw s.g.cash s.g.annual a.taxable a.plan a.gross a.pretax a.withhold
    a.people a.toward
  let (r, cash', annual') := out
  let s' ← finish s { s.g with cash := cash', annual := annual' } s.lots
  Result.ok (r, s')

/-- The payment from cash on the model book: `ledger.pay_cash` on the ledger's cash and month; the
lots are not touched. -/
noncomputable def payCashPhase (s : MState M S) (a : PayCashArgs) :
    Result (core.result.Result books.ledger.Spent books.postings.Fault × MState M S) := do
  let out ← books.ledger.pay_cash s.g.cash s.g.who a.taxable a.month a.income a.asked a.order a.pretax
  let (r, cash', who') := out
  let s' ← finish s { s.g with cash := cash', who := who' } s.lots
  Result.ok (r, s')

/-- The death: `ledger.pass` on the real lots. -/
noncomputable def deathPhase (BI : books.ledger.Bequest L) (s : MState M S) (a : DeathArgs) :
    Result (MState M S) := do
  let out ← books.ledger.pass BI s.g.who s.g.tallies.gains s.lots a.month a.death a.quote
  let (who', gains', lots') := out
  finish s { s.g with who := who', tallies := { s.g.tallies with gains := gains' } } lots'

/-- The month's deaths in turn: `ledger.pass` for each, on the state the one before left, the lots set
to its rate and steps (`MState.stepped`). -/
noncomputable def deathsPhase (BI : books.ledger.Bequest L) : MState M S → List DeathArgs → Result (MState M S)
  | s, [] => Result.ok s
  | s, a :: rest => do
    let s1 ← deathPhase BI (s.stepped a) a
    deathsPhase BI s1 rest

/-! ## 4. The conversions -/

/-- The shell's conversions and reports, arbitrary: floats to the integers the core takes, the
decisions that skip or refuse a core call (`Result` is a panic), the float totals it keeps. -/
structure Conv (M : Spec J P Sec W N L) (S : Type) (Level Spending Market Paid Receipt E A : Type) where
  order : MState M S → Usize → Level → Level → Spending → Option OrderArgs
  executed : MState M S → MState M S → books.ledger.Executed → core.result.Result S E
  unexecuted : books.postings.Fault → E
  drawn : MState M S → DrawArgs → U64 → core.result.Result S E
  undrawn : MState M S → DrawArgs → Option books.postings.Fault → E
  afterOrder : MState M S → S
  refuse : books.postings.Fault → E
  wages : MState M S → Usize → Level → Spending →
    Result (Option (Array (Array U64 2#usize) 2#usize × U64))
  income : MState M S → Level → Spending →
    Result (Option (Array books.ledger.Facts 2#usize × U64))
  afterIncome : MState M S → Array U64 2#usize → S
  /-- The dates the run is fixed by. -/
  dates : books.ledger.Calendar
  /-- The exchange rate the year so far is assessed at. -/
  rate : MState M S → U64
  payArgs : MState M S → Usize → Spending → PayCashArgs
  afterPay : MState M S → books.ledger.Spent → S
  report : MState M S → books.ledger.Spent → Paid
  growArgs : MState M S → Spending → Market → GrowArgs
  growShell : MState M S → Spending → Market → S
  receipt : MState M S → Paid → Receipt
  death : MState M S → Usize → Level → Result (List DeathArgs)
  afterDeath : MState M S → S
  /-- The tax engine the ledger is handed in a month of the run: the tables of its tax year. -/
  tables : Usize → A
  closeArgs : MState M S → Usize → Level → Bool → CloseArgs
  afterClose : MState M S → books.ledger.Closed → S
  estate : MState M S → books.ledger.Closed → Receipt → Receipt
  terminal : MState M S → Receipt → Receipt

/-! ## 5. The model book -/

variable {Level Spending Market Paid Receipt E A : Type}

/-- The order's withdrawals in turn. A withdrawal the ledger makes is judged by the shell (`C.drawn`:
the rule's cents, or an error that ends the month); one it refuses, or does not make because the
account holds less, is an error that ends the month (`C.undrawn`), and one that does not fit the
year's figures (`Unfit`) is a panic, as in the shell. -/
noncomputable def drawAll (C : Conv M S Level Spending Market Paid Receipt E A) :
    MState M S → List DrawArgs → Result (core.result.Result Unit E × MState M S)
  | s, [] => Result.ok (core.result.Result.Ok (), s)
  | s, d :: ds => do
    let out ← withdrawPhase s d
    match out.1 with
    | core.result.Result.Err books.ledger.Failure.Unfit => Result.fail Error.panic
    | core.result.Result.Err (books.ledger.Failure.Refused f) =>
      Result.ok (core.result.Result.Err (C.undrawn out.2 d (some f)), out.2)
    | core.result.Result.Ok none => Result.ok (core.result.Result.Err (C.undrawn out.2 d none), out.2)
    | core.result.Result.Ok (some x) =>
      match C.drawn out.2 d x with
      | core.result.Result.Err e => Result.ok (core.result.Result.Err e, out.2)
      | core.result.Result.Ok sh => drawAll C { out.2 with shell := sh } ds

/-- The month's order carried out: `execute` when it trades something, then the withdrawals. An
execution is judged by the shell (`C.executed`: the rule's cents, or an error that ends the month); one
the ledger refuses is an error that ends the month (`C.unexecuted`), as in the shell. -/
noncomputable def orderPhase (I : books.postings.Lots L)
    (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S) (a : OrderArgs) :
    Result (core.result.Result Unit E × MState M S) :=
  match a.order with
  | none => drawAll C s a.draws
  | some o => do
    let out ← executePhase I s a.taxable a.month a.quote o
    match out.1 with
    | core.result.Result.Err f => Result.ok (core.result.Result.Err (C.unexecuted f), out.2)
    | core.result.Result.Ok ex =>
      match C.executed s out.2 ex with
      | core.result.Result.Err e => Result.ok (core.result.Result.Err e, out.2)
      | core.result.Result.Ok sh => drawAll C { out.2 with shell := sh } a.draws

/-- After the year's close, on the last month of the horizon, every closed year's balance not yet
demanded comes due (`settle_up`); a balance that does not fit the bill is a panic, as in the
shell. -/
noncomputable def settleLast (g : Ghost J P Sec W N) (last : Bool) : Result (Ghost J P Sec W N) :=
  if last then do
    let (r, g') ← g.settleUp
    match r with
    | core.result.Result.Ok _ => Result.ok g'
    | core.result.Result.Err _ => Result.fail Error.panic
  else Result.ok g

theorem settleLast_appends {g g' : Ghost J P Sec W N} {last : Bool}
    (h : settleLast g last = Result.ok g') : journal.appends g g' := by
  unfold settleLast at h
  cases last
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [Result.ok_injective h]
    exact journal.appends_of_unchanged ⟨rfl, rfl⟩
  · simp only [↓reduceIte] at h
    obtain ⟨⟨r, g2⟩, hs, h⟩ := bind_returned h
    cases r with
    | Ok _ =>
      rw [← Result.ok_injective h]
      exact Ghost.settleUp_preserves g _ _ hs
    | Err _ => simp at h

omit [DecidableEq J] in
theorem settleLast_lots {g g' : Ghost J P Sec W N} {last : Bool}
    (h : settleLast g last = Result.ok g') : g'.lots = g.lots := by
  unfold settleLast at h
  cases last
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [Result.ok_injective h]
  · simp only [↓reduceIte] at h
    obtain ⟨⟨r, g2⟩, hs, h⟩ := bind_returned h
    unfold Ghost.settleUp at hs
    obtain ⟨⟨r0, c, o⟩, -, hh⟩ := bind_returned hs
    have := (Prod.mk.inj (Result.ok_injective hh)).2
    cases r with
    | Ok _ => rw [← Result.ok_injective h, ← this]
    | Err _ => simp at h

/-- The start of a month, before anything of it: the ledger's (`ledger::begin_month`), a refusal a panic, as
in the shell. -/
noncomputable def beginPhase (AI : books.ledger.Engine A) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (m : Usize) : Result (MState M S) := do
  let (r, g') ← Ghost.begin AI s.g (C.tables m) C.dates m (C.rate s)
  match r with
  | core.result.Result.Ok _ => keep s g' s.shell
  | core.result.Result.Err _ => Result.fail Error.panic

/-- The month's order, if any, carried out from the state the month begins with, and the shell's record. -/
noncomputable def tradePhase (I : books.postings.Lots L) (C : Conv M S Level Spending Market Paid Receipt E A)
    (s : MState M S) (m : Usize) (lv tg : Level) (sp : Spending) :
    Result (core.result.Result Unit E × MState M S) :=
  match C.order s m lv tg sp with
  | none => Result.ok (core.result.Result.Ok (), { s with shell := C.afterOrder s })
  | some a => do
    let out ← orderPhase I C (s.dated a) a
    match out.1 with
    | core.result.Result.Ok () => Result.ok (core.result.Result.Ok (), { out.2 with shell := C.afterOrder out.2 })
    | core.result.Result.Err e => Result.ok (core.result.Result.Err e, out.2)

/-- The model book: each method is its conversions, the integer function, the ghost update that
posts the phase's entries, and the report. -/
noncomputable def modelBook (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Engine A) (C : Conv M S Level Spending Market Paid Receipt E A) :
    settlement.Book (MState M S) Level Spending Market Paid Receipt E where
  trade s m lv tg sp := do
    let s0 ← beginPhase AI C s m
    tradePhase I C s0 m lv tg sp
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
  pay s m sp := do
    let now ← books.ledger.month_of C.dates m
    let (rd, g1) ← Ghost.postDues s.g now s.g.estimate
    let s1 ← keep s g1 s.shell
    match rd with
    | core.result.Result.Err f => Result.ok (core.result.Result.Err (C.refuse f), s1)
    | core.result.Result.Ok _ =>
      let (r, s') ← payCashPhase s1 (C.payArgs s m sp)
      match r with
      | core.result.Result.Ok p => Result.ok (core.result.Result.Ok (C.report s p),
          { s' with shell := C.afterPay s p })
      | core.result.Result.Err f => Result.ok (core.result.Result.Err (C.refuse f), s')
  grow s sp mk := do
    let a := C.growArgs s sp mk
    let (r, g') ← Ghost.grow s.g a.taxable a.units a.quote a.rates a.weights
    match r with
    | core.result.Result.Ok _ => keep s g' (C.growShell s sp mk)
    | core.result.Result.Err _ => Result.fail Error.panic
  mark s paid := Result.ok (C.receipt s paid)
  pass_at_death s m lv := do
    let d ← C.death s m lv
    match d with
    | [] => Result.ok s
    | a :: rest =>
      let s' ← deathsPhase BI s (a :: rest)
      Result.ok { s' with shell := C.afterDeath s }
  closes_tax_year _ m := books.ledger.closes_year C.dates m
  assess s m lv last receipt := do
    let a := C.closeArgs s m lv last
    let (r, g') ← Ghost.close AI s.g (C.tables m) C.dates m a.level a.fx a.marks
    match r with
    | core.result.Result.Ok closed =>
      let g'' ← settleLast g' last
      let s' ← keep s g'' (C.afterClose s closed)
      Result.ok (s', C.estate s closed receipt)
    | core.result.Result.Err _ => Result.fail Error.panic
  mark_terminal s r := Result.ok (C.terminal s r)

/-! ## 6. The seven journal obligations -/

/-- A new shell leaves the journal. -/
theorem shell_appends (s : MState M S) (sh : S) : mjournal.appends s { s with shell := sh } :=
  mjournal_unchanged ⟨rfl, rfl⟩

/-- Every return of a death appends to the journal. -/
theorem deathPhase_appends {BI : books.ledger.Bequest L} {s s' : MState M S} {a : DeathArgs}
    (h : deathPhase BI s a = Result.ok s') : mjournal.appends s s' := by
  unfold deathPhase at h
  obtain ⟨out, -, hrun⟩ := bind_returned h
  obtain ⟨who', gains', lots'⟩ := out
  change finish s _ _ = _ at hrun
  exact finish_appends hrun

/-- Every return of the month's deaths appends to the journal. -/
theorem deathsPhase_appends {BI : books.ledger.Bequest L} :
    ∀ {s s' : MState M S} {ds : List DeathArgs}, deathsPhase BI s ds = Result.ok s' → mjournal.appends s s'
  | s, s', [], h => by
    cases Result.ok_injective h
    exact mjournal_unchanged ⟨rfl, rfl⟩
  | s, s', a :: rest, h => by
    simp only [deathsPhase] at h
    obtain ⟨s1, h1, h⟩ := bind_returned h
    exact mjournal.appends_trans (deathPhase_appends (s := s.stepped a) h1) (deathsPhase_appends h)

/-- Every return of the order's execution appends to the journal. -/
theorem executePhase_appends {I : books.postings.Lots L} {s s' : MState M S} {taxable month : Usize}
    {quote : Array U64 2#usize} {o : books.ledger.Order} {r : _}
    (h : executePhase I s taxable month quote o = Result.ok (r, s')) : mjournal.appends s s' := by
  unfold executePhase at h
  obtain ⟨out, -, h⟩ := bind_returned h
  obtain ⟨r0, cash', who', lots'⟩ := out
  obtain ⟨s2, hfin, hh⟩ := bind_returned h
  have := (Prod.mk.inj (Result.ok_injective hh)).2
  subst this
  exact finish_appends hfin

/-- Every return of a withdrawal appends to the journal. -/
theorem withdrawPhase_appends {s s' : MState M S} {a : DrawArgs} {r : _}
    (h : withdrawPhase s a = Result.ok (r, s')) : mjournal.appends s s' := by
  unfold withdrawPhase at h
  obtain ⟨out, -, h⟩ := bind_returned h
  obtain ⟨r0, cash', annual'⟩ := out
  obtain ⟨s2, hfin, hh⟩ := bind_returned h
  have := (Prod.mk.inj (Result.ok_injective hh)).2
  subst this
  exact finish_appends hfin

/-- Every return of the payment from cash appends to the journal. -/
theorem payCashPhase_appends {s s' : MState M S} {a : PayCashArgs} {r : _}
    (h : payCashPhase s a = Result.ok (r, s')) : mjournal.appends s s' := by
  unfold payCashPhase at h
  obtain ⟨out, -, h⟩ := bind_returned h
  obtain ⟨r0, cash', who'⟩ := out
  obtain ⟨s2, hfin, hh⟩ := bind_returned h
  have := (Prod.mk.inj (Result.ok_injective hh)).2
  subst this
  exact finish_appends hfin

/-- Every return of the order's withdrawals appends to the journal. -/
theorem drawAll_appends (C : Conv M S Level Spending Market Paid Receipt E A) :
    ∀ (ds : List DrawArgs) (s s' : MState M S) (r : core.result.Result Unit E),
      drawAll C s ds = Result.ok (r, s') → mjournal.appends s s'
  | [], s, s', r, h => by
    simp only [drawAll] at h
    have := (Prod.mk.inj (Result.ok_injective h)).2
    subst this
    exact mjournal_unchanged ⟨rfl, rfl⟩
  | d :: ds, s, s', r, h => by
    simp only [drawAll] at h
    obtain ⟨⟨r1, s1⟩, hw, h⟩ := bind_returned h
    have a1 := withdrawPhase_appends hw
    have stop : ∀ e : E, Result.ok (core.result.Result.Err e, s1) = Result.ok (r, s') →
        mjournal.appends s s' := by
      intro e h
      have := (Prod.mk.inj (Result.ok_injective h)).2
      subst this
      exact a1
    rcases r1 with (_ | x) | f
    · exact stop _ h
    · replace h : (match C.drawn s1 d x with
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e, s1)
          | core.result.Result.Ok sh => drawAll C { s1 with shell := sh } ds) = Result.ok (r, s') := h
      cases hd : C.drawn s1 d x with
      | Err e => rw [hd] at h; exact stop _ h
      | Ok sh =>
        rw [hd] at h
        exact mjournal.appends_trans a1
          (mjournal.appends_trans (shell_appends s1 sh) (drawAll_appends C ds _ _ _ h))
    · cases f with
      | Unfit => simp at h
      | Refused f => exact stop _ h

/-- Every return of the month's order appends to the journal. -/
theorem orderPhase_appends (I : books.postings.Lots L) (C : Conv M S Level Spending Market Paid Receipt E A)
    {s s' : MState M S} {a : OrderArgs} {r : _} (h : orderPhase I C s a = Result.ok (r, s')) :
    mjournal.appends s s' := by
  unfold orderPhase at h
  rcases ho : a.order with _ | o
  · rw [ho] at h
    exact drawAll_appends C _ _ _ _ h
  · rw [ho] at h
    obtain ⟨⟨r1, s1⟩, hx, h⟩ := bind_returned h
    have a1 := executePhase_appends hx
    rcases r1 with ex | f
    · replace h : (match C.executed s s1 ex with
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e, s1)
          | core.result.Result.Ok sh => drawAll C { s1 with shell := sh } a.draws) = Result.ok (r, s') := h
      cases he : C.executed s s1 ex with
      | Err e =>
        simp only [he] at h
        have := (Prod.mk.inj (Result.ok_injective h)).2
        subst this
        exact a1
      | Ok sh =>
        simp only [he] at h
        exact mjournal.appends_trans a1
          (mjournal.appends_trans (shell_appends s1 sh) (drawAll_appends C _ _ _ _ h))
    · have := (Prod.mk.inj (Result.ok_injective h)).2
      subst this
      exact a1

/-- **Beginning a month changes only the household's estimate** (`BeginMonth.begin_only`). -/
structure Begun (s s0 : MState M S) : Prop where
  ghost : s0.g = { s.g with estimate := s0.g.estimate }
  lots : s0.lots = s.lots

omit [DecidableEq J] in
theorem Begun.unchanged [DecidableEq J] {s s0 : MState M S} (b : Begun s s0) : journal.unchanged s.g s0.g := by
  rw [b.ghost]
  exact ⟨rfl, rfl⟩

omit [DecidableEq J] in
theorem beginPhase_keeps {AI : books.ledger.Engine A} {C : Conv M S Level Spending Market Paid Receipt E A}
    {s s0 : MState M S} {m : Usize} (h : beginPhase AI C s m = Result.ok s0) : Begun s s0 := by
  unfold beginPhase at h
  obtain ⟨⟨r, g'⟩, hb, h⟩ := bind_returned h
  cases r with
  | Err f => simp at h
  | Ok u =>
    have hg := (keep_spec h).1
    refine ⟨by rw [hg]; exact BeginMonth.begin_only hb, ?_⟩
    change keep s g' s.shell = _ at h
    unfold keep at h
    split at h
    · rw [← Result.ok_injective h]
    · simp at h

omit [DecidableEq J] in
/-- In a month in which an instalment of the open year falls, the month begins with the estimate
`estimate_open` makes of the tax assessed of the state as it stands. -/
theorem beginPhase_falling {AI : books.ledger.Engine A} {C : Conv M S Level Spending Market Paid Receipt E A}
    {s s0 : MState M S} {m : Usize} (h : beginPhase AI C s m = Result.ok s0)
    (hf : BeginMonth.falling (BeginMonth.monthOf C.dates m).val = true) :
    ∃ tax t, books.ledger.assess_year AI (C.tables m) C.dates
        ⟨s.g.cash, s.g.tallies, s.g.who, s.g.pay, s.g.annual, s.g.owing, s.g.estimate⟩ m false s.g.tallies.gains
        (C.rate s) = Result.ok (.Ok tax) ∧
      books.ledger.estimate_open tax ⟨s.g.cash, s.g.tallies, s.g.who, s.g.pay, s.g.annual, s.g.owing, s.g.estimate⟩ =
        Result.ok (.Ok (t, s0.g.estimate)) := by
  unfold beginPhase Ghost.begin at h
  rw [BeginMonth.begin_month_estimate, hf] at h
  simp only [↓reduceIte] at h
  obtain ⟨⟨r, g'⟩, hb, h⟩ := bind_returned h
  obtain ⟨⟨r', st'⟩, hc, hg⟩ := bind_returned hb
  obtain ⟨rt, hAI, hc⟩ := bind_returned hc
  rcases rt with tax | f
  swap
  · have := (Prod.mk.inj (Result.ok_injective hc)).1
    have er := (Prod.mk.inj (Result.ok_injective hg)).1
    subst er; subst this
    simp at h
  obtain ⟨e, he, hc⟩ := bind_returned hc
  obtain ⟨er, eg⟩ := Prod.mk.inj (Result.ok_injective hg)
  refine ⟨tax, ?_⟩
  cases e with
  | Err f =>
    have := (Prod.mk.inj (Result.ok_injective hc)).1
    subst er; subst this
    simp at h
  | Ok p =>
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective hc)
    subst er; subst e1
    refine ⟨p.1, hAI, ?_⟩
    rw [(keep_spec h).1, ← eg, ← e2]
    exact he

/-- The book's `trade` is the month's order from the state the month begins with. -/
theorem trade_begun {I : books.postings.Lots L} {BI : books.ledger.Bequest L} {AI : books.ledger.Engine A}
    {C : Conv M S Level Spending Market Paid Receipt E A} {s s0 s3 : MState M S} {m : Usize} {lv tg : Level}
    {sp : Spending} {r : core.result.Result Unit E} (hb : beginPhase AI C s m = Result.ok s0)
    (ht : tradePhase I C s0 m lv tg sp = Result.ok (r, s3)) :
    (modelBook I BI AI C).trade s m lv tg sp = Result.ok (r, s3) := by
  simp [modelBook, hb, ht]

omit [DecidableEq J] in
/-- In any other month the state is as it was. -/
theorem beginPhase_idle {AI : books.ledger.Engine A} {C : Conv M S Level Spending Market Paid Receipt E A}
    (s : MState M S) {m : Usize} (hf : BeginMonth.falling (BeginMonth.monthOf C.dates m).val = false) :
    beginPhase AI C s m = Result.ok s := by
  unfold beginPhase Ghost.begin
  rw [BeginMonth.begin_month_estimate, hf]
  simp [keep]

/-- The model book keeps every obligation of `BookOperations`, for every conversion and report.
Every returned state appends: the phases that move the real lots return only states whose entries
land (`finish`), and the others post nothing. The content is that the model does not fail where
the shell would not: `deathPhase_returns` (and, next, the review's and the payment's). -/
theorem model_operations (I : books.postings.Lots L) (BI : books.ledger.Bequest L)
    (AI : books.ledger.Engine A) (C : Conv M S Level Spending Market Paid Receipt E A) :
    BookOperations (mjournal (J := J) (P := P) (Sec := Sec) (W := W) (N := N) (L := L) (S := S)
      (M := M)) (modelBook I BI AI C) := by
  have self : ∀ b : MState M S, mjournal.appends b b := fun b =>
    mjournal_unchanged ⟨rfl, rfl⟩
  constructor
  · intro b0 month level target spending v c h
    obtain ⟨b, hb, h⟩ := bind_returned h
    refine mjournal.appends_trans (mjournal_unchanged (beginPhase_keeps hb).unchanged) ?_
    unfold tradePhase at h
    rcases ho : C.order b month level target spending with _ | a
    · rw [ho] at h
      have := (Prod.mk.inj (Result.ok_injective h)).2
      subst this
      exact shell_appends b _
    · rw [ho] at h
      obtain ⟨⟨r, s'⟩, hrun, rest⟩ := bind_returned h
      have ap := orderPhase_appends I C (s := b.dated a) hrun
      cases r with
      | Ok u =>
        have := (Prod.mk.inj (Result.ok_injective rest)).2
        subst this
        exact mjournal.appends_trans ap (shell_appends s' _)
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
  · intro b month spending v c h
    simp only [modelBook] at h
    obtain ⟨now, -, h⟩ := bind_returned h
    obtain ⟨⟨rd, g1⟩, hd, h⟩ := bind_returned h
    obtain ⟨s1, hk, h⟩ := bind_returned h
    have a0 : mjournal.appends b s1 := mjournal_appends.mpr (by
      rw [(keep_spec hk).1]; exact Ghost.postDues_preserves b.g _ _ _ _ hd)
    cases rd with
    | Err f =>
      have := (Prod.mk.inj (Result.ok_injective h)).2
      subst this; exact a0
    | Ok _ =>
      obtain ⟨⟨r, s'⟩, hrun, rest⟩ := bind_returned h
      have ap := mjournal.appends_trans a0 (payCashPhase_appends hrun)
      cases r with
      | Ok p =>
        have := (Prod.mk.inj (Result.ok_injective rest)).2
        subst this
        exact mjournal.appends_trans ap (shell_appends s' _)
      | Err f =>
        have := (Prod.mk.inj (Result.ok_injective rest)).2
        subst this; exact ap
  · intro b after spending market h
    simp only [modelBook] at h
    obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
    cases r with
    | Ok u =>
      have hg := (keep_spec h).1
      exact mjournal_appends.mpr (by rw [hg]; exact Ghost.grow_appends b.g g' _ _ _ _ _ hrun)
    | Err f => simp at h
  · intro b after month level h
    simp only [modelBook] at h
    obtain ⟨d, hd, h⟩ := bind_returned h
    rcases d with _ | ⟨a, rest⟩
    · exact (Result.ok_injective h) ▸ self b
    · obtain ⟨s', hrun, h⟩ := bind_returned h
      have := Result.ok_injective h
      subst this
      exact mjournal.appends_trans (deathsPhase_appends hrun) (shell_appends s' _)
  · intro b after month level last receipt report h
    simp only [modelBook] at h
    obtain ⟨⟨r, g'⟩, hrun, h⟩ := bind_returned h
    cases r with
    | Ok closed =>
      obtain ⟨g'', hl, h⟩ := bind_returned h
      obtain ⟨s', hk, h⟩ := bind_returned h
      have := (Prod.mk.inj (Result.ok_injective h)).1
      subst this
      have hg := (keep_spec hk).1
      exact mjournal_appends.mpr (by
        rw [hg]
        exact journal.appends_trans (Ghost.close_preserves AI b.g _ _ _ _ _ _ _ _ hrun)
          (settleLast_appends hl))
    | Err f => simp at h

/-! ## 7. The phases that keep the real lots never fail

`keep` fails when the lots moved. They do not: wages, income, the year close and growth move
neither cash into the lots nor lots. -/

omit [DecidableEq J] in
theorem recordPay_keeps (s : Ghost J P Sec W N) (cents : Array (Array U64 2#usize) 2#usize)
    (fx : U64) (r : core.result.Result Unit books.postings.Fault) (g' : Ghost J P Sec W N)
    (h : s.recordPay cents fx = Result.ok (r, g')) : g'.lots = s.lots := by
  obtain ⟨⟨-, -, hl, -⟩, -⟩ := Ghost.recordPay_figures s cents fx r g' h
  exact hl

omit [DecidableEq J] in
theorem recordIncome_keeps (s : Ghost J P Sec W N) (facts : Array books.ledger.Facts 2#usize)
    (fx : U64) (r : core.result.Result (Array U64 2#usize) books.postings.Fault)
    (g' : Ghost J P Sec W N) (h : s.recordIncome facts fx = Result.ok (r, g')) :
    g'.lots = s.lots := by
  obtain ⟨⟨-, -, hl, -⟩, -⟩ := Ghost.recordIncome_figures s facts fx r g' h
  exact hl

omit [DecidableEq J] in
theorem close_keeps {A : Type} (AI : books.ledger.Engine A) (s : Ghost J P Sec W N) (a : A)
    (c : books.ledger.Calendar) (month : Usize) (level fx : U64)
    (estate_marks : Option (Array I64 2#usize))
    (r : core.result.Result books.ledger.Closed books.postings.Fault) (g' : Ghost J P Sec W N)
    (h : s.close AI a c month level fx estate_marks = Result.ok (r, g')) :
    g'.lots = s.lots := by
  unfold Journal.Ghost.close at h
  obtain ⟨⟨r', st'⟩, hc, hh⟩ := bind_returned h
  have hcl := (Prod.mk.inj (Result.ok_injective hh)).2
  subst hcl
  rfl

omit [DecidableEq J] in
/-- A growth that returns leaves the lots as they were. -/
theorem grow_keeps (s : Ghost J P Sec W N) (taxable : Usize) (units quote : Array U64 2#usize)
    (rates : books.postings.Rates) (weights : books.year.Weights)
    (g' : Ghost J P Sec W N)
    (h : ∃ r, s.grow taxable units quote rates weights = Result.ok (r, g')) :
    g'.lots = s.lots := by
  obtain ⟨r, h⟩ := h
  unfold Ghost.grow at h
  obtain ⟨⟨r1, c2, t2⟩, -, hh⟩ := bind_returned h
  have hcl := (Prod.mk.inj (Result.ok_injective hh)).2
  subst hcl
  rfl

/-! ## 8. The death

At a death the lots' decedent shares pass: the title changes (`retitle`), and with `deemed` the
US cost is stepped up (`stepUp`) and the Canadian disposition is a deemed sale (`deemSale`)
first. The contract is relational: for books `b` that read the lots, the entries replay on `b` to
books that read the lots after, no cash moves, the taxable account's neighbours are untouched,
and the gain the bequest returns is the Canadian gain the entries realize on the decedent. -/

/-- What the death needs of its arguments: a decedent is one of the two owners. The shell's
`decedent` is `filers.index(event.died)` among two filers (`owners.rs`), and `1 - decedent`
would otherwise panic in its own code. -/
def DeathPre (BI : books.ledger.Bequest L) (M : Spec J P Sec W N L) (s : MState M S) (a : DeathArgs) :
    Prop :=
  ∀ ev, a.death = some ev → ev.decedent.val < 2 ∧
    ∀ q0 q1, a.quote.val = [q0, q1] →
      M.PassRange s.lots 0#usize ev.decedent ev.deemed q0 ∧
      ∀ g0 l1, BI.pass s.lots 0#usize ev.decedent ev.deemed q0 = Result.ok (g0, l1) →
        M.PassRange l1 1#usize ev.decedent ev.deemed q1

/-- The contract of the lots at a death. For lots in the invariant, a sleeve and a decedent among
the two owners, the bequest returns and keeps the invariant (`pass`). And for the whole death as the
ledger performs it, sleeve 0's passing and then sleeve 1's on the lots the first returns: when both
return, every books `b` reading the lots before has entries that replay on it to books reading the lots
after both (`death`), moving no cash, and the gain the decedent realizes in the pooling country is the
sum of the two gains returned. Nothing is claimed of the books between the two passings. A bequest that
returns another gain, or loses a unit the books keep, violates it. -/
structure BequestJournal (BI : books.ledger.Bequest L) (M : Spec J P Sec W N L) (canada : J)
    (person : Fin 2 → P) : Prop where
  pass : ∀ lots, M.LInv lots → ∀ (sleeve died : Usize) (deemed : Bool) (quote : U64),
    sleeve.val < 2 → died.val < 2 → M.PassRange lots sleeve died deemed quote →
    ∃ (gain : I64) (lots' : L), BI.pass lots sleeve died deemed quote = Result.ok (gain, lots') ∧
      M.LInv lots'
  death : ∀ lots, M.LInv lots → ∀ (died : Usize) (deemed : Bool) (q0 q1 : U64) (hd : died.val < 2),
    M.PassRange lots 0#usize died deemed q0 →
    ∀ (g0 : I64) (l1 : L), BI.pass lots 0#usize died deemed q0 = Result.ok (g0, l1) →
    M.PassRange l1 1#usize died deemed q1 →
    ∀ (g1 : I64) (l2 : L), BI.pass l1 1#usize died deemed q1 = Result.ok (g1, l2) →
    ∀ b : Books J P (Fin N) Sec W, M.Rep lots b →
      ∃ (e : List (Books.Op J P (Fin N) Sec)) (b' : Books J P (Fin N) Sec W) (k : _),
        b.run e = some (b', k) ∧ M.Rep l2 b' ∧ b'.holdings.cash = b.holdings.cash ∧
        (k canada (person ⟨died.val, hd⟩)).gain = g0.val + g1.val

/-- The death returns whenever the bequest does, and under its contract it does: the new real
lots keep the invariant and the entries of the two sleeves land. -/
theorem deathPhase_returns {canada : J} {person : Fin 2 → P} (BI : books.ledger.Bequest L)
    (hb : BequestJournal BI M canada person) (s : MState M S) (a : DeathArgs) (hpre : DeathPre BI M s a) :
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
      ⟨⟨0, rfl⟩, rfl, s.rep⟩
  | some ev =>
    obtain ⟨hdl, hrange⟩ := hpre ev hd
    have hlen : a.quote.val.length = 2 := by simp
    obtain ⟨q0, q1, hq⟩ : ∃ q0 q1, a.quote.val = [q0, q1] := by
      rcases hv : a.quote.val with _ | ⟨q0, _ | ⟨q1, _ | ⟨x, t⟩⟩⟩ <;> simp [hv] at hlen
      exact ⟨q0, q1, rfl⟩
    obtain ⟨hp0, hp1⟩ := hrange q0 q1 hq
    obtain ⟨g0, l1, h0, i1⟩ := hb.pass s.lots s.inv 0#usize ev.decedent ev.deemed q0 (by simp) hdl hp0
    obtain ⟨g1, l2, h1, i2⟩ := hb.pass l1 i1 1#usize ev.decedent ev.deemed q1 (by simp) hdl (hp1 g0 l1 h0)
    obtain ⟨out, hout, hpost⟩ := spec_ok_val (ledger_pass_death_spec BI s.g.who s.g.tallies.gains
      s.lots a.month ev a.quote hdl q0 q1 hq g0 g1 l1 l2 h0 h1)
    rw [hout]
    obtain ⟨who', gains', lots'⟩ := out
    obtain ⟨-, -, -, -, hl, -⟩ := hpost
    simp only at hl
    subst hl
    simp only [bind_ok]
    obtain ⟨e, b2, k, hr, rep2, cash2, -⟩ := hb.death s.lots s.inv ev.decedent ev.deemed q0 q1 hdl hp0 g0 l1 h0
      (hp1 g0 l1 h0) g1 lots' h1 (journal.books s.g) s.rep
    exact finish_returns s _ _ i2 (e, b2)
      ⟨⟨k, hr⟩, withCash_eq_self _ _ (by rw [cash2]; rfl), rep2⟩

/-- **A call of the death phase with no death keeps the lots**: `ledger.pass` with no death changes only
when the last month was closed (`ledger_pass_spec`). -/
theorem deathPhase_none_lots {BI : books.ledger.Bequest L} {s s' : MState M S} {a : DeathArgs}
    (hn : a.death = none) (h : deathPhase BI s a = Result.ok s') : s'.lots = s.lots := by
  unfold deathPhase at h
  rw [hn] at h
  obtain ⟨out, hout, hpost⟩ := spec_ok_val (ledger_pass_spec BI s.g.who s.g.tallies.gains s.lots
    a.month a.quote)
  rw [hout] at h
  obtain ⟨who', gains', lots'⟩ := out
  simp only [Prod.mk.injEq] at hpost
  obtain ⟨-, -, hl⟩ := hpost
  subst hl
  simp only [bind_ok] at h
  obtain ⟨-, _, -, -, hl, -⟩ := finish_spec h
  exact hl

/-- What the month's deaths need of their arguments: each death's, at the state the one before it
leaves, its lots set for it (`DeathPre`). -/
def DeathsPre (BI : books.ledger.Bequest L) (M : Spec J P Sec W N L) : MState M S → List DeathArgs → Prop
  | _, [] => True
  | s, a :: rest => DeathPre BI M (s.stepped a) a ∧
      ∀ s1, deathPhase BI (s.stepped a) a = Result.ok s1 → DeathsPre BI M s1 rest

/-- **The month's deaths return**, each death on the state the one before it leaves, when each is in
range, and append to the journal. -/
theorem deathsPhase_returns {canada : J} {person : Fin 2 → P} (BI : books.ledger.Bequest L)
    (hb : BequestJournal BI M canada person) :
    ∀ (s : MState M S) (ds : List DeathArgs), DeathsPre BI M s ds →
      ∃ s', deathsPhase BI s ds = Result.ok s' ∧ mjournal.appends s s'
  | s, [], _ => ⟨s, rfl, mjournal_unchanged ⟨rfl, rfl⟩⟩
  | s, a :: rest, ⟨hpre, hrest⟩ => by
    obtain ⟨s1, hs1⟩ := deathPhase_returns BI hb (s.stepped a) a hpre
    obtain ⟨s', hs', ap⟩ := deathsPhase_returns BI hb s1 rest (hrest s1 hs1)
    exact ⟨s', by simp only [deathsPhase, hs1, bind_ok, hs'], mjournal.appends_trans
      (deathPhase_appends (s := s.stepped a) hs1) ap⟩

/-- The month's deaths with one more after them. -/
theorem deathsPhase_snoc {BI : books.ledger.Bequest L} {da : DeathArgs} {s5 : MState M S} :
    ∀ {s s1 : MState M S} {ds : List DeathArgs}, deathsPhase BI s ds = Result.ok s1 →
      deathPhase BI (s1.stepped da) da = Result.ok s5 → deathsPhase BI s (ds ++ [da]) = Result.ok s5
  | s, s1, [], h1, h2 => by
    cases Result.ok_injective h1
    simp only [List.nil_append, deathsPhase, h2, bind_ok]
  | s, s1, a :: ds, h1, h2 => by
    simp only [deathsPhase] at h1
    obtain ⟨t, ht, h1⟩ := bind_returned h1
    simp only [List.cons_append, deathsPhase, ht, bind_ok]
    exact deathsPhase_snoc h1 h2

/-- **The model's death phase, with deaths**: when the shell passes some deaths and they return in
turn, the phase returns their state with the shell's record of them. -/
theorem pass_at_death_deaths {Level Spending Market Paid Receipt E A : Type} (I : books.postings.Lots L)
    (BI : books.ledger.Bequest L) (AI : books.ledger.Engine A) (C : Conv M S Level Spending Market Paid Receipt E A)
    {s s' : MState M S} {m : Usize} {lv : Level} {ds : List DeathArgs} (hd : C.death s m lv = Result.ok ds)
    (ne : ds ≠ []) (h : deathsPhase BI s ds = Result.ok s') :
    (modelBook I BI AI C).pass_at_death s m lv = Result.ok { s' with shell := C.afterDeath s } := by
  rcases ds with _ | ⟨a, rest⟩
  · exact absurd rfl ne
  · simp only [modelBook, hd, bind_ok, h]

/-! ## 9. The taxable lots at the journal level (definitions)

The listed sale of the taxable lots posts one `sell` per piece of a lot it sold. -/

/-- One piece of a sale: the block's slot, the shares taken from it, and the proceeds booked. -/
structure Piece where
  slot : ℕ
  shares : ℕ
  proceeds : ℕ

/-- The pieces of a sale in the account `a`, as the specification's sales with their proceeds. -/
def asSells (a : Fin N) (ps : List Piece) : List (Sell (Fin N) × ℕ) :=
  ps.map fun p => (⟨a, p.slot, p.shares⟩, p.proceeds)

/-- The entries of a sale in the account `account`: one `sell` per piece, each country counting its
proceeds as `exchange` converts the cash. -/
def sellOps (account : Fin N) (exchange : J → ℕ → ℕ) (pieces : List Piece) :
    List (Books.Op J P (Fin N) Sec) :=
  pieces.map fun p => Books.Op.sell account p.slot p.shares p.proceeds exchange

/-- **The books after a sale do not depend on how the countries count its proceeds**: only what the
sale reports does. -/
theorem run_sellOps_exchange (account : Fin N) (exchange exchange' : J → ℕ → ℕ) :
    ∀ (pieces : List Piece) (b b' : Books J P (Fin N) Sec W) (k : J → P → Change),
      b.run (sellOps account exchange pieces) = some (b', k) →
      ∃ k', b.run (sellOps account exchange' pieces) = some (b', k')
  | [], b, b', k, hrun => ⟨k, hrun⟩
  | p :: ps, b, b', k, hrun => by
    simp only [sellOps, List.map_cons, Books.run, Books.step, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hrun ⊢
    obtain ⟨b1, k1, hs, b2, k2, hr, e1, -⟩ := hrun
    subst e1
    have same : (b.sell account p.slot p.shares p.proceeds exchange').map Prod.fst = some b1 := by
      have free : (b.sell account p.slot p.shares p.proceeds exchange').map Prod.fst =
          (b.sell account p.slot p.shares p.proceeds exchange).map Prod.fst := by
        unfold Books.sell
        split <;> rfl
      rw [free, hs]
      rfl
    obtain ⟨⟨b1', k1'⟩, hs', he⟩ := Option.map_eq_some_iff.mp same
    simp only at he
    subst he
    obtain ⟨k2', hr'⟩ := run_sellOps_exchange account exchange exchange' ps b1' b2 k2 hr
    exact ⟨k1' + k2', b1', k1', hs', b2, k2', hr', rfl, rfl⟩

end Merrillfront.Simulator.Ledger.Month
