module

public import Merrillfront.Simulator.Ledger.BeginMonth
public import Merrillfront.Simulator.Ledger.Sleeves
public import Merrillfront.Simulator.Ledger.Trade
public import Merrillfront.Simulator.Run.Scheduled

/-!
# A month of the ledger, phase by phase

`ledger::begin_month` and `ledger::finish_month` run a month (`FinishMonth.lean` ties them to what is here).
This file states the phases they go through, each an integer function of `books::ledger` on the state, with
the entries it posts to the specification's books beside it. A phase returns only when the function accepts:
a refusal ends the run, and nothing is claimed of the state it leaves.

## How the journal is kept

A phase that moves cash or the real lots (the order's execution and withdrawals, the payment, the
death) takes its new ghost by `Classical.choose` from an existence theorem: it returns only when
entries exist that replay on the books before to books that read the new real lots and cash
(`Landed`). So every returned state appends to the journal, and the substance is the other
direction, proved per phase: under the lots contracts the phase returns whenever the integer
function accepts (`Total.lean`).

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

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L : Type}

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
  /-- The lots lent the year's tallies for a trade: its sale gains and rows (`ledger::carry_out`). -/
  lend : L → books.ledger.Tallies → L
  /-- The tallies the state keeps of the lots after the trade: what the lots realized into them. -/
  kept : L → books.ledger.Tallies → books.ledger.Tallies
  /-- Lending the tallies changes nothing the specification reads of the lots. -/
  lend_inv : ∀ lots t, LInv lots → LInv (lend lots t)
  lend_rep : ∀ lots t b, Rep lots b → Rep (lend lots t) b
  /-- The state keeps only the gains and rows of the lots: the other tallies are its own. -/
  kept_other : ∀ lots t, ∃ gains rows, kept lots t = { t with gains := gains, rows := rows }
  /-- What each country counts a sale's cents as in the rows the lots record of it. -/
  rowsExchange : L → J → ℕ → ℕ
  /-- **The lots' rows grow by parts of sales**: `SoldRows lots lots' parts` says that the rows of
  sales `lots'` hold are those `lots` held and a row for each of `parts`, each person's parts of
  sales, in some order, and that their gain tallies took those rows' gains. -/
  SoldRows : L → L → (P → List (Books.Sold J (Fin N) Sec)) → Prop
  sold_refl : ∀ lots, SoldRows lots lots fun _ => []
  sold_trans : ∀ a b c p q, SoldRows a b p → SoldRows b c q → SoldRows a c fun m => p m ++ q m
  /-- The lots an order trades: at the exchange rate and on the day it is told (`ledger::carry_out`). -/
  dated : L → U64 → U64 → L
  /-- The lots a death passes: at the exchange rate and with the US step-up of each holding it is told
  (`ledger::end_month`). -/
  stepped : L → U64 → Array (Option books.lots.Step) 3#usize → L
  /-- Neither changes what the invariant or the books read of the lots. -/
  dated_inv : ∀ lots fx day, LInv lots → LInv (dated lots fx day)
  dated_rep : ∀ lots fx day b, Rep lots b → Rep (dated lots fx day) b
  stepped_inv : ∀ lots fx steps, LInv lots → LInv (stepped lots fx steps)
  stepped_rep : ∀ lots fx steps b, Rep lots b → Rep (stepped lots fx steps) b
  /-- Each owner's units of each sleeve, and whose each holding is. -/
  owned : L → Fin 2 → Array U64 2#usize
  titles : L → Array books.ledger.Title 3#usize
  /-- What the US steps up of each holding, as the last death left it. -/
  steps : L → Array (Option books.lots.Step) 3#usize
  /-- What an estate would gain in Canada on the lots at a quote and a rate (`ledger::unrealized`). -/
  marks : L → Array U64 2#usize → U64 → Option (Array I64 2#usize)

/-- The ledger's ghost state (cash, tallies, who, pay, annual, the lots book and the entries), the
real lots `lots` the review, the payment and the death thread through, and the agreements of the
ghost with them. -/
structure MState (M : Spec J P Sec W N L) where
  g : Ghost J P Sec W N
  lots : L
  inv : M.LInv lots
  rep : M.Rep lots (journal.books g)

variable {M : Spec J P Sec W N L}

/-- The journal of a state is its ghost's. -/
def mjournal : BookJournal (MState M) J P (Fin N) Sec W where
  books s := journal.books s.g
  entries s := journal.entries s.g

theorem mjournal_appends {s s' : MState M} :
    mjournal.appends s s' ↔ journal.appends s.g s'.g := Iff.rfl

theorem mjournal_unchanged {s s' : MState M}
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
noncomputable def keep (s : MState M) (g' : Ghost J P Sec W N) : Result (MState M) :=
  if h : g'.lots = s.g.lots then
    Result.ok
      { g := g', lots := s.lots, inv := s.inv
        rep := by
          have hb : journal.books g' = withCash (journal.books s.g)
              (fun a => cashOf g'.cash.accounts.val a.val) := by
            simp [journal, h, withCash_withCash]
          rw [hb, M.rep_cash]
          exact s.rep }
  else Result.fail Error.panic

omit [DecidableEq J] in
theorem keep_spec {s s' : MState M} {g' : Ghost J P Sec W N}
    (h : keep s g' = Result.ok s') :
    s'.g = g' ∧ g'.lots = s.g.lots := by
  unfold keep at h
  by_cases hc : g'.lots = s.g.lots
  · simp only [hc] at h
    have := Result.ok_injective h
    subst this
    exact ⟨rfl, hc⟩
  · simp only [hc] at h; simp at h

omit [DecidableEq J] in
theorem keep_returns (s : MState M) (g' : Ghost J P Sec W N)
    (h1 : g'.lots = s.g.lots) : ∃ s', keep s g' = Result.ok s' := by
  unfold keep
  simp only [h1, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-! ## 3. Phases that move the real lots -/

/-- What lands when the integer function returned the ghost `g1` (the cash, who, ... after, the
lots book and the entries still those before) and the real lots `lots'`: entries that replay on
the books before to books `p.2` whose cash is the ledger's and that read the new real lots. -/
def Landed (M : Spec J P Sec W N L) (s : MState M) (g1 : Ghost J P Sec W N) (lots' : L)
    (p : List (Books.Op J P (Fin N) Sec) × Books J P (Fin N) Sec W) : Prop :=
  (∃ k, (journal.books s.g).run p.1 = some (p.2, k)) ∧
  withCash p.2 (fun a => cashOf g1.cash.accounts.val a.val) = p.2 ∧
  M.Rep lots' p.2

open Classical in
/-- The state after a phase that moved the lots: the new ghost lots book and entries are chosen
among those that land; none landing is a model failure, which the contracts exclude. -/
noncomputable def finish (s : MState M) (g1 : Ghost J P Sec W N) (lots' : L) :
    Result (MState M) :=
  if h : M.LInv lots' ∧ ∃ p, Landed M s g1 lots' p then
    let p := Classical.choose h.2
    have hp := Classical.choose_spec h.2
    Result.ok
      { g := { g1 with lots := p.2, posted := s.g.posted ++ p.1 }, lots := lots', inv := h.1
        rep := by
          have : journal.books { g1 with lots := p.2, posted := s.g.posted ++ p.1 } = p.2 := hp.2.1
          rw [this]; exact hp.2.2 }
  else Result.fail Error.panic

theorem finish_spec {s s' : MState M} {g1 : Ghost J P Sec W N} {lots' : L}
    (h : finish s g1 lots' = Result.ok s') :
    M.LInv lots' ∧ ∃ p, Landed M s g1 lots' p ∧
      s'.g = { g1 with lots := p.2, posted := s.g.posted ++ p.1 } ∧ s'.lots = lots' := by
  unfold finish at h
  by_cases hc : M.LInv lots' ∧ ∃ p, Landed M s g1 lots' p
  · simp only [hc] at h
    have := Result.ok_injective h
    subst this
    exact ⟨hc.1, _, Classical.choose_spec hc.2, rfl, rfl⟩
  · simp only [hc] at h; simp at h

theorem finish_appends {s s' : MState M} {g1 : Ghost J P Sec W N} {lots' : L}
    (h : finish s g1 lots' = Result.ok s') : mjournal.appends s s' := by
  obtain ⟨-, p, ⟨⟨k, hrun⟩, hc, -⟩, hg, -⟩ := finish_spec h
  refine ⟨p.1, k, ?_, ?_⟩
  · simp [mjournal, journal, hg]
  · have : (mjournal (M := M)).books s' = p.2 := by
      show journal.books s'.g = p.2
      rw [hg]; exact hc
    rw [this]; exact hrun

theorem finish_returns (s : MState M) (g1 : Ghost J P Sec W N) (lots' : L)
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
  /-- The owner of the plan that covers each account, if one does. -/
  plans : alloc.vec.Vec (Option Usize)
  /-- The country the withholding is toward: 0 the US, 1 Canada. -/
  toward : Usize

structure GrowArgs where
  taxable : Usize
  units : Array U64 2#usize
  quote : Array U64 2#usize
  rates : books.postings.Rates
  weights : books.year.Weights

/-- A death's arguments, with what the ledger sets on the lots for it: the exchange rate of the month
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
rule's withdrawals, made after it in turn, and what the ledger sets on the lots for it: the month's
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
def MState.dated (s : MState M) (a : OrderArgs) : MState M :=
  { s with lots := M.dated s.lots a.fx a.day, inv := M.dated_inv _ _ _ s.inv, rep := M.dated_rep _ _ _ _ s.rep }

/-- The state a death passes from: the lots at the death's rate, with its steps. -/
def MState.stepped (s : MState M) (a : DeathArgs) : MState M :=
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
noncomputable def executePhase (I : books.postings.Lots L) (s : MState M) (taxable month : Usize)
    (quote : Array U64 2#usize) (order : books.ledger.Order) :
    Result (core.result.Result books.ledger.Executed books.postings.Fault × MState M) := do
  let out ← books.ledger.execute I s.g.cash s.g.who (M.lend s.lots s.g.tallies) taxable month quote order
  let (r, cash', who', lots') := out
  let s' ← finish s { s.g with cash := cash', who := who', tallies := M.kept lots' s.g.tallies } lots'
  Result.ok (r, s')

/-- One of the order's withdrawals: `ledger.withdraw`; the lots are not touched. -/
noncomputable def withdrawPhase (s : MState M) (a : DrawArgs) :
    Result (core.result.Result (Option U64) books.ledger.Failure × MState M) := do
  let out ← books.ledger.withdraw s.g.cash s.g.annual a.taxable a.plan a.gross a.pretax a.withhold
    a.plans s.g.who.died a.toward
  let (r, cash', annual') := out
  let s' ← finish s { s.g with cash := cash', annual := annual' } s.lots
  Result.ok (r, s')

/-- The payment from cash: `ledger.pay_cash` on the ledger's cash and month; the
lots are not touched. -/
noncomputable def payCashPhase (s : MState M) (a : PayCashArgs) :
    Result (core.result.Result books.ledger.Spent books.postings.Fault × MState M) := do
  let out ← books.ledger.pay_cash s.g.cash s.g.who a.taxable a.month a.income a.asked a.order a.pretax
  let (r, cash', who') := out
  let s' ← finish s { s.g with cash := cash', who := who' } s.lots
  Result.ok (r, s')

/-- The death: `ledger.pass` on the real lots. -/
noncomputable def deathPhase (BI : books.ledger.Bequest L) (s : MState M) (a : DeathArgs) :
    Result (MState M) := do
  let out ← books.ledger.pass BI s.g.who s.g.tallies.gains s.lots a.month a.death a.quote
  let (who', gains', lots') := out
  finish s { s.g with who := who', tallies := { s.g.tallies with gains := gains' } } lots'

/-- The month's deaths in turn: `ledger.pass` for each, on the state the one before left, the lots set
to its rate and steps (`MState.stepped`). -/
noncomputable def deathsPhase (BI : books.ledger.Bequest L) : MState M → List DeathArgs → Result (MState M)
  | s, [] => Result.ok s
  | s, a :: rest => do
    let s1 ← deathPhase BI (s.stepped a) a
    deathsPhase BI s1 rest

/-! ## 4. What a month is told -/

/-- One month of a run: the ledger's terms, the tax engine it is handed (the tables of the month's tax
year), the month, the quotes and the exchange rate the last month closed at, the deaths that fall in it and
whether the run ends with it, and what it is told. -/
structure Run (A : Type) where
  terms : books.ledger.Terms
  engine : A
  month : Usize
  quote : Array U64 2#usize
  fx : U64
  events : books.ledger.Events
  told : books.ledger.Told

variable {A : Type}

/-- What a call returns, or `d` if it returns nothing. -/
def got {X : Type} (r : Result X) (d : X) : X :=
  match r.match with
  | .ok x => x
  | _ => d

@[simp] theorem got_ok {X : Type} (x d : X) : got (Result.ok x) d = x := by simp [got]

/-- What a function of the ledger gives when it accepts. -/
def given? {X F : Type} (r : Result (core.result.Result X F)) : Option X :=
  match r.match with
  | .ok (.Ok x) => some x
  | _ => none

@[simp] theorem given?_ok {X F : Type} (x : X) : given? (F := F) (Result.ok (.Ok x)) = some x := by simp [given?]

theorem given?_some {X F : Type} {r : Result (core.result.Result X F)} {x : X} (h : given? r = some x) :
    r = Result.ok (.Ok x) := by
  cases r with
  | ret y => cases y with
    | Ok y => simpa [given?] using h
    | Err e => simp [given?] at h
  | vis _ _ | div => simp [given?] at h

namespace Run

/-- The first day of the month (`ledger::day_of`). -/
def date (C : Run A) : books.taxes.Date :=
  got (books.ledger.day_of C.terms.calendar C.month) ⟨0#u128, 0#u128, 0#u128⟩

/-- That day as the lots count it, which dates the month's purchases (`ledger::first_of`). -/
def day (C : Run A) : U64 :=
  (given? (books.ledger.first_of C.date.year C.date.month)).getD 0#u64

/-- One of the month's withdrawals, `ledger.withdraw`'s arguments by the terms. -/
def draw (C : Run A) (w : Usize × U64) : DrawArgs where
  taxable := C.terms.taxable
  plan := w.1
  gross := w.2
  pretax := C.terms.pretax
  withhold := C.terms.withheld.val[w.1.val]!.1
  plans := C.terms.plans
  toward := C.terms.withheld.val[w.1.val]!.2

/-- The month's order and withdrawals. -/
def order (C : Run A) : OrderArgs where
  taxable := C.terms.taxable
  month := C.month
  quote := C.quote
  order := C.told.order
  draws := C.told.withdrawals.val.map C.draw
  fx := C.fx
  day := C.day

/-- What the owner `i` is paid in US and in Canadian cents, and the facts of their income. -/
def pay (C : Run A) (i k : Fin 2) : U64 := (C.told.wages.val[i.val]'(by simp; omega)).val[k.val]'(by simp; omega)

def facts (C : Run A) (i : Fin 2) : books.ledger.Facts := C.told.facts.val[i.val]'(by simp; omega)

/-- The payment from cash. -/
def payArgs (C : Run A) : PayCashArgs where
  taxable := C.terms.taxable
  month := C.month
  income := C.told.income
  asked := C.told.asked
  order := C.terms.cash_order
  pretax := C.terms.pretax

/-- The growth, on what the lots hold. -/
def growArgs (C : Run A) (s : MState M) : GrowArgs where
  taxable := C.terms.taxable
  units := Array.make 2#usize [total (M.owned s.lots 0), total (M.owned s.lots 1)]
  quote := C.quote
  rates := C.terms.rates
  weights := ⟨M.owned s.lots 0, M.owned s.lots 1, s.g.who.cash_weights⟩
where
  total (of : Array U64 2#usize) : U64 := got (of.val[0]! + of.val[1]!) 0#u64

/-- The death of `dead`, whose other owner is dead when `alone`, on lots of the titles `titles`: deemed a
sale when no owner is left or the representative elects it, the US stepping up what `ledger::steps_at` says. -/
def death (C : Run A) (titles : Array books.ledger.Title 3#usize) (dead : Usize) (alone elects : Bool) : DeathArgs where
  month := C.month
  death := some ⟨dead, alone || elects⟩
  quote := C.told.closing_quote
  fx := C.told.closing_fx
  steps := (given? (books.ledger.steps_at titles dead alone C.date.year C.date.month)).getD
    (Array.make 3#usize [none, none, none])

/-- A month's end with no death, on lots of the steps `steps`: the owners' month moves on. -/
def quiet (C : Run A) (steps : Array (Option books.lots.Step) 3#usize) : DeathArgs :=
  ⟨C.month, none, C.told.closing_quote, C.told.closing_fx, steps⟩

/-- The owner still living, the second when the first has died. -/
def living (died : Array (Option Usize) 2#usize) : Usize := if died.val[0]!.isNone then 0#usize else 1#usize

/-- **The month's deaths in turn** (`ledger::pass_deaths`), the first then the last; a month with none still
ends. After a first death in the month the last is the other owner's. -/
def deaths (C : Run A) (s : MState M) : List DeathArgs :=
  let died := s.g.who.died
  let last (dead : Usize) (alone : Bool) := if C.events.last_death then [C.death (M.titles s.lots) dead alone false] else []
  match C.events.first_death with
  | some (dead, elects) =>
    C.death (M.titles s.lots) dead died.val[1 - dead.val]!.isSome elects ::
      last (if dead.val = 0 then 1#usize else 0#usize) true
  | none =>
    if C.events.last_death then last (living died) died.val[1 - (living died).val]!.isSome
    else [C.quiet (M.steps s.lots)]

/-- What the year's close is given of an estate: the lots' unrealized gains when the run ends with an owner
living, when their deaths are quoted. -/
def marks (C : Run A) (s : MState M) : Option (Array I64 2#usize) :=
  if C.events.last && (s.g.who.died.val[0]!.isNone || s.g.who.died.val[1]!.isNone) then
    M.marks s.lots C.told.closing_quote C.told.closing_fx
  else none

end Run

/-! ## 5. The phases of a month -/

/-- A function of the ledger that accepts gives its value; one that refuses ends the run. -/
def accept {X Y F : Type} (out : Result (core.result.Result X F × Y)) : Result (X × Y) := do
  let (r, y) ← out
  match r with
  | core.result.Result.Ok x => Result.ok (x, y)
  | core.result.Result.Err _ => Result.fail Error.panic

theorem accept_ok {X Y F : Type} {out : Result (core.result.Result X F × Y)} {x : X} {y : Y} :
    accept out = Result.ok (x, y) ↔ out = Result.ok (core.result.Result.Ok x, y) := by
  unfold accept
  constructor
  · intro h
    obtain ⟨⟨r, y'⟩, ho, h⟩ := bind_returned h
    cases r with
    | Ok x' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ho
    | Err f => simp at h
  · intro h
    simp [h]

/-- The start of a month, before anything of it: the household's estimate of the open year
(`ledger::estimate_ahead`), at the rate `fx` the last month closed at. -/
noncomputable def beginPhase (AI : books.ledger.Engine A) (C : Run A) (s : MState M) (fx : U64) :
    Result (MState M) := do
  let (_, g') ← accept (Ghost.begin AI s.g C.engine C.terms.calendar C.month fx)
  keep s g'

/-- The order's withdrawals in turn, each of what its account holds. -/
noncomputable def drawAll : MState M → List DrawArgs → Result (MState M)
  | s, [] => Result.ok s
  | s, d :: ds => do
    let (held, s') ← accept (withdrawPhase s d)
    match held with
    | some _ => drawAll s' ds
    | none => Result.fail Error.panic

/-- The month's order carried out, if it trades something, then the withdrawals. -/
noncomputable def tradePhase (I : books.postings.Lots L) (C : Run A) (s : MState M) : Result (MState M) :=
  match C.told.order with
  | none => drawAll s C.order.draws
  | some o => do
    let (_, s') ← accept (executePhase I (s.dated C.order) C.terms.taxable C.month C.quote o)
    drawAll s' C.order.draws

/-- The month's pay into the year's figures. -/
noncomputable def wagesPhase (C : Run A) (s : MState M) : Result (MState M) := do
  let (_, g') ← accept (Ghost.recordPay s.g C.told.wages C.fx)
  keep s g'

/-- The month's income facts into the year's figures. -/
noncomputable def incomePhase (C : Run A) (s : MState M) : Result (MState M) := do
  let (_, g') ← accept (Ghost.recordIncome s.g C.told.facts C.fx)
  keep s g'

/-- The tax that falls due into the bill, then the bill and the spending from cash. -/
noncomputable def payPhase (C : Run A) (s : MState M) : Result (books.ledger.Spent × MState M) := do
  let now ← books.ledger.month_of C.terms.calendar C.month
  let (_, g') ← accept (Ghost.postDues s.g now s.g.estimate)
  let s1 ← keep s g'
  accept (payCashPhase s1 C.payArgs)

/-- The growth on what the lots hold. -/
noncomputable def growPhase (C : Run A) (s : MState M) : Result (MState M) := do
  let a := C.growArgs s
  let (_, g') ← accept (Ghost.grow s.g a.taxable a.units a.quote a.rates a.weights)
  keep s g'

/-- The pay, the income, the payment and the growth. -/
noncomputable def settlePhase (C : Run A) (s : MState M) : Result (books.ledger.Spent × MState M) := do
  let s1 ← wagesPhase C s
  let s2 ← incomePhase C s1
  let (spent, s3) ← payPhase C s2
  let s4 ← growPhase C s3
  Result.ok (spent, s4)

/-- After the year's close, on the run's last month, every closed year's balance not yet demanded comes due
(`settle_up`). -/
noncomputable def settleLast (g : Ghost J P Sec W N) (last : Bool) : Result (Ghost J P Sec W N) :=
  if last then do
    let (_, g') ← accept g.settleUp
    Result.ok g'
  else Result.ok g

/-- The year's close, if the month closes one or is the run's last. -/
noncomputable def yearPhase (AI : books.ledger.Engine A) (C : Run A) (s : MState M) : Result (MState M) := do
  let closes ← books.ledger.closes_year C.terms.calendar C.month
  if C.events.last || closes then do
    let (_, g') ← accept (Ghost.close AI s.g C.engine C.terms.calendar C.month C.told.level C.told.closing_fx
      (C.marks s))
    let g'' ← settleLast g' C.events.last
    keep s g''
  else Result.ok s

/-- The deaths, then the year's close. -/
noncomputable def closePhase (BI : books.ledger.Bequest L) (AI : books.ledger.Engine A) (C : Run A) (s : MState M) :
    Result (MState M) := do
  let s5 ← deathsPhase BI s (C.deaths s)
  yearPhase AI C s5

/-! ## 6. Each phase appends to the journal -/

omit [DecidableEq J] in
theorem settleLast_lots {g g' : Ghost J P Sec W N} {last : Bool}
    (h : settleLast g last = Result.ok g') : g'.lots = g.lots := by
  unfold settleLast at h
  cases last
  · rw [Result.ok_injective h]
  · obtain ⟨⟨_, g2⟩, hs, h⟩ := bind_returned h
    have hs := accept_ok.mp hs
    unfold Ghost.settleUp at hs
    obtain ⟨⟨r0, c, o⟩, -, hh⟩ := bind_returned hs
    rw [← Result.ok_injective h, ← (Prod.mk.inj (Result.ok_injective hh)).2]

theorem settleLast_appends {g g' : Ghost J P Sec W N} {last : Bool}
    (h : settleLast g last = Result.ok g') : journal.appends g g' := by
  unfold settleLast at h
  cases last
  · rw [Result.ok_injective h]
    exact journal.appends_of_unchanged ⟨rfl, rfl⟩
  · obtain ⟨⟨_, g2⟩, hs, h⟩ := bind_returned h
    rw [← Result.ok_injective h]
    exact Ghost.settleUp_preserves g _ _ (accept_ok.mp hs)

theorem keep_appends {s s' : MState M} {g' : Ghost J P Sec W N} (h : keep s g' = Result.ok s')
    (a : journal.appends s.g g') : mjournal.appends s s' :=
  mjournal_appends.mpr (by rw [(keep_spec h).1]; exact a)

/-- Every return of a death appends to the journal. -/
theorem deathPhase_appends {BI : books.ledger.Bequest L} {s s' : MState M} {a : DeathArgs}
    (h : deathPhase BI s a = Result.ok s') : mjournal.appends s s' := by
  unfold deathPhase at h
  obtain ⟨out, -, hrun⟩ := bind_returned h
  obtain ⟨who', gains', lots'⟩ := out
  change finish s _ _ = _ at hrun
  exact finish_appends hrun

/-- Every return of the month's deaths appends to the journal. -/
theorem deathsPhase_appends {BI : books.ledger.Bequest L} :
    ∀ {s s' : MState M} {ds : List DeathArgs}, deathsPhase BI s ds = Result.ok s' → mjournal.appends s s'
  | s, s', [], h => by
    cases Result.ok_injective h
    exact mjournal_unchanged ⟨rfl, rfl⟩
  | s, s', a :: rest, h => by
    simp only [deathsPhase] at h
    obtain ⟨s1, h1, h⟩ := bind_returned h
    exact mjournal.appends_trans (deathPhase_appends (s := s.stepped a) h1) (deathsPhase_appends h)

/-- Every return of the order's execution appends to the journal. -/
theorem executePhase_appends {I : books.postings.Lots L} {s s' : MState M} {taxable month : Usize}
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
theorem withdrawPhase_appends {s s' : MState M} {a : DrawArgs} {r : _}
    (h : withdrawPhase s a = Result.ok (r, s')) : mjournal.appends s s' := by
  unfold withdrawPhase at h
  obtain ⟨out, -, h⟩ := bind_returned h
  obtain ⟨r0, cash', annual'⟩ := out
  obtain ⟨s2, hfin, hh⟩ := bind_returned h
  have := (Prod.mk.inj (Result.ok_injective hh)).2
  subst this
  exact finish_appends hfin

/-- Every return of the payment from cash appends to the journal. -/
theorem payCashPhase_appends {s s' : MState M} {a : PayCashArgs} {r : _}
    (h : payCashPhase s a = Result.ok (r, s')) : mjournal.appends s s' := by
  unfold payCashPhase at h
  obtain ⟨out, -, h⟩ := bind_returned h
  obtain ⟨r0, cash', who'⟩ := out
  obtain ⟨s2, hfin, hh⟩ := bind_returned h
  have := (Prod.mk.inj (Result.ok_injective hh)).2
  subst this
  exact finish_appends hfin

/-- Every return of the order's withdrawals appends to the journal. -/
theorem drawAll_appends : ∀ (ds : List DrawArgs) {s s' : MState M},
    drawAll s ds = Result.ok s' → mjournal.appends s s'
  | [], s, s', h => by
    rw [Result.ok_injective h]
    exact mjournal_unchanged ⟨rfl, rfl⟩
  | d :: ds, s, s', h => by
    obtain ⟨⟨held, s1⟩, hw, h⟩ := bind_returned h
    cases held with
    | none => simp at h
    | some x => exact mjournal.appends_trans (withdrawPhase_appends (accept_ok.mp hw)) (drawAll_appends ds h)

/-- Every return of the month's order appends to the journal. -/
theorem tradePhase_appends {I : books.postings.Lots L} {C : Run A} {s s' : MState M}
    (h : tradePhase I C s = Result.ok s') : mjournal.appends s s' := by
  unfold tradePhase at h
  split at h
  · exact drawAll_appends _ h
  · obtain ⟨⟨_, s1⟩, hx, h⟩ := bind_returned h
    exact mjournal.appends_trans (executePhase_appends (s := s.dated C.order) (accept_ok.mp hx)) (drawAll_appends _ h)

/-- **Beginning a month changes only the household's estimate** (`BeginMonth.begin_only`). -/
structure Begun (s s0 : MState M) : Prop where
  ghost : s0.g = { s.g with estimate := s0.g.estimate }
  lots : s0.lots = s.lots

omit [DecidableEq J] in
theorem Begun.unchanged [DecidableEq J] {s s0 : MState M} (b : Begun s s0) : journal.unchanged s.g s0.g := by
  rw [b.ghost]
  exact ⟨rfl, rfl⟩

omit [DecidableEq J] in
theorem beginPhase_keeps {AI : books.ledger.Engine A} {C : Run A} {s s0 : MState M} {fx : U64}
    (h : beginPhase AI C s fx = Result.ok s0) : Begun s s0 := by
  obtain ⟨⟨_, g'⟩, hb, h⟩ := bind_returned h
  refine ⟨by rw [(keep_spec h).1]; exact BeginMonth.begin_only (accept_ok.mp hb), ?_⟩
  change keep s g' = _ at h
  unfold keep at h
  split at h
  · rw [← Result.ok_injective h]
  · simp at h

omit [DecidableEq J] in
/-- In a month in which an instalment of the open year falls, the month begins with the estimate
`estimate_open` makes of the tax assessed of the state as it stands. -/
theorem beginPhase_falling {AI : books.ledger.Engine A} {C : Run A} {s s0 : MState M} {fx : U64}
    (h : beginPhase AI C s fx = Result.ok s0)
    (hf : BeginMonth.falling (BeginMonth.monthOf C.terms.calendar C.month).val = true) :
    ∃ tax t, books.ledger.assess_year AI C.engine C.terms.calendar
        ⟨s.g.cash, s.g.tallies, s.g.who, s.g.pay, s.g.annual, s.g.owing, s.g.estimate⟩ C.month false s.g.tallies.gains
        fx = Result.ok (.Ok tax) ∧
      books.ledger.estimate_open tax ⟨s.g.cash, s.g.tallies, s.g.who, s.g.pay, s.g.annual, s.g.owing, s.g.estimate⟩ =
        Result.ok (.Ok (t, s0.g.estimate)) := by
  obtain ⟨⟨_, g'⟩, hb, h⟩ := bind_returned h
  have hb := accept_ok.mp hb
  unfold Ghost.begin at hb
  rw [BeginMonth.begin_month_estimate, hf] at hb
  simp only [↓reduceIte] at hb
  obtain ⟨⟨r', st'⟩, hc, hg⟩ := bind_returned hb
  obtain ⟨er, eg⟩ := Prod.mk.inj (Result.ok_injective hg)
  subst er
  obtain ⟨rt, hAI, hc⟩ := bind_returned hc
  rcases rt with tax | f
  swap
  · exact nomatch (Prod.mk.inj (Result.ok_injective hc)).1
  obtain ⟨e, he, hc⟩ := bind_returned hc
  refine ⟨tax, ?_⟩
  cases e with
  | Err f => exact nomatch (Prod.mk.inj (Result.ok_injective hc)).1
  | Ok p =>
    obtain ⟨-, e2⟩ := Prod.mk.inj (Result.ok_injective hc)
    refine ⟨p.1, hAI, ?_⟩
    rw [(keep_spec h).1, ← eg, ← e2]
    exact he

omit [DecidableEq J] in
/-- In any other month the state is as it was. -/
theorem beginPhase_idle {AI : books.ledger.Engine A} {C : Run A} (s : MState M) (fx : U64)
    (hf : BeginMonth.falling (BeginMonth.monthOf C.terms.calendar C.month).val = false) :
    beginPhase AI C s fx = Result.ok s := by
  unfold beginPhase Ghost.begin
  rw [BeginMonth.begin_month_estimate, hf]
  simp [keep, accept]

theorem settlePhase_appends {C : Run A} {s s' : MState M} {spent : books.ledger.Spent}
    (h : settlePhase C s = Result.ok (spent, s')) : mjournal.appends s s' := by
  obtain ⟨s1, h1, h⟩ := bind_returned h
  obtain ⟨s2, h2, h⟩ := bind_returned h
  obtain ⟨⟨r, s3⟩, h3, h⟩ := bind_returned h
  obtain ⟨s4, h4, h⟩ := bind_returned h
  rw [← (Prod.mk.inj (Result.ok_injective h)).2]
  obtain ⟨⟨_, g1⟩, r1, k1⟩ := bind_returned h1
  obtain ⟨⟨_, g2⟩, r2, k2⟩ := bind_returned h2
  obtain ⟨now, -, h3⟩ := bind_returned h3
  obtain ⟨⟨_, g3⟩, r3, h3⟩ := bind_returned h3
  obtain ⟨t, k3, h3⟩ := bind_returned h3
  obtain ⟨⟨_, g4⟩, r4, k4⟩ := bind_returned h4
  exact mjournal.appends_trans (keep_appends k1 (Ghost.recordPay_preserves _ _ _ _ _ (accept_ok.mp r1)))
    (mjournal.appends_trans (keep_appends k2 (Ghost.recordIncome_preserves _ _ _ _ _ (accept_ok.mp r2)))
    (mjournal.appends_trans (keep_appends k3 (Ghost.postDues_preserves _ _ _ _ _ (accept_ok.mp r3)))
    (mjournal.appends_trans (payCashPhase_appends (accept_ok.mp h3))
      (keep_appends k4 (Ghost.grow_appends _ _ _ _ _ _ _ (accept_ok.mp r4))))))

theorem closePhase_appends {BI : books.ledger.Bequest L} {AI : books.ledger.Engine A} {C : Run A} {s s' : MState M}
    (h : closePhase BI AI C s = Result.ok s') : mjournal.appends s s' := by
  obtain ⟨s5, h5, h⟩ := bind_returned h
  refine mjournal.appends_trans (deathsPhase_appends h5) ?_
  obtain ⟨closes, -, h⟩ := bind_returned h
  split at h
  · obtain ⟨⟨_, g1⟩, r1, h⟩ := bind_returned h
    obtain ⟨g2, r2, k⟩ := bind_returned h
    exact keep_appends k (journal.appends_trans (Ghost.close_preserves AI _ _ _ _ _ _ _ _ _ (accept_ok.mp r1))
      (settleLast_appends r2))
  · rw [Result.ok_injective h]
    exact mjournal_unchanged ⟨rfl, rfl⟩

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

/-- What the death needs of its arguments: a decedent is one of the two owners
(`1 - decedent` would otherwise panic). -/
def DeathPre (BI : books.ledger.Bequest L) (M : Spec J P Sec W N L) (s : MState M) (a : DeathArgs) :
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
    (hb : BequestJournal BI M canada person) (s : MState M) (a : DeathArgs) (hpre : DeathPre BI M s a) :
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
theorem deathPhase_none_lots {BI : books.ledger.Bequest L} {s s' : MState M} {a : DeathArgs}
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
  obtain ⟨-, _, -, -, hl⟩ := finish_spec h
  exact hl

/-- What the month's deaths need of their arguments: each death's, at the state the one before it
leaves, its lots set for it (`DeathPre`). -/
def DeathsPre (BI : books.ledger.Bequest L) (M : Spec J P Sec W N L) : MState M → List DeathArgs → Prop
  | _, [] => True
  | s, a :: rest => DeathPre BI M (s.stepped a) a ∧
      ∀ s1, deathPhase BI (s.stepped a) a = Result.ok s1 → DeathsPre BI M s1 rest

/-- **The month's deaths return**, each death on the state the one before it leaves, when each is in
range, and append to the journal. -/
theorem deathsPhase_returns {canada : J} {person : Fin 2 → P} (BI : books.ledger.Bequest L)
    (hb : BequestJournal BI M canada person) :
    ∀ (s : MState M) (ds : List DeathArgs), DeathsPre BI M s ds →
      ∃ s', deathsPhase BI s ds = Result.ok s' ∧ mjournal.appends s s'
  | s, [], _ => ⟨s, rfl, mjournal_unchanged ⟨rfl, rfl⟩⟩
  | s, a :: rest, ⟨hpre, hrest⟩ => by
    obtain ⟨s1, hs1⟩ := deathPhase_returns BI hb (s.stepped a) a hpre
    obtain ⟨s', hs', ap⟩ := deathsPhase_returns BI hb s1 rest (hrest s1 hs1)
    exact ⟨s', by simp only [deathsPhase, hs1, bind_ok, hs'], mjournal.appends_trans
      (deathPhase_appends (s := s.stepped a) hs1) ap⟩

/-- The month's deaths with one more after them. -/
theorem deathsPhase_snoc {BI : books.ledger.Bequest L} {da : DeathArgs} {s5 : MState M} :
    ∀ {s s1 : MState M} {ds : List DeathArgs}, deathsPhase BI s ds = Result.ok s1 →
      deathPhase BI (s1.stepped da) da = Result.ok s5 → deathsPhase BI s (ds ++ [da]) = Result.ok s5
  | s, s1, [], h1, h2 => by
    rw [← Result.ok_injective h1] at h2
    simp only [List.nil_append, deathsPhase, h2, bind_ok]
  | s, s1, a :: ds, h1, h2 => by
    simp only [deathsPhase] at h1
    obtain ⟨t, ht, h1⟩ := bind_returned h1
    simp only [List.cons_append, deathsPhase, ht, bind_ok]
    exact deathsPhase_snoc h1 h2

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
