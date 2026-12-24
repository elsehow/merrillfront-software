module

public import Merrillfront.Household.Register
public import Merrillfront.Law.US.HoldingPeriod
public import Mathlib.Data.FinEnum

/-!
# Trades and deaths on the books, with what they realize recorded

The household's books beside what was realized on them (`Register`,
`Household/Register.lean`). A basket's trades (`Trade`) are made on one day,
in turn (`runTrades`), on the books in every country at once; a sale records
each owner's gain and each owner's part of it. A death's operations are
booked with the account each is in (`book`).

What is proved, for every history: **each member's record grows by exactly
the gains the books report them realizing** (`Recorded`,
`runTrades_recorded`, `book_spec`), each on its date in its account.
-/

@[expose] public section

namespace Merrillfront.Books

variable {Jurisdiction Person Account Security Wrapper : Type} [DecidableEq Person] [DecidableEq Account]
  [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]

/-- A trade, as a dated history holds it: `shares` of `security` acquired into
a new block of `account`, paying `paid` from its cash, at `cost j` in each
country `j`; or `shares` sold out of the block in slot `slot` of `account` for
`paid` into its cash, an amount `x` of which country `j` counts at
`proceeds j x`. -/
inductive Trade (Jurisdiction Account Security : Type) where
  | acquire (account : Account) (security : Security) (shares paid : ℕ) (cost : Jurisdiction → ℕ)
  | sell (account : Account) (slot shares paid : ℕ) (proceeds : Jurisdiction → ℕ → ℕ)

/-- What a trade runs on the books, on `date`. -/
def Trade.op (date : Date) : Trade Jurisdiction Account Security → Op Jurisdiction Person Account Security
  | .acquire account security shares paid cost => .acquire account security date shares paid cost
  | .sell account slot shares paid proceeds => .sell account slot shares paid proceeds

/-- What `changes` reports each member realizing in each country, recorded on
`date` in `account`: nothing for a member who realized nothing. -/
def gained (date : Date) (account : Account) (changes : Jurisdiction → Person → Change) (j : Jurisdiction)
    (member : Person) : List (Realized Account) :=
  if (changes j member).gain = 0 then [] else [⟨date, account, (changes j member).gain⟩]

omit [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction] in
theorem sum_gained (date : Date) (account : Account) (changes : Jurisdiction → Person → Change) (j : Jurisdiction)
    (member : Person) : ((gained date account changes j member).map (·.gain)).sum = (changes j member).gain := by
  unfold gained; split <;> simp_all

/-- Whether shares of the block `held` sold on `date` were held long-term:
by the US holding period from the block's acquisition (§1222,
`Law.US.classifyHoldingPeriod`), the one definition. -/
def heldLong (held : Block Person Security) (date : Date) : Bool :=
  Law.US.classifyHoldingPeriod held.acquired date == .longTerm

/-- Each member's part of a sale out of `held` on `date` in `account`: for each
owner of the block, the gain each country realized on their part
(`changes`). -/
def soldOf (date : Date) (account : Account) (held : Block Person Security)
    (changes : Jurisdiction → Person → Change) (member : Person) : List (Sold Jurisdiction Account Security) :=
  if 0 < held.owners.weightOf member then
    [⟨date, account, held.security, heldLong held date, fun j => (changes j member).gain⟩]
  else []

/-- Make a trade on `date`: on the books, in every country at once, a sale
recording each owner's gain and part of it. -/
def make (b : Books Jurisdiction Person Account Security Wrapper) (r : Register Jurisdiction Person Account Security) (date : Date) :
    Trade Jurisdiction Account Security → Option (Books Jurisdiction Person Account Security Wrapper × Register Jurisdiction Person Account Security)
  | .acquire account security shares paid cost =>
    (b.acquire account security date shares paid cost).map fun (after, _) => (after, r)
  | .sell account slot shares paid proceeds =>
    ((b.holdings.lots account)[slot]?.join).bind fun held =>
      (b.sell account slot shares paid proceeds).map fun (after, changes) =>
        (after, ⟨fun j member => r.realized j member ++ gained date account changes j member,
          fun member => r.sold member ++ soldOf date account held changes member⟩)

/-- Make each trade in turn on `date`. Refused if any trade is. -/
def runTrades (date : Date) : List (Trade Jurisdiction Account Security) →
    Books Jurisdiction Person Account Security Wrapper → Register Jurisdiction Person Account Security →
      Option (Books Jurisdiction Person Account Security Wrapper × Register Jurisdiction Person Account Security)
  | [], b, r => some (b, r)
  | t :: rest, b, r => (b.make r date t).bind fun (b', r') => runTrades date rest b' r'

/-! ## Each member's record is the gain the books report for them -/

/-- **The record is what the books report.** Running `ops` from `b` leaves
`b'`, and for each country and member the gains `r'` adds to `r`'s record add
up to exactly what the history reports that member realizing there. -/
def Recorded (b b' : Books Jurisdiction Person Account Security Wrapper)
    (r r' : Register Jurisdiction Person Account Security) (ops : List (Op Jurisdiction Person Account Security)) :
    Prop :=
  ∃ changes, b.run ops = some (b', changes) ∧ (∀ j member, ∃ added,
    r'.realized j member = r.realized j member ++ added ∧ (added.map (·.gain)).sum = (changes j member).gain) ∧
    ∀ member, ∃ added, r'.sold member = r.sold member ++ added

theorem Recorded.trans {b₁ b₂ b₃ : Books Jurisdiction Person Account Security Wrapper}
    {r₁ r₂ r₃ : Register Jurisdiction Person Account Security} {ops₁ ops₂ : List (Op Jurisdiction Person Account Security)}
    (first : Recorded b₁ b₂ r₁ r₂ ops₁) (later : Recorded b₂ b₃ r₂ r₃ ops₂) : Recorded b₁ b₃ r₁ r₃ (ops₁ ++ ops₂) := by
  obtain ⟨c₁, ran₁, each₁, sold₁⟩ := first
  obtain ⟨c₂, ran₂, each₂, sold₂⟩ := later
  refine ⟨c₁ + c₂, by simp [run_append, ran₁, ran₂], fun j member => ?_, fun member => ?_⟩
  · obtain ⟨a₁, is₁, sum₁⟩ := each₁ j member
    obtain ⟨a₂, is₂, sum₂⟩ := each₂ j member
    exact ⟨a₁ ++ a₂, by rw [is₂, is₁, List.append_assoc], by simp [sum₁, sum₂]⟩
  · obtain ⟨a₁, is₁⟩ := sold₁ member
    obtain ⟨a₂, is₂⟩ := sold₂ member
    exact ⟨a₁ ++ a₂, by rw [is₂, is₁, List.append_assoc]⟩

/-- A history that realizes nothing leaves the record as it was. -/
theorem Recorded.of_run {b b' : Books Jurisdiction Person Account Security Wrapper}
    (r : Register Jurisdiction Person Account Security) {ops : List (Op Jurisdiction Person Account Security)}
    {changes : Jurisdiction → Person → Change} (ran : b.run ops = some (b', changes))
    (nothing : ∀ j member, (changes j member).gain = 0) : Recorded b b' r r ops :=
  ⟨changes, ran, fun j member => ⟨[], by simp, by simp [nothing]⟩, fun _ => ⟨[], by simp⟩⟩

/-- Run `ops` on the books on `date`, recording each member's gains from each
operation in the account paired with it (`gained`). Refused if the books
refuse an operation. -/
def book (date : Date) :
    List (Op Jurisdiction Person Account Security × Account) → Books Jurisdiction Person Account Security Wrapper →
      Register Jurisdiction Person Account Security →
      Option (Books Jurisdiction Person Account Security Wrapper × Register Jurisdiction Person Account Security)
  | [], b, r => some (b, r)
  | (op, account) :: rest, b, r => (b.step op).bind fun (next, c) =>
      book date rest next { r with realized := fun j member => r.realized j member ++ gained date account c j member }

/-- **A booked history is recorded where and when it realizes.** Booked on
`date`, a history the books accept runs as they run it, each member's record
grows by exactly what it reports them realizing. -/
theorem book_spec (date : Date) :
    ∀ (ops : List (Op Jurisdiction Person Account Security × Account))
      (b b' : Books Jurisdiction Person Account Security Wrapper) (r : Register Jurisdiction Person Account Security)
      (changes : Jurisdiction → Person → Change), b.run (ops.map (·.1)) = some (b', changes) →
      ∃ r', book date ops b r = some (b', r') ∧ Recorded b b' r r' (ops.map (·.1))
  | [], b, b', r, changes, ran => by
    simp only [List.map_nil, run, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨r, rfl, Recorded.of_run r rfl fun _ _ => rfl⟩
  | (op, account) :: rest, b, b', r, changes, ran => by
    simp only [List.map_cons, run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
      Prod.exists] at ran
    obtain ⟨next, first, stepped, b'', later, ran, rfl, rfl⟩ := ran
    obtain ⟨r', booked, recorded⟩ := book_spec date rest next b''
      { r with realized := fun j member => r.realized j member ++ gained date account first j member } later ran
    refine ⟨r', by simp [book, stepped, booked], ?_⟩
    have one : Recorded b next r { r with realized := fun j member => r.realized j member ++ gained date account first j member }
        [op] := ⟨first + 0, by simp [run, stepped], fun j member => ⟨_, rfl, by simp [sum_gained]⟩,
          fun _ => ⟨[], by simp⟩⟩
    simpa using one.trans recorded

/-- **A booked history sells nothing**: it leaves every member's sales as they were. -/
theorem book_sold (date : Date) :
    ∀ (ops : List (Op Jurisdiction Person Account Security × Account))
      (b b' : Books Jurisdiction Person Account Security Wrapper)
      (r r' : Register Jurisdiction Person Account Security),
      book date ops b r = some (b', r') → r'.sold = r.sold
  | [], b, b', r, r', booked => by
    simp only [book, Option.some.injEq, Prod.mk.injEq] at booked
    obtain ⟨-, rfl⟩ := booked
    rfl
  | (op, account) :: rest, b, b', r, r', booked => by
    simp only [book, Option.bind_eq_some_iff, Prod.exists] at booked
    obtain ⟨next, c, -, later⟩ := booked
    have := book_sold date rest next b' _ r' later
    exact this

/-- **A trade's gains are recorded where and when they are realized.** An
acquisition realizes nothing and records nothing; a sale records each owner's
gain on its date, in its account, as the books report it. -/
theorem make_recorded (b b' : Books Jurisdiction Person Account Security Wrapper)
    (r r' : Register Jurisdiction Person Account Security) (date : Date) (t : Trade Jurisdiction Account Security)
    (made : make b r date t = some (b', r')) : Recorded b b' r r' [t.op date] := by
  cases t with
  | acquire account security shares paid cost =>
    simp only [make, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at made
    obtain ⟨after, changes, bought, rfl, rfl⟩ := made
    refine ⟨changes + 0, by simp [run, step, Trade.op, bought], fun j member => ⟨[], by simp, ?_⟩, fun _ => ⟨[], by simp⟩⟩
    simp only [acquire] at bought
    split at bought
    · split at bought
      · cases bought
      · simp only [Option.some.injEq, Prod.mk.injEq] at bought
        obtain ⟨-, rfl⟩ := bought
        simp
    · cases bought
  | sell account slot shares paid proceeds =>
    simp only [make, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at made
    obtain ⟨held, -, after, changes, sold, rfl, rfl⟩ := made
    exact ⟨changes + 0, by simp [run, step, Trade.op, sold], fun j member =>
      ⟨_, rfl, by simp [sum_gained]⟩, fun _ => ⟨_, rfl⟩⟩

/-- **The record is the books' realized gain**, over a history of trades: each
member's record grows by gains that add up to exactly what the history
reports that member realizing. -/
theorem runTrades_recorded (date : Date) :
    ∀ (trades : List (Trade Jurisdiction Account Security)) (b b' : Books Jurisdiction Person Account Security Wrapper)
      (r r' : Register Jurisdiction Person Account Security), runTrades date trades b r = some (b', r') → Recorded b b' r r' (trades.map (Trade.op date))
  | [], b, b', r, r', ran => by
    simp only [runTrades, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact Recorded.of_run r rfl fun _ _ => rfl
  | t :: rest, b, b', r, r', ran => by
    simp only [runTrades, Option.bind_eq_some_iff, Prod.exists] at ran
    obtain ⟨b₁, r₁, made, later⟩ := ran
    exact (make_recorded b b₁ r r₁ date t made).trans (runTrades_recorded date rest b₁ b' r₁ r' later)

end Merrillfront.Books
