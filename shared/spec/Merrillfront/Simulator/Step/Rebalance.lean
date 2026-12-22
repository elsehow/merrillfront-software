module

public import Merrillfront.Simulator.Step.Parts

/-!
# An all-or-nothing rebalance

Use the step's dated trades on both sides of the cash transfers. Sales
supply cash, transfers route it, the basket pays one fee, and the rest
can fund purchases. Each leg runs on the books left by the preceding leg.
A refusal returns no successor, including when part of the fee is unpaid.

The policy names permitted lots, securities and cash routes. The monthly step permits ordinary cash transfers and
qualifying direct rollovers. A change of owner, contribution to a plan
or withdrawal from a plan has its own tax consequences and belongs outside
this basket. An order's charge, what its fill costs against the price (the
broker's commission and the spread), is part of its trade: a sale is paid
what the broker pays, a purchase costs it too. The fee here is a cash
expense: only the part of a sale's charge more than its order is worth.
The step pays it from the taxable account, where the orders are placed
(`Action.feeFrom`), not as spending in the funding order.
-/

@[expose] public section

namespace Merrillfront

structure Rebalance (Account Security : Type) where
  date : Date
  sells : List (Sell Account)
  transfers : List (CashMove Account)
  buys : List (Buy Account Security)
  fee : ℕ
  funding : FundingOrder Account
  /-- The charge on each order of the sells, those of one security from one account: the
  broker's commission and the spread. -/
  charges : Account → Security → ℕ := fun _ _ => 0

def Rebalance.allowed {Account Security : Type} (basket : Rebalance Account Security)
    (policy : Permissions Account Security) : Bool :=
  basket.sells.all (fun s => policy.sell s.account s.slot) &&
  basket.transfers.all (fun t => policy.transfer t.source t.target) &&
  basket.buys.all (fun b => policy.buy b.account b.security)

namespace Household

variable {Jurisdiction Person Account Security Wrapper Status Item Carry : Type} {Rates : Jurisdiction → Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]
  {year : TaxYear}

def routes (moves : List (CashMove Account)) : List (Books.Op Jurisdiction Person Account Security) :=
  moves.map fun t => .transfer t.source t.target t.amount

private theorem routes_moved (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (b : Books Jurisdiction Person Account Security Wrapper) (changes : Jurisdiction → Person → Change)
    (moves : List (CashMove Account)) (ran : h.books.run (routes moves) = some (b, changes)) :
    Moved h { h with books := b } (routes moves) 0 0 := by
  induction moves generalizing h changes with
  | nil =>
    simp [routes, Books.run] at ran
    rw [← ran.1]
    exact Moved.refl h
  | cons t moves ih =>
    simp only [routes, List.map_cons, Books.run, Books.step, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at ran
    obtain ⟨_, _, ⟨mid, transferred, rfl, rfl⟩, _, later, rest, rfl, rfl⟩ := ran
    have first : Moved h { h with books := mid } [.transfer t.source t.target t.amount] 0 0 := by
      have ran : h.books.run [.transfer t.source t.target t.amount] = some (mid, 0) := by
        simp [Books.run, Books.step, transferred]; rfl
      exact ⟨Books.Recorded.of_run h.register ran (fun _ _ => rfl), by simp [Books.Op.acquires],
        rfl, rfl, rfl⟩
    exact first.trans (ih { h with books := mid } later rest)

variable [FinEnum Jurisdiction]
  (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
  (law : Laws Jurisdiction Person Wrapper Status Rates year)
  (identical : Jurisdiction → Security → Security → Bool)
  (month : Month) (quote : Date → Security → ℕ) (policy : Permissions Account Security)
  (basket : Rebalance Account Security) (exchange : Date → Jurisdiction → ℕ → ℕ)

/-- Run a candidate on a copy of the opening. The successful result carries
the register and the complete history, including any matched losses. -/
def rebalance :
    Option (Household Jurisdiction Person Account Security Wrapper Status Item Carry ×
      List (Books.Op Jurisdiction Person Account Security)) :=
  if basket.date.toMonth ≠ month ∨ basket.allowed policy = false then none else do
    let price := quote basket.date
    let (sold, sales) ← h.trade law identical basket.date price exchange basket.sells basket.charges []
    let cash : List (Books.Op Jurisdiction Person Account Security) := routes basket.transfers
    let (books, _) ← sold.books.run cash
    let (paid, charges, left) := ({ sold with books }).spend basket.funding basket.fee
    if left ≠ 0 then none else do
      let (after, purchases) ← paid.trade law identical basket.date price exchange [] (fun _ _ => 0) basket.buys
      return (after, sales ++ cash ++ charges ++ purchases)

/-- A basket is feasible if its dated sales, transfers and buys are
permitted, the books accept them in order and the full fee can be paid.
The trades use the step's quotes and the household's forbidden list. -/
def Feasible : Prop :=
  basket.date.toMonth = month ∧ basket.allowed policy = true ∧
  ∃ sold sales, h.trade law identical basket.date (quote basket.date) exchange basket.sells basket.charges [] = some (sold, sales) ∧
  ∃ books changes, sold.books.run (routes basket.transfers) = some (books, changes) ∧
    let spent := ({ sold with books }).spend basket.funding basket.fee
    spent.2.2 = 0 ∧ (spent.1.trade law identical basket.date (quote basket.date) exchange [] (fun _ _ => 0) basket.buys).isSome

theorem rebalance_iff :
    (h.rebalance law identical month quote policy basket exchange).isSome ↔
      h.Feasible law identical month quote policy basket exchange := by
  by_cases date : basket.date.toMonth = month
  · cases allowed : basket.allowed policy <;>
      simp [rebalance, Feasible, date, allowed, Option.isSome_iff_exists, bind,
        Option.bind_eq_some_iff, Prod.exists]
    exact ⟨fun ⟨after, sold, sales, ok, books, ran, paid, buys, bought⟩ =>
        ⟨sold, ⟨sales, ok⟩, books, ran, paid, after, buys, bought⟩,
      fun ⟨sold, ⟨sales, ok⟩, books, ran, paid, after, buys, bought⟩ =>
        ⟨after, sold, sales, ok, books, ran, paid, buys, bought⟩⟩
  · simp [rebalance, Feasible, date]

/-- The books accept the entire history, every member's realized amounts
reconcile, no forbidden security is acquired, and exactly the fee leaves
the household. -/
theorem rebalance_moved (after : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (ops : List (Books.Op Jurisdiction Person Account Security))
    (ok : h.rebalance law identical month quote policy basket exchange = some (after, ops)) :
    basket.date.toMonth = month ∧ basket.allowed policy = true ∧ Moved h after ops 0 basket.fee ∧
      after.facts = h.facts ∧ after.heirs = h.heirs ∧
      after.books.holdings.holding = h.books.holdings.holding := by
  unfold rebalance at ok
  split at ok
  · contradiction
  rename_i permitted
  simp at permitted
  refine ⟨permitted.1, permitted.2, ?_⟩
  simp only [bind, Option.bind_eq_some_iff, Prod.exists] at ok
  obtain ⟨sold, sales, sale, books, changes, ran, ok⟩ := ok
  split at ok
  · contradiction
  rename_i full
  simp only [not_not] at full
  simp only [Option.bind_eq_some_iff, Prod.exists] at ok
  obtain ⟨bought, purchases, purchase, ok⟩ := ok
  cases ok
  obtain ⟨first, f₁, e₁, h₁⟩ := h.trade_moved sold law identical _ _ _ _ _ _ sales sale
  have middle := routes_moved sold books changes basket.transfers ran
  obtain ⟨paid, _, f₂, e₂, h₂⟩ := ({ sold with books }).spend_moved basket.funding basket.fee
  obtain ⟨last, f₃, e₃, h₃⟩ := trade_moved _ after law identical _ _ _ _ _ _ purchases purchase
  have holding := Books.holding_run _ _ _ _ ran (by
    intro op mem
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp mem
    simp)
  refine ⟨?_, f₃.trans (f₂.trans f₁), e₃.trans (e₂.trans e₁), h₃.trans (h₂.trans (holding.trans h₁))⟩
  simpa [full] using (((first.trans middle).trans paid).trans last)

/-- The same persons must own both accounts in the same proportions and
form. A direct rollover also needs affirmative evidence for the plan pair.
Neither permission allows moving money between a plan and ordinary cash. -/
def routeAllowed (plans : Plans Jurisdiction Wrapper) (s t : Account) : Bool :=
  decide (h.books.holdings.holding s = h.books.holdings.holding t) &&
    ((policy.transfer s t && !h.isPlan plans s && !h.isPlan plans t) ||
     (policy.rollover s t && h.isPlan plans s && h.isPlan plans t))

omit [DecidableEq Jurisdiction] [FinEnum Jurisdiction] in
theorem route_preserves_owner (plans : Plans Jurisdiction Wrapper) (s t : Account)
    (ok : h.routeAllowed policy plans s t) :
    h.books.holdings.holding s = h.books.holdings.holding t ∧
      h.isPlan plans s = h.isPlan plans t := by
  cases hs : h.isPlan plans s <;> cases ht : h.isPlan plans t <;>
    simp [routeAllowed, hs, ht] at ok ⊢ <;> exact ok.1

/-- The fee is paid from the account the action names (`Action.feeFrom`), refused when its cash
does not cover the fee; the fee can draw only on an ordinary account, so one named that is a plan pays
nothing and the basket is refused when there is a fee. A qualifying direct
rollover goes straight between plans without a distribution or contribution. -/
def executeBasket {Election : Type} (plans : Plans Jurisdiction Wrapper)
    (a : Action Jurisdiction Account Security Election) (exchange : Date → Jurisdiction → ℕ → ℕ) :=
  h.rebalance law identical month quote
    { policy with transfer := h.routeAllowed policy plans }
    ⟨a.date, a.sells, a.transfers, a.buys, a.fee, h.funding plans (.only a.feeFrom), a.charges⟩ exchange

end Household
end Merrillfront
