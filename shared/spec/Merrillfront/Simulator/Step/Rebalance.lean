module

public import Merrillfront.Simulator.Step.Parts

/-!
# An all-or-nothing rebalance

Sales supply cash, the basket pays one fee, and the rest can fund
purchases. Each leg runs on the books left by the preceding leg.
A refusal returns no successor, including when part of the fee is unpaid.

A basket is refused, too, when it would leave a country barring the loss of a
sale (`Household.barred`): one of its own sales, by a lot the household held
before it or by one of its purchases; or an earlier sale, by one of its
purchases. So no month realizes a loss a country bars, and no month leaves one
barred later.

An order's charge, what its fill costs against the price (the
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
  buys : List (Buy Account Security)
  fee : ℕ
  funding : FundingOrder Account
  /-- The charge on each order of the sells, those of one security from one account: the
  broker's commission and the spread. -/
  charges : Account → Security → ℕ := fun _ _ => 0

namespace Household

variable {Jurisdiction Person Account Security Wrapper Status Item Carry : Type} {Rates : Jurisdiction → Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account] [DecidableEq Jurisdiction]
  {year : TaxYear}

variable [FinEnum Jurisdiction] [FinEnum Person] [FinEnum Account]
  (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
  (law : Laws Jurisdiction Person Wrapper Status Rates year)
  (identical : Jurisdiction → Security → Security → Bool)
  (month : Month) (quote : Date → Security → ℕ)
  (basket : Rebalance Account Security) (exchange : Date → Jurisdiction → ℕ → ℕ)

/-- Whether some country bars the loss of the sale `s` by an acquisition of
`bought` on `acquired` (`Bars`): a sale at a loss there, in an account it does
not shelter. -/
def bars (s : Books.Sold Jurisdiction Account Security) (bought : Security) (acquired : Date) : Bool :=
  (FinEnum.toList Jurisdiction).any fun j => decide (s.gain j < 0) && !(law j).shelters (h.books.holdings.wrapper s.account) &&
    decide (Bars (law j).replacing (identical j) s.security s.date bought acquired)

/-- **Whether a loss is barred** by a basket of `buys` on `date`, of a
household that held `h`'s lots before it and has sold what `sold` records:
the loss of a sale of the day by a lot held before or by one of the buys, or
the loss of an earlier sale by one of the buys. It does not matter which
member, or which account, sold or acquired. -/
def barred (sold : Person → List (Books.Sold Jurisdiction Account Security)) (date : Date)
    (buys : List (Buy Account Security)) : Bool :=
  (FinEnum.toList Person).any fun m => (sold m).any fun s =>
    (decide (s.date = date) && (FinEnum.toList Account).any fun a => (h.books.holdings.lots a).any fun slot =>
      slot.any fun lot => h.bars law identical s lot.security lot.acquired) ||
    buys.any fun b => h.bars law identical s b.security date

/-- Run a candidate on a copy of the opening. The successful result carries
the register and the complete history. -/
def rebalance :
    Option (Household Jurisdiction Person Account Security Wrapper Status Item Carry ×
      List (Books.Op Jurisdiction Person Account Security)) :=
  if basket.date.toMonth ≠ month then none else do
    let price := quote basket.date
    let (sold, sales) ← h.trade basket.date price exchange basket.sells basket.charges []
    if h.barred law identical sold.register.sold basket.date basket.buys then none else do
    let (paid, charges, left) := sold.spend basket.funding basket.fee
    if left ≠ 0 then none else do
      let (after, purchases) ← paid.trade basket.date price exchange [] (fun _ _ => 0) basket.buys
      return (after, sales ++ charges ++ purchases)

/-- The books accept the entire history, every member's realized amounts
reconcile, no forbidden security is acquired, and exactly the fee leaves
the household. -/
theorem rebalance_moved (after : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
    (ops : List (Books.Op Jurisdiction Person Account Security))
    (ok : h.rebalance law identical month quote basket exchange = some (after, ops)) :
    basket.date.toMonth = month ∧ Moved h after ops 0 basket.fee ∧
      after.facts = h.facts ∧ after.heirs = h.heirs ∧
      after.books.holdings.holding = h.books.holdings.holding := by
  unfold rebalance at ok
  split at ok
  · contradiction
  rename_i dated
  refine ⟨not_not.mp dated, ?_⟩
  simp only [bind, Option.bind_eq_some_iff, Prod.exists] at ok
  obtain ⟨sold, sales, sale, ok⟩ := ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i full
  simp only [not_not] at full
  simp only [Option.bind_eq_some_iff, Prod.exists] at ok
  obtain ⟨bought, purchases, purchase, ok⟩ := ok
  cases ok
  obtain ⟨first, f₁, e₁, h₁⟩ := h.trade_moved sold _ _ _ _ _ _ sales sale
  obtain ⟨paid, _, f₂, e₂, h₂⟩ := sold.spend_moved basket.funding basket.fee
  obtain ⟨last, f₃, e₃, h₃⟩ := trade_moved _ after _ _ _ _ _ _ purchases purchase
  refine ⟨?_, f₃.trans (f₂.trans f₁), e₃.trans (e₂.trans e₁), h₃.trans (h₂.trans h₁)⟩
  simpa [full] using ((first.trans paid).trans last)

/-- The fee is paid from the account the action names (`Action.feeFrom`), refused when its cash
does not cover the fee; the fee can draw only on an ordinary account, so one named that is a plan pays
nothing and the basket is refused when there is a fee. -/
def executeBasket {Election : Type} (plans : Plans Jurisdiction Wrapper)
    (a : Action Jurisdiction Account Security Election) (exchange : Date → Jurisdiction → ℕ → ℕ) :=
  h.rebalance law identical month quote
    ⟨a.date, a.sells, a.buys, a.fee, h.funding plans (.only a.feeFrom), a.charges⟩ exchange

end Household
end Merrillfront
