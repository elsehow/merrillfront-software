module

public import Merrillfront.Core.Cash.Spec

/-!
# Trading shares for cash in the security's currency

The household has one set of purses. Only those purses can fund purchases,
and only they receive proceeds. A country's books put the same value on
both sides of a trade, translating once at the day's quotes. Its gain is on
the asset given up: currency on a purchase and shares on a sale.

The owners giving up the asset receive the other in proportion to what
each gave. This matters when cash moved into a joint account remained its
original owner's. As for an exchange, division is in whole units.
-/

@[expose] public section

namespace Merrillfront

/-- Cash books and lots, with the share records agreeing on each owner's
shares. The view of the lots used by the share operations has no cash. -/
structure TradeBooks {Jurisdiction Currency Security : Type}
    (functional : Jurisdiction → Currency) (currency : Security → Currency) (Person Account Wrapper : Type)
    [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [DecidableEq Currency]
    [Fintype Account] [Fintype Currency] where
  funds : CashBooks functional Person Account Wrapper
  lots : Account → List (Option (Block Person Security))
  records : Jurisdiction → Person → Record (Key Account Security)
  agrees : ∀ j member key, (records j member).sharesAt key =
    (Holdings.mk funds.cash.wrapper funds.cash.holding 0 lots).sharesUnder (funds.pools j) member key

namespace TradeBooks

variable {Jurisdiction Currency Security Person Account Wrapper : Type}
  {functional : Jurisdiction → Currency} {currency : Security → Currency}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [DecidableEq Currency]
  [Fintype Account] [Fintype Currency]

/-- Begin with cash alone. -/
def opening (currency : Security → Currency) (funds : CashBooks functional Person Account Wrapper) :
    TradeBooks functional currency Person Account Wrapper where
  funds := funds
  lots := fun _ => []
  records := fun _ _ => Record.empty
  agrees := (Books.opening (Security := Security) funds.cash.wrapper funds.cash.holding 0 funds.pools).agrees

/-- Share operations use the existing books, projecting just the lots. -/
def stock (b : TradeBooks functional currency Person Account Wrapper) :
    Books Jurisdiction Person Account Security Wrapper :=
  ⟨⟨b.funds.cash.wrapper, b.funds.cash.holding, 0, b.lots⟩, b.funds.pools, b.records, b.agrees⟩

/-- Buy in the security's currency, reporting each member's gain on spending
foreign currency. A receipt without payment is not a purchase. -/
def buy (b : TradeBooks functional currency Person Account Wrapper) (account : Account) (security : Security)
    (day : Date) (shares : ℕ) (paid : Money (currency security)) (q : Quotes Currency) :
    Option (TradeBooks functional currency Person Account Wrapper × (Jurisdiction → Person → ℤ)) :=
  if pos : 0 < shares then
    match took : b.funds.cash.take account (currency security) paid.cents with
    | none => none
    | some (cash, payers) =>
      let worth := CashBooks.value functional q paid
      let out := CashBooks.leaveAt functional b.funds.money b.funds.pools b.funds.cash.wrapper account
        (currency security) payers.weightOf
      let funds : CashBooks functional Person Account Wrapper :=
        ⟨cash, b.funds.pools, fun j member => (out j member).1, CashBooks.agrees_take b.funds.agrees _ _ _ _ took⟩
      let block : Block Person Security := ⟨security, day, payers.apportion shares pos⟩
      let cost := fun j member => block.owners.partOf (worth j) member
      let key := b.stock.keyOf account (b.lots account).length security
      some (⟨funds, (b.stock.holdings.addBlock account block).lots,
        Books.enter b.records key block.owners.weightOf cost, by
          intro j member k
          have agree := Books.agrees_enter b.stock.agrees account _ rfl block cost j member k
          obtain ⟨_, _, _, _, _, rfl⟩ := Cash.take_accepted _ _ _ _ _ _ took
          exact agree⟩,
        fun j member => (CashBooks.sold functional (currency security) out payers worth j member).gain)
  else none

/-- Credit proceeds to the owners of the shares sold. A worthless sale
brings no cash into the account. -/
def proceedsTo (b : CashBooks functional Person Account Wrapper) (account : Account) {c : Currency}
    (sellers : Ownership Person) (proceeds : Money c) (q : Quotes Currency) :
    CashBooks functional Person Account Wrapper :=
  if pos : 0 < proceeds.cents then
    let parts := sellers.apportion proceeds.cents pos
    let cost := fun j member => parts.partOf (CashBooks.value functional q proceeds j) member
    ⟨b.cash.put account c parts, b.pools,
      CashBooks.enterAt functional b.money b.pools b.cash.wrapper account c parts.weightOf cost,
      CashBooks.agrees_put b.agrees account c parts cost⟩
  else b

/-- Sell from a specified block, reporting each member's gain on their
shares. Checking the security prevents settlement in the wrong currency. -/
def sell (b : TradeBooks functional currency Person Account Wrapper) (account : Account) (security : Security)
    (slot shares : ℕ) (proceeds : Money (currency security)) (q : Quotes Currency) :
    Option (TradeBooks functional currency Person Account Wrapper × (Jurisdiction → Person → ℤ)) :=
  match took : b.stock.holdings.takeOut account slot shares with
  | none => none
  | some (remaining, sold) =>
    if same : sold.security = security then
      let funds := proceedsTo b.funds account sold.owners proceeds q
      let out := Books.leave b.records (b.stock.keyOf account slot security) sold.owners.weightOf
      some (⟨funds, remaining.lots, fun j member => (out j member).1, by
          intro j member k
          have agree := Books.agrees_leave b.stock.agrees account slot shares sold took j member k
          rw [same] at agree
          obtain ⟨_, _, _, _, _, rfl⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
          unfold funds proceedsTo
          split <;> exact agree⟩,
        fun j member => (sold.owners.partOf (CashBooks.value functional q proceeds j) member : ℤ)
          - (out j member).2)
    else none

theorem buy_isSome (b : TradeBooks functional currency Person Account Wrapper) (account : Account)
    (security : Security) (day : Date) (shares : ℕ) (paid : Money (currency security)) (q : Quotes Currency) :
    (b.buy account security day shares paid q).isSome ↔
      0 < shares ∧ 0 < paid.cents ∧ paid.cents ≤ (b.funds.cash.purse account (currency security)).units := by
  rw [← Cash.take_isSome]
  unfold buy
  split
  · rename_i pos
    split <;> simp [*]
  · simp [*]

theorem sell_isSome (b : TradeBooks functional currency Person Account Wrapper) (account : Account)
    (security : Security) (slot shares : ℕ) (proceeds : Money (currency security)) (q : Quotes Currency) :
    (b.sell account security slot shares proceeds q).isSome ↔ ∃ held, (b.lots account)[slot]? = some (some held)
      ∧ held.security = security ∧ 0 < shares ∧ shares ≤ held.shares := by
  unfold sell
  split
  · rename_i none
    have := (Holdings.takeOut_isSome b.stock.holdings account slot shares).mpr
    simp only [none, Option.isSome_none, Bool.false_eq_true] at this ⊢
    exact ⟨False.elim, fun ⟨h, found, _, pos, enough⟩ => this ⟨h, found, pos, enough⟩⟩
  · rename_i remaining sold took
    obtain ⟨held, pos, found, enough, rfl, _⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
    change (b.lots account)[slot]? = _ at found
    split
    · rename_i same; change held.security = security at same; simp [found, pos, enough, same]
    · rename_i other; change held.security ≠ security at other; simp [found, other]

variable [Fintype Person]

/-- At cost in one country: the currency it measures in, plus each owner's
basis in foreign currencies and in securities. -/
def balance (b : TradeBooks functional currency Person Account Wrapper) (j : Jurisdiction) : ℤ :=
  b.funds.cash.unitsIn (functional j) + ∑ p, ((b.funds.money j p).basis : ℤ) +
    ∑ p, ((b.records j p).basis : ℤ)

section
variable {K : Type} [DecidableEq K]

/-- A purchase of either asset adds its translated cost once. -/
private theorem sum_enter (r : Jurisdiction → Person → Record K) (key : Jurisdiction → K)
    (w : Jurisdiction → ℕ) (owners : Ownership Person) (j : Jurisdiction) :
    ∑ p, ((Books.enter r key owners.weightOf (fun i m => owners.partOf (w i) m) j p).basis : ℤ)
      = ∑ p, ((r j p).basis : ℤ) + (w j : ℤ) := by
  have parts : ∑ p, (owners.partOf (w j) p : ℤ) = w j := by exact_mod_cast owners.sum_partOf _
  rw [← parts, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Books.basis_enter, Nat.cast_add]
  split
  · rfl
  · rw [Ownership.partOf_eq_zero owners (w j) p (by omega)]

/-- A sale of either asset removes the basis and realizes the difference. -/
private theorem sum_leave (r : Jurisdiction → Person → Record K) (key : Jurisdiction → K)
    (w : Jurisdiction → ℕ) (owners : Ownership Person) (j : Jurisdiction)
    (enough : ∀ p, owners.weightOf p ≤ (r j p).sharesAt (key j)) :
    ∑ p, ((Books.leave r key owners.weightOf j p).1.basis : ℤ) + (w j : ℤ) =
      ∑ p, ((r j p).basis : ℤ) +
        ∑ p, ((owners.partOf (w j) p : ℤ) - (Books.leave r key owners.weightOf j p).2) := by
  have parts : ∑ p, (owners.partOf (w j) p : ℤ) = w j := by exact_mod_cast owners.sum_partOf _
  rw [← parts, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have := (Books.leave_spec r key owners.weightOf j p (enough p)).2.1
  omega

end

/-- Buying shares changes the balance only by the currency gain. -/
theorem buy_balances (b after : TradeBooks functional currency Person Account Wrapper) (account : Account)
    (security : Security) (day : Date) (shares : ℕ) (paid : Money (currency security)) (q : Quotes Currency)
    (gains : Jurisdiction → Person → ℤ)
    (accepted : b.buy account security day shares paid q = some (after, gains)) (j : Jurisdiction) :
    after.balance j = b.balance j + ∑ p, gains j p := by
  unfold buy at accepted
  split at accepted
  · rename_i pos
    split at accepted
    · cases accepted
    · rename_i cash payers took
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      have units := Cash.unitsIn_take _ _ _ _ _ _ took (functional j)
      simp only [balance, sum_enter, CashBooks.sold, CashBooks.leaveAt]
      by_cases home : currency security = functional j
      · have converted := CashBooks.value_home (functional := functional) q paid j home
        simp only [home, ne_eq, not_true_eq_false, ite_false, ite_true, converted,
          Change.zero_fields, Finset.sum_const_zero] at units ⊢
        omega
      · have enough := fun p => CashBooks.enough_take b.funds.agrees _ _ _ _ took j p home
        have left := sum_leave b.funds.money
          (fun i => CashKey.of (b.funds.pools i) b.funds.cash.wrapper account (currency security))
          (CashBooks.value functional q paid) payers j enough
        simp only [home, ne_eq, not_false_eq_true, ite_true, ite_false] at units ⊢
        omega
  · cases accepted

/-- Selling shares changes the balance only by the gain on the shares. -/
theorem sell_balances (b after : TradeBooks functional currency Person Account Wrapper) (account : Account)
    (security : Security) (slot shares : ℕ) (proceeds : Money (currency security)) (q : Quotes Currency)
    (gains : Jurisdiction → Person → ℤ)
    (accepted : b.sell account security slot shares proceeds q = some (after, gains)) (j : Jurisdiction) :
    after.balance j = b.balance j + ∑ p, gains j p := by
  unfold sell at accepted
  split at accepted
  · cases accepted
  · rename_i remaining sold took
    split at accepted
    · rename_i same
      simp only [Option.some.injEq, Prod.mk.injEq] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      have enough : ∀ p, sold.owners.weightOf p ≤
          (b.records j p).sharesAt (b.stock.keyOf account slot security j) := by
        intro p
        rw [← same]
        obtain ⟨held, pos, found, fits, rfl, _⟩ := Holdings.takeOut_accepted _ _ _ _ _ _ took
        exact (Ownership.partOf_le held.owners shares fits p).trans (b.stock.block_le account slot held found j p)
      have left := sum_leave b.records (b.stock.keyOf account slot security)
        (CashBooks.value functional q proceeds) sold.owners j enough
      simp only [balance, proceedsTo]
      split
      · simp only [Cash.unitsIn_put, Ownership.total_apportion, CashBooks.enterAt]
        by_cases home : currency security = functional j
        · have converted := CashBooks.value_home (functional := functional) q proceeds j home
          simp only [home, ne_eq, not_true_eq_false, ite_false, ite_true]
          omega
        · simp only [home, ne_eq, not_false_eq_true, ite_true, ite_false, sum_enter]
          omega
      · have := CashBooks.value_zero (functional := functional) q proceeds j (by omega)
        omega
    · cases accepted

omit [Fintype Person] in
private theorem keys_preserved (b after : CashBooks functional Person Account Wrapper)
    (op : CashOp Jurisdiction Person Account Currency) (changes : Jurisdiction → Person → Change)
    (ok : b.step op = some (after, changes)) :
    after.pools = b.pools ∧ after.cash.wrapper = b.cash.wrapper := by
  cases op with
  | deposit =>
    simp only [CashBooks.step, Option.some.injEq] at ok
    unfold CashBooks.deposit at ok
    split at ok
    · rename_i pos; cases ok; simp [Cash.deposit, pos, Cash.put]
    · cases ok; exact ⟨rfl, rfl⟩
  | withdraw =>
    simp only [CashBooks.step, CashBooks.withdraw] at ok
    split at ok
    · cases ok
    · rename_i took; cases ok; exact ⟨rfl, Cash.wrapper_take _ _ _ _ _ _ took⟩
  | transfer =>
    simp only [CashBooks.step, CashBooks.transfer] at ok
    split at ok
    · cases ok
    · rename_i moved
      obtain ⟨mid, took, rfl⟩ := Cash.transfer_accepted _ _ _ _ _ _ _ moved
      cases ok
      exact ⟨rfl, Cash.wrapper_take _ mid _ _ _ _ took⟩
  | exchange =>
    simp only [CashBooks.step, CashBooks.exchange] at ok
    split at ok
    · cases ok
    · rename_i swapped
      obtain ⟨_, mid, took, _, rfl⟩ := Cash.exchange_accepted _ _ _ _ _ _ _ _ _ _ swapped
      cases ok
      exact ⟨rfl, Cash.wrapper_take _ mid _ _ _ _ took⟩
  | pass =>
    simp only [CashBooks.step, CashBooks.pass] at ok
    split at ok
    · rename_i found; cases ok; simp [Cash.pass, found]
    · cases ok; exact ⟨rfl, rfl⟩

/-- Cash operations between trades keep the shares and their records intact. -/
def cashStep (b : TradeBooks functional currency Person Account Wrapper)
    (op : CashOp Jurisdiction Person Account Currency) :
    Option (TradeBooks functional currency Person Account Wrapper × (Jurisdiction → Person → Change)) :=
  match ok : b.funds.step op with
  | none => none
  | some (funds, changes) =>
    some (⟨funds, b.lots, b.records, by
      obtain ⟨pools, wrapper⟩ := keys_preserved _ _ _ _ ok
      intro j member key
      rw [pools, wrapper]
      exact b.agrees j member key⟩, changes)

theorem cashStep_balances [DecidableEq Jurisdiction]
    (b after : TradeBooks functional currency Person Account Wrapper)
    (op : CashOp Jurisdiction Person Account Currency) (changes : Jurisdiction → Person → Change)
    (accepted : b.cashStep op = some (after, changes)) (j : Jurisdiction) :
    after.balance j = b.balance j + op.deposited functional j - op.withdrawn functional j +
      Books.realized changes j := by
  unfold cashStep at accepted
  split at accepted
  · cases accepted
  · rename_i ok
    cases accepted
    have := CashBooks.step_balances _ _ _ _ ok j
    simp only [balance]
    omega

end TradeBooks
end Merrillfront
