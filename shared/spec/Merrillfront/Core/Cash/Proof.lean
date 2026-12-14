module

public import Merrillfront.Core.Cash.Spec
public import Merrillfront.Core.Books.Proof.Owners

/-!
# The Rust debit of a foreign currency record

The caller selects the country's key for one owner's currency and the number
of cents they give up. The Rust operation computes exactly the remaining
units, remaining basis and cost taken by `Record.take`, the operation
underlying `CashBooks.leaveAt`. It also refuses the same debits.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.RustBooks

/-- Each debit agrees with the selected entry's transition, including
an empty entry, a partial debit with rounding, and a full withdrawal. -/
theorem foreign_debit_spec {Account Currency : Type} [DecidableEq Account] [DecidableEq Currency]
    (units basis spend : U64) (r : Record (CashKey Account Currency)) (k : CashKey Account Currency)
    (count : units.val = r.sharesAt k) (cost : basis.val = basisIn (r.get k)) :
    books.foreign_debit units basis spend ⦃ result =>
      result.map (fun (u, b, d) => (u.val, b.val, d.val)) =
        (r.take k spend.val).map (fun (after, taken) => (after.sharesAt k, basisIn (after.get k), taken)) ⦄ := by
  unfold books.foreign_debit
  by_cases pos : 0 < spend.val
  · have yes : 0#u64 < spend := by scalar_tac
    simp only [yes, ↓reduceIte]
    by_cases enough : spend.val ≤ units.val
    · have fits : spend ≤ units := by scalar_tac
      simp only [fits, ↓reduceIte]
      step with portion_spec basis spend units (by omega) enough as ⟨debit, eq⟩
      cases found : r.get k with
      | none =>
        simp [Record.sharesAt, found, sharesIn] at count
        omega
      | some held =>
        simp only [Record.sharesAt, found, sharesIn, basisIn, Option.elim_some] at count cost
        have taken : debit.val = held.basisOf spend.val := by rw [eq, cost, count, Lot.basisOf]
        have le : spend.val ≤ held.shares := by omega
        have safe : debit.val ≤ basis.val := by rw [taken, cost]; exact held.basisOf_le _ le
        step as ⟨u, units_eq⟩
        step as ⟨b, basis_eq⟩
        have := held.shares_less spend.val le
        have := held.basis_less spend.val le
        simp [Record.take, found, pos, le, Record.sharesAt, Record.get_set]
        omega
    · have no : ¬ spend ≤ units := by scalar_tac
      have refused : r.take k spend.val = none := by
        cases h : r.take k spend.val with
        | none => rfl
        | some pair =>
          have := (Record.take_isSome r k spend.val).mp (by simp [h])
          omega
      simp [no, refused]
  · have no : ¬ 0#u64 < spend := by scalar_tac
    simp [no, Record.take, pos]
    cases r.get k <;> simp


/-- The quote boundary retains the entire fraction and rounds proceeds down
before checking whether the resulting cents fit. -/
theorem exchange_proceeds_spec (sold numerator denominator : U64) :
    books.exchange_proceeds sold numerator denominator ⦃ r =>
      r.map (·.val) = (if 0 < numerator.val ∧ 0 < denominator.val ∧
          sold.val * numerator.val / denominator.val ≤ U64.max then
        some (sold.val * numerator.val / denominator.val) else none) ⦄ := by
  unfold books.exchange_proceeds
  split
  · rename_i zero; simp [zero]
  · rename_i n
    have np : 0 < numerator.val := by scalar_tac
    split
    · rename_i zero; simp [zero]
    · rename_i d
      have dp : 0 < denominator.val := by scalar_tac
      step with UScalar.cast_inBounds_spec .U128 sold (by scalar_tac) as ⟨a, a_eq⟩
      step with UScalar.cast_inBounds_spec .U128 numerator (by scalar_tac) as ⟨b, b_eq⟩
      have : a.val * b.val ≤ U128.max := by
        rw [a_eq, b_eq]
        exact (Nat.mul_le_mul (show sold.val ≤ U64.max by scalar_tac)
          (show numerator.val ≤ U64.max by scalar_tac)).trans (by simp [U64.max_eq, U128.max_eq])
      step as ⟨product, product_eq⟩
      step with UScalar.cast_inBounds_spec .U128 denominator (by scalar_tac) as ⟨divisor, divisor_eq⟩
      have : divisor.val ≠ 0 := by omega
      step as ⟨proceeds, proceeds_eq⟩
      have max64 : (core.num.U64.MAX).val = U64.max := by
        change (U64.ofNatCore U64.rMax _).val = U64.max
        simp [U64.max_eq, U64.rMax]
      step with UScalar.cast_inBounds_spec .U128 core.num.U64.MAX (by rw [max64]; scalar_tac) as ⟨cap, cap_eq⟩
      have cap' : cap.val = U64.max := cap_eq.trans max64
      have quot : proceeds.val = sold.val * numerator.val / denominator.val := by
        rw [proceeds_eq, product_eq, a_eq, b_eq, divisor_eq]
      split
      · have : U64.max < sold.val * numerator.val / denominator.val := by scalar_tac
        simp [not_le.mpr this]
      · have fits : proceeds.val ≤ U64.max := by scalar_tac
        step with UScalar.cast_inBounds_spec .U64 proceeds (by scalar_tac) as ⟨whole, whole_eq⟩
        simp [np, dp, ← quot, fits, whole_eq]

/-- A purse's units, the units under its country's key, and the basis there. -/
abbrev CurrencyPositionView := ℕ × ℕ × ℕ

/-- The two updated positions, basis removed, and signed gain. -/
abbrev CurrencyExchangeView := CurrencyPositionView × CurrencyPositionView × ℕ × ℤ

def currencyExchangeView (x : books.CurrencyExchange) : CurrencyExchangeView :=
  ((x.source.balance.val, x.source.units.val, x.source.basis.val),
    (x.target.balance.val, x.target.units.val, x.target.basis.val), x.basis_sold.val, x.gain.val)

/-- The cents exchange applies a take to the source key, with the sale also
bounded by the source purse, and adds the proceeds to the target key at the
amount paid. The inputs are selected records of the same owner. -/
def currencySettlement {Key : Type} [DecidableEq Key] (source target : Record Key) (fromKey toKey : Key)
    (fromBalance toBalance : ℕ) (sameOwner : Bool) (sold bought : ℕ) : Option CurrencyExchangeView :=
  if sameOwner ∧ sold ≤ fromBalance ∧ 0 < bought ∧ toBalance + bought ≤ U64.max ∧
      target.sharesAt toKey + bought ≤ U64.max ∧ basisIn (target.get toKey) + sold ≤ U64.max then
    (source.take fromKey sold).map fun (after, cost) =>
      ((fromBalance - sold, after.sharesAt fromKey, basisIn (after.get fromKey)),
        (toBalance + bought, target.sharesAt toKey + bought, basisIn (target.get toKey) + sold),
        cost, (bought : ℤ) - cost)
  else none

theorem exchange_currency_spec {Account Currency : Type} [DecidableEq Account] [DecidableEq Currency]
    (fromPos toPos : books.CurrencyPosition) (sameOwner : Bool) (sold bought : U64)
    (source target : Record (CashKey Account Currency)) (fromKey toKey : CashKey Account Currency)
    (fromUnits : fromPos.units.val = source.sharesAt fromKey)
    (fromCost : fromPos.basis.val = basisIn (source.get fromKey))
    (toUnits : toPos.units.val = target.sharesAt toKey)
    (toCost : toPos.basis.val = basisIn (target.get toKey)) :
    books.exchange_currency fromPos toPos sameOwner sold bought ⦃ result =>
      result.map currencyExchangeView = currencySettlement source target fromKey toKey
        fromPos.balance.val toPos.balance.val sameOwner sold.val bought.val ⦄ := by
  unfold books.exchange_currency currencySettlement
  cases sameOwner
  · simp
  · simp only [true_and, ↓reduceIte]
    split
    · have : ¬ sold.val ≤ fromPos.balance.val := by scalar_tac
      simp [this]
    · have enough : sold.val ≤ fromPos.balance.val := by scalar_tac
      split
      · rename_i zero; simp [zero]
      · have pos : 0 < bought.val := by scalar_tac
        simp only [enough, pos, true_and]
        step with foreign_debit_spec _ _ _ source fromKey fromUnits fromCost as ⟨debit, matched⟩
        cases take : source.take fromKey sold.val with
        | none => cases debit <;> simp_all
        | some pair =>
          obtain ⟨after, cost⟩ := pair
          cases debit with
          | none => simp [take] at matched
          | some amounts =>
            obtain ⟨remaining, basis, removed⟩ := amounts
            simp only [take, Option.map_some, Option.some.injEq, Prod.mk.injEq] at matched
            obtain ⟨remaining_eq, basis_eq, removed_eq⟩ := matched
            simp only [lift]
            generalize hBal : U64.checked_add toPos.balance bought = newBalance
            generalize hUnits : U64.checked_add toPos.units bought = newUnits
            generalize hCost : U64.checked_add toPos.basis sold = newCost
            have bal := U64.checked_add_bv_spec toPos.balance bought
            have units := U64.checked_add_bv_spec toPos.units bought
            have basis' := U64.checked_add_bv_spec toPos.basis sold
            rw [hBal] at bal
            rw [hUnits, toUnits] at units
            rw [hCost, toCost] at basis'
            cases newBalance with
            | none => simp [not_le.mpr bal]
            | some newBalance =>
              cases newUnits with
              | none => simp [not_le.mpr units]
              | some newUnits =>
                cases newCost with
                | none => simp [not_le.mpr basis']
                | some newCost =>
                  simp only [bal.1, units.1, basis'.1, and_self, ↓reduceIte, Option.map_some]
                  step as ⟨balance, balance_eq⟩
                  have value_eq : (UScalar.hcast .I128 bought).val = (bought.val : ℤ) := by
                    simpa [lift] using UScalar.hcast_inBounds_spec .I128 bought (by scalar_tac)
                  have cost_eq : (UScalar.hcast .I128 removed).val = (removed.val : ℤ) := by
                    simpa [lift] using UScalar.hcast_inBounds_spec .I128 removed (by scalar_tac)
                  step as ⟨gain, gain_eq⟩
                  simp [currencyExchangeView, balance_eq, remaining_eq, basis_eq, removed_eq,
                    bal.2.1, units.2.1, basis'.2.1, gain_eq, value_eq, cost_eq]


section CashBooks

variable {J Person Account Currency Wrapper : Type} [Fintype Person] [Fintype Account] [Fintype Currency]
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Currency]
  {functional : J → Currency}

private theorem partOf_only (held : Ownership Person) (member : Person)
    (sole : ∀ other ≠ member, held.weightOf other = 0) (amount : ℕ) : held.partOf amount member = amount := by
  have total : ∑ other, held.partOf amount other = held.partOf amount member :=
    Finset.sum_eq_single member (fun other _ ne => held.partOf_eq_zero amount other (sole other ne)) (fun notMem =>
      False.elim (notMem (Finset.mem_univ _)))
  exact total.symm.trans (held.sum_partOf amount)

omit [Fintype Person] in
private theorem apportion_only (held : Ownership Person) (member : Person)
    (sole : ∀ other ≠ member, held.weightOf other = 0) (amount : ℕ) (pos : 0 < amount) :
    ∀ other ≠ member, (held.apportion amount pos).weightOf other = 0 := by
  intro other ne
  rw [Ownership.weightOf_apportion]
  exact held.partOf_eq_zero amount other (sole other ne)

/-- The selected cash purse and foreign-currency entry. The entry may be an
account key or a pool that includes the owner's other accounts. -/
def cashPosition (b : CashBooks functional Person Account Wrapper) (account : Account) (c : Currency)
    (j : J) (member : Person) : CurrencyPositionView :=
  let key := CashKey.of (b.pools j) b.cash.wrapper account c
  ((b.cash.purse account c).units, (b.money j member).sharesAt key, basisIn ((b.money j member).get key))

private theorem basisIn_put_here {Key : Type} [DecidableEq Key] (r : Record Key) (key : Key) (lot : Lot) :
    basisIn ((r.put key lot).get key) = basisIn (r.get key) + lot.basis := by
  simp only [Record.put, Record.get_set]
  cases r.get key <;> simp [basisIn, Lot.add]

/-- The same-owner settlement is exactly the two-purse exchange on the cash
books, viewed in the two native currencies. The finite-width guard concerns
only what can be posted to the receiving position. -/
theorem currencySettlement_cashBooks (b : CashBooks functional Person Account Wrapper)
    (source target : Account) (c d : Currency) (seller buyer : J) (member : Person)
    (saleHome : functional seller = d) (buyHome : functional buyer = c) (distinct : c ≠ d)
    (sole : ∀ held, b.cash.purse source c = some held → ∀ other ≠ member, held.weightOf other = 0)
    (paid : Money c) (rate : Quote c d) (q : Quotes Currency) :
    let sourceKey := CashKey.of (b.pools seller) b.cash.wrapper source c
    let targetKey := CashKey.of (b.pools buyer) b.cash.wrapper target d
    let fromBalance := (b.cash.purse source c).units
    let toBalance := (b.cash.purse target d).units
    let proceeds := (rate.proceeds paid).cents
    currencySettlement (b.money seller member) (b.money buyer member) sourceKey targetKey
        fromBalance toBalance true paid.cents proceeds =
      if toBalance + proceeds ≤ U64.max ∧ (b.money buyer member).sharesAt targetKey + proceeds ≤ U64.max ∧
          basisIn ((b.money buyer member).get targetKey) + paid.cents ≤ U64.max then
        (b.exchange source target c d paid rate q).map fun (after, changes) =>
          (cashPosition after source c seller member, cashPosition after target d buyer member,
            ((changes seller member).left - (changes seller member).gain : ℤ).toNat, (changes seller member).gain)
      else none := by
  dsimp only
  rw [currencySettlement]
  simp only [true_and]
  let proceeds := (rate.proceeds paid).cents
  let sourceKey := CashKey.of (b.pools seller) b.cash.wrapper source c
  let targetKey := CashKey.of (b.pools buyer) b.cash.wrapper target d
  by_cases fits : (b.cash.purse target d).units + proceeds ≤ U64.max ∧
      (b.money buyer member).sharesAt targetKey + proceeds ≤ U64.max ∧
      basisIn ((b.money buyer member).get targetKey) + paid.cents ≤ U64.max
  · dsimp [proceeds, targetKey] at fits
    simp only [fits.1, fits.2.1, fits.2.2, and_true, ↓reduceIte]
    by_cases input : paid.cents ≤ (b.cash.purse source c).units ∧ 0 < (rate.proceeds paid).cents
    · simp only [input.1, input.2, and_self, ↓reduceIte]
      unfold CashBooks.exchange
      split
      · rename_i swapped
        have refused : ¬ (b.cash.exchange source target c d paid rate).isSome := by simp [swapped]
        rw [Cash.exchange_isSome] at refused
        have zero : paid.cents = 0 := by
          by_contra nonzero
          exact refused ⟨distinct, input.2, by omega, input.1⟩
        simp [zero, Record.take]
        cases (b.money seller member).get (CashKey.of (b.pools seller) b.cash.wrapper source c) <;> simp
      · rename_i after taken got swapped
        obtain ⟨ok, mid, took, rfl, rfl⟩ := b.cash.exchange_accepted after source target c d paid rate taken got swapped
        obtain ⟨held, paidPos, found, heldEnough, rfl, rfl⟩ := b.cash.take_accepted mid source c paid.cents taken took
        let taken := held.apportion paid.cents paidPos
        let got := taken.apportion proceeds ok.2
        have soleTaken := apportion_only held member (sole held found) paid.cents paidPos
        have soleGot := apportion_only taken member soleTaken proceeds ok.2
        have takenEq : taken.weightOf member = paid.cents := by
          rw [Ownership.weightOf_apportion, partOf_only held member (sole held found)]
        have gotEq : got.weightOf member = proceeds := by
          rw [Ownership.weightOf_apportion, partOf_only taken member soleTaken]
        have foreignSale : c ≠ functional seller := saleHome.symm ▸ distinct
        have foreignBuy : d ≠ functional buyer := buyHome.symm ▸ distinct.symm
        have recordEnough := CashBooks.enough_take b.agrees source c paid.cents taken took seller member foreignSale
        rw [takenEq] at recordEnough
        have takeSome := (Record.take_isSome (b.money seller member) sourceKey paid.cents).mpr ⟨paidPos, recordEnough⟩
        cases left : (b.money seller member).take sourceKey paid.cents with
        | none => simp [left] at takeSome
        | some leftResult =>
          obtain ⟨sourceRecord, cost⟩ := leftResult
          have saleWorth : CashBooks.worth functional q paid (rate.proceeds paid) seller = proceeds := by
            simp [CashBooks.worth, saleHome, proceeds]
          have buyWorth : CashBooks.worth functional q paid (rate.proceeds paid) buyer = paid.cents := by
            simp [CashBooks.worth, buyHome, distinct.symm,
              CashBooks.value_home (functional := functional) q paid buyer buyHome.symm]
          simp only [Option.map_some, cashPosition, Option.some.injEq]
          have sourceBalance :
              (((b.cash.set source c (held.less paid.cents)).put target d got).purse source c).units =
                (b.cash.purse source c).units - paid.cents := by
            have ne : ¬ (source = target ∧ c = d) := fun h => distinct h.2
            simp only [Cash.put, Cash.purse_set, ne, ↓reduceIte, and_self, found, Purse.units, Option.elim_some]
            have := held.total_less paid.cents heldEnough
            change (held.less paid.cents).elim 0 Ownership.total + paid.cents = held.total at this
            omega
          have targetBalance :
              (((b.cash.set source c (held.less paid.cents)).put target d got).purse target d).units =
                  (b.cash.purse target d).units + proceeds := by
            have ne : ¬ (target = source ∧ d = c) := fun h => distinct h.2.symm
            simp only [Cash.put, Cash.purse_set, ne, ↓reduceIte, and_self]
            exact ((b.cash.purse target d).total_add got).trans (by rw [Ownership.total_apportion])
          rw [sourceBalance, targetBalance]
          have left' : (b.money seller member).take
              (CashKey.of (b.pools seller) b.cash.wrapper source c) paid.cents = some (sourceRecord, cost) := left
          have saleCount : (held.apportion paid.cents paidPos).weightOf member = paid.cents := takenEq
          have buyCount : ((held.apportion paid.cents paidPos).apportion (rate.proceeds paid).cents ok.2).weightOf member
              = proceeds := gotEq
          have salePart : (held.apportion paid.cents paidPos).partOf proceeds member = proceeds :=
            partOf_only taken member soleTaken _
          have buyPart : ((held.apportion paid.cents paidPos).apportion (rate.proceeds paid).cents ok.2).partOf
              paid.cents member = paid.cents := partOf_only got member soleGot _
          simp [Cash.put, Cash.wrapper_set, CashBooks.enterAt, CashBooks.leaveAt, Books.leave, Books.enter, saleCount, buyCount,
            salePart, buyPart, left', saleWorth, buyWorth, CashBooks.sold, CashBooks.bought,
            saleHome, buyHome, distinct, distinct.symm, ok.2, basisIn_put_here, Record.sharesAt_put, proceeds]
    · rw [ite_eq_right input]
      unfold CashBooks.exchange
      split
      · rfl
      · rename_i swapped
        have accepted := (b.cash.exchange_isSome source target c d paid rate).mp (by simp [swapped])
        exact False.elim (input ⟨accepted.2.2.2, accepted.2.1⟩)
  · dsimp [proceeds, targetKey] at fits
    rw [ite_eq_right fits, ite_eq_right (fun accepted => fits accepted.2.2)]


/-- The production sequence for representable quotes and positions: quote,
then atomically settle. The source and destination carry opposite native
currencies, and the admission check has identified the same sole owner. -/
theorem quoted_exchange_cashBooks (b : CashBooks functional Person Account Wrapper)
    (source target : Account) (c d : Currency) (seller buyer : J) (member : Person)
    (saleHome : functional seller = d) (buyHome : functional buyer = c) (distinct : c ≠ d)
    (sole : ∀ held, b.cash.purse source c = some held → ∀ other ≠ member, held.weightOf other = 0)
    (fromPos toPos : books.CurrencyPosition) (sold numerator denominator : U64)
    (numPos : 0 < numerator.val) (denPos : 0 < denominator.val) (q : Quotes Currency)
    (fromView : (fromPos.balance.val, fromPos.units.val, fromPos.basis.val) = cashPosition b source c seller member)
    (toView : (toPos.balance.val, toPos.units.val, toPos.basis.val) = cashPosition b target d buyer member) :
    let rate : Quote c d := ⟨numerator.val, denominator.val, numPos, denPos⟩
    let paid : Money c := ⟨sold.val⟩
    let proceeds := (rate.proceeds paid).cents
    let key := CashKey.of (b.pools buyer) b.cash.wrapper target d
    ((do
      let converted ← books.exchange_proceeds sold numerator denominator
      match converted with
      | none => Result.ok none
      | some bought => books.exchange_currency fromPos toPos true sold bought) :
      Result (Option books.CurrencyExchange)) ⦃ r =>
      r.map currencyExchangeView =
        if (b.cash.purse target d).units + proceeds ≤ U64.max ∧
            (b.money buyer member).sharesAt key + proceeds ≤ U64.max ∧
            basisIn ((b.money buyer member).get key) + paid.cents ≤ U64.max then
          (b.exchange source target c d paid rate q).map fun (after, changes) =>
            (cashPosition after source c seller member, cashPosition after target d buyer member,
              ((changes seller member).left - (changes seller member).gain : ℤ).toNat, (changes seller member).gain)
        else none ⦄ := by
  dsimp only
  step with exchange_proceeds_spec sold numerator denominator as ⟨converted, rounded⟩
  simp only [numPos, denPos, true_and] at rounded
  cases converted with
  | none =>
    have wide : U64.max < sold.val * numerator.val / denominator.val := by
      by_contra notWide
      have fits : sold.val * numerator.val / denominator.val ≤ U64.max := by omega
      simp [fits] at rounded
    have no : ¬ (b.cash.purse target d).units + sold.val * numerator.val / denominator.val ≤ U64.max := by omega
    simp [Quote.proceeds, no]
  | some bought =>
    have amount : bought.val = sold.val * numerator.val / denominator.val := by
      split at rounded <;> simp_all
    simp only [cashPosition, Prod.mk.injEq] at fromView toView
    step with exchange_currency_spec fromPos toPos true sold bought (b.money seller member) (b.money buyer member)
      _ _ fromView.2.1 fromView.2.2 toView.2.1 toView.2.2 as ⟨settled, matched⟩
    rw [matched, fromView.1, toView.1, amount]
    exact currencySettlement_cashBooks b source target c d seller buyer member saleHome buyHome distinct sole
      ⟨sold.val⟩ ⟨numerator.val, denominator.val, numPos, denPos⟩ q

end CashBooks

end Merrillfront.RustBooks
