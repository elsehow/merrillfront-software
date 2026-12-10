module

public import Merrillfront.Ledger.Contract
public import Merrillfront.Extracted.Ledger

/-!
# The Rust ledger meets the specification

`Extracted/Ledger.lean` is the Aeneas translation of `rust/src/lib.rs`: cash
in a `Vec<u64>`, a `Vec<Option<Lot>>` of purchases per account, an account
named by its index.
This file proves that translation correct and packages it as a `LedgerImpl`.

The accounts are `Fin n`: the numbers below `n`.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.VecLedger

variable {n : ℕ}

/-! ## When a Rust ledger stands for a specification ledger -/

/-- An account as a `usize` index. -/
def index (account : Fin n) : Usize := ⟨BitVec.ofNat _ account⟩

/-- A Rust lot's shares and basis, as plain numbers. -/
def meaning (lot : ledger.Lot) : ℕ × ℕ := (lot.shares.val, lot.basis.val)

/-- A specification lot's shares and basis. -/
def amounts (lot : Lot) : ℕ × ℕ := (lot.shares, lot.basis)

/-- Read as plain numbers, account by account and slot by slot, the Rust
ledger's cash and lots are the specification ledger's. -/
def Represents (r : ledger.Ledger) (l : Ledger (Fin n)) : Prop :=
  r.cash.val.map (·.val) = List.ofFn l.cash ∧
  r.lots.val.map (·.val.map (Option.map meaning))
    = List.ofFn fun account => (l.lots account).map (Option.map amounts)

/-- Listing every account's entry after changing one is changing one entry of the list. -/
theorem ofFn_update {α : Type} (f : Fin n → α) (account : Fin n) (new : α) :
    List.ofFn (Function.update f account new) = (List.ofFn f).set account new := by
  apply List.ext_getElem
  · simp
  · intro i _ in_range
    simp only [List.length_set, List.length_ofFn] at in_range
    by_cases same : i = account.val
    · subst same; simp
    · have : (⟨i, in_range⟩ : Fin n) ≠ account := fun eq => same (congrArg Fin.val eq)
      simp [Function.update, this, Ne.symm same]

section
variable {r : ledger.Ledger} {l : Ledger (Fin n)} (rep : Represents r l)
include rep

theorem cash_length : r.cash.val.length = n := by
  simpa using congrArg List.length rep.1

theorem lots_length : r.lots.val.length = n := by
  simpa using congrArg List.length rep.2

/-- An account's index is the account's number. It fits in a `usize` because
the ledger's vectors have an entry per account. -/
theorem index_val (account : Fin n) : (index account).val = account := by
  have := cash_length rep
  have := r.cash.property
  have := account.isLt
  simp only [index, UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  scalar_tac

/-- An account's slot holds its cash. -/
theorem cash_at (account : Fin n) (h : (index account).val < r.cash.val.length) :
    (r.cash.val[(index account).val]).val = l.cash account := by
  have := congrArg (·[account.val]?) rep.1
  simp only [index_val rep]
  simpa [List.getElem?_eq_getElem (index_val rep account ▸ h)] using this

/-- An account's slot holds its lots. -/
theorem lots_at (account : Fin n) (h : (index account).val < r.lots.val.length) :
    (r.lots.val[(index account).val]).val.map (Option.map meaning)
      = (l.lots account).map (Option.map amounts) := by
  have := congrArg (·[account.val]?) rep.2
  simp only [index_val rep]
  simpa [List.getElem?_eq_getElem (index_val rep account ▸ h)] using this

/-- Writing an account's cash slot is updating its cash. -/
theorem set_cash (account : Fin n) (new : U64) :
    Represents { r with cash := r.cash.set (index account) new }
      { l with cash := Function.update l.cash account new.val } := by
  refine ⟨?_, rep.2⟩
  simp [ofFn_update, ← rep.1, index_val rep, List.map_set]

/-- Writing an account's lots slot is updating its lots. -/
theorem set_lots (account : Fin n) (new : alloc.vec.Vec (Option ledger.Lot))
    (spec_new : List (Option Lot))
    (same : new.val.map (Option.map meaning) = spec_new.map (Option.map amounts)) :
    Represents { r with lots := r.lots.set (index account) new }
      { l with lots := Function.update l.lots account spec_new } := by
  refine ⟨rep.1, ?_⟩
  have moved : (fun a => (Function.update l.lots account spec_new a).map (Option.map amounts))
      = Function.update (fun a => (l.lots a).map (Option.map amounts)) account
        (spec_new.map (Option.map amounts)) := by
    funext a
    by_cases same_account : a = account <;> simp [Function.update, same_account]
  simp [moved, ofFn_update, ← rep.2, index_val rep, List.map_set, same]
end

/-- No account holds more cash than the household's total. -/
theorem le_totalCash (l : Ledger (Fin n)) (account : Fin n) : l.cash account ≤ l.totalCash :=
  Finset.single_le_sum (f := l.cash) (fun _ _ => Nat.zero_le _) (Finset.mem_univ account)

/-! ## The six Rust functions do what the specification does -/

theorem deposit_spec (r : ledger.Ledger) (l : Ledger (Fin n)) (account : Fin n) (amount : U64)
    (rep : Represents r l) (fits : l.totalCash + amount.val ≤ U64.max) :
    ledger.deposit r (index account) amount
      ⦃ out => Represents out (l.deposit account amount.val) ⦄ := by
  have := le_totalCash l account
  have in_range : (index account).val < r.cash.length := by simp [index_val rep, cash_length rep]
  have held := cash_at rep account in_range
  unfold ledger.deposit
  step with alloc.vec.Vec.index_mut_usize_spec _ _ in_range as ⟨slot, write, slot_eq, write_eq⟩
  subst slot_eq write_eq
  step as ⟨sum, sum_eq⟩
  have := set_cash rep account sum
  simpa [Ledger.deposit, sum_eq, held] using this

theorem withdraw_spec (r : ledger.Ledger) (l : Ledger (Fin n)) (account : Fin n) (amount : U64)
    (rep : Represents r l) :
    ledger.withdraw r (index account) amount
      ⦃ out => Agree Represents out (l.withdraw account amount.val) ⦄ := by
  have in_range : (index account).val < r.cash.length := by simp [index_val rep, cash_length rep]
  have held := cash_at rep account in_range
  unfold ledger.withdraw
  step with alloc.vec.Vec.index_usize_spec _ _ in_range as ⟨slot, slot_eq⟩
  subst slot_eq
  by_cases enough : amount.val ≤ l.cash account
  · have : amount ≤ r.cash.val[(index account).val] := by scalar_tac
    simp only [this, ↓reduceIte]
    step with alloc.vec.Vec.index_mut_usize_spec _ _ in_range as ⟨slot, write, slot_eq, write_eq⟩
    subst slot_eq write_eq
    step as ⟨rest, rest_eq⟩
    have := set_cash rep account rest
    simpa [Ledger.withdraw, enough, rest_eq, held] using this
  · have : ¬ amount ≤ r.cash.val[(index account).val] := by scalar_tac
    simp [this, Ledger.withdraw, enough]

theorem transfer_spec (r : ledger.Ledger) (l : Ledger (Fin n)) (source target : Fin n)
    (amount : U64) (rep : Represents r l) (fits : l.totalCash ≤ U64.max) :
    ledger.transfer r (index source) (index target) amount
      ⦃ out => Agree Represents out (l.transfer source target amount.val) ⦄ := by
  unfold ledger.transfer
  step with withdraw_spec r l source amount rep as ⟨withdrawn, agree⟩
  cases spec_withdraw : l.withdraw source amount.val with
  | none => cases withdrawn <;> simp [spec_withdraw, Ledger.transfer] at agree ⊢
  | some debited =>
    cases withdrawn with
    | none => simp [spec_withdraw] at agree
    | some rust_debited =>
      simp only [spec_withdraw, Agree] at agree
      have := Ledger.totalCash_withdraw l debited source amount.val spec_withdraw
      step with deposit_spec rust_debited debited target amount agree (by omega) as ⟨out, out_rep⟩
      simpa [Ledger.transfer, spec_withdraw] using out_rep

theorem receive_spec (r : ledger.Ledger) (l : Ledger (Fin n)) (account : Fin n)
    (shares basis : U64) (rep : Represents r l) (room : (l.lots account).length < Usize.max) :
    ledger.receive r (index account) shares basis
      ⦃ out => Agree Represents out (l.receive account shares.val basis.val) ⦄ := by
  unfold ledger.receive
  by_cases some_shares : 0 < shares.val
  · have : 0#u64 < shares := by scalar_tac
    simp only [this, ↓reduceIte]
    have in_range : (index account).val < r.lots.length := by
      simp [index_val rep, lots_length rep]
    have held := lots_at rep account in_range
    have count := congrArg List.length held
    simp only [List.length_map] at count
    step with alloc.vec.Vec.index_mut_usize_spec _ _ in_range as ⟨lots, write, lots_eq, write_eq⟩
    subst lots_eq write_eq
    have room' : (r.lots.val[(index account).val]).val.length < Usize.max := by omega
    step with alloc.vec.Vec.push_spec _ _ room' as ⟨pushed, pushed_eq⟩
    have := set_lots rep account pushed
      (l.lots account ++ [some ⟨shares.val, basis.val, some_shares⟩])
      (by simp [pushed_eq, held, meaning, amounts])
    simpa [Ledger.receive, some_shares, Ledger.addLot] using this
  · have : ¬ 0#u64 < shares := by scalar_tac
    simp [this, Ledger.receive, some_shares]

theorem buy_spec (r : ledger.Ledger) (l : Ledger (Fin n)) (account : Fin n) (shares cost : U64)
    (rep : Represents r l) (room : (l.lots account).length < Usize.max) :
    ledger.buy r (index account) shares cost
      ⦃ out => Agree Represents out (l.buy account shares.val cost.val) ⦄ := by
  unfold ledger.buy
  step with withdraw_spec r l account cost rep as ⟨withdrawn, agree⟩
  cases spec_withdraw : l.withdraw account cost.val with
  | none => cases withdrawn <;> simp [spec_withdraw, Ledger.buy] at agree ⊢
  | some paid =>
    cases withdrawn with
    | none => simp [spec_withdraw] at agree
    | some rust_paid =>
      simp only [spec_withdraw, Agree] at agree
      have same_lots := Ledger.lots_withdraw l paid account cost.val spec_withdraw
      simpa [Ledger.buy, spec_withdraw] using
        receive_spec rust_paid paid account shares cost agree (same_lots ▸ room)

theorem sell_spec (r : ledger.Ledger) (l : Ledger (Fin n)) (account : Fin n) (lot : Usize)
    (shares proceeds : U64) (rep : Represents r l)
    (fits : l.totalCash + proceeds.val ≤ U64.max) :
    ledger.sell r (index account) lot shares proceeds
      ⦃ out => Agree (fun out want => Represents out.1 want.1 ∧ out.2.val = want.2) out
        (l.sell account lot.val shares.val proceeds.val) ⦄ := by
  have in_range : (index account).val < r.lots.length := by
    simp [index_val rep, lots_length rep]
  have held_lots := lots_at rep account in_range
  have count := congrArg List.length held_lots
  simp only [List.length_map] at count
  unfold ledger.sell
  step with alloc.vec.Vec.index_mut_usize_spec _ _ in_range as ⟨lots, write, lots_eq, write_eq⟩
  subst lots_eq write_eq
  by_cases found : lot.val < (l.lots account).length
  · have : lot < alloc.vec.Vec.len r.lots.val[(index account).val] := by scalar_tac
    simp only [this, ↓reduceIte]
    have lot_in_range : lot.val < (r.lots.val[(index account).val]).length := by
      simp only [alloc.vec.Vec.length]; omega
    step with alloc.vec.Vec.index_usize_spec _ _ lot_in_range as ⟨slot, slot_eq⟩
    -- The Rust slot and the specification's slot hold the same thing.
    have same_slot : Option.map meaning slot = Option.map amounts (l.lots account)[lot.val] := by
      have := congrArg (·[lot.val]?) held_lots
      simpa [List.getElem?_eq_getElem lot_in_range, List.getElem?_eq_getElem found, slot_eq]
        using this
    have spec_slot : (l.lots account)[lot.val]? = some (l.lots account)[lot.val] :=
      List.getElem?_eq_getElem found
    cases slot with
    | none =>
      have : (l.lots account)[lot.val] = none := by simpa using same_slot.symm
      simp [Ledger.sell, spec_slot, this]
    | some held =>
      obtain ⟨spec_held, is_held, same_held⟩ : ∃ spec_held,
          (l.lots account)[lot.val] = some spec_held ∧ amounts spec_held = meaning held := by
        simpa [Option.map_eq_some_iff] using same_slot.symm
      rw [is_held] at spec_slot
      simp only [amounts, meaning, Prod.mk.injEq] at same_held
      obtain ⟨same_shares, same_basis⟩ := same_held
      by_cases some_shares : 0 < shares.val
      · have : 0#u64 < shares := by scalar_tac
        simp only [this, ↓reduceIte]
        by_cases enough : shares.val ≤ held.shares.val
        · have : shares ≤ held.shares := by scalar_tac
          simp only [this, ↓reduceIte]
          -- The basis sold, worked out in `u128` so the product cannot overflow.
          step with UScalar.cast_inBounds_spec .U128 held.basis (by scalar_tac)
            as ⟨wide_basis, wide_basis_eq⟩
          step with UScalar.cast_inBounds_spec .U128 shares (by scalar_tac)
            as ⟨wide_shares, wide_shares_eq⟩
          step as ⟨product, product_eq⟩
          step with UScalar.cast_inBounds_spec .U128 held.shares (by scalar_tac)
            as ⟨wide_held, wide_held_eq⟩
          step as ⟨quotient, quotient_eq⟩
          have sold_eq : quotient.val = spec_held.basisOf shares.val := by
            simp [Lot.basisOf, same_shares, same_basis, quotient_eq, product_eq, wide_basis_eq,
              wide_shares_eq, wide_held_eq]
          -- It is at most the lot's basis, so it fits back in a `u64`.
          have sold_le : quotient.val ≤ held.basis.val :=
            sold_eq ▸ same_basis ▸ spec_held.basisOf_le shares.val (same_shares ▸ enough)
          step with UScalar.cast_inBounds_spec .U64 quotient (by scalar_tac) as ⟨basis, basis_eq⟩
          -- What is left of the lot is the same in Rust and in the specification.
          have left_spec : (if shares < held.shares then do
                let shares_left ← held.shares - shares
                let basis_left ← held.basis - basis
                .ok (some ({ shares := shares_left, basis := basis_left } : ledger.Lot))
              else .ok none)
              ⦃ left => Option.map meaning left = Option.map amounts (spec_held.less shares.val) ⦄ := by
            by_cases some_left : shares.val < held.shares.val
            · have : shares < held.shares := by scalar_tac
              simp only [this, ↓reduceIte]
              step as ⟨shares_left, shares_left_eq⟩
              step as ⟨basis_left, basis_left_eq⟩
              simp [Lot.less, same_shares, same_basis, some_left, meaning, amounts, shares_left_eq,
                basis_left_eq, basis_eq, sold_eq]
            · have : ¬ shares < held.shares := by scalar_tac
              simp [this, Lot.less, same_shares, some_left]
          step with left_spec as ⟨left, left_eq⟩
          step with alloc.vec.Vec.index_mut_usize_spec _ _ lot_in_range
            as ⟨_, write_lot, _, write_lot_eq⟩
          subst write_lot_eq
          -- Writing it back gives the specification's ledger before the deposit.
          have sold_rep := set_lots rep account ((r.lots.val[(index account).val]).set lot left)
            ((l.lots account).set lot.val (spec_held.less shares.val))
            (by simp [List.map_set, held_lots, left_eq])
          step with deposit_spec _ _ account proceeds sold_rep fits as ⟨out, out_rep⟩
          have accepted : 0 < shares.val ∧ shares.val ≤ spec_held.shares :=
            ⟨some_shares, same_shares ▸ enough⟩
          simp only [Ledger.sell, spec_slot, accepted, and_self, ↓reduceIte, Agree]
          exact ⟨out_rep, by rw [basis_eq, sold_eq]⟩
        · have : ¬ shares ≤ held.shares := by scalar_tac
          simp [this, Ledger.sell, spec_slot, same_shares, enough]
      · have : ¬ 0#u64 < shares := by scalar_tac
        simp [this, Ledger.sell, spec_slot, some_shares]
  · have : ¬ lot < alloc.vec.Vec.len r.lots.val[(index account).val] := by scalar_tac
    have none_found : (l.lots account)[lot.val]? = none := by simp; omega
    simp [this, Ledger.sell, none_found]

/-! ## The implementation -/

/-- Zero cash and no lots in every account stands for the empty ledger. -/
theorem represents_empty (hn : n ≤ Usize.max) : ∃ r, Represents r (Ledger.empty : Ledger (Fin n)) :=
  ⟨⟨alloc.vec.Vec.from (List.replicate n 0#u64) (by simpa using hn),
    alloc.vec.Vec.from (List.replicate n (alloc.vec.Vec.new (Option ledger.Lot))) (by simpa using hn)⟩,
    by constructor <;> apply List.ext_getElem <;> simp [Ledger.empty]⟩

/-- The Rust ledger, as an implementation of the specification for `n`
accounts. `n` must be a count Rust can index, which every real `Vec` length is. -/
def impl (hn : n ≤ Usize.max) : LedgerImpl (Fin n) ledger.Ledger Usize where
  deposit := ledger.deposit
  withdraw := ledger.withdraw
  transfer := ledger.transfer
  receive := ledger.receive
  buy := ledger.buy
  sell := ledger.sell
  Represents := Represents
  account := index
  represents_empty := represents_empty hn
  deposit_spec := deposit_spec
  withdraw_spec := withdraw_spec
  transfer_spec := transfer_spec
  receive_spec := receive_spec
  buy_spec := buy_spec
  sell_spec := sell_spec
end Merrillfront.VecLedger
