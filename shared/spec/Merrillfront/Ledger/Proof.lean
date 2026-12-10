module

public import Merrillfront.Ledger.Contract
public import Merrillfront.Extracted.Ledger

/-!
# The Rust ledger meets the specification

`Extracted/Ledger.lean` is the Aeneas translation of `rust/src/lib.rs`: a
ledger stored as a `Vec<u64>`, with an account named by its index. This file
proves that translation correct and packages it as a `LedgerImpl`.

The accounts are `Fin n`: the numbers below `n`.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.VecLedger

variable {n : ℕ}

/-! ## Writing specification values as Rust values -/

/-- An amount as a `u64`. Only meaningful when the amount fits. -/
def cents (amount : ℕ) : U64 := ⟨BitVec.ofNat _ amount⟩

theorem cents_val {amount : ℕ} (fits : amount ≤ U64.max) : (cents amount).val = amount := by
  simp only [cents, UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  scalar_tac

theorem cents_of_val (u : U64) : cents u.val = u := by
  apply U64.bv_eq_imp_eq
  simp only [cents, UScalar.val, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- An account as a `usize` index. -/
def index (account : Fin n) : Usize := ⟨BitVec.ofNat _ account⟩

theorem index_val (hn : n ≤ Usize.max) (account : Fin n) : (index account).val = account := by
  simp only [index, UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := account.isLt
  scalar_tac

/-- A ledger as a vector holding each account's balance in order. -/
def encode (hn : n ≤ Usize.max) (b : Balances (Fin n)) : alloc.vec.Vec U64 :=
  alloc.vec.Vec.from (List.ofFn fun account => cents (b account)) (by simpa using hn)

@[simp] theorem encode_val (hn : n ≤ Usize.max) (b : Balances (Fin n)) :
    (encode hn b).val = List.ofFn fun account => cents (b account) := by
  simp [encode]

/-- Every account's index is inside the vector. -/
theorem index_lt (hn : n ≤ Usize.max) (b : Balances (Fin n)) (account : Fin n) :
    (index account).val < (encode hn b).length := by
  simp [index_val hn]

/-- Reading an account's slot never panics and gives its balance. -/
theorem read_spec (hn : n ≤ Usize.max) (b : Balances (Fin n)) (account : Fin n) :
    (encode hn b).index_usize (index account) ⦃ slot => slot = cents (b account) ⦄ := by
  step with alloc.vec.Vec.index_usize_spec _ _ (index_lt hn b account) as ⟨slot, slot_eq⟩
  simp [slot_eq, index_val hn]

/-- Borrowing an account's slot never panics, and gives its balance together
with the way to write a new one back. -/
theorem borrow_spec (hn : n ≤ Usize.max) (b : Balances (Fin n)) (account : Fin n) :
    (encode hn b).index_mut_usize (index account)
      ⦃ slot write => slot = cents (b account) ∧ write = (encode hn b).set (index account) ⦄ := by
  step with alloc.vec.Vec.index_mut_usize_spec _ _ (index_lt hn b account)
    as ⟨slot, write, slot_eq, write_eq⟩
  simp [slot_eq, write_eq, index_val hn]

/-- Writing an account's slot is the same as updating its balance. -/
theorem set_encode (hn : n ≤ Usize.max) (b : Balances (Fin n)) (account : Fin n) (amount : ℕ) :
    (encode hn b).set (index account) (cents amount)
      = encode hn (Function.update b account amount) := by
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.set_val_eq, encode_val, index_val hn]
  apply List.ext_getElem
  · simp
  · intro i _ in_range
    simp only [List.length_ofFn] at in_range
    by_cases same : i = account.val
    · subst same; simp
    · have : (⟨i, in_range⟩ : Fin n) ≠ account := fun eq => same (congrArg Fin.val eq)
      simp [Function.update, this, Ne.symm same]

/-- No account holds more than the household's total. -/
theorem le_total (b : Balances (Fin n)) (account : Fin n) : b account ≤ b.total :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ account)

/-! ## The three Rust functions do what the specification does -/

theorem deposit_spec (hn : n ≤ Usize.max) (b : Balances (Fin n)) (account : Fin n)
    (amount : U64) (fits : b.total + amount.val ≤ U64.max) :
    ledger.deposit (encode hn b) (index account) amount
      ⦃ r => r = encode hn (b.deposit account amount.val) ⦄ := by
  have := le_total b account
  have held : (cents (b account)).val = b account := cents_val (by omega)
  unfold ledger.deposit
  step with borrow_spec hn b account as ⟨slot, write, slot_eq, write_eq⟩
  subst slot_eq write_eq
  step as ⟨sum, sum_eq⟩
  rw [← cents_of_val sum, sum_eq, held, set_encode]
  rfl

theorem withdraw_spec (hn : n ≤ Usize.max) (b : Balances (Fin n)) (account : Fin n)
    (amount : U64) (fits : b.total ≤ U64.max) :
    ledger.withdraw (encode hn b) (index account) amount
      ⦃ r => r = (b.withdraw account amount.val).map (encode hn) ⦄ := by
  have := le_total b account
  have held : (cents (b account)).val = b account := cents_val (by omega)
  unfold ledger.withdraw
  step with read_spec hn b account as ⟨slot, slot_eq⟩
  subst slot_eq
  by_cases enough : amount.val ≤ b account
  · have : amount ≤ cents (b account) := by scalar_tac
    simp only [this, ↓reduceIte]
    step with borrow_spec hn b account as ⟨slot, write, slot_eq, write_eq⟩
    subst slot_eq write_eq
    step as ⟨rest, rest_eq⟩
    rw [← cents_of_val rest, rest_eq, held, set_encode]
    simp [Balances.withdraw, enough]
  · have : ¬ amount ≤ cents (b account) := by scalar_tac
    simp [this, Balances.withdraw, enough]

theorem transfer_spec (hn : n ≤ Usize.max) (b : Balances (Fin n)) (source target : Fin n)
    (amount : U64) (fits : b.total ≤ U64.max) :
    ledger.transfer (encode hn b) (index source) (index target) amount
      ⦃ r => r = (b.transfer source target amount.val).map (encode hn) ⦄ := by
  unfold ledger.transfer
  step with withdraw_spec hn b source amount fits as ⟨withdrawn, withdrawn_eq⟩
  subst withdrawn_eq
  cases spec_withdraw : b.withdraw source amount.val with
  | none => simp [Balances.transfer, spec_withdraw]
  | some debited =>
    have := Balances.total_withdraw b debited source amount.val spec_withdraw
    simp only [Option.map_some]
    step with deposit_spec hn debited target amount (by omega) as ⟨r, r_eq⟩
    simp [Balances.transfer, spec_withdraw, r_eq]

/-! ## The implementation -/

/-- The Rust ledger, as an implementation of the specification for `n`
accounts. `n` must be a count Rust can index, which every real `Vec` length is. -/
def impl (hn : n ≤ Usize.max) : LedgerImpl (Fin n) (alloc.vec.Vec U64) Usize where
  deposit := ledger.deposit
  withdraw := ledger.withdraw
  transfer := ledger.transfer
  encode := encode hn
  account := index
  deposit_spec := deposit_spec hn
  withdraw_spec := withdraw_spec hn
  transfer_spec := transfer_spec hn

end Merrillfront.VecLedger
