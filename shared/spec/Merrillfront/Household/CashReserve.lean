module

public import Merrillfront.Core.Extracted.Books
import all Aeneas.Std.Scalar.SaturatingOps

/-!
# Cash needed before the next rebalance

A schedule is affordable if each bill can be paid when it arrives.
An earlier receipt can fund a later bill. A later receipt cannot fund
an earlier bill. All amounts use the same integer unit.
-/

@[expose] public section

open Aeneas Aeneas.Std books.broker_cash

namespace Merrillfront.BrokerCash.Native

def affordable : List (Bool × U128) → ℕ → Prop
  | [], _ => True
  | (true, income) :: rest, cash => affordable rest (cash + income.val)
  | (false, bill) :: rest, cash => bill.val ≤ cash ∧ affordable rest (cash - bill.val)

private theorem clipped (x y : U128) :
    (core.num.U128.saturating_sub x y).val = x.val - y.val := by
  unfold core.num.U128.saturating_sub UScalar.saturating_sub
  simp only [UScalar.val]
  rw [BitVec.toNat_ofNat, Nat.max_eq_right (Nat.zero_le _)]
  apply Nat.mod_eq_of_lt
  exact lt_of_le_of_lt (Nat.sub_le _ _) x.bv.isLt

def raised (sales : List U128) : ℕ := (sales.map (·.val)).sum

/-- Each receipt is credited in full. At a bill only the unfunded part
is raised. The two subtractions below are natural number subtractions. -/
inductive Funding (opening : ℕ) : List (Bool × U128) → List ℕ → ℕ → Prop
  | start : Funding opening [] [] opening
  | deposit : Funding opening events sales cash →
      Funding opening (events ++ [(true, income)]) (sales ++ [0]) (cash + income.val)
  | pay : Funding opening events sales cash →
      Funding opening (events ++ [(false, bill)]) (sales ++ [bill.val - cash]) (cash - bill.val)

/-- Add all the sales to the initial balance instead. The resulting cash
covers every bill, and any smaller increment falls short on some date. -/
theorem cashflow_reserve_spec (opening : U128) (events : Slice (Bool × U128)) :
    cashflow_reserve opening events ⦃ r => ∀ sales, r = some sales →
      (∃ closing, Funding opening.val events.val (sales.val.map (·.val)) closing) ∧
      ∀ extra, affordable events.val (opening.val + extra) ↔ raised sales.val ≤ extra ⦄ := by
  unfold cashflow_reserve cashflow_reserve_loop
  apply loop.spec_decr_nat (measure := fun (_, _, i) => events.val.length - i.val)
    (inv := fun (cash, sales, i) => i.val ≤ events.val.length ∧ sales.val.length = i.val ∧
      Funding opening.val (events.val.take i.val) (sales.val.map (·.val)) cash.val ∧
      ∀ extra, affordable events.val (opening.val + extra) ↔
        raised sales.val ≤ extra ∧
        affordable (events.val.drop i.val) (cash.val + (extra - raised sales.val)))
  · rintro ⟨cash, sales, i⟩ ⟨bound, size, history, funds⟩
    simp only [cashflow_reserve_loop.body]
    split
    · have lt : i.val < events.val.length := by scalar_tac
      have room : sales.val.length < Usize.max := by scalar_tac
      step with Slice.index_usize_spec events i lt as ⟨p, hp⟩
      rw [List.drop_eq_getElem_cons lt, ←hp] at funds
      rcases p with ⟨false | true, amount⟩
      · simp [lift]
        step with alloc.vec.Vec.push_spec sales _ room as ⟨next, hn⟩
        step as ⟨j, hj⟩
        refine ⟨by omega, by simp [hn, size, hj], ?_, ?_, by omega⟩
        · rw [hn, hj, List.take_succ_eq_append_getElem lt, ←hp]
          simp only [List.map_append, List.map_singleton, clipped]
          exact .pay history
        intro extra
        rw [funds, hn, hj, affordable]
        simp only [raised, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, clipped]
        constructor
        · rintro ⟨enough, bill, rest⟩
          refine ⟨by omega, ?_⟩
          convert rest using 1
          omega
        · rintro ⟨enough, rest⟩
          refine ⟨by omega, by omega, ?_⟩
          convert rest using 1
          omega
      · simp [lift]
        cases h : cash.checked_add amount with
        | none => simp
        | some z =>
          have spec := U128.checked_add_bv_spec cash amount
          rw [h] at spec
          have sum : z.val = cash.val + amount.val := spec.2.1
          step with alloc.vec.Vec.push_spec sales _ room as ⟨next, hn⟩
          step as ⟨j, hj⟩
          refine ⟨by omega, by simp [hn, size, hj], ?_, ?_, by omega⟩
          · rw [hn, hj, List.take_succ_eq_append_getElem lt, ←hp]
            simp only [List.map_append, List.map_singleton, sum]
            exact .deposit history
          intro extra
          rw [funds, hn, hj, affordable]
          simp [raised, sum, Nat.add_right_comm cash.val amount.val]
    · have last : i.val = events.val.length := by scalar_tac
      simp [last, affordable] at funds
      simp [last] at history
      simp only [WP.spec_ok]
      intro out eq
      cases eq
      exact ⟨⟨_, history⟩, funds⟩
  · simp [raised, Funding.start]

end Merrillfront.BrokerCash.Native
