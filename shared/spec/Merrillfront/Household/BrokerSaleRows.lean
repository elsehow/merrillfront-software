module

public import Merrillfront.Household.BrokerRounding
public import Merrillfront.Household.BrokerPostingProof

/-! A sale order can contain several lots. The order pays one commission.
A row keeps the offered lot, quantity and rounded proceeds. Its commission
uses the lot's relative mark before rounding, in the supplied common units. -/

@[expose] public section

open Aeneas Aeneas.Std books.broker_cash

namespace Merrillfront.BrokerCash.Native

def offeredLot (s : Offered) := (s.slot, s.shares, s.gross)
def bookedLot (s : SaleRow) := (s.slot, s.shares, s.gross)
def charge (s : SaleRow) : ℕ := s.commission.val

private theorem rows_spec (offers : Slice Offered) (parts : Slice U64)
    (len : offers.val.length = parts.val.length) :
    priced_rows offers parts ⦃ r => ∀ rows, r = some rows →
      rows.val.map bookedLot = offers.val.map offeredLot ∧
      rows.val.map charge = parts.val.map (·.val) ∧
      ∀ o ∈ offers.val, 0 < o.shares.val ∧ o.shares.val ≤ o.held.val ⦄ := by
  unfold priced_rows priced_rows_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => offers.val.length - i.val)
    (inv := fun (rows, i) => i.val ≤ offers.val.length ∧ rows.val.length = i.val ∧
      rows.val.map bookedLot = (offers.val.take i.val).map offeredLot ∧
      rows.val.map charge = (parts.val.take i.val).map (·.val) ∧
      ∀ o ∈ offers.val.take i.val, 0 < o.shares.val ∧ o.shares.val ≤ o.held.val)
  · rintro ⟨rows, i⟩ ⟨le, size, lots, fees, qty⟩
    simp only
    simp only [priced_rows_loop.body]
    split
    · have lt : i.val < offers.val.length := by scalar_tac
      have lp : i.val < parts.val.length := by omega
      step with Slice.index_usize_spec offers i lt as ⟨s, hs⟩
      split
      · simp
      · split
        · simp
        · have valid : 0 < s.shares.val ∧ s.shares.val ≤ s.held.val := by scalar_tac
          step with Slice.index_usize_spec parts i lp as ⟨cost, hc⟩
          have room : rows.val.length < Usize.max := by scalar_tac
          step with alloc.vec.Vec.push_spec rows _ room as ⟨next, hn⟩
          step as ⟨j, hj⟩
          refine ⟨by omega, by simp [hn, size, hj], ?_, ?_, ?_, by omega⟩
          · simp only [hn, hj, List.take_succ_eq_append_getElem lt, List.map_append,
              lots, List.map_cons, List.map_nil, hs, bookedLot, offeredLot]
          · simp only [hn, hj, List.take_succ_eq_append_getElem lp, List.map_append,
              fees, List.map_cons, List.map_nil, hc, charge]
          · rw [hj, List.take_succ_eq_append_getElem lt, ←hs]
            simp only [List.mem_append, List.mem_singleton]
            rintro o (h | rfl)
            · exact qty o h
            · exact valid
    · have he : i.val = offers.val.length := by scalar_tac
      simp [he] at lots qty
      simp [he, len] at fees
      simp [lots, fees]
      exact qty
  · simp

/-- An accepted symbol group uses the source quantities within their
holdings and allocates every cent once, in source order. -/
theorem price_group_spec (offers : Slice Offered) (weights : Slice U128) (commission : U64) :
    price_group offers weights commission ⦃ r => ∀ rows, r = some rows →
      let ws := weights.val.map (·.val)
      rows.val.map bookedLot = offers.val.map offeredLot ∧
      (∀ o ∈ offers.val, 0 < o.shares.val ∧ o.shares.val ≤ o.held.val) ∧
      rows.val.map charge = Shares.divide commission.val ws.sum 0 ws ∧
      (rows.val.map charge).sum = commission.val ⦄ := by
  unfold price_group
  apply WP.spec_bind (Rounding.split_spec commission weights)
  rintro (_|parts) splitFees
  · simp
  · simp only
    split
    · simp
    · have len : offers.val.length = parts.val.length := by scalar_tac
      apply WP.spec_mono (rows_spec offers parts.deref (by simpa [alloc.vec.Vec.deref] using len))
      intro result good rows eq
      obtain ⟨lots, fees, valid⟩ := good rows eq
      refine ⟨lots, valid, ?_⟩
      rw [fees]
      simpa [alloc.vec.Vec.deref] using splitFees parts rfl

/-- After symbol orders are joined, every original offer has a priced
row. The posted rows preserve both the source data in offer order and
the entire priced rows, including their assigned commissions. -/
theorem assemble_sales_spec (sales : Slice (Offered × Option SaleRow)) :
    assemble_sales sales ⦃ r => ∀ rows, r = some rows →
      rows.val.map bookedLot = sales.val.map (offeredLot ∘ Prod.fst) ∧
      rows.val.map some = sales.val.map Prod.snd ⦄ := by
  unfold assemble_sales assemble_sales_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => sales.val.length - i.val)
    (inv := fun (rows, i) => i.val ≤ sales.val.length ∧ rows.val.length = i.val ∧
      rows.val.map bookedLot = (sales.val.take i.val).map (offeredLot ∘ Prod.fst) ∧
      rows.val.map some = (sales.val.take i.val).map Prod.snd)
  · rintro ⟨rows, i⟩ ⟨le, size, lots, priced⟩
    simp only [assemble_sales_loop.body]
    split
    · have lt : i.val < sales.val.length := by scalar_tac
      step with Slice.index_usize_spec sales i lt as ⟨p, hp⟩
      rcases p with ⟨offer, _ | row⟩
      · simp
      simp [bne_iff_ne, -List.map_take]
      split
      case isFalse => simp
      split
      case isFalse => simp
      split
      case isFalse => simp
      have slot : row.slot = offer.slot := by scalar_tac
      have shares : row.shares = offer.shares := by scalar_tac
      have gross : row.gross = offer.gross := by scalar_tac
      have room : rows.val.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec rows _ room as ⟨next, hn⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, by simp [hn, size, hj], ?_, ?_, by omega⟩
      · rw [hn, hj, List.take_succ_eq_append_getElem lt, ←hp, List.map_append,
          List.map_append, lots]
        simp [bookedLot, offeredLot, slot, shares, gross]
      · rw [hn, hj, List.take_succ_eq_append_getElem lt, ←hp, List.map_append,
          List.map_append, priced]
        rfl
    · have he : i.val = sales.val.length := by scalar_tac
      simp [he] at lots priced
      simp [lots, priced]
  · simp

end Merrillfront.BrokerCash.Native
