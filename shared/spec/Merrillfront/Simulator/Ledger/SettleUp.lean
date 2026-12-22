module

public import Merrillfront.Simulator.Ledger.DuesFall

/-!
# The end of a run: what of the closed years' tax is left to fall due, exactly

`ledger::settle_up` ends a run: what of each closed year's tax has not yet fallen due, each country's
balance not yet demanded (`ledger::left_over`, of the year before and of this year:
`ledger::outstanding`), falls due into the bill. This file says what it is (`leftOverV`) and that
`settle_up` puts it in the bill when it and the bill after fit `i64` (`settle_up_val`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.SettleUp

open Merrillfront.Simulator.Ledger

/-- Country `k`'s balance of a closed year not yet demanded: nothing once settled, else the close's tax
left less what was demanded on account. -/
def termV (d : books.ledger.Dues) (cl : books.ledger.Closing) (k : ℕ) : ℤ :=
  if d.settled.val[k]! then 0 else (cl.left.val[k]!).val - (d.demanded.val[k]!).val

/-- **What of a year's tax has not fallen due** (`ledger::left_over`): nothing if the year is not closed,
else each country's balance not yet demanded (`termV`). -/
def leftOverV (d : books.ledger.Dues) : ℤ :=
  match d.closed with
  | none => 0
  | some cl => termV d cl 0 + termV d cl 1

theorem termV_bounds (d : books.ledger.Dues) (cl : books.ledger.Closing) (k : ℕ) :
    -2 ^ 65 ≤ termV d cl k ∧ termV d cl k ≤ 2 ^ 65 := by
  unfold termV
  split
  · omega
  · have := (cl.left.val[k]!).hmin
    have := (cl.left.val[k]!).hmax
    have := (d.demanded.val[k]!).hmax
    have : (0 : ℤ) ≤ (d.demanded.val[k]!).val := by simp
    scalar_tac

theorem left_over_loop_val (d : books.ledger.Dues) (cl : books.ledger.Closing) :
    books.ledger.left_over_loop d.demanded d.settled 0#i128 cl 0#usize ⦃ v => v.val = termV d cl 0 + termV d cl 1 ⦄ := by
  unfold books.ledger.left_over_loop
  apply loop.spec_decr_nat (measure := fun (_, _, c) => 2 - c.val)
    (inv := fun (t, cl', c) => cl' = cl ∧ ((c.val = 0 ∧ t.val = 0) ∨ (c.val = 1 ∧ t.val = termV d cl 0) ∨
      (c.val = 2 ∧ t.val = termV d cl 0 + termV d cl 1)))
  · rintro ⟨t, cl', c⟩ ⟨rfl, hinv⟩
    simp only [books.ledger.left_over_loop.body]
    rcases hinv with ⟨hc, ht⟩ | ⟨hc, ht⟩ | ⟨hc, ht⟩
    · have hlt : c < 2#usize := by scalar_tac
      simp only [hlt, ite_true]
      step as ⟨b, hb⟩
      have hb' : b = d.settled.val[0]! := by
        obtain rfl : c = 0#usize := UScalar.eq_of_val_eq (by rw [hc]; rfl)
        rw [hb]; simp
      by_cases bs : b = true
      · simp only [bs, ite_true, bind_ok]
        step as ⟨c1, hc1⟩
        refine ⟨Or.inr (Or.inl ⟨by omega, ?_⟩), by omega⟩
        rw [ht]; unfold termV; rw [← hb', bs]; simp
      · simp only [bs, Bool.false_eq_true, ite_false]
        step as ⟨l, hl⟩
        step as ⟨l1, hl1⟩
        step as ⟨m, hm⟩
        simp only [lift, bind_ok]
        have e1 := Year.i128_of_i64 l
        have e2 := Year.i128_of_u64 m
        have tb := termV_bounds d cl' 0
        step as ⟨i4, hi4⟩
        step as ⟨t3, ht3⟩
        step as ⟨c1, hc1⟩
        refine ⟨Or.inr (Or.inl ⟨by omega, ?_⟩), by omega⟩
        rw [ht3, hi4, ht, hl1, e1, e2, hl, hm]
        have bf : b = false := by simpa using bs
        obtain rfl : c = 0#usize := UScalar.eq_of_val_eq (by rw [hc]; rfl)
        unfold termV; rw [← hb', bf]
        simp [getElem!_pos]
    · have hlt : c < 2#usize := by scalar_tac
      simp only [hlt, ite_true]
      step as ⟨b, hb⟩
      have hb' : b = d.settled.val[1]! := by
        obtain rfl : c = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; rfl)
        rw [hb]; simp
      by_cases bs : b = true
      · simp only [bs, ite_true, bind_ok]
        step as ⟨c1, hc1⟩
        refine ⟨Or.inr (Or.inr ⟨by omega, ?_⟩), by omega⟩
        rw [ht]; unfold termV; rw [← hb', bs]; simp
      · simp only [bs, Bool.false_eq_true, ite_false]
        step as ⟨l, hl⟩
        step as ⟨l1, hl1⟩
        step as ⟨m, hm⟩
        simp only [lift, bind_ok]
        have e1 := Year.i128_of_i64 l
        have e2 := Year.i128_of_u64 m
        have tb := termV_bounds d cl' 0
        step as ⟨i4, hi4⟩
        step as ⟨t3, ht3⟩
        step as ⟨c1, hc1⟩
        refine ⟨Or.inr (Or.inr ⟨by omega, ?_⟩), by omega⟩
        rw [ht3, hi4, ht, hl1, e1, e2, hl, hm]
        have bf : b = false := by simpa using bs
        obtain rfl : c = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; rfl)
        unfold termV; rw [← hb', bf]
        simp [getElem!_pos]
    · have : ¬ c < 2#usize := by scalar_tac
      simp only [this, ite_false, WP.spec_ok]
      exact ht
  · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem left_over_val (d : books.ledger.Dues) : books.ledger.left_over d ⦃ v => v.val = leftOverV d ⦄ := by
  unfold books.ledger.left_over leftOverV
  cases hcl : d.closed with
  | none => simp
  | some cl => exact left_over_loop_val d cl

theorem leftOverV_bounds (d : books.ledger.Dues) : -2 ^ 66 ≤ leftOverV d ∧ leftOverV d ≤ 2 ^ 66 := by
  unfold leftOverV
  split
  · omega
  · have := termV_bounds d ‹_› 0
    have := termV_bounds d ‹_› 1
    omega

/-- **What `settle_up` puts in the bill** (`outstanding`): what of the year before's and this year's tax
has not fallen due (`leftOverV`), when it fits `i64`, and the bill after it does too. It changes nothing
else of the cash. -/
theorem settle_up_spec (cash : books.ledger.Cash) (owing : books.ledger.Owing)
    (fit : lo ≤ leftOverV owing.before + leftOverV owing.this ∧ leftOverV owing.before + leftOverV owing.this ≤ hi)
    (fitb : lo ≤ cash.bill.val + (leftOverV owing.before + leftOverV owing.this) ∧
      cash.bill.val + (leftOverV owing.before + leftOverV owing.this) ≤ hi) :
    books.ledger.settle_up cash owing ⦃ r => ∃ v : I64, r.1 = .Ok v ∧
      v.val = leftOverV owing.before + leftOverV owing.this ∧ r.2.1 = { cash with bill := r.2.1.bill } ∧
      r.2.1.bill.val = cash.bill.val + v.val ⦄ := by
  unfold books.ledger.settle_up books.ledger.outstanding
  have b0 := leftOverV_bounds owing.before
  have b1 := leftOverV_bounds owing.this
  step with left_over_val owing.before as ⟨i, hi0⟩
  step with left_over_val owing.this as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hv : i2.val = leftOverV owing.before + leftOverV owing.this := by rw [hi2, hi0, hi1]
  unfold books.ledger.fits
  simp only [lift, bind_ok]
  have hmax : (IScalar.cast .I128 core.num.I64.MAX).val = 2 ^ 63 - 1 := by
    rw [Year.i128_of_i64]; simp [core.num.I64.MAX, I64.rMax]
  have hmin : (IScalar.cast .I128 core.num.I64.MIN).val = -2 ^ 63 := by
    rw [Year.i128_of_i64]; simp [core.num.I64.MIN, I64.rMin]
  simp only [lo, hi] at fit fitb
  have g1 : ¬ i2 > IScalar.cast .I128 core.num.I64.MAX := by
    intro h; have : (2 ^ 63 - 1 : ℤ) < i2.val := by rw [← hmax]; exact h
    omega
  have g2 : ¬ i2 < IScalar.cast .I128 core.num.I64.MIN := by
    intro h; have : i2.val < -2 ^ 63 := by rw [← hmin]; exact h
    omega
  simp only [g1, g2, ite_false, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have hc := Year.i64_of_i128 i2 ⟨by simp only [lo]; omega, by simp only [hi]; omega⟩
  have hc' := Year.i128_of_i64 (IScalar.cast .I64 i2)
  have fo : I128.min ≤ cash.bill.val + (IScalar.cast .I128 (IScalar.cast .I64 i2)).val ∧
      cash.bill.val + (IScalar.cast .I128 (IScalar.cast .I64 i2)).val ≤ I128.max := by
    rw [hc', hc]; constructor <;> scalar_tac
  by_cases e1 : owing.before.closed.isSome = true <;>
    simp only [e1, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
    by_cases e2 : owing.this.closed.isSome = true <;>
    simp only [e2, Bool.false_eq_true, ↓reduceIte, bind_ok]
  all_goals
    apply WP.spec_bind (owe_spec cash.bill (IScalar.cast .I128 (IScalar.cast .I64 i2)) fo)
    intro b hb
    simp only [WP.spec_ok]
    refine ⟨_, rfl, by rw [hc, hv], trivial, ?_⟩
    rw [hb, hc', hc, hv]
    unfold clampV
    simp only [lo, hi]
    omega

end Merrillfront.Simulator.Ledger.SettleUp
