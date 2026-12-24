module

public import Merrillfront.Household.BrokerPurchases
public import Merrillfront.Simulator.Ledger.Flows

/-!
# What the sheltered accounts give toward the cash to keep

When the taxable account opens short of the cash to keep, the sheltered accounts named
before it in the cash order give first, and those named after it give what is then still
missing (S4 and S21 of the household's rule). Each withdraws the smallest gross whose
net covers what is missing, or all it holds, from its cash, then its bond fund, then its
stock fund (`TakesTurn`, `Gives`). There is one such list, and the translated Rust gives
it (`turns_spec`). `CashOrderExample.lean` works an invented household through it.
-/

@[expose] public section

open Aeneas Aeneas.Std Result books.choice
open Merrillfront.BrokerCash.Native (clipped)
open Merrillfront.Simulator.Ledger (netN rate netN_mono net_of_total gross_for_spec)

namespace Merrillfront.OneBasket

/-- What an account holds, in cents. -/
def holds (a : Sheltered) : ℕ := a.cash.val + a.bond.val + a.stock.val

/-- **An account's turn in the cash order** (S4, S21) when `still` cents are missing. It
withdraws the smallest gross whose net covers them, or all it holds; from its cash
first, then its bond fund, then its stock fund; and the net arrives. -/
structure TakesTurn (a : Sheltered) (still : ℕ) (t : Turn) : Prop where
  gross : IsLeast {g | g = holds a ∨ still ≤ netN g a.withheld.val}
    (t.cash.val + t.bond.val + t.stock.val)
  bond : 0 < t.bond.val → t.cash.val = a.cash.val
  stock : 0 < t.stock.val → t.cash.val = a.cash.val ∧ t.bond.val = a.bond.val
  within : t.cash.val ≤ a.cash.val ∧ t.bond.val ≤ a.bond.val ∧ t.stock.val ≤ a.stock.val
  net : t.net.val = netN (t.cash.val + t.bond.val + t.stock.val) a.withheld.val

/-- **The accounts give in order**, each for what those before it left missing; `short`
is what is missing after all of them. -/
def Gives : List Sheltered → ℕ → List Turn → ℕ → Prop
  | [], still, [], short => short = still
  | a :: xs, still, t :: ts, short => TakesTurn a still t ∧ Gives xs (still - t.net.val) ts short
  | _, _, _, _ => False

private theorem turn_unique {a : Sheltered} {still : ℕ} {t u : Turn} (h : TakesTurn a still t)
    (h' : TakesTurn a still u) : t = u := by
  have g := h.gross.unique h'.gross
  have n : t.net.val = u.net.val := by rw [h.net, h'.net, g]
  have w := h.within
  have w' := h'.within
  have b := h.bond
  have b' := h'.bond
  have s := h.stock
  have s' := h'.stock
  have e1 : t.cash.val = u.cash.val := by omega
  have e2 : t.bond.val = u.bond.val := by omega
  have e3 : t.stock.val = u.stock.val := by omega
  cases t; cases u
  simp only [Turn.mk.injEq]
  exact ⟨UScalar.eq_of_val_eq e1, UScalar.eq_of_val_eq e2, UScalar.eq_of_val_eq e3,
    UScalar.eq_of_val_eq n⟩

/-- **The accounts give in one way.** -/
theorem gives_unique : ∀ {xs : List Sheltered} {still : ℕ} {ts us : List Turn} {s s' : ℕ},
    Gives xs still ts s → Gives xs still us s' → ts = us ∧ s = s'
  | [], _, [], [], _, _, h, h' => ⟨rfl, h.trans h'.symm⟩
  | [], _, [], _ :: _, _, _, _, h' => h'.elim
  | [], _, _ :: _, _, _, _, h, _ => h.elim
  | _ :: _, _, [], _, _, _, h, _ => h.elim
  | _ :: _, _, _ :: _, [], _, _, _, h' => h'.elim
  | _ :: _, _, _ :: _, _ :: _, _, _, h, h' => by
    obtain rfl := turn_unique h.1 h'.1
    obtain ⟨rfl, rfl⟩ := gives_unique h.2 h'.2
    exact ⟨rfl, rfl⟩

private theorem gives_more : ∀ {xs : List Sheltered} {still : ℕ} {ts : List Turn} {s : ℕ}
    {a : Sheltered} {t : Turn}, Gives xs still ts s → TakesTurn a s t →
      Gives (xs ++ [a]) still (ts ++ [t]) (s - t.net.val)
  | [], _, [], _, _, _, h, ht => by cases h; exact ⟨ht, rfl⟩
  | [], _, _ :: _, _, _, _, h, _ => h.elim
  | _ :: _, _, [], _, _, _, h, _ => h.elim
  | _ :: _, _, _ :: _, _, _, _, h, ht => ⟨h.1, gives_more h.2 ht⟩

private theorem turn_spec (a : Sheltered) (still : U64) :
    turn a still ⦃ r => ∀ t, r = some t → TakesTurn a still.val t ⦄ := by
  have least : ∀ x y : U64, (if x < y then ok x else ok y : Result U64) ⦃ m =>
      m.val = min x.val y.val ⦄ := by
    intro x y
    split
    · rename_i l
      have : x.val < y.val := l
      simp only [WP.spec_ok]; omega
    · rename_i l
      have : ¬ x.val < y.val := l
      simp only [WP.spec_ok]; omega
  unfold turn
  simp only [lift, bind_ok]
  have a1 := U64.checked_add_bv_spec a.cash a.bond
  cases e1 : a.cash.checked_add a.bond with
  | none => simp
  | some part =>
  rw [e1] at a1
  simp only
  have a2 := U64.checked_add_bv_spec part a.stock
  cases e2 : part.checked_add a.stock with
  | none => simp
  | some all =>
  rw [e2] at a2
  have hall : all.val = holds a := by unfold holds; omega
  simp only
  apply WP.spec_bind (gross_for_spec still a.withheld)
  rintro (_ | wanted) ⟨some_, -⟩
  · simp
  obtain ⟨small, -, covers, short⟩ := some_ wanted rfl
  simp only
  apply WP.spec_bind (least wanted all)
  intro gross hg
  apply WP.spec_bind (net_of_total gross a.withheld small.le)
  rintro _ ⟨net, rfl, hn⟩
  simp only
  apply WP.spec_bind (least a.cash gross)
  intro cash hc
  apply WP.spec_bind (U64.sub_spec (x := gross) (y := cash) (by omega))
  rintro rest ⟨hr, -⟩
  apply WP.spec_bind (least a.bond rest)
  intro bond hb
  apply WP.spec_bind (U64.sub_spec (x := rest) (y := bond) (by omega))
  rintro stock ⟨hs, -⟩
  simp only [WP.spec_ok]
  rintro t ht
  cases ht
  have whole : cash.val + bond.val + stock.val = gross.val := by omega
  unfold holds at hall
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [whole]
  · constructor
    · by_cases c : wanted.val ≤ all.val
      · refine Or.inr ?_
        rw [show gross.val = wanted.val by omega]
        exact covers
      · exact Or.inl (by unfold holds; omega)
    · rintro g (rfl | h)
      · unfold holds; omega
      · by_contra lt
        have := short g (by omega)
        omega
  · intro; omega
  · intro; omega
  · omega
  · exact hn

/-- **The turns are those** (S4, S21), and there are no others. The function never fails,
and gives nothing only when a figure does not fit or a rate is the whole or more. -/
theorem turns_spec (accounts : Slice Sheltered) (need : U64) :
    turns accounts need ⦃ r => ∀ ts short, r = some (ts, short) →
      Gives accounts.val need.val ts.val short.val ∧
      ∀ us s, Gives accounts.val need.val us s → us = ts.val ∧ s = short.val ⦄ := by
  unfold turns turns_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Turn × U64 × Usize) => accounts.val.length - x.2.2.val)
    (inv := fun (x : alloc.vec.Vec Turn × U64 × Usize) => x.2.2.val ≤ accounts.val.length ∧
      x.1.val.length = x.2.2.val ∧
      Gives (accounts.val.take x.2.2.val) need.val x.1.val x.2.1.val)
  · rintro ⟨ts, still, i⟩ ⟨le, size, so_far⟩
    replace le : i.val ≤ accounts.val.length := le
    replace size : ts.val.length = i.val := size
    replace so_far : Gives (accounts.val.take i.val) need.val ts.val still.val := so_far
    simp only [turns_loop.body]
    split
    · rename_i lt
      have hi : i.val < accounts.val.length := by simpa using lt
      have most : accounts.val.length ≤ Usize.max := accounts.property
      apply WP.spec_bind (Slice.index_usize_spec accounts i hi)
      intro a ha
      apply WP.spec_bind (turn_spec a still)
      rintro (_ | t) ht
      · simp
      simp only
      apply WP.spec_bind (alloc.vec.Vec.push_spec ts t (by omega))
      intro ts1 h1
      simp only [lift, bind_ok]
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      intro i1 hi1
      replace hi1 : i1.val = i.val + 1 := by simpa using hi1
      simp only [WP.spec_ok]
      refine ⟨⟨by omega, by simp [h1, size, hi1], ?_⟩, by omega⟩
      show Gives (accounts.val.take i1.val) need.val ts1.val
        (core.num.U64.saturating_sub still t.net).val
      rw [clipped, h1, hi1, List.take_succ_eq_append_getElem hi, ← ha]
      exact gives_more so_far (ht t rfl)
    · rename_i ge
      have ge : accounts.val.length ≤ i.val := by
        have : ¬ i.val < accounts.val.length := by simpa using ge
        omega
      simp only [WP.spec_ok]
      rintro ts' short e
      cases e
      rw [List.take_of_length_le ge] at so_far
      exact ⟨so_far, fun us s h => gives_unique h so_far⟩
  · exact ⟨by simp, by simp, rfl⟩

end Merrillfront.OneBasket
