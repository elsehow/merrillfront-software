module

public import Merrillfront.Simulator.Step.Parts

/-!
# Cash gifts out of flexible spending

A gift is a use of the money already drawn. Skip the essentials first.
Of the rest, give up to the amount requested, in withdrawal order, and
divide each account's gift among its owners. The charity must qualify in
both countries as required by `Flow.given`. These receipts feed the tax
return. They cause no further withdrawal or deposit.
-/

@[expose] public section

namespace Merrillfront.Household

variable {Jurisdiction Person Account Security Wrapper Status Item Carry : Type}
  [DecidableEq Person] [DecidableEq Account] [DecidableEq Security] [Fintype Account]
  (h : Household Jurisdiction Person Account Security Wrapper Status Item Carry)
  (date : Date)

def giftFrom (account : Account) (amount : ℕ) : List (Payment Person Account Item) :=
  if amount = 0 then [] else
    ((h.books.holdings.holding account).ownership.divide amount).map fun owner =>
      ⟨owner.1, date, account, owner.2, .given .cash⟩

def cashGifts (essentials requested : ℕ) :
    List (Books.Op Jurisdiction Person Account Security) → List (Payment Person Account Item)
  | [] => []
  | .withdraw account amount :: rest =>
    let gift := min requested (amount - essentials)
    giftFrom h date account gift ++
      cashGifts (essentials - amount) (requested - gift) rest
  | _ :: rest => cashGifts essentials requested rest

/-- Only money actually drawn after essentials can generate a receipt. -/
theorem cashGifts_amount (essentials requested : ℕ)
    (ops : List (Books.Op Jurisdiction Person Account Security)) :
    ((h.cashGifts date essentials requested ops).map Payment.amount).sum =
      min requested ((ops.map Books.Op.withdrawn).sum - essentials) := by
  have one (a : Account) (n : ℕ) :
      ((giftFrom h date a n).map Payment.amount).sum = n := by
    unfold giftFrom
    split
    · simp_all
    · rw [List.map_map]
      exact ((h.books.holdings.holding a).ownership.divide_whole n).2.2
  induction ops generalizing essentials requested with
  | nil => simp [cashGifts]
  | cons op rest ih =>
    cases op <;> simp only [cashGifts, List.map_append, List.sum_append, one, ih,
      List.map_cons, List.sum_cons, Books.Op.withdrawn, Nat.zero_add]
    omega

theorem cashGifts_paidIn (essentials requested : ℕ)
    (ops : List (Books.Op Jurisdiction Person Account Security)) :
    ((h.cashGifts date essentials requested ops).map Payment.paidIn).sum = 0 := by
  have one (a : Account) (n : ℕ) :
      ((giftFrom h date a n).map Payment.paidIn).sum = 0 := by
    unfold giftFrom
    split
    · rfl
    · apply List.sum_eq_zero
      simp [Payment.paidIn]
      intros
      exact Eq.symm (by assumption)
  induction ops generalizing essentials requested with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp only [cashGifts, List.map_append, List.sum_append, one, ih, Nat.zero_add]

end Merrillfront.Household
