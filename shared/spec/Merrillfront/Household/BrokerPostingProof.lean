module

public import Merrillfront.Household.BrokerOrders
import all Aeneas.Std.Scalar.SaturatingOps

/-!
# The Rust posting builder

Read a successful result as calls to the translated books. The sale loop
accumulates fees that exceed proceeds until every sale has posted. The
purchase loop records separate debits at marks and limits. Both loops
report gross figures and commissions, so the cash identities can be
checked independently of their net postings.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.BrokerCash.Native

variable {J : ℕ}

def sale (s : books.broker_cash.SaleRow) : Sale :=
  ⟨s.slot.val, s.shares.val, s.gross.val, s.commission.val⟩

def costs (p : books.broker_cash.Purchase) : List ℕ :=
  (p.marked.val + p.commission.val) ::
    match p.cad_basis with
    | none => []
    | some cad => [cad.val, cad.val, cad.val]

def purchase (date : Date) (p : books.broker_cash.Purchase) : Purchase J :=
  ⟨p.security.val, date, p.shares.val, p.marked.val, p.limit.val, p.commission.val,
    fun j => (costs p).getD j.val 0⟩

/-- Interpret the native arguments. The ordinary book bounds require the
supplied calendar date and every basis entry to match the encoded values. -/
def call (date : Date) : books.broker_cash.Posting → BookCall J
  | .Sell a slot shares amount => .sell a slot shares amount
  | .Deposit a amount => .deposit a amount
  | .Withdraw a amount => .withdraw a amount
  | .Acquire a security day shares paid basis =>
    .acquire a security day shares paid basis date fun j => (basis.val.map (·.val)).getD j.val 0

abbrev Calls := alloc.vec.Vec books.broker_cash.Posting

def history (J : ℕ) (date : Date) (calls : Calls) :=
  calls.val.map (BookCall.posting (J := J) ∘ call date)

private theorem clipped (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  unfold core.num.U64.saturating_sub UScalar.saturating_sub
  simp only [UScalar.val]
  rw [BitVec.toNat_ofNat, Nat.max_eq_right (Nat.zero_le _)]
  apply Nat.mod_eq_of_lt
  exact lt_of_le_of_lt (Nat.sub_le _ _) x.bv.isLt

private theorem added {x y z : U64} (h : x.checked_add y = some z) :
    z.val = x.val + y.val := by
  have spec := U64.checked_add_bv_spec x y
  rw [h] at spec
  exact spec.2.1

private def credits (J : ℕ) (marks limits : Usize) (rows : List Sale) :=
  rows.flatMap (Basket.credits (J := J) (Acct.of marks) (Acct.of limits))

private def afterSales (J : ℕ) (marks limits : Usize) (rows : List Sale) :=
  let deferred := (rows.map fun s => s.commission - s.gross).sum
  credits J marks limits rows ++
    [.withdraw (Acct.of marks) deferred, .withdraw (Acct.of limits) deferred]

private theorem sales_spec (J : ℕ) (date : Date) (m l : Usize) (sales : Slice books.broker_cash.SaleRow)
    (room : 2 * sales.val.length + 2 ≤ Usize.max) :
    books.broker_cash.sales_at m l sales ⦃ result =>
      match result with
      | none => True
      | some (calls, gross, fees) =>
        let rows := sales.val.map sale
        calls.val.length = 2 * rows.length + 2 ∧
        history J date calls = afterSales J m l rows ∧
        gross.val = (rows.map Sale.gross).sum ∧
        fees.val = (rows.map Sale.commission).sum ⦄ := by
  unfold books.broker_cash.sales_at books.broker_cash.sales_at_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, i) => sales.val.length - i.val)
    (inv := fun (calls, gross, fees, deferred, i) =>
      let rows := (sales.val.take i.val).map sale
      i.val ≤ sales.val.length ∧ calls.val.length = 2 * i.val ∧
      history J date calls = credits J m l rows ∧
      gross.val = (rows.map Sale.gross).sum ∧
      fees.val = (rows.map Sale.commission).sum ∧
      deferred.val = (rows.map fun s => s.commission - s.gross).sum)
  · rintro ⟨calls, gross, fees, deferred, i⟩ ⟨bound, len, hist, g, f, d⟩
    simp only
    simp only [books.broker_cash.sales_at_loop.body]
    split
    · have lt : i.val < sales.val.length := by scalar_tac
      step with Slice.index_usize_spec sales i lt as ⟨s, eq⟩
      simp only [lift]
      step with alloc.vec.Vec.push_spec calls _ (by omega) as ⟨a, ha⟩
      step with alloc.vec.Vec.push_spec a _ (by simp [ha]; omega) as ⟨b, hb⟩
      split
      · simp
      split
      · simp
      split
      · simp
      step as ⟨next, hi⟩
      rename_i _ g1 hg _ f1 hf _ d1 hd
      simp only [hi, List.take_succ_eq_append_getElem lt, ← eq, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
      refine ⟨by omega, by simp [hb, ha, len]; omega, ?_, ?_, ?_, ?_, by omega⟩
      · simp only [history] at hist
        simp [history, hb, ha, hist, credits, Basket.credits, call, BookCall.posting, sale, clipped, List.flatMap_append] at *
      · rw [added hg, g]; rfl
      · rw [added hf, f]; rfl
      · rw [added hd, d, clipped]; rfl
    · have he : i.val = sales.val.length := by scalar_tac
      step with alloc.vec.Vec.push_spec calls _ (by omega) as ⟨a, ha⟩
      step with alloc.vec.Vec.push_spec a _ (by simp [ha]; omega) as ⟨b, hb⟩
      simp only [he, List.take_length] at g f d hist len
      simp [history] at hist
      simp [history, hb, ha, len, afterSales, hist, g, f, d, call, BookCall.posting]
  · simp [history, credits]

private theorem purchase_costs (p : books.broker_cash.Purchase) (base : alloc.vec.Vec U64)
    (first : base.val.map (·.val) = [p.marked.val + p.commission.val]) :
    (match p.cad_basis with
     | none => Result.ok base
     | some cad => do
       let a ← base.push cad
       let b ← a.push cad
       b.push cad) ⦃ v => v.val.map (·.val) = costs p ⦄ := by
  have one : base.val.length = 1 := by simpa using congrArg List.length first
  split
  · next h => simp only [WP.spec_ok, first, costs, h]
  · next cad h =>
    step with alloc.vec.Vec.push_spec base cad (by scalar_tac) as ⟨a, ha⟩
    step with alloc.vec.Vec.push_spec a cad (by simp [ha, one]; scalar_tac) as ⟨b, hb⟩
    step with alloc.vec.Vec.push_spec b cad (by simp [hb, ha, one]; scalar_tac) as ⟨c, hc⟩
    simp [hc, hb, ha, first, costs, h]

def basket (J : ℕ) (date : Date) (sales : Slice books.broker_cash.SaleRow)
    (buys : Slice books.broker_cash.Purchase) (spread : U64) : Basket J :=
  ⟨sales.val.map sale, buys.val.map (purchase date), spread.val⟩

/-- The order builder computes every argument to the cash checks from
the rounded rows. It returns no plan when a checked addition overflows. -/
theorem plan_spec (J : ℕ) (date : Date) (m l : Usize) (day : U64)
    (sales : Slice books.broker_cash.SaleRow) (buys : Slice books.broker_cash.Purchase) (spread : U64)
    (room : 2 * sales.val.length + 2 * buys.val.length + 4 ≤ Usize.max) :
    books.broker_cash.plan m l day sales buys spread ⦃ result =>
      match result with
      | none => True
      | some plan =>
        let orders := basket J date sales buys spread
        history J date plan.calls = orders.postings (Acct.of m) (Acct.of l) ∧
        plan.gross.val = (orders.sales.map Sale.gross).sum ∧
        plan.marked.val = (orders.purchases.map Purchase.marked).sum ∧
        plan.limits.val = (orders.purchases.map Purchase.limit).sum ∧
        plan.commissions.val = (orders.sales.map Sale.commission).sum +
          (orders.purchases.map Purchase.commission).sum ⦄ := by
  unfold books.broker_cash.plan
  step with sales_spec J date m l sales (by omega) as ⟨result, sold⟩
  rcases result with _ | ⟨start, gross, charges⟩
  · simp
  obtain ⟨n, credited, gross_eq, charges_eq⟩ := sold
  simp only [List.length_map] at n
  simp only [books.broker_cash.plan_loop]
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, j) => buys.val.length - j.val)
    (inv := fun (calls, fees, marked, reserved, j) =>
      let rows := (buys.val.take j.val).map (purchase (J := J) date)
      j.val ≤ buys.val.length ∧ calls.val.length = start.val.length + 2 * j.val ∧
      history J date calls = history J date start ++
        rows.flatMap (Basket.debits (Acct.of m) (Acct.of l)) ∧
      fees.val = charges.val + (rows.map Purchase.commission).sum ∧
      marked.val = (rows.map Purchase.marked).sum ∧
      reserved.val = (rows.map Purchase.limit).sum)
  · rintro ⟨calls, fees, marked, reserved, j⟩ ⟨bound, len, hist, f, u, v⟩
    simp only [books.broker_cash.plan_loop.body]
    split
    · have lt : j.val < buys.val.length := by scalar_tac
      step with Slice.index_usize_spec buys j lt as ⟨p, eq⟩
      simp only [lift]
      cases hp : p.marked.checked_add p.commission
      · simp
      rename_i paid
      cases hl : p.limit.checked_add p.commission
      · simp
      rename_i atLimit
      step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new U64) paid (by simp; scalar_tac) as ⟨base, base_eq⟩
      step with purchase_costs p base (by simp [base_eq, added hp]) as ⟨basis, basis_eq⟩
      step with alloc.vec.Vec.push_spec calls _ (by omega) as ⟨a, ha⟩
      step with alloc.vec.Vec.push_spec a _ (by simp [ha]; omega) as ⟨b, hb⟩
      split
      · simp
      split
      · simp
      split
      · simp
      step as ⟨next, hj⟩
      rename_i _ m1 hm _ l1 hr _ c1 hc
      simp only [hj, List.take_succ_eq_append_getElem lt, ← eq, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
      refine ⟨by omega, by simp [hb, ha, len]; omega, ?_, ?_, ?_, ?_, by omega⟩
      · simp [history] at hist
        simp [history, hb, ha, hist, Basket.debits, call, BookCall.posting, purchase,
          basis_eq, added hp, added hl, List.flatMap_append]
      · rw [added hc, f, Nat.add_assoc]; rfl
      · rw [added hm, u]; rfl
      · rw [added hr, v]; rfl
    · have he : j.val = buys.val.length := by scalar_tac
      step with alloc.vec.Vec.push_spec calls _ (by omega) as ⟨a, ha⟩
      step with alloc.vec.Vec.push_spec a _ (by simp [ha]; omega) as ⟨b, hb⟩
      simp only [he, List.take_length] at f u v hist
      simp [history] at hist credited
      simp [history, hb, ha, hist, credited, afterSales, credits, call, BookCall.posting,
        basket, Basket.postings, gross_eq, f, charges_eq, u, v]
  · simp


def view (account : Usize) (opening purchased spread : U64) (plan : books.broker_cash.Plan) : CashView :=
  ⟨account, opening, plan.gross, purchased, plan.commissions, spread⟩

/-- The caller supplies opening balances, primitive bounds and successful
execution of the generated calls. The two posting histories and four
reported totals follow from the Rust builder itself. -/
theorem plan_cash {W : Type} (date : Date) (m l : Usize) (day : U64)
    (sales : Slice books.broker_cash.SaleRow) (buys : Slice books.broker_cash.Purchase) (spread cash : U64)
    (room : 2 * sales.val.length + 2 * buys.val.length + 4 ≤ Usize.max)
    (plan : books.broker_cash.Plan)
    (built : books.broker_cash.plan m l day sales buys spread = .ok (some plan))
    (r closing : books.Books) (opening : RustSpecBooks J W)
    (represented : RustBooks.Represents J r opening)
    (bounded : BookCall.PrefixBounds r.accounts.length opening (plan.calls.val.map (call date)))
    (success : BookCall.executeAll (J := J) r (plan.calls.val.map (call date)) = .ok (some closing))
    (marksOpen : m.val < r.accounts.length) (limitsOpen : l.val < r.accounts.length)
    (different : Acct.of m ≠ Acct.of l)
    (marksCash : cash.val = opening.holdings.cash (Acct.of m))
    (limitsCash : cash.val = opening.holdings.cash (Acct.of l)) :
    (do
      let atMarks ← (view m cash plan.marked spread plan).check closing
      let atLimits ← (view l cash plan.limits spread plan).check closing
      .ok (atMarks, atLimits)) ⦃ ok => ok = (true, true) ⦄ := by
  have generated := plan_spec J date m l day sales buys spread room
  rw [built, WP.spec_ok] at generated
  obtain ⟨posted, gross, marked, reserved, fees⟩ := generated
  apply Basket.both_checks (basket J date sales buys spread)
    (view m cash plan.marked spread plan) (view l cash plan.limits spread plan)
    r closing opening _ represented bounded success marksOpen limitsOpen different
  · rw [List.map_map]
    exact posted
  · exact ⟨marksCash, gross, marked, fees, rfl⟩
  · exact ⟨limitsCash, gross, reserved, fees, rfl⟩

end Merrillfront.BrokerCash.Native
