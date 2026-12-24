module

public import Merrillfront.Simulator.Ledger.Posts
public import Merrillfront.Simulator.Ledger.Figures

/-!
# One withdrawal

`ledger::withdraw` makes one withdrawal the household orders from an account. From a pretax account
(a plan) the gross leaves the plan's cash, what is withheld at the ledger's rate leaves the
household, the net joins the taxable account's cash, and the gross and the withholding go into the
year's income figures as a payment's withdrawals do (`ledger.distribute`): the specification's
`Household.withdraw`. From any other account (an untaxed shelter, say) it is a plain move of cash
into the taxable account, nothing withheld and the year's figures untouched: the books'
`transfer`. As the specification's `Household.withdraw` does, it is made only from an account that
holds the gross in cash; otherwise it is skipped and nothing changes. Both cases share one move of
cash (`ledger.move_cash`).

`withdraw_spec` says what every return leaves; `withdraw_laws` says what a withdrawal that was
made did, in plain terms (the cash and what was withheld add up to the gross, the figures are those
`distribute` gives, nothing else moves); `withdraw_posts` is its journal form: the books withdraw
the gross from the plan and deposit the net in the taxable account.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Withdraw

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Posts Merrillfront.Simulator.Ledger.Figures

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L : Type}

/-! ## 1. Accounts with one cash changed -/

theorem cashAt_set (A : List books.postings.Account) (a : ℕ) (x : books.postings.Account)
    (ha : a < A.length) (j : ℕ) :
    cashAt (A.set a x) j = if j = a then x.cash.val else cashAt A j := by
  unfold cashAt
  by_cases h : j = a
  · subst h; simp [ha]
  · simp [h, Ne.symm h]

theorem unitsOf_set_cash (A : List books.postings.Account) (a : ℕ) (x : books.postings.Account)
    (c : U64) (hx : A[a]? = some x) (j s : ℕ) :
    unitsOf (A.set a { x with cash := c }) j s = unitsOf A j s := by
  unfold unitsOf
  by_cases h : j = a
  · subst h
    have ha : j < A.length := by
      by_contra hn
      simp [List.getElem?_eq_none (by omega : A.length ≤ j)] at hx
    have e : A[j] = x := by rw [List.getElem?_eq_getElem ha] at hx; exact Option.some.inj hx
    simp [ha, e]
    rfl
  · simp [Ne.symm h]

theorem cashAt_get {A : List books.postings.Account} {a : ℕ} {x : books.postings.Account}
    (hx : A[a]? = some x) : cashAt A a = x.cash.val := by
  simp [cashAt, hx]

/-! ## 2. Moving cash between two accounts -/

/-- **Moving cash**: the `gross` leaves the account `f`, which holds it, and `net` joins the account
`t`. The bill, what is overdue, the number of accounts and every account's units stay. If `net` does
not fit `t`'s cash it is refused there, the gross gone from `f`. -/
theorem move_cash_spec (cash : books.ledger.Cash) (t f : Usize) (gross net : U64)
    (ht : t.val < cash.accounts.val.length) (hf : f.val < cash.accounts.val.length)
    (hge : gross.val ≤ cashAt cash.accounts.val f.val) :
    books.ledger.move_cash cash t f gross net ⦃ p =>
      p.2.bill = cash.bill ∧ p.2.overdue = cash.overdue ∧
      p.2.accounts.val.length = cash.accounts.val.length ∧
      (∀ j s, unitsOf p.2.accounts.val j s = unitsOf cash.accounts.val j s) ∧
      (top < cashAt cash.accounts.val t.val - (if t.val = f.val then gross.val else 0) + net.val →
        p.1 = .Err .Range ∧
        ∀ j, cashAt p.2.accounts.val j = cashAt cash.accounts.val j - (if j = f.val then gross.val else 0)) ∧
      (cashAt cash.accounts.val t.val - (if t.val = f.val then gross.val else 0) + net.val ≤ top →
        p.1 = .Ok () ∧
        ∀ j, cashAt p.2.accounts.val j = cashAt cash.accounts.val j - (if j = f.val then gross.val else 0) +
          (if j = t.val then net.val else 0)) ⦄ := by
  unfold books.ledger.move_cash
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, lift, bind_ok]
  apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec cash.accounts f hf)
  rintro ⟨x, back⟩ ⟨hx, hback⟩
  have hxo : cash.accounts.val[f.val]? = some x := by
    rw [hx]; exact List.getElem?_eq_getElem hf
  have hcx : cashAt cash.accounts.val f.val = x.cash.val := cashAt_get hxo
  have hge' : gross.val ≤ x.cash.val := by omega
  step as ⟨i, hi⟩
  set v := back { x with cash := i } with hv
  have hvset : v.val = cash.accounts.val.set f.val { x with cash := i } := by
    rw [hv, hback]; simp [alloc.vec.Vec.set_val_eq]
  have hvl : v.val.length = cash.accounts.val.length := by rw [hvset]; simp
  have hcv : ∀ j, cashAt v.val j =
      cashAt cash.accounts.val j - (if j = f.val then gross.val else 0) := by
    intro j
    rw [hvset, cashAt_set _ _ _ hf]
    by_cases hj : j = f.val
    · simp [hj, hi, hcx]
    · simp [hj]
  have huv : ∀ j s, unitsOf v.val j s = unitsOf cash.accounts.val j s := by
    intro j s; rw [hvset]; exact unitsOf_set_cash _ _ _ _ hxo j s
  have htv : t.val < v.val.length := by rw [hvl]; exact ht
  step with alloc.vec.Vec.index_usize_spec v t htv as ⟨y, hy⟩
  have hyo : v.val[t.val]? = some y := by
    rw [hy]; exact List.getElem?_eq_getElem htv
  have hcy : cashAt v.val t.val = y.cash.val := cashAt_get hyo
  have e := hcv t.val
  rw [hcy] at e
  have h := U64.checked_add_bv_spec y.cash net
  cases eq : U64.checked_add y.cash net with
  | none =>
    rw [eq] at h
    simp only at h
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, rfl, hvl, huv, fun _ => ⟨rfl, hcv⟩, fun hfit => ?_⟩
    exfalso
    rw [top_eq] at hfit
    omega
  | some v1 =>
    rw [eq] at h
    obtain ⟨h1, h2, -⟩ := h
    apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec v t htv)
    rintro ⟨a3, back1⟩ ⟨ha3, hback1⟩
    have ha3' : a3 = y := by rw [ha3, hy]
    subst ha3'
    set v2 := back1 { a3 with cash := v1 } with hv2
    have hv2set : v2.val = v.val.set t.val { a3 with cash := v1 } := by
      rw [hv2, hback1]; simp [alloc.vec.Vec.set_val_eq]
    have hv2l : v2.val.length = cash.accounts.val.length := by rw [hv2set]; simp [hvl]
    have hcv2 : ∀ j, cashAt v2.val j =
        cashAt cash.accounts.val j - (if j = f.val then gross.val else 0) +
          (if j = t.val then net.val else 0) := by
      intro j
      rw [hv2set, cashAt_set _ _ _ htv, ← hcv j]
      by_cases hj : j = t.val
      · subst hj; simp [h2, hcy]
      · simp [hj]
    have huv2 : ∀ j s, unitsOf v2.val j s = unitsOf cash.accounts.val j s := by
      intro j s; rw [hv2set, unitsOf_set_cash _ _ _ _ hyo j s]; exact huv j s
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, rfl, hv2l, huv2, fun hbig => ?_, fun _ => ⟨rfl, hcv2⟩⟩
    exfalso
    rw [top_eq] at hbig
    omega

/-! ## 3. What a withdrawal does -/

/-- What is withheld from a withdrawal of `gross` from an account: at the rate `withhold` from a
pretax account (`partV`, nothing if that does not fit), nothing from any other. -/
def heldV (taxed : Bool) (gross withhold : ℕ) : Option ℕ :=
  if taxed then partV gross withhold else some 0

/-- The year's figures after a withdrawal of `gross` withholding `w` toward the country `toward`
from the account `a`: from a pretax account what `distribute` makes of them, from any other account
the figures as they were. `run.1` says whether they took it. -/
def figuresRun (annual : books.ledger.Annual) (payee : Option Usize) (toward : Usize)
    (taxed : Bool) (gross w : ℕ) : Bool × List (List ℕ) × List (List ℕ) :=
  if taxed then
    distRun payee toward gross w (rowsOf annual.benefits) (rowsOf annual.withheld)
  else (true, rowsOf annual.benefits, rowsOf annual.withheld)

/-- **One withdrawal, for every return.** The bill, what is overdue, the number of accounts and every
account's units stay. Write `t` for whether the account `plan` is pretax.

* It is skipped, nothing changed, when the account holds less cash than the gross.
* Otherwise, when what is withheld (`heldV`: at `withhold` from a pretax account, nothing from any
  other) does not fit or is more than the gross, it is refused and nothing changes.
* Otherwise, with `w` withheld, the gross leaves the account's cash; if the net `gross - w` does not
  fit the taxable account's cash it is refused there, the gross gone.
* Otherwise the net joins the taxable account's cash, and the year's figures are what `figuresRun`
  makes of them: from a pretax account what `distribute` makes of them, from any other account the
  figures as they were, untouched. When they take it, the withdrawal gives `w`; when not, `Unfit`. -/
theorem withdraw_spec (cash : books.ledger.Cash) (annual : books.ledger.Annual)
    (taxable plan : Usize) (gross : U64) (pretax : alloc.vec.Vec Bool) (withhold : U64)
    (plans : alloc.vec.Vec (Option Usize)) (died : Array (Option Usize) 2#usize) (toward : Usize)
    (htax : taxable.val < cash.accounts.val.length) (hplan : plan.val < cash.accounts.val.length)
    (hpre : plan.val < pretax.val.length)
    (hpe : pretax.val[plan.val]! = true → plan.val < plans.val.length)
    (hq : ∀ q, plans.val[plan.val]! = some q → q.val < 2) :
    books.ledger.withdraw cash annual taxable plan gross pretax withhold plans died toward ⦃ p =>
      p.2.1.bill = cash.bill ∧ p.2.1.overdue = cash.overdue ∧
      p.2.1.accounts.val.length = cash.accounts.val.length ∧
      (∀ j s, unitsOf p.2.1.accounts.val j s = unitsOf cash.accounts.val j s) ∧
      (cashAt cash.accounts.val plan.val < gross.val →
        p.1 = .Ok none ∧ p.2.1 = cash ∧ p.2.2 = annual) ∧
      (gross.val ≤ cashAt cash.accounts.val plan.val →
        (heldV pretax.val[plan.val]! gross.val withhold.val = none →
          p.1 = .Err (.Refused .Range) ∧ p.2.1 = cash ∧ p.2.2 = annual) ∧
        ∀ w, heldV pretax.val[plan.val]! gross.val withhold.val = some w →
          (gross.val < w → p.1 = .Err (.Refused .Range) ∧ p.2.1 = cash ∧ p.2.2 = annual) ∧
          (w ≤ gross.val →
            (top < cashAt cash.accounts.val taxable.val - (if taxable.val = plan.val then gross.val else 0) +
                (gross.val - w) →
              p.1 = .Err (.Refused .Range) ∧ p.2.2 = annual ∧
              ∀ j, cashAt p.2.1.accounts.val j =
                cashAt cash.accounts.val j - (if j = plan.val then gross.val else 0)) ∧
            (cashAt cash.accounts.val taxable.val - (if taxable.val = plan.val then gross.val else 0) +
                (gross.val - w) ≤ top →
              (∀ j, cashAt p.2.1.accounts.val j =
                cashAt cash.accounts.val j - (if j = plan.val then gross.val else 0) +
                  (if j = taxable.val then gross.val - w else 0)) ∧
              ((figuresRun annual (payeeOf plans died plan.val) toward pretax.val[plan.val]! gross.val w).1 = true →
                ∃ x : U64, p.1 = .Ok (some x) ∧ x.val = w) ∧
              ((figuresRun annual (payeeOf plans died plan.val) toward pretax.val[plan.val]! gross.val w).1 = false →
                p.1 = .Err .Unfit) ∧
              rowsOf p.2.2.benefits = (figuresRun annual (payeeOf plans died plan.val) toward pretax.val[plan.val]! gross.val w).2.1 ∧
              rowsOf p.2.2.withheld = (figuresRun annual (payeeOf plans died plan.val) toward pretax.val[plan.val]! gross.val w).2.2 ∧
              rowsOf p.2.2.leave = rowsOf annual.leave ∧
              (pretax.val[plan.val]! = false → p.2.2 = annual)))) ⦄ := by
  unfold books.ledger.withdraw
  simp only [alloc.vec.Vec.index_slice_index]
  step with alloc.vec.Vec.index_usize_spec cash.accounts plan hplan as ⟨x, hx⟩
  have hxo : cash.accounts.val[plan.val]? = some x := by
    rw [hx]; exact List.getElem?_eq_getElem hplan
  have hcx : cashAt cash.accounts.val plan.val = x.cash.val := cashAt_get hxo
  split
  · rename_i hlt
    have hlt' : x.cash.val < gross.val := by scalar_tac
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun hge => ?_⟩
    omega
  rename_i hge0
  have hge' : gross.val ≤ x.cash.val := by scalar_tac
  have hge : gross.val ≤ cashAt cash.accounts.val plan.val := by omega
  step with alloc.vec.Vec.index_usize_spec pretax plan hpre as ⟨b, hb⟩
  have hbv : pretax.val[plan.val]! = b := by
    rw [hb]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hpre]
  rw [hbv]
  have hnolt : ¬ cashAt cash.accounts.val plan.val < gross.val := by omega
  split
  · -- a pretax account: withheld at the rate, into the year's figures
    rename_i hbt
    subst hbt
    apply WP.spec_bind (part_spec gross withhold)
    intro o ho
    cases o with
    | none =>
      apply (WP.spec_ok _).mpr
      refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun h => absurd h hnolt, fun _ => ⟨fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩⟩
      intro w hw
      simp only [heldV, ite_true] at hw
      simp at ho
      rw [← ho] at hw
      cases hw
    | some cents =>
      simp only [Option.map_some] at ho
      have hheld : ∀ w, heldV true gross.val withhold.val = some w → w = cents.val := by
        intro w hw; simp only [heldV, ite_true] at hw; rw [← ho] at hw; cases hw; rfl
      have hheld' : heldV true gross.val withhold.val ≠ none := by
        simp only [heldV, ite_true]; rw [← ho]; simp
      dsimp only
      split
      · rename_i hgt
        have hgt' : gross.val < cents.val := by scalar_tac
        apply (WP.spec_ok _).mpr
        refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun h => absurd h hnolt, fun _ =>
          ⟨fun hn => absurd hn hheld', fun w hw => ?_⟩⟩
        have := hheld w hw
        subst this
        exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun hle => absurd hle (by omega)⟩
      · rename_i hle
        have hle' : cents.val ≤ gross.val := by scalar_tac
        step as ⟨i, hi⟩
        apply WP.spec_bind (move_cash_spec cash taxable plan gross i htax hplan hge)
        rintro ⟨r, cash1⟩ ⟨hb1, ho1, hl1, hu1, hbig1, hfit1⟩
        cases r with
        | Err fault =>
          by_cases hfits : cashAt cash.accounts.val taxable.val -
              (if taxable.val = plan.val then gross.val else 0) + i.val ≤ top
          · have := (hfit1 hfits).1; cases this
          obtain ⟨hr, hc⟩ := hbig1 (by omega)
          cases hr
          apply (WP.spec_ok _).mpr
          refine ⟨hb1, ho1, hl1, hu1, fun h => absurd h hnolt, fun _ =>
            ⟨fun hn => absurd hn hheld', fun w hw => ?_⟩⟩
          have := hheld w hw
          subst this
          refine ⟨fun h => absurd h (by omega), fun _ => ⟨fun _ => ⟨rfl, rfl, hc⟩, fun hf => ?_⟩⟩
          exfalso; apply hfits; rw [hi]; exact hf
        | Ok u =>
          by_cases hfits : cashAt cash.accounts.val taxable.val -
              (if taxable.val = plan.val then gross.val else 0) + i.val ≤ top
          swap
          · have := (hbig1 (by omega)).1; cases this
          have hc := (hfit1 hfits).2
          apply WP.spec_bind (payee_spec plans died plan (hpe hbv) hq)
          rintro _ rfl
          apply WP.spec_bind (distribute_spec annual _ gross cents toward (payeeOf_two hq))
          rintro ⟨r, annual1⟩ ⟨hr, hben, hw', hleave⟩
          apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
          intro cf hcf
          have hcv : ∀ j, cashAt cash1.accounts.val j =
              cashAt cash.accounts.val j - (if j = plan.val then gross.val else 0) +
                (if j = taxable.val then gross.val - cents.val else 0) := by
            intro j; rw [hc j, hi]
          cases r with
          | Ok u' =>
            dsimp only at hcf
            subst hcf
            dsimp only
            apply (WP.spec_ok _).mpr
            refine ⟨hb1, ho1, hl1, hu1, fun h => absurd h hnolt, fun _ =>
              ⟨fun hn => absurd hn hheld', fun w hw => ?_⟩⟩
            have := hheld w hw
            subst this
            refine ⟨fun h => absurd h (by omega), fun _ => ⟨fun hbig => ?_, fun _ =>
              ⟨hcv, fun _ => ⟨cents, rfl, rfl⟩, fun hf => ?_, by simpa [figuresRun] using hben,
                by simpa [figuresRun] using hw', hleave, fun h => by cases h⟩⟩⟩
            · exfalso; rw [← hi] at hbig; omega
            · simp only [figuresRun, ite_true] at hf
              rw [hf] at hr
              simp at hr
          | Err f =>
            dsimp only at hcf
            subst hcf
            dsimp only
            simp only [from_residual_same, bind_ok]
            apply (WP.spec_ok _).mpr
            refine ⟨hb1, ho1, hl1, hu1, fun h => absurd h hnolt, fun _ =>
              ⟨fun hn => absurd hn hheld', fun w hw => ?_⟩⟩
            have := hheld w hw
            subst this
            refine ⟨fun h => absurd h (by omega), fun _ => ⟨fun hbig => ?_, fun _ =>
              ⟨hcv, fun ht => ?_, fun hf => ?_, by simpa [figuresRun] using hben,
                by simpa [figuresRun] using hw', hleave, fun h => by cases h⟩⟩⟩
            · exfalso; rw [← hi] at hbig; omega
            · simp only [figuresRun, ite_true] at ht
              rw [ht] at hr
              simp at hr
            · simp only [figuresRun, ite_true] at hf
              rw [hf] at hr
              simp at hr
              rw [hr]
  · -- any other account: a plain move, nothing withheld, the figures untouched
    rename_i hbf
    have hbf' : b = false := by simpa using hbf
    subst hbf'
    have hheld : ∀ w, heldV false gross.val withhold.val = some w → w = 0 := by
      intro w hw; simp only [heldV] at hw; cases hw; rfl
    have hheld' : heldV false gross.val withhold.val ≠ none := by simp [heldV]
    apply WP.spec_bind (move_cash_spec cash taxable plan gross gross htax hplan hge)
    rintro ⟨r, cash1⟩ ⟨hb1, ho1, hl1, hu1, hbig1, hfit1⟩
    cases r with
    | Err fault =>
      by_cases hfits : cashAt cash.accounts.val taxable.val -
          (if taxable.val = plan.val then gross.val else 0) + gross.val ≤ top
      · have := (hfit1 hfits).1; cases this
      obtain ⟨hr, hc⟩ := hbig1 (by omega)
      cases hr
      apply (WP.spec_ok _).mpr
      refine ⟨hb1, ho1, hl1, hu1, fun h => absurd h hnolt, fun _ =>
        ⟨fun hn => absurd hn hheld', fun w hw => ?_⟩⟩
      have := hheld w hw
      subst this
      refine ⟨fun h => absurd h (by omega), fun _ => ⟨fun _ => ⟨rfl, rfl, hc⟩, fun hf => ?_⟩⟩
      exfalso; apply hfits; simpa using hf
    | Ok u =>
      by_cases hfits : cashAt cash.accounts.val taxable.val -
          (if taxable.val = plan.val then gross.val else 0) + gross.val ≤ top
      swap
      · have := (hbig1 (by omega)).1; cases this
      have hc := (hfit1 hfits).2
      apply (WP.spec_ok _).mpr
      refine ⟨hb1, ho1, hl1, hu1, fun h => absurd h hnolt, fun _ =>
        ⟨fun hn => absurd hn hheld', fun w hw => ?_⟩⟩
      have := hheld w hw
      subst this
      refine ⟨fun h => absurd h (by omega), fun _ => ⟨fun hbig => ?_, fun _ =>
        ⟨fun j => by rw [hc j]; simp, fun _ => ⟨0#u64, rfl, rfl⟩, fun hf => ?_, by simp [figuresRun],
          by simp [figuresRun], rfl, fun _ => rfl⟩⟩⟩
      · exfalso; simp only [Nat.sub_zero] at hbig; omega
      · simp [figuresRun] at hf

/-! ## 3. A withdrawal that was made, in plain terms -/

/-- A figure step that went through: the country is one of the two, the gross went into the
person's fourth benefit row (`post`), the withholding into the person's withheld toward the
country. -/
theorem distRun_true {q : Option Usize} {toward : Usize} {g h : ℕ} {ben w : List (List ℕ)}
    (hr : (distRun q toward g h ben w).1 = true) :
    ∃ q', toward.val ≤ 1 ∧ q = some q' ∧
      post ben q' 3#usize g = some (distRun q toward g h ben w).2.1 ∧
      post w q' toward h = some (distRun q toward g h ben w).2.2 := by
  unfold distRun at hr ⊢
  by_cases ht : toward > 1#usize
  · simp [ht] at hr
  have ht' : toward.val ≤ 1 := by scalar_tac
  simp only [ht, ite_false] at hr ⊢
  cases q with
  | none => simp at hr
  | some q' =>
  refine ⟨q', ht', rfl, ?_⟩
  cases hp : post ben q' 3#usize g with
  | none => simp [hp] at hr
  | some ben' =>
    cases hs : post w q' toward h with
    | none => simp [hp, hs] at hr
    | some w' => simp [hp, hs]

/-- An indicator summed over the accounts is its amount, for an account among them. -/
theorem sum_ite_at (n a d : ℕ) (ha : a < n) :
    (∑ j ∈ Finset.range n, if j = a then d else 0) = d := by
  rw [Finset.sum_ite_eq' (Finset.range n) a (fun _ => d)]
  simp [ha]

/-- **What a withdrawal that was made did** (`withdraw_spec`, read for a return of `some x`). The
account held the gross; `x` is what was withheld (`heldV`: at the ledger's rate from a pretax
account, nothing from any other) and at most the gross.

* Each account's cash plus what it gave equals its cash before plus what it got: the account gave
  the gross, the taxable account got the net, `gross - x`; no other account moved. So the cash of all
  the accounts plus what was withheld is what the accounts held before: the withholding is all that
  left them.
* The units, the bill and what is overdue stay.
* From a pretax account the year's figures are what `distribute` gives: the gross into the fourth
  benefit row of the person the plan names, and the withholding into that person's withheld toward
  the country `toward`, one of the two; the leave stays.
* From any other account nothing was withheld and the year's figures are untouched: a plain move of
  cash. -/
theorem withdraw_laws (cash : books.ledger.Cash) (annual : books.ledger.Annual)
    (taxable plan : Usize) (gross : U64) (pretax : alloc.vec.Vec Bool) (withhold : U64)
    (plans : alloc.vec.Vec (Option Usize)) (died : Array (Option Usize) 2#usize) (toward : Usize)
    (htax : taxable.val < cash.accounts.val.length) (hplan : plan.val < cash.accounts.val.length)
    (hpre : plan.val < pretax.val.length)
    (hpe : pretax.val[plan.val]! = true → plan.val < plans.val.length)
    (hq : ∀ q, plans.val[plan.val]! = some q → q.val < 2) :
    books.ledger.withdraw cash annual taxable plan gross pretax withhold plans died toward ⦃ p =>
      ∀ x, p.1 = .Ok (some x) →
        gross.val ≤ cashAt cash.accounts.val plan.val ∧
        heldV pretax.val[plan.val]! gross.val withhold.val = some x.val ∧ x.val ≤ gross.val ∧
        (∀ j, cashAt p.2.1.accounts.val j + (if j = plan.val then gross.val else 0) =
          cashAt cash.accounts.val j + (if j = taxable.val then gross.val - x.val else 0)) ∧
        (∑ j ∈ Finset.range cash.accounts.val.length, cashAt p.2.1.accounts.val j) + x.val =
          ∑ j ∈ Finset.range cash.accounts.val.length, cashAt cash.accounts.val j ∧
        p.2.1.accounts.val.length = cash.accounts.val.length ∧
        (∀ j s, unitsOf p.2.1.accounts.val j s = unitsOf cash.accounts.val j s) ∧
        p.2.1.bill = cash.bill ∧ p.2.1.overdue = cash.overdue ∧
        (pretax.val[plan.val]! = true →
          ∃ q, toward.val ≤ 1 ∧ payeeOf plans died plan.val = some q ∧
            post (rowsOf annual.benefits) q 3#usize gross.val = some (rowsOf p.2.2.benefits) ∧
            post (rowsOf annual.withheld) q toward x.val = some (rowsOf p.2.2.withheld) ∧
            rowsOf p.2.2.leave = rowsOf annual.leave) ∧
        (pretax.val[plan.val]! = false → x.val = 0 ∧ p.2.2 = annual) ⦄ := by
  apply WP.spec_mono (withdraw_spec cash annual taxable plan gross pretax withhold plans died toward htax
    hplan hpre hpe hq)
  rintro p ⟨hbill, hov, hlen, hunits, hskip, hmade⟩ x hx
  have hge : gross.val ≤ cashAt cash.accounts.val plan.val := by
    by_contra h
    rw [(hskip (by omega)).1] at hx; cases hx
  obtain ⟨hnone, hsome⟩ := hmade hge
  cases hpv : heldV pretax.val[plan.val]! gross.val withhold.val with
  | none => rw [(hnone hpv).1] at hx; cases hx
  | some w =>
    obtain ⟨hgt, hle⟩ := hsome w hpv
    by_cases hwg : w ≤ gross.val
    swap
    · rw [(hgt (by omega)).1] at hx; cases hx
    obtain ⟨hbig, hfit⟩ := hle hwg
    by_cases hf : cashAt cash.accounts.val taxable.val - (if taxable.val = plan.val then gross.val else 0) +
        (gross.val - w) ≤ top
    swap
    · rw [(hbig (by omega)).1] at hx; cases hx
    obtain ⟨hcash, hok, hunfit, hben, hwh, hleave, hann⟩ := hfit hf
    cases hrun : (figuresRun annual (payeeOf plans died plan.val) toward pretax.val[plan.val]! gross.val w).1 with
    | false => rw [hunfit hrun] at hx; cases hx
    | true =>
      obtain ⟨y, hy, hyw⟩ := hok hrun
      have hxw : x.val = w := by
        rw [hy] at hx; injection hx with hx; injection hx with hx; rw [← hx]; exact hyw
      have hmove : ∀ j, cashAt p.2.1.accounts.val j + (if j = plan.val then gross.val else 0) =
          cashAt cash.accounts.val j + (if j = taxable.val then gross.val - x.val else 0) := by
        intro j
        rw [hcash j, hxw]
        by_cases hj : j = plan.val
        · subst hj; simp only [ite_true]; split <;> omega
        · simp only [hj, ite_false]; omega
      refine ⟨hge, by rw [hxw], by omega, hmove, ?_, hlen, hunits, hbill, hov, fun ht => ?_, fun hf' => ?_⟩
      · have hs := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.range cash.accounts.val.length) => hmove j)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ite_at _ _ _ hplan,
          sum_ite_at _ _ _ htax] at hs
        omega
      · have hrun' := hrun
        simp only [figuresRun, ht, ite_true] at hrun'
        obtain ⟨q, hto, hq', hpost, hw2⟩ := distRun_true hrun'
        refine ⟨q, hto, hq', ?_, ?_, hleave⟩
        · rw [hben]; simp only [figuresRun, ht, ite_true]; exact hpost
        · rw [hwh, hxw]; simp only [figuresRun, ht, ite_true]; exact hw2
      · rw [hf'] at hpv
        simp only [heldV] at hpv
        cases hpv
        exact ⟨hxw, hann hf'⟩

/-! ## 4. The journal form -/

section Posts

variable {M : Spec J P Sec W N L}

/-- Cash that left one account and cash that joined another, nothing else changed: one `withdraw`,
then one `deposit`. -/
theorem moved_posted {b : Books J P (Fin N) Sec W} {A A' : alloc.vec.Vec books.postings.Account}
    {lots : L} (hb : Ties M b A lots) (hlen : A'.val.length = A.val.length)
    {a t d e : ℕ} (ha : a < N) (ht : t < N) (hd : d ≤ cashOf A.val a)
    (hc : ∀ j, cashOf A'.val j = cashOf A.val j - (if j = a then d else 0) + (if j = t then e else 0)) :
    Posted M b A A' lots := by
  have hca : b.holdings.cash ⟨a, ha⟩ = cashOf A.val a := by rw [hb.2.2]
  set b1 := withCash b (Function.update b.holdings.cash ⟨a, ha⟩ (b.holdings.cash ⟨a, ha⟩ - d)) with hb1
  set b2 := withCash b1 (Function.update b1.holdings.cash ⟨t, ht⟩ (b1.holdings.cash ⟨t, ht⟩ + e)) with hb2
  have h1 : b.run [Books.Op.withdraw ⟨a, ha⟩ d] = some (b1, 0 + 0) :=
    run_snoc (e := []) (k1 := 0) (by simp [Books.run]) (withdraw_step b _ d (by rw [hca]; exact hd))
  refine ⟨[Books.Op.withdraw ⟨a, ha⟩ d, Books.Op.deposit ⟨t, ht⟩ e], b2, 0 + 0 + 0,
    run_snoc (e := [Books.Op.withdraw ⟨a, ha⟩ d]) h1 (deposit_step b1 _ e), ⟨hb.1, ?_, ?_⟩, hlen⟩
  · rw [hb2, M.rep_cash, hb1, M.rep_cash]; exact hb.2.1
  · funext j
    rw [hb2, withCash_cash, hb1, withCash_cash, hc j.val]
    have hbj : ∀ k : Fin N, b.holdings.cash k = cashOf A.val k.val := fun k => by rw [hb.2.2]
    by_cases hjt : j = ⟨t, ht⟩
    · subst hjt
      simp only [Function.update_self]
      by_cases hta : (⟨t, ht⟩ : Fin N) = ⟨a, ha⟩
      · have : t = a := by simpa using hta
        subst this
        simp [hbj]
      · have : t ≠ a := fun e => hta (by simp [e])
        simp [this, hbj]
    · have hjt' : j.val ≠ t := fun e => hjt (Fin.ext e)
      rw [Function.update_of_ne hjt]
      by_cases hja : j = ⟨a, ha⟩
      · subst hja
        simp [hjt', hbj]
      · have hja' : j.val ≠ a := fun e => hja (Fin.ext e)
        simp [Function.update_of_ne hja, hja', hjt', hbj]

/-- **The journal form of a withdrawal**, for every return: the books in step with the accounts and
the real lots before are moved, by entries that replay on them, to books in step with the accounts
after and the same lots. A withdrawal that was made withdraws the gross from the account and
deposits the net in the taxable account (what was withheld leaves the books); one refused at the
taxable account withdraws the gross alone; one skipped or refused before posts nothing. -/
theorem withdraw_posts (cash : books.ledger.Cash) (annual : books.ledger.Annual)
    (taxable plan : Usize) (gross : U64) (pretax : alloc.vec.Vec Bool) (withhold : U64)
    (plans : alloc.vec.Vec (Option Usize)) (died : Array (Option Usize) 2#usize) (toward : Usize)
    (htax : taxable.val < cash.accounts.val.length) (hplan : plan.val < cash.accounts.val.length)
    (hpre : plan.val < pretax.val.length)
    (hpe : pretax.val[plan.val]! = true → plan.val < plans.val.length)
    (hq : ∀ q, plans.val[plan.val]! = some q → q.val < 2)
    (hlN : cash.accounts.val.length ≤ N) {b : Books J P (Fin N) Sec W} {lots : L}
    (hb : Ties M b cash.accounts lots) :
    books.ledger.withdraw cash annual taxable plan gross pretax withhold plans died toward ⦃ p =>
      Posted M b cash.accounts p.2.1.accounts lots ⦄ := by
  apply WP.spec_mono (withdraw_spec cash annual taxable plan gross pretax withhold plans died toward htax
    hplan hpre hpe hq)
  rintro p ⟨-, -, hlen, -, hskip, hmade⟩
  have hcO : ∀ (A : alloc.vec.Vec books.postings.Account) j, cashOf A.val j = cashAt A.val j :=
    fun _ _ => rfl
  by_cases hs : cashAt cash.accounts.val plan.val < gross.val
  · rw [(hskip hs).2.1]; exact posted_refl hb
  have hge : gross.val ≤ cashAt cash.accounts.val plan.val := by omega
  obtain ⟨hnone, hsome⟩ := hmade hge
  cases hpv : heldV pretax.val[plan.val]! gross.val withhold.val with
  | none => rw [(hnone hpv).2.1]; exact posted_refl hb
  | some w =>
    obtain ⟨hgt, hle⟩ := hsome w hpv
    by_cases hwg : w ≤ gross.val
    swap
    · rw [(hgt (by omega)).2.1]; exact posted_refl hb
    obtain ⟨hbig, hfit⟩ := hle hwg
    by_cases hf : cashAt cash.accounts.val taxable.val - (if taxable.val = plan.val then gross.val else 0) +
        (gross.val - w) ≤ top
    · obtain ⟨hcash, -⟩ := hfit hf
      exact moved_posted (a := plan.val) (t := taxable.val) (d := gross.val) (e := gross.val - w) hb hlen
        (by omega) (by omega) (by rw [hcO]; exact hge) (fun j => by rw [hcO, hcO, hcash j])
    · obtain ⟨-, -, hcash⟩ := hbig (by omega)
      exact moved_posted (a := plan.val) (t := taxable.val) (d := gross.val) (e := 0) hb hlen
        (by omega) (by omega) (by rw [hcO]; exact hge)
        (fun j => by rw [hcO, hcO, hcash j]; simp)

end Posts

/-! ## The withdrawal's phase on the model book -/

section Phase

variable {M : Spec J P Sec W N L} {S : Type}

/-- What a withdrawal needs of its arguments, on a ledger of `n` accounts: the taxable account and the
account drawn on are among them, the account has a `pretax` entry, and a pretax account names an owner
among two. -/
def DrawPre (n : ℕ) (a : DrawArgs) : Prop :=
  a.taxable.val < n ∧ a.plan.val < n ∧ a.plan.val < a.pretax.val.length ∧
    (a.pretax.val[a.plan.val]! = true → a.plan.val < a.plans.val.length) ∧
    (∀ q, a.plans.val[a.plan.val]! = some q → q.val < 2)

/-- **A withdrawal's phase returns** for every outcome (`Unfit` included: the model book, not the
phase, panics on it): it appends its entries to the journal, leaves as many accounts and the real
lots as they were. -/
theorem withdrawPhase_returns (s : MState M S) (a : DrawArgs)
    (hpre : DrawPre s.g.cash.accounts.val.length a) (hlN : s.g.cash.accounts.val.length ≤ N) :
    ∃ r s', withdrawPhase s a = Result.ok (r, s') ∧ (mjournal (M := M) (S := S)).appends s s' ∧
      s'.g.cash.accounts.val.length = s.g.cash.accounts.val.length ∧ s'.lots = s.lots := by
  obtain ⟨htax, hplan, hp, hpe, hq⟩ := hpre
  unfold withdrawPhase
  obtain ⟨out, hout, hpost⟩ := spec_ok_val (withdraw_posts s.g.cash s.g.annual a.taxable a.plan a.gross
    a.pretax a.withhold a.plans s.g.who.died a.toward htax hplan hp hpe hq hlN (b := journal.books s.g) (lots := s.lots)
    ⟨s.inv, s.rep, rfl⟩)
  rw [hout]
  obtain ⟨r, cash', annual'⟩ := out
  obtain ⟨e, b', k, hrun, ⟨hinv, hrep, hc⟩, hlen⟩ := hpost
  obtain ⟨s', hs'⟩ := finish_returns s { s.g with cash := cash', annual := annual' } s.lots hinv (e, b')
    ⟨⟨k, hrun⟩, withCash_eq_self _ _ hc, hrep⟩
  obtain ⟨-, p, -, hg, hl, -⟩ := finish_spec hs'
  refine ⟨r, s', ?_, finish_appends hs', by rw [hg]; exact hlen, hl⟩
  simp only [bind_ok]
  simp [hs']

end Phase

end Merrillfront.Simulator.Ledger.Withdraw
