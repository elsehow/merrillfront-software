module

public import Merrillfront.Simulator.Ledger.PayPosts

/-!
# The model book returns

`model_operations` says that whatever the model book returns appends to the journal. A model book
that failed everywhere would satisfy it. `model_total` is the other half: the model book returns
where the shell does.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Total

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.Posts
  Merrillfront.Simulator.Ledger.PayPosts Merrillfront.Monthly.Scheduled monthly.scheduled

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L S : Type}
  {Level Spending Market Paid Receipt E A : Type}

/-- **The model book returns whenever the shell's integer function does.** For every conversion and
report `C` (arbitrary), under the two journal contracts of the lots, each of the seven methods of
the book that touch the books returns, and what it returns appends to the journal
(`mjournal.appends s s'`: the entries of the state before are a prefix of those after). A model
that failed everywhere satisfies none of the seven clauses: each one asserts `= Result.ok _`.

The seven clauses, in the form each method really has:
* `rebalance`: for arguments satisfying `ReviewPre`, it returns either `Ok ()` or the refusal
  `C.refuse f` the review's fault `f` gives (a plan that faults); both leave appended entries.
* `record_wages`, `record_income`, `grow`, `assess`: if the conversions return and the integer
  function of the ghost returns `Ok`, the method returns. An integer function that returns `Err`
  is a `fail` in the model and a panic in the shell (the shell expects these to fit).
* `pay`: for arguments satisfying `PayPre` the integer payment returns (`payPhase_returns`); a
  refusal or a payment returns and appends; the one outcome that does not is `Failure::Unfit`
  (a pretax withdrawal that does not fit the year's figures), which is `fail` in the model and a
  panic in the shell. The clause says so: `Unfit` is `fail`, every other outcome returns.
* `pass_at_death`: no death returns the state itself; a death satisfying `DeathPre` (a decedent among two owners, and the lots' passing in range) returns.

What remains assumed, and nothing else:
* `LotsJournal I U M` and `BequestJournal BI M canada person`: what the real taxable lot code
  does at the journal level (the pieces and the paid cents of a sale, the one acquisition of a
  purchase, the entries of a bequest). They are to be proved of the real lots when the lots'
  bookkeeping is in the proved crate.
* For each method, that the shell method is the model method for the real conversions: for
  `rebalance`, `pay`, `grow`, `pass_at_death` and `assess` that the shell's float-to-integer
  conversions and reports are `C`'s (a `Conv` is arbitrary here), and for `record_wages` and
  `record_income` the same.
* The `Pre` conditions are about the arguments the conversions give (accounts named by the
  spending order, a decedent among two owners, and so on); they are assumed here, and the shell
  is to be read for each where it builds those arguments.

Sheltered accounts' units are ledger state outside the books, governed by `trade_laws` and
`draw_laws`, not by the journal: the journal's books hold the taxable lots and every account's
cash. -/
theorem model_total {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    {BI : books.ledger.Bequest L} {AI : books.ledger.Assessor A} {canada : J} {person : Fin 2 → P}
    (hj : LotsJournal I U M) (hb : BequestJournal BI M canada person)
    (C : Conv M S Level Spending Market Paid Receipt E A) :
    -- the review
    (∀ (s : MState M S) m lv tg sp, ReviewPre M s (C.reviewArgs s m lv tg) →
      (∃ s', (modelBook I BI AI C).rebalance s m lv tg sp = Result.ok (core.result.Result.Ok (), s') ∧
          (mjournal (M := M) (S := S)).appends s s') ∨
      (∃ f s', (modelBook I BI AI C).rebalance s m lv tg sp =
          Result.ok (core.result.Result.Err (C.refuse f), s') ∧ (mjournal (M := M) (S := S)).appends s s')) ∧
    -- the wages
    (∀ (s : MState M S) m lv sp w, C.wages s m lv sp = Result.ok w →
      (w = none → (modelBook I BI AI C).record_wages s m lv sp = Result.ok s) ∧
      ∀ cents fx u g', w = some (cents, fx) →
        s.g.recordPay cents fx = Result.ok (core.result.Result.Ok u, g') →
        ∃ s', (modelBook I BI AI C).record_wages s m lv sp = Result.ok s' ∧
          (mjournal (M := M) (S := S)).appends s s') ∧
    -- the income
    (∀ (s : MState M S) lv sp w, C.income s lv sp = Result.ok w →
      (w = none → (modelBook I BI AI C).record_income s lv sp = Result.ok s) ∧
      ∀ facts fx credits g', w = some (facts, fx) →
        s.g.recordIncome facts fx = Result.ok (core.result.Result.Ok credits, g') →
        ∃ s', (modelBook I BI AI C).record_income s lv sp = Result.ok s' ∧
          (mjournal (M := M) (S := S)).appends s s') ∧
    -- the payment
    (∀ (s : MState M S) m lv sp, PayPre M s (C.payArgs s m lv sp) →
      ∃ r s0, payPhase I s (C.payArgs s m lv sp) = Result.ok (r, s0) ∧
        (mjournal (M := M) (S := S)).appends s s0 ∧
        (r = core.result.Result.Err books.ledger.Failure.Unfit →
          (modelBook I BI AI C).pay s m lv sp = Result.fail Error.panic) ∧
        (r ≠ core.result.Result.Err books.ledger.Failure.Unfit →
          ∃ res s', (modelBook I BI AI C).pay s m lv sp = Result.ok (res, s') ∧
            (mjournal (M := M) (S := S)).appends s s')) ∧
    -- the growth
    (∀ (s : MState M S) sp mk u g',
      s.g.grow (C.growArgs s sp mk).taxable (C.growArgs s sp mk).units (C.growArgs s sp mk).quote
        (C.growArgs s sp mk).rates (C.growArgs s sp mk).weights (C.growArgs s sp mk).before
        (C.growArgs s sp mk).after = Result.ok (core.result.Result.Ok u, g') →
      ∃ s', (modelBook I BI AI C).grow s sp mk = Result.ok s' ∧
        (mjournal (M := M) (S := S)).appends s s') ∧
    -- the death
    (∀ (s : MState M S) m lv d, C.death s m lv = Result.ok d →
      (d = none → (modelBook I BI AI C).pass_at_death s m lv = Result.ok s) ∧
      ∀ a, d = some a → DeathPre BI M s a →
        ∃ s', (modelBook I BI AI C).pass_at_death s m lv = Result.ok s' ∧
          (mjournal (M := M) (S := S)).appends s s') ∧
    -- the year's close
    (∀ (s : MState M S) m lv last receipt closed g',
      s.g.close AI (C.assessor s m lv) m (C.closeArgs s m lv last).level (C.closeArgs s m lv last).fx
        (C.closeArgs s m lv last).marks =
          Result.ok (core.result.Result.Ok closed, g') →
      ∃ s', (modelBook I BI AI C).assess s m lv last receipt = Result.ok (s', C.estate s closed receipt) ∧
        (mjournal (M := M) (S := S)).appends s s') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s m lv tg sp hpre
    obtain ⟨r, s', hph, hap⟩ := reviewPhase_returns hj s _ hpre
    cases r with
    | Ok fee =>
      left
      exact ⟨{ s' with shell := C.afterReview s fee }, by simp only [modelBook, hph, bind_ok]; rfl, hap⟩
    | Err f =>
      right
      exact ⟨f, s', by simp only [modelBook, hph, bind_ok]; rfl, hap⟩
  · intro s m lv sp w hw
    refine ⟨fun hn => ?_, fun cents fx u g' hs hr => ?_⟩
    · subst hn
      simp only [modelBook, hw, bind_ok]
    · subst hs
      obtain ⟨s', hk⟩ := keep_returns s g' s.shell (recordPay_keeps s.g cents fx _ g' hr)
      refine ⟨s', ?_, ?_⟩
      · simp only [modelBook, hw, bind_ok, hr]
        exact hk
      · rw [mjournal_appends, (keep_spec hk).1]
        exact Ghost.recordPay_preserves s.g cents fx _ _ hr
  · intro s lv sp w hw
    refine ⟨fun hn => ?_, fun facts fx credits g' hs hr => ?_⟩
    · subst hn
      simp only [modelBook, hw, bind_ok]
    · subst hs
      obtain ⟨s', hk⟩ := keep_returns s g' (C.afterIncome s credits)
        (recordIncome_keeps s.g facts fx _ g' hr)
      refine ⟨s', ?_, ?_⟩
      · simp only [modelBook, hw, bind_ok, hr]
        exact hk
      · rw [mjournal_appends, (keep_spec hk).1]
        exact Ghost.recordIncome_preserves s.g facts fx _ _ hr
  · intro s m lv sp hpre
    obtain ⟨r, s0, hph, hap⟩ := payPhase_returns hj s _ hpre
    refine ⟨r, s0, hph, hap, ?_, ?_⟩
    · intro hr
      subst hr
      simp only [modelBook, hph, bind_ok]
      rfl
    · intro hr
      cases r with
      | Ok p =>
        exact ⟨core.result.Result.Ok (C.report s p), { s0 with shell := C.afterPay s p }, by simp only [modelBook, hph, bind_ok]; rfl, hap⟩
      | Err f =>
        cases f with
        | Refused f => exact ⟨core.result.Result.Err (C.refuse f), s0, by simp only [modelBook, hph, bind_ok]; rfl, hap⟩
        | Unfit => exact absurd rfl hr
  · intro s sp mk u g' hr
    obtain ⟨s', hk⟩ := keep_returns s g' (C.growShell s sp mk) (grow_keeps s.g _ _ _ _ _ _ _ g' ⟨_, hr⟩)
    refine ⟨s', ?_, ?_⟩
    · simp only [modelBook, hr, bind_ok]
      exact hk
    · rw [mjournal_appends, (keep_spec hk).1]
      exact Ghost.grow_appends s.g g' _ _ _ _ _ _ _ hr
  · intro s m lv d hd
    refine ⟨fun hn => ?_, fun a hs hpre => ?_⟩
    · subst hn
      simp only [modelBook, hd, bind_ok]
    · subst hs
      obtain ⟨s', hs'⟩ := deathPhase_returns BI hb s a hpre
      refine ⟨{ s' with shell := C.afterDeath s }, ?_, ?_⟩
      · simp only [modelBook, hd, bind_ok, hs']
      · have : mjournal.appends s s' := by
          unfold deathPhase at hs'
          obtain ⟨out, -, hrun⟩ := bind_returned hs'
          obtain ⟨who', gains', lots'⟩ := out
          change finish s _ _ = _ at hrun
          exact finish_appends hrun
        exact this
  · intro s m lv last receipt closed g' hr
    obtain ⟨s', hk⟩ := keep_returns s g' (C.afterClose s closed)
      (close_keeps AI s.g _ m _ _ _ _ g' hr)
    refine ⟨s', ?_, ?_⟩
    · simp only [modelBook, hr, bind_ok]
      simp [hk]
    · rw [mjournal_appends, (keep_spec hk).1]
      exact Ghost.close_preserves AI s.g _ _ _ _ _ _ _ hr

end Merrillfront.Simulator.Ledger.Total
