module

public import Merrillfront.Simulator.Ledger.PayCash
public import Merrillfront.Simulator.Ledger.Execute
public import Merrillfront.Simulator.Ledger.Dues

/-!
# The model book returns

`model_operations` says that whatever the model book returns appends to the journal. A model book
that failed everywhere would satisfy it. `model_total` is the other half: the model book returns
where the shell does.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Total

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Posts Merrillfront.Simulator.Ledger.PayCash
  Merrillfront.Simulator.Ledger.Withdraw Merrillfront.Simulator.Ledger.Execute
  Merrillfront.Monthly.Scheduled monthly.scheduled

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L S : Type}
  {Level Spending Market Paid Receipt E A : Type}

/-! ## The month's order returns -/

/-- What the month's order needs of its arguments, when there is one: its taxable index is the books'
taxable account and one of the ledger's accounts, the ledger has no more accounts than the books, and
each withdrawal's arguments are in range (`DrawPre`). -/
def TradePre (M : Spec J P Sec W N L) (s : MState M S) : Option OrderArgs → Prop
  | none => True
  | some a => a.taxable.val = M.taxable.val ∧ a.taxable.val < s.g.cash.accounts.val.length ∧
      s.g.cash.accounts.val.length ≤ N ∧ ∀ d ∈ a.draws, DrawPre s.g.cash.accounts.val.length d

/-- **The order's withdrawals return**, appending to the journal, unless one of them does not fit
the year's figures (`Unfit`), which is a panic in the model book as in the shell. -/
theorem drawAll_returns {M : Spec J P Sec W N L} (C : Conv M S Level Spending Market Paid Receipt E A) :
    ∀ (ds : List DrawArgs) (s : MState M S),
      (∀ d ∈ ds, DrawPre s.g.cash.accounts.val.length d) → s.g.cash.accounts.val.length ≤ N →
      (∃ r s', drawAll C s ds = Result.ok (r, s') ∧ (mjournal (M := M) (S := S)).appends s s') ∨
      (drawAll C s ds = Result.fail Error.panic ∧ ∃ d ∈ ds, ∃ s1 s2 : MState M S,
        withdrawPhase s1 d = Result.ok (core.result.Result.Err books.ledger.Failure.Unfit, s2))
  | [], s, _, _ => Or.inl ⟨_, s, rfl, mjournal_unchanged ⟨rfl, rfl⟩⟩
  | d :: ds, s, hpre, hlN => by
    obtain ⟨r, s1, hw, ap, hlen, -⟩ := withdrawPhase_returns s d (hpre d List.mem_cons_self) hlN
    have next : ∀ x : U64, withdrawPhase s d = Result.ok (core.result.Result.Ok (some x), s1) →
        (∃ r s', drawAll C s (d :: ds) = Result.ok (r, s') ∧ (mjournal (M := M) (S := S)).appends s s') ∨
        (drawAll C s (d :: ds) = Result.fail Error.panic ∧ ∃ d' ∈ d :: ds, ∃ s1 s2 : MState M S,
          withdrawPhase s1 d' = Result.ok (core.result.Result.Err books.ledger.Failure.Unfit, s2)) := by
      intro x hw'
      have hd : drawAll C s (d :: ds) = (match C.drawn s1 d x with
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e, s1)
          | core.result.Result.Ok sh => drawAll C { s1 with shell := sh } ds) := by
        simp only [drawAll, hw', bind_ok]; rfl
      rw [hd]
      cases hdr : C.drawn s1 d x with
      | Err e => exact Or.inl ⟨_, s1, rfl, ap⟩
      | Ok sh =>
        have hpre' : ∀ d' ∈ ds, DrawPre ({ s1 with shell := sh } : MState M S).g.cash.accounts.val.length d' :=
          fun d' hd' => by
            show DrawPre s1.g.cash.accounts.val.length d'
            rw [hlen]; exact hpre d' (List.mem_cons_of_mem _ hd')
        rcases drawAll_returns C ds { s1 with shell := sh } hpre' (by show s1.g.cash.accounts.val.length ≤ N; omega)
          with ⟨r2, s2, h2, ap2⟩ | ⟨hf, d', hd', t1, t2, hu⟩
        · exact Or.inl ⟨r2, s2, h2, mjournal.appends_trans ap ap2⟩
        · exact Or.inr ⟨hf, d', List.mem_cons_of_mem _ hd', t1, t2, hu⟩
    rcases r with (_ | x) | f
    · exact Or.inl ⟨_, s1, by simp only [drawAll, hw, bind_ok]; rfl, ap⟩
    · exact next x hw
    · cases f with
      | Refused f => exact Or.inl ⟨_, s1, by simp only [drawAll, hw, bind_ok]; rfl, ap⟩
      | Unfit =>
        refine Or.inr ⟨?_, d, List.mem_cons_self, s, s1, hw⟩
        simp [drawAll, hw]

/-- **The month's order returns**, appending to the journal, unless one of its withdrawals does not
fit the year's figures. -/
theorem orderPhase_returns {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    (hj : ListedJournal I U M) (C : Conv M S Level Spending Market Paid Receipt E A) (s : MState M S)
    (a : OrderArgs) (hpre : TradePre M s (some a)) :
    (∃ r s', orderPhase I C s a = Result.ok (r, s') ∧ (mjournal (M := M) (S := S)).appends s s') ∨
    (orderPhase I C s a = Result.fail Error.panic ∧ ∃ d ∈ a.draws, ∃ s1 s2 : MState M S,
      withdrawPhase s1 d = Result.ok (core.result.Result.Err books.ledger.Failure.Unfit, s2)) := by
  obtain ⟨htax, ha, hlN, hdraws⟩ := hpre
  unfold orderPhase
  rcases ho : a.order with _ | o
  · exact drawAll_returns C a.draws s hdraws hlN
  · obtain ⟨r, s1, hx, ap, hlen⟩ := executePhase_returns hj s a.taxable a.month a.quote o htax ha hlN
    rcases r with ex | f
    swap
    · exact Or.inl ⟨_, s1, by simp only [hx, bind_ok]; rfl, ap⟩
    cases he : C.executed s s1 ex with
    | Err e => exact Or.inl ⟨core.result.Result.Err e, s1, by simp only [hx, bind_ok, he], ap⟩
    | Ok sh =>
      simp only [hx, bind_ok, he]
      have hpre' : ∀ d ∈ a.draws, DrawPre ({ s1 with shell := sh } : MState M S).g.cash.accounts.val.length d :=
        fun d hd => by
          show DrawPre s1.g.cash.accounts.val.length d
          rw [hlen]; exact hdraws d hd
      rcases drawAll_returns C a.draws { s1 with shell := sh } hpre'
          (by show s1.g.cash.accounts.val.length ≤ N; omega) with ⟨r2, s2, h2, ap2⟩ | ⟨hf, rest⟩
      · exact Or.inl ⟨r2, s2, h2, mjournal.appends_trans ap ap2⟩
      · exact Or.inr ⟨hf, rest⟩

/-- **The model book returns whenever the shell's integer function does.** For every conversion and
report `C` (arbitrary), under the two journal contracts of the lots, each of the seven methods of
the book that touch the books returns, and what it returns appends to the journal
(`mjournal.appends s s'`: the entries of the state before are a prefix of those after). A model
that failed everywhere satisfies none of the seven clauses: each one asserts `= Result.ok _`.

The seven clauses, in the form each method really has:
* `trade`: when the month begins (`beginPhase`: the ledger's `begin_month` returns `Ok`, or the model
  fails and the shell panics), for an order satisfying `TradePre` (none, or one whose arguments are in range), it
  returns, every outcome a refusal or an error of the shell included, and appends; the one outcome
  that does not is a withdrawal of the order that does not fit the year's figures (`Unfit`), which
  is `fail` in the model and a panic in the shell. The clause says so.
* `record_wages`, `record_income`, `grow`, `assess`: if the conversions return and the integer
  function of the ghost returns `Ok`, the method returns. An integer function that returns `Err`
  is a `fail` in the model and a panic in the shell (the shell expects these to fit).
* `pay`: for arguments satisfying `PayCashPre` the payment from cash returns and appends, every
  outcome a refusal included (`payCashPhase_returns`).
* `pass_at_death`: no death returns the state itself; the month's deaths, each satisfying `DeathPre` (a decedent among two owners, and the lots' passing in range) on the state the one before leaves (`DeathsPre`), return.

What remains assumed, and nothing else:
* `ListedJournal I U M` and `BequestJournal BI M canada person`: what the real taxable lot code
  does at the journal level (the pieces and the paid cents of a sale, the one acquisition of a
  purchase, the entries of a bequest). They are to be proved of the real lots when the lots'
  bookkeeping is in the proved crate.
* For each method, that the shell method is the model method for the real conversions: for
  `trade`, `pay`, `grow`, `pass_at_death` and `assess` that the shell's float-to-integer
  conversions, its rule and its reports are `C`'s (a `Conv` is arbitrary here), and for
  `record_wages` and `record_income` the same.
* The `Pre` conditions are about the arguments the conversions give (accounts named by the
  order, a decedent among two owners, and so on); they are assumed here, and the shell
  is to be read for each where it builds those arguments.

Sheltered accounts' units are ledger state outside the books, governed by `trade_laws` and
`withdraw_laws`, not by the journal: the journal's books hold the taxable lots and every account's
cash. -/
theorem model_total {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    {BI : books.ledger.Bequest L} {AI : books.ledger.Engine A} {canada : J} {person : Fin 2 → P}
    (hj : ListedJournal I U M) (hb : BequestJournal BI M canada person)
    (C : Conv M S Level Spending Market Paid Receipt E A) :
    -- the month's order
    (∀ (s s0 : MState M S) m lv tg sp, beginPhase AI C s m = Result.ok s0 → TradePre M s0 (C.order s0 m lv tg sp) →
      (∃ r s', (modelBook I BI AI C).trade s m lv tg sp = Result.ok (r, s') ∧
          (mjournal (M := M) (S := S)).appends s s') ∨
      ((modelBook I BI AI C).trade s m lv tg sp = Result.fail Error.panic ∧
        ∃ a, C.order s0 m lv tg sp = some a ∧ ∃ d ∈ a.draws, ∃ s1 s2 : MState M S,
          withdrawPhase s1 d = Result.ok (core.result.Result.Err books.ledger.Failure.Unfit, s2))) ∧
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
    (∀ (s : MState M S) m sp, PayCashPre M s (C.payArgs s m sp) →
      ∃ r s', (modelBook I BI AI C).pay s m sp = Result.ok (r, s') ∧
        (mjournal (M := M) (S := S)).appends s s') ∧
    -- the growth
    (∀ (s : MState M S) sp mk u g',
      s.g.grow (C.growArgs s sp mk).taxable (C.growArgs s sp mk).units (C.growArgs s sp mk).quote
        (C.growArgs s sp mk).rates (C.growArgs s sp mk).weights = Result.ok (core.result.Result.Ok u, g') →
      ∃ s', (modelBook I BI AI C).grow s sp mk = Result.ok s' ∧
        (mjournal (M := M) (S := S)).appends s s') ∧
    -- the death
    (∀ (s : MState M S) m lv d, C.death s m lv = Result.ok d →
      (d = [] → (modelBook I BI AI C).pass_at_death s m lv = Result.ok s) ∧
      (DeathsPre BI M s d →
        ∃ s', (modelBook I BI AI C).pass_at_death s m lv = Result.ok s' ∧
          (mjournal (M := M) (S := S)).appends s s')) ∧
    -- the year's close
    (∀ (s : MState M S) m lv last receipt closed g' g'',
      s.g.close AI (C.tables m) C.dates m (C.closeArgs s m lv last).level (C.closeArgs s m lv last).fx
        (C.closeArgs s m lv last).marks =
          Result.ok (core.result.Result.Ok closed, g') →
      settleLast g' last = Result.ok g'' →
      ∃ s', (modelBook I BI AI C).assess s m lv last receipt = Result.ok (s', C.estate s closed receipt) ∧
        (mjournal (M := M) (S := S)).appends s s') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s s0 m lv tg sp hb hpre
    have ab : (mjournal (M := M) (S := S)).appends s s0 := mjournal_unchanged (beginPhase_keeps hb).unchanged
    have trade : (modelBook I BI AI C).trade s m lv tg sp = tradePhase I C s0 m lv tg sp := by
      simp only [modelBook, hb, bind_ok]
    rw [trade]
    rcases ho : C.order s0 m lv tg sp with _ | a
    · left
      refine ⟨core.result.Result.Ok (), { s0 with shell := C.afterOrder s0 }, ?_,
        mjournal.appends_trans ab (mjournal_unchanged ⟨rfl, rfl⟩)⟩
      simp only [tradePhase, ho]
    · rw [ho] at hpre
      rcases orderPhase_returns hj C (s0.dated a) a hpre with ⟨r, s1, h1, ap⟩ | ⟨hf, rest⟩
      · left
        cases r with
        | Ok u =>
          refine ⟨core.result.Result.Ok (), { s1 with shell := C.afterOrder s1 }, ?_, mjournal.appends_trans ab ap⟩
          simp only [tradePhase, ho, h1, bind_ok]
        | Err e =>
          refine ⟨core.result.Result.Err e, s1, ?_, mjournal.appends_trans ab ap⟩
          simp only [tradePhase, ho, h1, bind_ok]
      · right
        refine ⟨?_, a, rfl, rest⟩
        simp only [tradePhase, ho, hf, bind_fail]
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
  · intro s m sp hpre
    obtain ⟨rd, g1, hd⟩ := Dues.Ghost.postDues_returns s.g (BeginMonth.monthOf C.dates m) (s.g.estimate)
    have hacc : g1.cash.accounts = s.g.cash.accounts := by
      unfold Ghost.postDues at hd
      obtain ⟨⟨r0, c, o⟩, hp, hh⟩ := bind_returned hd
      rw [← (Prod.mk.inj (Result.ok_injective hh)).2]
      exact post_dues_accounts _ _ _ _ _ hp
    have hlots : g1.lots = s.g.lots := by
      unfold Ghost.postDues at hd
      obtain ⟨⟨r0, c, o⟩, hp, hh⟩ := bind_returned hd
      rw [← (Prod.mk.inj (Result.ok_injective hh)).2]
    obtain ⟨s1, hk⟩ := keep_returns s g1 s.shell hlots
    have a0 : (mjournal (M := M) (S := S)).appends s s1 := mjournal_appends.mpr (by
      rw [(keep_spec hk).1]; exact Ghost.postDues_preserves s.g _ _ _ _ hd)
    cases rd with
    | Err f =>
      exact ⟨core.result.Result.Err (C.refuse f), s1, by simp [modelBook, BeginMonth.month_of_eq, hd, hk], a0⟩
    | Ok _ =>
      have hpre1 : PayCashPre M s1 (C.payArgs s m sp) := by
        have : s1.g.cash.accounts = s.g.cash.accounts := by rw [(keep_spec hk).1, hacc]
        unfold PayCashPre at hpre ⊢
        rw [this]; exact hpre
      obtain ⟨r, s0, hph, hap⟩ := payCashPhase_returns s1 _ hpre1
      cases r with
      | Ok p =>
        exact ⟨core.result.Result.Ok (C.report s p), { s0 with shell := C.afterPay s p },
          by simp [modelBook, BeginMonth.month_of_eq, hd, hk, hph], mjournal.appends_trans a0 hap⟩
      | Err f =>
        exact ⟨core.result.Result.Err (C.refuse f), s0, by simp [modelBook, BeginMonth.month_of_eq, hd, hk, hph],
          mjournal.appends_trans a0 hap⟩
  · intro s sp mk u g' hr
    obtain ⟨s', hk⟩ := keep_returns s g' (C.growShell s sp mk) (grow_keeps s.g _ _ _ _ _ g' ⟨_, hr⟩)
    refine ⟨s', ?_, ?_⟩
    · simp only [modelBook, hr, bind_ok]
      exact hk
    · rw [mjournal_appends, (keep_spec hk).1]
      exact Ghost.grow_appends s.g g' _ _ _ _ _ hr
  · intro s m lv d hd
    refine ⟨fun hn => ?_, fun hpre => ?_⟩
    · subst hn
      simp only [modelBook, hd, bind_ok]
    · rcases d with _ | ⟨a, rest⟩
      · exact ⟨s, by simp only [modelBook, hd, bind_ok], mjournal_unchanged ⟨rfl, rfl⟩⟩
      obtain ⟨s', hs', ap⟩ := deathsPhase_returns BI hb s (a :: rest) hpre
      refine ⟨{ s' with shell := C.afterDeath s }, ?_, ?_⟩
      · simp only [modelBook, hd, bind_ok, hs']
      · exact mjournal.appends_trans ap (shell_appends s' _)
  · intro s m lv last receipt closed g' g'' hr hl
    obtain ⟨s', hk⟩ := keep_returns s g'' (C.afterClose s closed)
      (by rw [settleLast_lots hl]; exact close_keeps AI s.g _ _ m _ _ _ _ g' hr)
    refine ⟨s', ?_, ?_⟩
    · simp [modelBook, hr, hl, hk]
    · rw [mjournal_appends, (keep_spec hk).1]
      exact journal.appends_trans (Ghost.close_preserves AI s.g _ _ _ _ _ _ _ _ hr) (settleLast_appends hl)

end Merrillfront.Simulator.Ledger.Total
