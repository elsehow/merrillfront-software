module

public import Merrillfront.Simulator.Ledger.PayCash
public import Merrillfront.Simulator.Ledger.Execute
public import Merrillfront.Simulator.Ledger.Dues

/-!
# The phases return

The phases of a month (`Month.lean`) append to the journal whatever they return. Phases that failed
everywhere would satisfy that. `phases_total` is the other half: each returns where the ledger's function
accepts.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.Total

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger
  Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month
  Merrillfront.Simulator.Ledger.Posts Merrillfront.Simulator.Ledger.PayCash
  Merrillfront.Simulator.Ledger.Withdraw Merrillfront.Simulator.Ledger.Execute
  Merrillfront.Monthly.Scheduled monthly.scheduled

variable {J P Sec W : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ} {L A : Type}

/-! ## The month's order returns -/

/-- What the month's order needs of its arguments: its taxable index is the books' taxable account and one of
the ledger's accounts, the ledger has no more accounts than the books, and each withdrawal's arguments are in
range (`DrawPre`). -/
def TradePre (M : Spec J P Sec W N L) (s : MState M) (a : OrderArgs) : Prop :=
  a.taxable.val = M.taxable.val ∧ a.taxable.val < s.g.cash.accounts.val.length ∧
    s.g.cash.accounts.val.length ≤ N ∧ ∀ d ∈ a.draws, DrawPre s.g.cash.accounts.val.length d

/-- A withdrawal the ledger does not make: refused, or of more than the account holds. -/
def Undrawn (M : Spec J P Sec W N L) (d : DrawArgs) : Prop :=
  ∃ (s1 s2 : MState M) (r : _), withdrawPhase s1 d = Result.ok (r, s2) ∧ ∀ x, r ≠ core.result.Result.Ok (some x)

/-- **The order's withdrawals return**, unless the ledger does not make one of them. -/
theorem drawAll_returns {M : Spec J P Sec W N L} : ∀ (ds : List DrawArgs) (s : MState M),
    (∀ d ∈ ds, DrawPre s.g.cash.accounts.val.length d) → s.g.cash.accounts.val.length ≤ N →
    (∃ s', drawAll s ds = Result.ok s') ∨ ∃ d ∈ ds, Undrawn M d
  | [], s, _, _ => Or.inl ⟨s, rfl⟩
  | d :: ds, s, hpre, hlN => by
    obtain ⟨r, s1, hw, -, hlen, -⟩ := withdrawPhase_returns s d (hpre d List.mem_cons_self) hlN
    by_cases made : ∃ x, r = core.result.Result.Ok (some x)
    · obtain ⟨x, rfl⟩ := made
      rcases drawAll_returns ds s1 (fun d' h => by rw [hlen]; exact hpre d' (List.mem_cons_of_mem _ h)) (by omega)
        with ⟨s', h⟩ | ⟨d', h, u⟩
      · exact Or.inl ⟨s', by simp [drawAll, accept_ok.mpr hw, bind_ok, h]⟩
      · exact Or.inr ⟨d', List.mem_cons_of_mem _ h, u⟩
    · exact Or.inr ⟨d, List.mem_cons_self, s, s1, r, hw, fun x e => made ⟨x, e⟩⟩

/-- **Each phase of a month returns whenever the ledger's function accepts**, under the two journal contracts
of the lots:
* the month's order: for arguments in range (`TradePre`), unless the ledger refuses the order or does not make
  one of its withdrawals;
* the pay, the income, the growth and the year's close: when the ledger's function accepts;
* the payment: for arguments in range (`PayCashPre`), when the dues are posted, unless the ledger refuses it;
* the deaths: each with a decedent among two owners and the lots' passing in range, on the state the one before
  leaves (`DeathsPre`).

What each returns appends to the journal (`Month.lean`'s section 6). Assumed are `ListedJournal I U M` and
`BequestJournal BI M canada person`, what the lot code does at the journal level, which are proved of the real
lots (`LotsListed.lean`, `LotsBequest.lean`), and the conditions on the arguments. -/
theorem phases_total {I : books.postings.Lots L} {U : L → ℕ → ℕ} {M : Spec J P Sec W N L}
    {BI : books.ledger.Bequest L} {AI : books.ledger.Engine A} {canada : J} {person : Fin 2 → P}
    (hj : ListedJournal I U M) (hb : BequestJournal BI M canada person) (C : Run A) (s : MState M) :
    (TradePre M s C.order → (∃ s', tradePhase I C s = Result.ok s') ∨
      (∃ o f s', C.told.order = some o ∧ executePhase I (s.dated C.order) C.terms.taxable C.month C.told.quote o =
        Result.ok (core.result.Result.Err f, s')) ∨ ∃ d ∈ C.order.draws, Undrawn M d) ∧
    (∀ u g', s.g.recordPay C.told.wages C.told.fx = Result.ok (core.result.Result.Ok u, g') →
      ∃ s', wagesPhase C s = Result.ok s') ∧
    (∀ credits g', s.g.recordIncome C.told.facts C.told.fx = Result.ok (core.result.Result.Ok credits, g') →
      ∃ s', incomePhase C s = Result.ok s') ∧
    (PayCashPre M s C.payArgs →
      ∀ v g', s.g.postDues (BeginMonth.monthOf C.terms.calendar C.month) s.g.estimate =
        Result.ok (core.result.Result.Ok v, g') →
      (∃ spent s', payPhase C s = Result.ok (spent, s')) ∨
        ∃ (s1 : MState M) (f : _) (s' : _), payCashPhase s1 C.payArgs = Result.ok (core.result.Result.Err f, s')) ∧
    (∀ u g', s.g.grow (C.growArgs s).taxable (C.growArgs s).units (C.growArgs s).quote (C.growArgs s).rates
        (C.growArgs s).weights = Result.ok (core.result.Result.Ok u, g') → ∃ s', growPhase C s = Result.ok s') ∧
    (DeathsPre BI M s (C.deaths s) → ∃ s', deathsPhase BI s (C.deaths s) = Result.ok s') ∧
    (∀ closed g' g'', s.g.close AI C.engine C.terms.calendar C.month C.told.level C.told.closing_fx (C.marks s) =
        Result.ok (core.result.Result.Ok closed, g') → settleLast g' C.told.last = Result.ok g'' →
      ∃ s', yearPhase AI C s = Result.ok s') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨htax, ha, hlN, hdraws⟩
    unfold tradePhase
    rcases ho : C.told.order with _ | o
    · exact (drawAll_returns _ s hdraws hlN).imp_right Or.inr
    · obtain ⟨r, s1, hx, -, hlen⟩ := executePhase_returns hj (s.dated C.order) C.terms.taxable C.month C.told.quote o
        htax ha hlN
      cases r with
      | Err f => exact Or.inr (Or.inl ⟨o, f, s1, rfl, hx⟩)
      | Ok ex =>
        have hlen : s1.g.cash.accounts.val.length = s.g.cash.accounts.val.length := hlen
        rcases drawAll_returns C.order.draws s1 (fun d hd => by rw [hlen]; exact hdraws d hd) (by omega)
          with ⟨s', h⟩ | u
        · exact Or.inl ⟨s', by simp [accept_ok.mpr hx, bind_ok, h]⟩
        · exact Or.inr (Or.inr u)
  · intro u g' hr
    obtain ⟨s', hk⟩ := keep_returns s g' (recordPay_keeps s.g _ _ _ g' hr)
    exact ⟨s', by simp [wagesPhase, accept_ok.mpr hr, bind_ok, hk]⟩
  · intro credits g' hr
    obtain ⟨s', hk⟩ := keep_returns s g' (recordIncome_keeps s.g _ _ _ g' hr)
    exact ⟨s', by simp [incomePhase, accept_ok.mpr hr, bind_ok, hk]⟩
  · intro hpre v g1 hd
    obtain ⟨hacc, hlots⟩ : g1.cash.accounts = s.g.cash.accounts ∧ g1.lots = s.g.lots := by
      have h := hd
      unfold Ghost.postDues at h
      obtain ⟨⟨r0, c, o⟩, hp, hh⟩ := bind_returned h
      rw [← (Prod.mk.inj (Result.ok_injective hh)).2]
      exact ⟨post_dues_accounts _ _ _ _ _ hp, rfl⟩
    obtain ⟨s1, hk⟩ := keep_returns s g1 hlots
    have hpre1 : PayCashPre M s1 C.payArgs := by
      unfold PayCashPre at hpre ⊢
      rw [(keep_spec hk).1, hacc]; exact hpre
    obtain ⟨r, s0, hph, -⟩ := payCashPhase_returns s1 _ hpre1
    cases r with
    | Ok p => exact Or.inl ⟨p, s0, by simp [payPhase, BeginMonth.month_of_eq, accept_ok.mpr hd, hk, accept_ok.mpr hph, bind_ok]⟩
    | Err f => exact Or.inr ⟨s1, f, s0, hph⟩
  · intro u g' hr
    obtain ⟨s', hk⟩ := keep_returns s g' (grow_keeps s.g _ _ _ _ _ g' ⟨_, hr⟩)
    exact ⟨s', by simp [growPhase, accept_ok.mpr hr, bind_ok, hk]⟩
  · intro hpre
    obtain ⟨s', hs', -⟩ := deathsPhase_returns BI hb s _ hpre
    exact ⟨s', hs'⟩
  · intro closed g' g'' hr hl
    obtain ⟨s', hk⟩ := keep_returns s g'' (by rw [settleLast_lots hl]; exact close_keeps AI s.g _ _ _ _ _ _ _ g' hr)
    unfold yearPhase
    rw [BeginMonth.closes_year_eq]
    simp only [bind_ok]
    split
    · exact ⟨s', by simp [accept_ok.mpr hr, bind_ok, hl, hk]⟩
    · exact ⟨s, rfl⟩

end Merrillfront.Simulator.Ledger.Total
