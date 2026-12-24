module

public import Merrillfront.Simulator.Ledger.CorrLots
public import Merrillfront.Simulator.Death.Spec
public import Merrillfront.Simulator.Step.Parts

/-!
# The ledger's death against the specification's death

What is proved: the cash side. From corresponding cash (`Corr`) and a death the ledger accepts
(`DeathPre`), the ledger's death phase returns (`deathPhase_returns`) and keeps the cash accounts, the
bill, what is overdue, the figures and the payout tallies (`deathPhase_keeps`); the specification's death (`Household.die`, never
refused) keeps every account's cash, every account's shares of every security and what is owed
(`die_keeps`); so `Corr` holds of the state after and the household after (`death_keeps_corr`).

The lots' side is in `TieDeathLift`: the real lots after a death with a survivor read the household
after the death (`death_keeps_lotsCorr_month`).
-/

@[expose] public section

namespace Merrillfront.Simulator.Ledger.Tie

open Aeneas Aeneas.Std Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger.Journal Merrillfront.Simulator.Ledger.Month

section Books

variable {Jc Pn Ac Sc Wr : Type} [DecidableEq Jc] [DecidableEq Pn] [DecidableEq Ac] [DecidableEq Sc]
  [Fintype Ac]

/-- The shares of the blocks of security `sec` in account `a`. -/
def hshares (h : Holdings Pn Ac Sc Wr) (a : Ac) (sec : Sc) : ℕ :=
  (((h.lots a).filterMap id).filter (·.security = sec)).map (·.shares) |>.sum

omit [DecidableEq Pn] in
theorem bshares_set (sec : Sc) : ∀ (l : List (Option (Block Pn Sc))) (slot : ℕ) (held held' : Block Pn Sc),
    l[slot]? = some (some held) → held'.security = held.security → held'.shares = held.shares →
    ((((l.set slot (some held')).filterMap id).filter (·.security = sec)).map (·.shares)).sum =
      (((l.filterMap id).filter (·.security = sec)).map (·.shares)).sum
  | [], slot, held, held', found, _, _ => by simp at found
  | x :: t, 0, held, held', found, hs, hsh => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    simp only [List.set_cons_zero, List.filterMap_cons, id_eq, List.filter_cons, hs]
    split <;> simp [hsh]
  | x :: t, k + 1, held, held', found, hs, hsh => by
    simp only [List.getElem?_cons_succ] at found
    have := bshares_set sec t k held held' found hs hsh
    simp only [id] at this
    cases x with
    | none => simpa [List.set, id] using this
    | some y => simp only [List.set_cons_succ, List.filterMap_cons, id_eq, List.filter_cons]; split <;> simp [this]

omit [Fintype Ac] in
theorem hshares_passBlock (h : Holdings Pn Ac Sc Wr) (account : Ac) (slot : ℕ) (died : Pn)
    (successors : Ownership Pn) (a : Ac) (sec : Sc) :
    hshares (h.passBlock account slot died successors) a sec = hshares h a sec := by
  unfold Holdings.passBlock
  cases found : (h.lots account)[slot]? with
  | none => rfl
  | some x =>
    cases x with
    | none => rfl
    | some held =>
      simp only [hshares, Function.update_apply]
      split
      · subst_vars
        exact bshares_set sec _ slot held _ found rfl (held.shares_pass died successors)
      · rfl

omit [Fintype Ac] [DecidableEq Pn] in
theorem hshares_holdFrom (h : Holdings Pn Ac Sc Wr) (account : Ac) (slot : ℕ) (start : Date) (a : Ac) (sec : Sc) :
    hshares (h.holdFrom account slot start) a sec = hshares h a sec := by
  unfold Holdings.holdFrom
  cases found : (h.lots account)[slot]? with
  | none => rfl
  | some x =>
    cases x with
    | none => rfl
    | some held =>
      simp only
      split
      · simp only [hshares, Function.update_apply]
        split
        · subst_vars
          exact bshares_set sec _ slot held _ found rfl rfl
        · rfl
      · rfl

/-- The operations of a death: costs set, shares passed, accounts retitled. -/
def Benign : Books.Op Jc Pn Ac Sc → Prop
  | .deny .. => True
  | .defer .. => True
  | .stepUp .. => True
  | .deemSale .. => True
  | .pass .. => True
  | .retitle .. => True
  | .hold .. => True
  | _ => False

omit [DecidableEq Jc] in
theorem pass_holdings (b : Books Jc Pn Ac Sc Wr) (account : Ac) (slot : ℕ) (died : Pn)
    (successors : Ownership Pn) (valued : Jc → Option Valued) :
    (b.pass account slot died successors valued).1.holdings = b.holdings.passBlock account slot died successors := by
  unfold Books.pass Holdings.passBlock
  split
  · rename_i held found
    simp [found]
  · rename_i hn
    split
    · rename_i held found; exact absurd found (hn held)
    · rfl

theorem rebase_holdings (b : Books Jc Pn Ac Sc Wr) (j : Jc) (m : Pn) (key : Key Ac Sc) (n v : ℕ)
    {b' : Books Jc Pn Ac Sc Wr} {cost : ℕ} (h : b.rebase j m key n v = some (b', cost)) :
    b'.holdings = b.holdings := by
  unfold Books.rebase at h
  split at h
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl

theorem step_benign (b : Books Jc Pn Ac Sc Wr) (op : Books.Op Jc Pn Ac Sc) (hop : Benign op)
    {b' : Books Jc Pn Ac Sc Wr} {c} (h : b.step op = some (b', c)) :
    b'.holdings.cash = b.holdings.cash ∧ ∀ a sec, hshares b'.holdings a sec = hshares b.holdings a sec := by
  have same : b'.holdings = b.holdings →
      b'.holdings.cash = b.holdings.cash ∧ ∀ a sec, hshares b'.holdings a sec = hshares b.holdings a sec :=
    fun e => ⟨by rw [e], fun a sec => by rw [e]⟩
  cases op with
  | deposit _ _ | withdraw _ _ | transfer _ _ _ | acquire _ _ _ _ _ _ | sell _ _ _ _ _ | split _ _ _ => exact hop.elim
  | deny j m amt =>
    simp only [Books.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact same rfl
  | defer j sl aq key amt =>
    simp only [Books.step] at h
    unfold Books.defer at h
    split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact same rfl
  | stepUp j m key n v =>
    simp only [Books.step] at h
    obtain ⟨⟨after, cost⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact same (rebase_holdings b j m key n v hr)
  | deemSale j m key n v =>
    simp only [Books.step] at h
    obtain ⟨⟨after, cost⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact same (rebase_holdings b j m key n v hr)
  | pass account slot died succ valued =>
    have hb : b' = (b.pass account slot died succ valued).1 := by
      simp only [Books.step] at h
      exact (congrArg Prod.fst (Option.some.inj h)).symm
    rw [hb, pass_holdings]
    exact ⟨Holdings.cash_passBlock _ _ _ _ _, fun a sec => hshares_passBlock _ _ _ _ _ _ _⟩
  | retitle holding =>
    simp only [Books.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, fun _ _ => rfl⟩
  | hold account slot start =>
    simp only [Books.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨(b.holdings.holdFrom_frame account slot start).1, fun a sec => hshares_holdFrom _ _ _ _ _ _⟩

/-- A history of such operations leaves every account's cash and every account's shares of every
security as they were. -/
theorem run_benign (ops : List (Books.Op Jc Pn Ac Sc)) (each : ∀ op ∈ ops, Benign op) :
    ∀ (b : Books Jc Pn Ac Sc Wr) {b' : Books Jc Pn Ac Sc Wr} {c}, b.run ops = some (b', c) →
      b'.holdings.cash = b.holdings.cash ∧ ∀ a sec, hshares b'.holdings a sec = hshares b.holdings a sec := by
  induction ops with
  | nil =>
    intro b b' c h
    simp only [Books.run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons op rest ih =>
    intro b b' c h
    simp only [Books.run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨next, first, stepped, after, later, ran, rfl, -⟩ := h
    obtain ⟨c1, s1⟩ := step_benign b op (each op List.mem_cons_self) stepped
    obtain ⟨c2, s2⟩ := ih (fun op mem => each op (List.mem_cons_of_mem _ mem)) next ran
    exact ⟨c2.trans c1, fun a sec => (s2 a sec).trans (s1 a sec)⟩

end Books


section Death

variable {Jc Pn Ac Sc Wr Status Item Carry : Type} {Rates : Jc → Type} {year : TaxYear}
  [DecidableEq Jc] [DecidableEq Pn] [DecidableEq Ac] [DecidableEq Sc] [Fintype Ac] [FinEnum Jc] [FinEnum Pn]
  [FinEnum Ac]

theorem die_owed (h : Household Jc Pn Ac Sc Wr Status Item Carry)
    (law : Laws Jc Pn Wr Status Rates year) (price : Sc → ℕ) (exchange : Jc → ℕ → ℕ) (date : Date) (died : Pn)
    {h' : Household Jc Pn Ac Sc Wr Status Item Carry} {ops} (hd : h.die law price exchange date died = some (h', ops)) :
    h'.owed = h.owed ∧ h'.paid = h.paid ∧ h'.withheld = h.withheld := by
  simp only [Household.die, Household.dieWith, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.mk.injEq] at hd
  obtain ⟨⟨a, r₁⟩, -, ⟨b, r₂⟩, -, ⟨c, r₃⟩, -, ⟨e, r₄⟩, -, ⟨x, y⟩, -, rfl, -⟩ := hd
  exact ⟨rfl, rfl, rfl⟩

/-- **A death keeps every account's cash and every account's shares of every security**, and what the
household owes, and the payments and withholdings it has recorded: it only sets costs, passes shares to successors and retitles accounts. -/
theorem die_keeps (h : Household Jc Pn Ac Sc Wr Status Item Carry)
    (law : Laws Jc Pn Wr Status Rates year) (price : Sc → ℕ) (exchange : Jc → ℕ → ℕ) (date : Date) (died : Pn)
    {h' : Household Jc Pn Ac Sc Wr Status Item Carry} {ops} (hd : h.die law price exchange date died = some (h', ops)) :
    h'.books.holdings.cash = h.books.holdings.cash ∧
      (∀ a sec, hshares h'.books.holdings a sec = hshares h.books.holdings a sec) ∧ h'.owed = h.owed ∧
      h'.paid = h.paid ∧ h'.withheld = h.withheld := by
  refine ⟨?_, ?_, die_owed h law price exchange date died hd⟩ <;>
  · obtain ⟨after, ops2, is2, ⟨ch, hrun, -⟩, -⟩ := h.die_spec law price exchange date died
    rw [hd] at is2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj is2)
    obtain ⟨a, c, ops_eq⟩ := h.die_ops law price exchange date died hd
    have each : ∀ op ∈ ops, Benign op := by
      intro op mem
      rw [ops_eq] at mem
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
      rcases mem with ((((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)) | held | rfl
      · simp only [Household.firstPasses, Household.passesWhere, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, -, _, -, rfl⟩ := hx
        trivial
      · have := h.rules_setsCost law (h.death died) price exchange a x.1 (List.mem_map_of_mem hx)
        revert this; cases x.1 <;> simp [Benign, Books.Op.SetsCost]
      · simp only [Household.lastPasses, Household.passesWhere, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, -, _, -, rfl⟩ := hx
        trivial
      · have := h.steps_setsCost law (h.death died) price exchange c x.1 (List.mem_map_of_mem hx)
        revert this; cases x.1 <;> simp [Benign, Books.Op.SetsCost]
      · obtain ⟨_, _, _, rfl⟩ := h.holds_hold law (h.death died) date _ held
        trivial
      · trivial
    obtain ⟨c, s⟩ := run_benign ops each h.books hrun
    first | exact c | exact s

end Death

section Phase

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec]
  {N : ℕ} {L S : Type} {M : Spec J P Sec W N L}

/-- The ledger's death leaves everything of its books but the owners, the gains tallies and the lots as
it was: the cash accounts, the bill, what is overdue, the pay, the leave and the benefit figures, the
withholding and the payout tallies. -/
theorem deathPhase_keeps {BI : books.ledger.Bequest L} {s : MState M S} {a : DeathArgs} {s' : MState M S}
    (h : deathPhase BI s a = Result.ok s') :
    s'.g.cash = s.g.cash ∧ s'.g.pay = s.g.pay ∧ s'.g.annual = s.g.annual ∧
      s'.g.tallies.payouts = s.g.tallies.payouts ∧ s'.g.owing = s.g.owing := by
  unfold deathPhase at h
  obtain ⟨⟨who', gains', lots'⟩, -, h2⟩ := bind_returned h
  obtain ⟨-, p, -, hg, -⟩ := finish_spec h2
  rw [hg]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

variable [FinEnum J] [FinEnum P] {year : TaxYear} {Rates : J → Type}

/-- **The correspondence of `Corr` survives a death.** From a corresponding state and household, and a
death the ledger's phase accepts (`DeathPre`: the decedent is one of the two owners and each sleeve's
passing is in range), the ledger's death phase returns, the specification's death of `died` is never
refused, and the ledger's cash, bill, overdue, pay and leave and benefit figures, withholding and
payout tallies still stand for the household the death leaves, to the same dues. A death deposits and
withdraws nothing, moves no share out of its account, and records no payment and no withholding, on
either side, so the figures need no condition on the month's inputs. -/
theorem death_keeps_corr {BI : books.ledger.Bequest L} {canada : J} {person : Fin 2 → P}
    (hb : BequestJournal BI M canada person) (R : Readings J P (Fin N) Item) (s : MState M S) (a : DeathArgs)
    (hpre : DeathPre BI M s a)
    (h : Household J P (Fin N) Sec W Status Item Carry) (dues : List (TaxDue J))
    {ow : books.ledger.Owing} (hc : Corr M person year R s h dues ow)
    (law : Laws J P W Status Rates year) (price : Sec → ℕ) (exchange : J → ℕ → ℕ) (date : Date) (died : P) :
    ∃ (s' : MState M S) (h' : Household J P (Fin N) Sec W Status Item Carry) (ops : List (Books.Op J P (Fin N) Sec)),
      deathPhase BI s a = Result.ok s' ∧ h.die law price exchange date died = some (h', ops) ∧
        Corr M person year R s' h' dues ow := by
  obtain ⟨s', hs'⟩ := deathPhase_returns BI hb s a hpre
  obtain ⟨⟨h', ops⟩, hd⟩ := Option.isSome_iff_exists.mp (h.die_isSome law price exchange date died)
  obtain ⟨hcash, hsh, howed, hpaid, hwith⟩ := die_keeps h law price exchange date died hd
  obtain ⟨hg, hpay, hann, hpo, how⟩ := deathPhase_keeps hs'
  refine ⟨s', h', ops, hs', hd, ?_, ?_, ?_, by rw [how]; exact hc.2.2.2⟩
  · rw [hg]
    obtain ⟨hc, -, -, -⟩ := hc
    exact ⟨hc.accounts, fun a => by rw [hcash]; exact hc.cash a,
      fun a ha k => (hc.units a ha k).trans (hsh a _).symm, by rw [howed]; exact hc.bill,
      by rw [howed]; exact hc.overdue⟩
  · obtain ⟨-, hf, -, -⟩ := hc
    exact ⟨fun i k => by rw [hpay, hpaid]; exact hf.pay i k,
      fun i k => by rw [hann, hpaid]; exact hf.leave i k,
      fun i k => by rw [hann, hpaid]; exact hf.benefits i k,
      fun i k => by rw [hann, hwith]; exact hf.withheld i k⟩
  · obtain ⟨-, -, hp, -⟩ := hc
    exact ⟨fun i k => by rw [hpo, hpaid]; exact hp.payouts i k⟩

end Phase

/-! ## The Canadian value of a deemed sale, the ledger's and the specification's

The ledger values a pool of `units` at the sleeve's quote, rounds to cents (`worthV`, one `nearest`), then
converts to Canadian cents at the month's rate and rounds again (`convertV`, one `nearest`): `Year.deemed`.
The specification's deemed sale values a member's counted shares under one key, a pool, at once, rounds
the product to cents (`Share.cents`, one `nearest`), and counts the cents at the country's rate of the day
(`Quote.count`, one `nearest`): the same two roundings (`ledger_deemed_eq_spec`), and for several blocks
in a pool, one amount (`pool_deemed_agrees`, in `TieDeathStepUp.lean`). -/

/-- **The specification's step is the ledger's `Year.stepUp`** when the counted fraction is the step's share
over the rate: `Passing.stepped basis value share rate` is `Year.stepUp basis value share`. The shell computes
`share` as the holding's counted fraction (`TaxTreatment::counted_share`, exact) times `RATE`, rounded to
the nearest integer (`share_rate`), where the specification's fraction is the law's own, the dead owner's
weight in the count over all its weights (`Passing.sum_countedParts`): the two fractions agree when the counted fraction times `RATE` is a whole
number (none, half, a quarter, all), and otherwise differ by at most one part in 10^12, which can flip a
cent only for a step of more than about 10^6 cents. That is a scope condition on the shell's input, not
provable from constants. -/
theorem stepped_eq_stepUp (basis value share : ℕ) :
    Passing.stepped basis value share rate = Year.stepUp basis value share := by
  unfold Passing.stepped Year.stepUp
  rfl

/-- Scaling numerator and divisor together does not change the rounding. -/
theorem nearest_scale (n d m : ℕ) (pos : 0 < m) : nearest (n * m) (d * m) = nearest n d := by
  unfold nearest
  rw [Nat.mul_div_mul_right _ _ pos, Nat.mul_mod_mul_right]
  have e1 : 2 * (n % d * m) = 2 * (n % d) * m := by ring
  have e2 : (2 * (n % d) * m > d * m) ↔ 2 * (n % d) > d := Nat.mul_lt_mul_right pos
  have e3 : (2 * (n % d) * m = d * m) ↔ 2 * (n % d) = d := Nat.mul_left_inj (Nat.pos_iff_ne_zero.mp pos)
  simp only [e1, e2, e3]

/-- Two proportional pairs round alike. -/
theorem nearest_eq_of_cross {n d n' d' : ℕ} (pd : 0 < d) (pd' : 0 < d') (cross : n * d' = n' * d) :
    nearest n d = nearest n' d' := by
  rw [← nearest_scale n d d' pd', ← nearest_scale n' d' d pd, cross, Nat.mul_comm d' d]

/-- **The exact cases of the share condition.** If the counted fraction is exactly the step's share over
the rate (`counted * rate = share * whole`: none, a half, a quarter, all, or any fraction with a
denominator dividing the rate), the specification's step is the ledger's `Year.stepUp`. This is the
named scope condition of the death's input correspondence on the shell's `Step.share`. -/
theorem stepped_eq_stepUp_of_fraction (basis value counted whole share : ℕ) (pos : 0 < whole)
    (cross : counted * rate = share * whole) : Passing.stepped basis value counted whole = Year.stepUp basis value share := by
  have rpos : 0 < rate := by simp [rate]
  have le : whole ≤ counted ↔ rate ≤ share := by
    constructor
    · intro h
      by_contra no
      have : share * whole < rate * whole := Nat.mul_lt_mul_of_pos_right (by omega) pos
      have : rate * whole ≤ counted * rate := by rw [Nat.mul_comm rate whole]; exact Nat.mul_le_mul_right rate h
      omega
    · intro h
      by_contra no
      have : counted * rate < whole * rate := Nat.mul_lt_mul_of_pos_right (by omega) rpos
      have : whole * rate ≤ share * whole := by rw [Nat.mul_comm whole rate]; exact Nat.mul_le_mul_right whole h
      omega
  unfold Passing.stepped Year.stepUp
  have up : nearest ((value - basis) * counted) whole = nearest ((value - basis) * share) rate :=
    nearest_eq_of_cross pos rpos (by rw [Nat.mul_assoc, Nat.mul_assoc, cross])
  have down : nearest ((basis - value) * counted) whole = nearest ((basis - value) * share) rate :=
    nearest_eq_of_cross pos rpos (by rw [Nat.mul_assoc, Nat.mul_assoc, cross])
  simp only [le, up, down]

/-- None counted: the step's share is none. -/
theorem stepped_none_share (basis value whole : ℕ) (pos : 0 < whole) :
    Passing.stepped basis value 0 whole = Year.stepUp basis value 0 :=
  stepped_eq_stepUp_of_fraction _ _ _ _ _ pos (by simp)

/-- Half counted: the step's share is half the rate. -/
theorem stepped_half_share (basis value k : ℕ) (pos : 0 < k) :
    Passing.stepped basis value k (2 * k) = Year.stepUp basis value (rate / 2) :=
  stepped_eq_stepUp_of_fraction _ _ _ _ _ (by omega) (by simp [rate]; omega)

/-- A quarter counted: the step's share is a quarter of the rate. -/
theorem stepped_quarter_share (basis value k : ℕ) (pos : 0 < k) :
    Passing.stepped basis value k (4 * k) = Year.stepUp basis value (rate / 4) :=
  stepped_eq_stepUp_of_fraction _ _ _ _ _ (by omega) (by simp [rate]; omega)

/-- All counted: the step's share is the whole rate. -/
theorem stepped_all_share (basis value whole : ℕ) (pos : 0 < whole) :
    Passing.stepped basis value whole whole = Year.stepUp basis value rate :=
  stepped_eq_stepUp_of_fraction _ _ _ _ _ pos (by rw [Nat.mul_comm])

/-- **The ledger's deemed value of a pool is the specification's, in general.** The ledger values the
pool's `units` at the sleeve's `quote` (one `nearest`) and converts at the rate `fx` (a second); the
specification counts the one amount `Share.cents (units * quote)`, the pool's counted shares at the price,
at the rate of cash cents per `fx` (`Quote.count`, a second `nearest`). The two are the same integer
whenever the ledger's two roundings fit the 64 bits it computes in (a scope condition on the inputs:
the ledger fails otherwise). Several lots in the pool, or several members, change nothing: both sides
value the pool's total units, once. -/
theorem ledger_deemed_eq_spec (units quote fx : ℕ) (hfx : 0 < fx)
    (hw : nearest (units * quote) perCent ≤ top)
    (hc : nearest (nearest (units * quote) perCent * rate) fx ≤ top) :
    Year.deemed units quote fx =
      some (Quote.count (Currency := Unit) (c := ()) (d := ()) ⟨rate, fx, by simp [rate], hfx⟩
        (Share.cents (units * quote))) := by
  unfold Year.deemed worthV convertV
  rw [Year.ratio_some _ _ (by simp [perCent]) hw]
  simp only [Option.bind_some]
  rw [Year.ratio_some _ _ hfx hc]
  rfl

/-- The exchange rate at par, in the ledger's integers. -/
def par : ℕ := 1_000_000_000_000

/-- One share (in fine units) at a quote of 100 dollars a share, the specification's value in cents. -/
theorem spec_value_one_share : Share.value 100_000_000 1_000_000_000_000 = 10_000 := by decide

/-- At par the ledger's Canadian value is the specification's. -/
theorem ledger_deemed_at_par : Year.deemed 100_000_000 1_000_000_000_000 par = some 10_000 := by decide

/-- At an exchange rate of 0.8 the ledger deems the share sold for 12500 Canadian cents, and so does the
specification's death: the US value 10000 counted at 1.25 (`Quote.count` of the rate 5 over 4). -/
theorem canadian_value_agrees :
    Year.deemed 100_000_000 1_000_000_000_000 800_000_000_000 = some 12_500 ∧
      nearest (Share.value 100_000_000 1_000_000_000_000 * 5) 4 = 12_500 := by
  refine ⟨by decide, ?_⟩
  rw [spec_value_one_share]
  decide

end Merrillfront.Simulator.Ledger.Tie
