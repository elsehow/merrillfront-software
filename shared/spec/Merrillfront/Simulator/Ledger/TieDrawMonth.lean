module

public import Merrillfront.Simulator.Ledger.TieOrder
public import Merrillfront.Simulator.Ledger.TieState
public import Merrillfront.Simulator.Ledger.CorrLots

/-!
# The rule's withdrawals against the specification's

After the order, the ledger makes the rule's withdrawals in turn (`Month.drawAll`): each is
`ledger.withdraw`, from a pretax account withheld at the ledger's rate toward the country it names, from
any other a plain move of cash into the taxable account. The specification's step makes the action's withdrawals the same way
(`Household.withdraw`): from a plan withholding at least each country's minimum, from a shelter that
pays out (`Plans.payout`) withholding nothing; each pays its gross out of the account to its owners
and deposits the rest in the account it names. Here the two are set side by side, withdrawal for
withdrawal: the ledger's cash, its year's figures and its lots after the withdrawals stand for the
household after the specification's, with the payments and the withholding the step keeps.

* Section 1: one withdrawal on the specification's side (`withdraw_one`).
* Section 2: one withdrawal on the ledger's side (`withdrawPhase_made`).
* Section 3: one withdrawal on both sides, and what it is told (`DrawIn`, `draw_one`).
* Section 4: all of them (`draw_month`), and what the step makes of each (`drawOf_made`).
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieDrawMonth

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger Merrillfront.Simulator.Ledger.Journal
  Merrillfront.Simulator.Ledger.Month Merrillfront.Simulator.Ledger.Posts Merrillfront.Simulator.Ledger.Tie
  Merrillfront.Simulator.Ledger.TieIncome Merrillfront.Simulator.Ledger.Withdraw Merrillfront.Simulator.Ledger.Figures

variable {J P Sec W Status Item Carry : Type} [DecidableEq J] [DecidableEq P] [DecidableEq Sec] {N : ℕ}
  {L : Type}

/-! ## 1. One withdrawal on the specification's side -/

/-- The cash after a withdrawal of `gross` from `plan` that deposits `net` in `into`. -/
def drawnCash (c : Fin N → ℕ) (plan into : Fin N) (gross net : ℕ) : Fin N → ℕ :=
  let c1 := Function.update c plan (c plan - gross)
  Function.update c1 into (c1 into + net)

/-- **One withdrawal the plan can pay**: the gross leaves the plan's cash, the net joins the account it
names, the payments are the plan's owners', and what is withheld is the withdrawal's. -/
theorem withdraw_one [FinEnum J] [FinEnum P] [FinEnum (Fin N)]
    (h : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ) (date : Date)
    (w : Withdrawal J (Fin N)) (pos : 0 < w.amount) (held : w.amount ≤ h.books.holdings.cash w.plan) :
    h.withdraw price date [w] =
      ({ h with books := withCash h.books (drawnCash h.books.holdings.cash w.plan w.account w.amount w.net) },
        [Books.Op.withdraw w.plan w.amount, Books.Op.deposit w.account w.net],
        h.drawn price date [Books.Op.withdraw w.plan w.amount],
        w.withholdings (h.books.holdings.holding w.plan).ownership date, w.amount) := by
  have fund : h.books.fund [w.plan] w.amount = ([Books.Op.withdraw w.plan w.amount], 0) := by
    have m : min w.amount (h.books.holdings.cash w.plan) = w.amount := Nat.min_eq_left held
    simp [Books.fund, m, Nat.pos_iff_ne_zero.mp pos]
  have r1 : h.books.run [Books.Op.withdraw w.plan w.amount] =
      some (withCash h.books (Function.update h.books.holdings.cash w.plan
        (h.books.holdings.cash w.plan - w.amount)), 0 + 0) :=
    run_snoc (e := []) (k1 := 0) (by simp [Books.run]) (withdraw_step h.books w.plan w.amount held)
  simp only [Household.withdraw, held, ↓reduceIte, Household.spend, Books.fundBy, fund, r1,
    Household.depositIn, List.head?_cons, Option.toList_some, List.map_cons, List.map_nil, Option.map_some,
    Option.getD_some]
  simp [Books.run, deposit_step, withCash_withCash, drawnCash]

/-- **One entry of a table of figures posted**: the entry in row `q`, column `k` grows by `g`, and every
other stays. -/
theorem figureAt_post {n m : Usize} (t t' : Array (Array U64 n) m) (q k : Usize) (g : ℕ)
    (h : post (rowsOf t) q k g = some (rowsOf t')) (hq : q.val < m.val) (hk : k.val < n.val) (i j : ℕ) :
    figureAt t' i j = figureAt t i j + if i = q.val ∧ j = k.val then g else 0 := by
  rw [post_eq] at h
  split at h
  · have e : rowsOf t' = bump (rowsOf t) q k g := (Option.some.inj h).symm
    have hl : q.val < (rowsOf t).length := by rw [rowsOf_length]; exact hq
    have hr : k.val < ((rowsOf t)[q.val]!).length := by
      rw [getElem!_pos (rowsOf t) q.val hl, rowsOf_getElem t q.val hl]
      simpa using hk
    unfold figureAt
    rw [e]
    unfold bump
    have hr' : k.val < ((rowsOf t)[q.val]).length := by
      simpa [getElem!_pos (rowsOf t) q.val hl] using hr
    by_cases hi : i = q.val
    · subst hi
      by_cases hj : j = k.val
      · subst hj
        simp [hl, hr']
      · simp [List.getElem!_eq_getElem?_getD, hl, hj, Ne.symm hj]
    · simp [List.getElem!_eq_getElem?_getD, hi, Ne.symm hi]
  · cases h

/-! ## 2. One withdrawal on the ledger's side -/

section Ledger

variable {M : Spec J P Sec W N L}

/-- **A withdrawal the ledger made**, as `Month.withdrawPhase` made it: the account held the gross;
`x` was withheld (`heldV`), no more than the gross; the gross left the account and the rest joined the
taxable account; the units, the bill and what is overdue stay; from a pretax account the gross and the
withholding went into the year's figures as `withdraw_laws` says, from any other nothing was withheld
and the figures stay; and the pay, the tallies, the tax owing and the lots stay. -/
theorem withdrawPhase_made (s : MState M) (d : DrawArgs) (hpre : DrawPre s.g.cash.accounts.val.length d)
    {x : U64} {s' : MState M} (run : withdrawPhase s d = Result.ok (core.result.Result.Ok (some x), s')) :
    d.gross.val ≤ cashAt s.g.cash.accounts.val d.plan.val ∧
      heldV d.pretax.val[d.plan.val]! d.gross.val d.withhold.val = some x.val ∧ x.val ≤ d.gross.val ∧
      (∀ j, cashAt s'.g.cash.accounts.val j + (if j = d.plan.val then d.gross.val else 0) =
        cashAt s.g.cash.accounts.val j + (if j = d.taxable.val then d.gross.val - x.val else 0)) ∧
      s'.g.cash.accounts.val.length = s.g.cash.accounts.val.length ∧
      (∀ j k, unitsOf s'.g.cash.accounts.val j k = unitsOf s.g.cash.accounts.val j k) ∧
      s'.g.cash.bill = s.g.cash.bill ∧ s'.g.cash.overdue = s.g.cash.overdue ∧
      (d.pretax.val[d.plan.val]! = true →
        ∃ q, d.toward.val ≤ 1 ∧ Figures.payeeOf d.plans s.g.who.died d.plan.val = some q ∧
          post (Figures.rowsOf s.g.annual.benefits) q 3#usize d.gross.val =
            some (Figures.rowsOf s'.g.annual.benefits) ∧
          post (Figures.rowsOf s.g.annual.withheld) q d.toward x.val =
            some (Figures.rowsOf s'.g.annual.withheld) ∧
          Figures.rowsOf s'.g.annual.leave = Figures.rowsOf s.g.annual.leave) ∧
      (d.pretax.val[d.plan.val]! = false → x.val = 0 ∧ s'.g.annual = s.g.annual) ∧
      s'.g.pay = s.g.pay ∧ s'.g.tallies = s.g.tallies ∧ s'.g.owing = s.g.owing ∧ s'.lots = s.lots ∧ s'.g.who = s.g.who := by
  obtain ⟨htax, hplan, hp, hpe, hq⟩ := hpre
  obtain ⟨out, hout, post⟩ := spec_ok_val (Withdraw.withdraw_laws s.g.cash s.g.annual d.taxable d.plan d.gross
    d.pretax d.withhold d.plans s.g.who.died d.toward htax hplan hp hpe hq)
  unfold withdrawPhase at run
  rw [hout] at run
  obtain ⟨r, cash', annual'⟩ := out
  simp only [bind_ok] at run
  cases hf : finish s { s.g with cash := cash', annual := annual' } s.lots with
  | ret s1 =>
    simp [hf] at run
    obtain ⟨rfl, rfl⟩ := run
    obtain ⟨-, p, -, hg, hl⟩ := finish_spec hf
    obtain ⟨h1, h2, h3, h4, -, h6, h7, h8, h9, h10, h11⟩ := post x rfl
    rw [hg]
    exact ⟨h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, rfl, rfl, rfl, hl, rfl⟩
  | vis e k => simp [hf] at run
  | div => simp [hf] at run

end Ledger

/-! ## 3. One withdrawal on both sides -/

section Both

variable {M : Spec J P Sec W N L}

/-- **The specification's withdrawal for one the ledger made** from the account `plan`, `x` withheld:
the gross out of `plan` into the taxable account, of it `x` withheld toward `country` from a pretax
account, nothing from any other. -/
def drawOf (M : Spec J P Sec W N L) (d : DrawArgs) (plan : Fin N) (country : J) (x : ℕ)
    (le : x ≤ d.gross.val) : Withdrawal J (Fin N) where
  plan := plan
  account := M.taxable
  amount := d.gross.val
  withheld := if d.pretax.val[d.plan.val]! then [(country, x)] else []
  within := by split <;> simp [le]

/-- **What one withdrawal is told on the two sides, and that they correspond**: the ledger's draw `d`
from the account `plan`, owned by the ledger's owner `q`, and the household `h`, with the readings `R`
of the tax year `year`, on the date `date`.
* `plan_is`, `taxable`, `apart`: the draw is from `plan`, into the taxable account, which it is not.
* `pos`: the rule withdraws something.
* `dated`: the date is in the year.
* `kind`: a pretax account is one of the household's plans, any other pays out (`Plans.payout`).
* `people`, `sole`, `two`: a pretax account's withdrawals are the income of the ledger's owner `q`, the owner
  of its plan or, once that owner is no longer a member, the other, and the household's account is
  held by `person q` alone (that the ledger pays that person is proved, `DrawIn.payee`); the ledger's two owners are two people.
* `read_drawn`, `read_nothing`, `read_withheld`: the readings take the withdrawal from a pretax account
  at the gross into the fourth benefit figure (the plans'), and what it withholds at that toward the
  country the draw names (`toward`), and toward no other; and they read nothing of a withdrawal from an
  account that is not pretax. -/
structure DrawIn (M : Spec J P Sec W N L) (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (h : Household J P (Fin N) Sec W Status Item Carry)
    (d : DrawArgs) (plan : Fin N) (q : Fin 2) (country : J) (date : Date) :
    Prop where
  plan_is : plan.val = d.plan.val
  taxable : d.taxable.val = M.taxable.val
  apart : plan ≠ M.taxable
  pos : 0 < d.gross.val
  dated : date.taxYear = year
  kind : if d.pretax.val[d.plan.val]! then h.isPlan plans plan = true else h.paysOut plans plan = true
  people : ∀ o : Usize, d.plans.val[d.plan.val]! = some o →
    ∃ i : Fin 2, i.val = o.val ∧ q = if (h.facts (person i)).member then i else 1 - i
  sole : d.pretax.val[d.plan.val]! = true →
    ∀ amount, (h.books.holdings.holding plan).ownership.divide amount = [(person q, amount)]
  two : person 0 ≠ person 1
  read_drawn : d.pretax.val[d.plan.val]! = true →
    ∀ (k : Fin 4) v, R.drawn k ⟨person q, date, plan, d.gross.val, .withdrawn v⟩ =
      if k.val = 3 then d.gross.val else 0
  read_nothing : ∀ (y : Payment P (Fin N) Item) (k : Fin 4), d.pretax.val[y.account.val]! = false →
    isDrawn y = true → R.drawn k y = 0
  read_withheld : d.pretax.val[d.plan.val]! = true → ∀ (k : Fin 2) x,
    R.withheld k ⟨person q, country, date, x⟩ = if k.val = d.toward.val then x else 0

omit [DecidableEq J] [DecidableEq P] [DecidableEq Sec] in
theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- What the household after a withdrawal keeps: the books after it, and its payments and withholdings
kept with the rest. -/
def kept (h : Household J P (Fin N) Sec W Status Item Carry) (price : Sec → ℕ) (date : Date)
    (ws : List (Withdrawal J (Fin N))) : Household J P (Fin N) Sec W Status Item Carry :=
  let t := h.withdraw price date ws
  { t.1 with paid := h.paid ++ t.2.2.1, withheld := h.withheld ++ t.2.2.2.1 }

/-- The owners the ledger has living are the household's members. -/
def Living (person : Fin 2 → P) (died : Array (Option Usize) 2#usize)
    (h : Household J P (Fin N) Sec W Status Item Carry) : Prop :=
  ∀ i : Fin 2, (h.facts (person i)).member = !(died.val[i.val]!).isSome

omit [DecidableEq J] in
/-- **The ledger pays the person the household does**: the owner of the account's plan, or the survivor once
that owner has died (`ledger::payee`). -/
theorem DrawIn.payee {M : Spec J P Sec W N L} {person : Fin 2 → P} {year : TaxYear}
    {R : Readings J P (Fin N) Item} {plans : Plans J W} {h : Household J P (Fin N) Sec W Status Item Carry}
    {died : Array (Option Usize) 2#usize} {d : DrawArgs} {plan : Fin N} {q : Fin 2} {country : J} {date : Date}
    (hin : DrawIn M person year R plans h d plan q country date) (alive : Living person died h) (q' : Usize)
    (hq : Figures.payeeOf d.plans died d.plan.val = some q') : q'.val = q.val := by
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨i, hi, rfl⟩ := hin.people o ho
  rw [alive i, ← hi]
  cases (died.val[i.val]!).isSome
  · simpa using hi.symm
  · fin_cases i <;> simp

/-- **One withdrawal on both sides.** From a ledger state `s` that stands for the household `h` with the
dues `dues`, cash and lots, a withdrawal the ledger made of `x` (`withdrawPhase`), told as `DrawIn`
says, leaves a state `s'` that stands for the household after the specification's withdrawal `drawOf`,
with its payments and withholding kept (`kept`), with the same dues. -/
theorem draw_one [FinEnum J] [FinEnum P] [FinEnum (Fin N)] (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (h : Household J P (Fin N) Sec W Status Item Carry)
    (dues : List (TaxDue J)) (s s' : MState M) (d : DrawArgs) (plan : Fin N) (q : Fin 2) (country : J)
    (date : Date) (price : Sec → ℕ) (x : U64)
    {ow : books.ledger.Owing} (corr : CorrAll M person year R s h dues ow) (hpre : DrawPre s.g.cash.accounts.val.length d)
    (hin : DrawIn M person year R plans h d plan q country date) (alive : Living person s.g.who.died h)
    (run : withdrawPhase s d = Result.ok (core.result.Result.Ok (some x), s')) :
    ∃ le : x.val ≤ d.gross.val,
      CorrAll M person year R s' (kept h price date [drawOf M d plan country x.val le]) dues ow := by
  obtain ⟨hcash, hheld, hle, hmove, hlen, hunits, hbill, hover, hpretax, hplain, hpay, htal, howing, hlots, -⟩ :=
    withdrawPhase_made s d hpre run
  refine ⟨hle, ?_⟩
  obtain ⟨⟨cc, fc, pc, oq⟩, lc⟩ := corr
  set w := drawOf M d plan country x.val hle with hw
  have wplan : w.plan = plan := rfl
  have hc : ∀ a : Fin N, h.books.holdings.cash a = cashAt s.g.cash.accounts.val a.val := cc.cash
  have held : w.amount ≤ h.books.holdings.cash w.plan := by
    show d.gross.val ≤ _
    rw [hc, wplan, hin.plan_is]; exact hcash
  have one := withdraw_one h price date w hin.pos held
  have net : w.net = d.gross.val - x.val := by
    show d.gross.val - ((if d.pretax.val[d.plan.val]! then [(country, x.val)] else []).map (·.2)).sum = _
    by_cases hp : d.pretax.val[d.plan.val]! = true
    · simp [hp]
    · simp [hp, (hplain (by simpa using hp)).1]
  -- the household after
  have after : kept h price date [w] =
      { h with
        books := withCash h.books (drawnCash h.books.holdings.cash plan M.taxable d.gross.val
          (d.gross.val - x.val))
        paid := h.paid ++ h.drawn price date [Books.Op.withdraw plan d.gross.val]
        withheld := h.withheld ++ w.withholdings (h.books.holdings.holding plan).ownership date } := by
    simp only [kept, one, net]
    rfl
  rw [after]
  have pays_not : ∀ y ∈ h.drawn price date [Books.Op.withdraw plan d.gross.val], isReceipt y = false :=
    drawn_not_receipt h price date _
  have pays_from : ∀ y ∈ h.drawn price date [Books.Op.withdraw plan d.gross.val], y.account = plan :=
    drawn_from h price date (S := (· = plan)) _ (fun a m mem => by simp at mem; exact mem.1)
  have iff_plan : ∀ a : Fin N, a.val = d.plan.val ↔ a = plan := fun a =>
    ⟨fun e => Fin.ext (e.trans hin.plan_is.symm), fun e => e ▸ hin.plan_is⟩
  have iff_tax : ∀ a : Fin N, a.val = d.taxable.val ↔ a = M.taxable := fun a =>
    ⟨fun e => Fin.ext (e.trans hin.taxable), fun e => e ▸ hin.taxable.symm⟩
  have hgross : d.gross.val ≤ h.books.holdings.cash plan := held
  have two_ne : ∀ i q : Fin 2, i ≠ q → person q ≠ person i := by
    intro i q hi e
    apply hi
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases q with rfl | rfl
    · rfl
    · exact absurd e.symm hin.two
    · exact absurd e hin.two
    · rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_⟩, by rw [howing]; exact oq⟩, ?_⟩
  · -- accounts
    rw [hlen]; exact cc.accounts
  · -- cash
    intro a
    show drawnCash h.books.holdings.cash plan M.taxable d.gross.val (d.gross.val - x.val) a = cashAt _ _
    have m := hmove a.val
    have ha := hc a
    simp only [iff_plan, iff_tax] at m
    simp only [drawnCash]
    by_cases at_t : a = M.taxable
    · have ap : a ≠ plan := fun e => hin.apart (e.symm.trans at_t)
      rw [at_t, Function.update_self, Function.update_of_ne (Ne.symm hin.apart)]
      rw [at_t] at ha
      simp only [at_t, Ne.symm hin.apart, ↓reduceIte] at m
      omega
    · rw [Function.update_of_ne at_t]
      by_cases at_p : a = plan
      · rw [at_p, Function.update_self]
        rw [at_p] at ha
        simp only [at_p] at at_t m
        simp only [at_t, ↓reduceIte] at m
        omega
      · rw [Function.update_of_ne at_p]
        simp only [at_p, at_t, ↓reduceIte] at m
        omega
  · -- units
    intro a ha k
    have u := hunits a.val k.val
    simp only [ledgerUnits, unitsOf, unitsAt] at u ⊢
    rw [u]
    exact cc.units a ha k
  · rw [hbill]; exact cc.bill
  · rw [hover]; exact cc.overdue
  · -- pay
    intro i k
    rw [hpay, fc.pay i k]
    show _ = paidFigure _ _ _ (h.paid ++ _)
    rw [paidFigure_append, paidFigure_none _ _ _ _ fun y m => not_income (pays_not y m)]
    rfl
  · -- leave
    intro i k
    have hl : Figures.rowsOf s'.g.annual.leave = Figures.rowsOf s.g.annual.leave := by
      by_cases hp : d.pretax.val[d.plan.val]! = true
      · obtain ⟨-, -, -, -, -, l⟩ := hpretax hp
        exact l
      · rw [(hplain (by simpa using hp)).2]
    have e : figureAt s'.g.annual.leave i.val k.val = figureAt s.g.annual.leave i.val k.val := by
      unfold figureAt; rw [hl]
    rw [e, fc.leave i k]
    show _ = paidFigure _ _ _ (h.paid ++ _)
    rw [paidFigure_append, paidFigure_none _ _ _ _ fun y m => not_income (pays_not y m)]
    rfl
  · -- benefits
    intro i k
    show _ = paidFigure _ _ _ (h.paid ++ _) + drawnFigure _ _ _ (h.paid ++ _)
    rw [paidFigure_append, paidFigure_none _ _ _ _ fun y m => not_income (pays_not y m),
      drawnFigure_append, Nat.add_zero, ← Nat.add_assoc, ← fc.benefits i k]
    by_cases hp : d.pretax.val[d.plan.val]! = true
    · obtain ⟨q', -, hq', hpost, -, -⟩ := hpretax hp
      have qq := hin.payee alive q' hq'
      have pays : h.drawn price date [Books.Op.withdraw plan d.gross.val] =
          [⟨person q, date, plan, d.gross.val, .withdrawn (h.worth price plan)⟩] := by
        simp [Household.drawn, hin.sole hp]
      rw [figureAt_post _ _ q' 3#usize d.gross.val hpost (by rw [qq]; exact q.isLt) (by decide) i.val k.val,
        pays]
      have rd := hin.read_drawn hp k (h.worth price plan)
      unfold drawnFigure
      by_cases hi : i = q
      · subst hi
        by_cases hk : k.val = 3
        · simp [hin.dated, isDrawn, rd, qq, hk]
        · simp [hin.dated, isDrawn, rd, qq, hk]
      · have pne : person q ≠ person i := two_ne i q hi
        have : ¬(i.val = q'.val) := by rw [qq]; exact fun e => hi (Fin.ext e)
        simp [pne, this]
    · rw [(hplain (by simpa using hp)).2, drawnFigure_none _ _ _ _ fun y m dr =>
        hin.read_nothing y k (by rw [pays_from y m, hin.plan_is]; simpa using hp) dr]
      rfl
  · -- withheld
    intro i k
    show _ = withheldFigure (R.withheld k) year (person i)
      (h.withheld ++ w.withholdings (h.books.holdings.holding plan).ownership date)
    rw [withheldFigure_append, ← fc.withheld i k]
    by_cases hp : d.pretax.val[d.plan.val]! = true
    · obtain ⟨q', ht, hq', -, hwith, -⟩ := hpretax hp
      have qq := hin.payee alive q' hq'
      have e : w.withholdings (h.books.holdings.holding plan).ownership date =
          [⟨person q, country, date, x.val⟩] := by
        simp [Withdrawal.withholdings, hw, drawOf, hp, hin.sole hp]
      rw [figureAt_post _ _ q' d.toward x.val hwith (by rw [qq]; exact q.isLt) (by simp; omega) i.val k.val,
        e]
      have rw' := hin.read_withheld hp k x.val
      unfold withheldFigure
      by_cases hi : i = q
      · subst hi
        by_cases hk : k.val = d.toward.val
        · simp [hin.dated, rw', qq, hk]
        · simp [hin.dated, rw', qq, hk]
      · have pne : person q ≠ person i := two_ne i q hi
        have : ¬(i.val = q'.val) := by rw [qq]; exact fun e => hi (Fin.ext e)
        simp [pne, this]
    · have e : w.withholdings (h.books.holdings.holding plan).ownership date = [] := by
        simp [Withdrawal.withholdings, hw, drawOf, hp]
      rw [(hplain (by simpa using hp)).2, e]
      rfl
  · -- payouts
    intro i k
    rw [htal, pc.payouts i k]
    show _ = receivedFigure _ _ _ (h.paid ++ _)
    rw [receivedFigure_append, receivedFigure_none _ _ _ _ pays_not]
    rfl
  · -- the lots
    show M.Rep s'.lots (withCash h.books _)
    rw [M.rep_cash, hlots]
    exact lc

end Both

/-! ## 4. All of the withdrawals -/

/-- The withdrawals change only the books, and they read only the books: two households with the same
books make the same withdrawals, the same payments and withholding, to the same books. -/
theorem withdraw_books [FinEnum J] [FinEnum P] [FinEnum (Fin N)] (price : Sec → ℕ) (date : Date) :
    ∀ (ws : List (Withdrawal J (Fin N))) (g g' : Household J P (Fin N) Sec W Status Item Carry),
      g.books = g'.books →
      (g.withdraw price date ws).1 = { g with books := (g.withdraw price date ws).1.books } ∧
        (g.withdraw price date ws).1.books = (g'.withdraw price date ws).1.books ∧
        (g.withdraw price date ws).2 = (g'.withdraw price date ws).2
  | [], g, g', hb => ⟨rfl, hb, rfl⟩
  | w :: rest, g, g', hb => by
    have hw : g.worth price = g'.worth price := by funext a; simp [Household.worth, hb]
    have hd : ∀ ops, g.drawn price date ops = g'.drawn (Item := Item) price date ops := by
      intro ops; simp [Household.drawn, hb, hw]
    by_cases held : w.amount ≤ g.books.holdings.cash w.plan
    · have held' : w.amount ≤ g'.books.holdings.cash w.plan := hb ▸ held
      let mid := ((g.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount).1.depositIn
        ⟨[w.account], List.nodup_singleton _⟩ w.net).1
      let mid' := ((g'.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount).1.depositIn
        ⟨[w.account], List.nodup_singleton _⟩ w.net).1
      have hm : mid.books = mid'.books := by simp [mid, mid', Household.spend, Household.depositIn, hb]
      obtain ⟨e1, e2, e3⟩ := withdraw_books price date rest mid mid' hm
      have hs : (g.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount).2 =
          (g'.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount).2 := by simp [Household.spend, hb]
      have hdep : ((g.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount).1.depositIn
          ⟨[w.account], List.nodup_singleton _⟩ w.net).2 =
          ((g'.spend ⟨[w.plan], List.nodup_singleton _⟩ w.amount).1.depositIn
          ⟨[w.account], List.nodup_singleton _⟩ w.net).2 := rfl
      simp only [Household.withdraw, held, held', ↓reduceIte]
      refine ⟨?_, e2, ?_⟩
      · show (mid.withdraw price date rest).1 = _
        rw [e1]
        rfl
      · have e3' := e3
        simp only [mid, mid'] at e3'
        simp only [hs, hdep, hd, hb, e3']
    · have held' : ¬ w.amount ≤ g'.books.holdings.cash w.plan := hb ▸ held
      simp only [Household.withdraw, held, held', ↓reduceIte]
      exact withdraw_books price date rest g g' hb

omit [DecidableEq J] in
/-- The correspondence reads of the household only its books, what it owes, its payments and its
withholding. -/
theorem corrAll_congr {M : Spec J P Sec W N L} {person : Fin 2 → P} {year : TaxYear}
    {R : Readings J P (Fin N) Item} {s : MState M} {g g' : Household J P (Fin N) Sec W Status Item Carry}
    {dues : List (TaxDue J)} {ow : books.ledger.Owing} (c : CorrAll M person year R s g dues ow) (hb : g'.books = g.books)
    (ho : g'.owed = g.owed) (hp : g'.paid = g.paid) (hw : g'.withheld = g.withheld) :
    CorrAll M person year R s g' dues ow := by
  obtain ⟨⟨cc, fc, pc, oq⟩, lc⟩ := c
  have bs : ∀ a sec, blockShares g' a sec = blockShares g a sec := fun a sec => by simp [blockShares, hb]
  refine ⟨⟨⟨cc.accounts, fun a => by rw [hb]; exact cc.cash a, fun a ha k => by rw [bs]; exact cc.units a ha k,
    by rw [ho]; exact cc.bill, by rw [ho]; exact cc.overdue⟩,
    ⟨fun i k => by rw [hp]; exact fc.pay i k, fun i k => by rw [hp]; exact fc.leave i k,
      fun i k => by rw [hp]; exact fc.benefits i k, fun i k => by rw [hw]; exact fc.withheld i k⟩,
    ⟨fun i k => by rw [hp]; exact pc.payouts i k⟩, oq⟩, ?_⟩
  show M.Rep s.lots g'.books
  rw [hb]; exact lc

/-- **Withdrawals one after another**: a withdrawal its plan can pay, then the rest, keep what the first
keeps and then what the rest keep after it. -/
theorem kept_cons [FinEnum J] [FinEnum P] [FinEnum (Fin N)] (h : Household J P (Fin N) Sec W Status Item Carry)
    (price : Sec → ℕ) (date : Date) (w : Withdrawal J (Fin N)) (rest : List (Withdrawal J (Fin N)))
    (held : w.amount ≤ h.books.holdings.cash w.plan) :
    let k1 := kept h price date [w]
    let k := kept h price date (w :: rest)
    let k2 := kept k1 price date rest
    k.books = k2.books ∧ k.owed = k2.owed ∧ k.paid = k2.paid ∧ k.withheld = k2.withheld := by
  intro k1 k k2
  obtain ⟨a1, -, -⟩ := withdraw_books price date rest k1 k1 rfl
  have same : k1.books = (h.withdraw price date [w]).1.books := rfl
  obtain ⟨-, b2, p2⟩ := withdraw_books price date rest k1 (h.withdraw price date [w]).1 same
  obtain ⟨a3, -, -⟩ := withdraw_books price date rest (h.withdraw price date [w]).1
    (h.withdraw price date [w]).1 rfl
  have cons : h.withdraw price date (w :: rest) =
      (((h.withdraw price date [w]).1.withdraw price date rest).1,
        (h.withdraw price date [w]).2.1 ++ ((h.withdraw price date [w]).1.withdraw price date rest).2.1,
        (h.withdraw price date [w]).2.2.1 ++ ((h.withdraw price date [w]).1.withdraw price date rest).2.2.1,
        (h.withdraw price date [w]).2.2.2.1 ++ ((h.withdraw price date [w]).1.withdraw price date rest).2.2.2.1,
        (h.withdraw price date [w]).2.2.2.2 + ((h.withdraw price date [w]).1.withdraw price date rest).2.2.2.2) := by
    simp [Household.withdraw, held]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (h.withdraw price date (w :: rest)).1.books = (k1.withdraw price date rest).1.books
    rw [cons, b2]
  · show (h.withdraw price date (w :: rest)).1.owed = (k1.withdraw price date rest).1.owed
    rw [cons, a1, a3]
    rfl
  · show h.paid ++ (h.withdraw price date (w :: rest)).2.2.1 = k1.paid ++ (k1.withdraw price date rest).2.2.1
    rw [cons, p2]
    simp [k1, kept]
  · show h.withheld ++ (h.withdraw price date (w :: rest)).2.2.2.1 =
      k1.withheld ++ (k1.withdraw price date rest).2.2.2.1
    rw [cons, p2]
    simp [k1, kept]

omit [DecidableEq J] in
/-- **What the specification makes of one of the ledger's withdrawals**: one from a plan, or a payout,
with nothing withheld, from a shelter that is not one. -/
theorem drawOf_made {M : Spec J P Sec W N L} {person : Fin 2 → P} {year : TaxYear}
    {R : Readings J P (Fin N) Item} {plans : Plans J W} {h : Household J P (Fin N) Sec W Status Item Carry}
    {d : DrawArgs} {plan : Fin N} {q : Fin 2} {country : J} {date : Date} {x : ℕ} (le : x ≤ d.gross.val)
    (hin : DrawIn M person year R plans h d plan q country date) :
    h.isPlan plans (drawOf M d plan country x le).plan = true ∨
      (h.paysOut plans (drawOf M d plan country x le).plan = true ∧
        ((drawOf M d plan country x le).withheld.map (·.2)).sum = 0) := by
  have k := hin.kind
  show h.isPlan plans plan = true ∨ (h.paysOut plans plan = true ∧
    ((if d.pretax.val[d.plan.val]! then [(country, x)] else []).map (·.2)).sum = 0)
  by_cases hp : d.pretax.val[d.plan.val]! = true
  · left
    simpa [hp] using k
  · right
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at k ⊢
    exact ⟨k, rfl⟩

omit [DecidableEq J] in
/-- What is told of a withdrawal holds of any household with the same wrappers and holdings. -/
theorem DrawIn.same {M : Spec J P Sec W N L} {person : Fin 2 → P} {year : TaxYear}
    {R : Readings J P (Fin N) Item} {plans : Plans J W} {h h' : Household J P (Fin N) Sec W Status Item Carry}
    {d : DrawArgs} {plan : Fin N} {q : Fin 2} {country : J} {date : Date}
    (hin : DrawIn M person year R plans h d plan q country date)
    (hf : h'.facts = h.facts) (hw : h'.books.holdings.wrapper = h.books.holdings.wrapper)
    (hh : h'.books.holdings.holding = h.books.holdings.holding) :
    DrawIn M person year R plans h' d plan q country date where
  plan_is := hin.plan_is
  taxable := hin.taxable
  apart := hin.apart
  pos := hin.pos
  dated := hin.dated
  kind := by
    have k := hin.kind
    simp only [Household.isPlan, Household.paysOut, hw] at k ⊢
    exact k
  people := by rw [hf]; exact hin.people
  sole := by rw [hh]; exact hin.sole
  two := hin.two
  read_drawn := hin.read_drawn
  read_nothing := hin.read_nothing
  read_withheld := hin.read_withheld

/-- **The month's withdrawals on both sides.** From a ledger state `s` that stands for the household
`h`, the ledger's withdrawals `ds` in turn (`drawAll`), when they all go through, leave a state that
stands for the household after the specification's withdrawals `ws`, one `drawOf` for each, of what
the ledger withheld (`heldV`), with their
payments and withholding kept, with the same dues. Each is told as `DrawIn` says; a withdrawal goes
through only when the ledger made it (`drawAll`). -/
theorem draw_month [FinEnum J] [FinEnum P] [FinEnum (Fin N)] (person : Fin 2 → P) (year : TaxYear)
    (R : Readings J P (Fin N) Item) (plans : Plans J W) (dues : List (TaxDue J)) (ow : books.ledger.Owing)
    (date : Date) (price : Sec → ℕ) (planOf : DrawArgs → Fin N) (ownerOf : DrawArgs → Fin 2) (countryOf : DrawArgs → J) :
    ∀ (ds : List DrawArgs) (h : Household J P (Fin N) Sec W Status Item Carry) (s s' : MState M),
      CorrAll M person year R s h dues ow →
      (∀ d ∈ ds, DrawPre s.g.cash.accounts.val.length d) →
      (∀ d ∈ ds, DrawIn M person year R plans h d (planOf d) (ownerOf d) (countryOf d) date) →
      Living person s.g.who.died h →
      drawAll s ds = Result.ok s' →
      ∃ ws : List (Withdrawal J (Fin N)),
        List.Forall₂ (fun d w => ∃ x le, heldV d.pretax.val[d.plan.val]! d.gross.val d.withhold.val = some x ∧
          w = drawOf M d (planOf d) (countryOf d) x le) ds ws ∧
        CorrAll M person year R s' (kept h price date ws) dues ow
  | [], h, s, s', corr, _, _, _, run => by
    simp only [drawAll] at run
    obtain rfl := Result.ok_injective run
    refine ⟨[], List.Forall₂.nil, corrAll_congr corr rfl rfl ?_ ?_⟩
    · show h.paid ++ [] = h.paid; simp
    · show h.withheld ++ [] = h.withheld; simp
  | d :: ds, h, s, s', corr, pre, ins, alive, run => by
    simp only [drawAll] at run
    obtain ⟨⟨r1, s1⟩, hw, hrest⟩ := bind_returned run
    have hw := accept_ok.mp hw
    cases r1 with
    | none => simp at hrest
    | some x =>
    have p0 := pre d List.mem_cons_self
    have i0 := ins d List.mem_cons_self
    obtain ⟨le, c1⟩ := draw_one person year R plans h dues s s1 d (planOf d) (ownerOf d) (countryOf d)
      date price x corr p0 i0 alive hw
    obtain ⟨hcash, hheld, -, -, hlen, -, -, -, -, -, -, -, -, -, hwho⟩ := withdrawPhase_made s d p0 hw
    set w := drawOf M d (planOf d) (countryOf d) x.val le with hw'
    have held : w.amount ≤ h.books.holdings.cash w.plan := by
      show d.gross.val ≤ h.books.holdings.cash (planOf d)
      rw [corr.1.1.cash, i0.plan_is]; exact hcash
    have one := withdraw_one h price date w i0.pos held
    have wr : (kept h price date [w]).books.holdings.wrapper = h.books.holdings.wrapper := by
      simp only [kept, one]; rfl
    have ho : (kept h price date [w]).books.holdings.holding = h.books.holdings.holding := by
      simp only [kept, one]; rfl
    have fa : (kept h price date [w]).facts = h.facts := by simp only [kept, one]
    obtain ⟨ws, f2, c2⟩ := draw_month person year R plans dues ow date price planOf ownerOf countryOf
      ds (kept h price date [w]) s1 s' c1
      (fun d' m => by have := pre d' (List.mem_cons_of_mem _ m); rw [← hlen] at this; exact this)
      (fun d' m => by
        exact (ins d' (List.mem_cons_of_mem _ m)).same fa wr ho)
      (fun i => by rw [fa, hwho]; exact alive i) hrest
    obtain ⟨b, o, p, wh⟩ := kept_cons h price date w ws held
    exact ⟨w :: ws, List.Forall₂.cons ⟨x.val, le, hheld, rfl⟩ f2, corrAll_congr c2 b o p wh⟩

end Merrillfront.Simulator.Ledger.TieDrawMonth
