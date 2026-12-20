module

public import Merrillfront.Simulator.Ledger.Trade
public import Merrillfront.Simulator.Ledger.Figures

/-!
# The month's cash flow and payment

`cashflow` banks a surplus as the taxable account's cash, or draws a need from the accounts
(`postings.draw`, whose laws are in `Draw.lean`), puts each pretax withdrawal into the year's
income figures (`ledger.distribute`) and adds the trading fee to the bill. `pay` settles the
bill, pays the month's spending in priority from the cash and income (`postings.payments`), has
`cashflow` take what is needed and carries the unpaid part of the bill (`postings.carry`).

Each step that gives out leaves what the earlier steps did, so every failure below says what
stands. The draw is described by equation: the cash flow is stated from the `postings.draw`
call it makes, whose own specification is `draw_spec` and `draw_laws`.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger

open Merrillfront.Simulator.Ledger.Figures (distRun distribute_spec rowsOf)

/-! ## 1. The income loop as plain numbers -/

/-- Where the loop over the accounts stands: the year's benefit rows, the year's withheld, what
has been withheld so far (one entry for each account passed) and whether nothing has failed. -/
structure CfS where
  ben : List (List ℕ)
  w : ℕ
  wh : List ℕ
  ok : Bool

/-- The loop over the taken rows from account `a` on: each account's withholding is noted; an
account with a positive gross that is pretax puts it into the figures (`distRun`), and the first
that does not fit stops the loop, keeping what that step posted. -/
def cfLoop (on : Bool) (level : ℕ) (pretax : List Bool) (people : List (Option Usize)) :
    ℕ → List (Array U64 2#usize) → CfS → CfS
  | _, [], s => s
  | a, r :: rest, s =>
    let g := r.val[0]!.val
    let h := r.val[1]!.val
    let s1 : CfS := { s with wh := s.wh ++ [h] }
    if 0 < g ∧ pretax[a]! = true then
      let run := distRun on (Year.deflateU g level) (Year.deflateU h level) (people[a]!) s1.ben s1.w
      if run.1 then cfLoop on level pretax people (a + 1) rest { s1 with ben := run.2.1, w := run.2.2 }
      else { s1 with ben := run.2.1, w := run.2.2, ok := false }
    else cfLoop on level pretax people (a + 1) rest s1

/-- What the loop over a draw's taken rows makes of the year's figures: the whole run from account
0, with nothing yet withheld. -/
def cfRun (annual : books.ledger.Annual) (level : U64) (pretax : alloc.vec.Vec Bool)
    (people : alloc.vec.Vec (Option Usize)) (d : books.postings.Drawn) : CfS :=
  cfLoop annual.on level.val pretax.val people.val 0 d.taken.val
    ⟨rowsOf annual.benefits, annual.withheld.val, [], true⟩

/-- The loop's state in the Rust values. -/
def cfS (annual : books.ledger.Annual) (withheld : alloc.vec.Vec U64) (ok : Bool) : CfS :=
  ⟨rowsOf annual.benefits, annual.withheld.val, withheld.val.map (·.val), ok⟩

private theorem bang' {α : Type _} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) :
    l[i]! = l[i] := by
  simp [h]

theorem cashflow_loop_body_spec (pretax : alloc.vec.Vec Bool) (level : U64)
    (people : alloc.vec.Vec (Option Usize)) (drawn : books.postings.Drawn)
    (annual : books.ledger.Annual) (withheld : alloc.vec.Vec U64) (a : Usize)
    (hp : drawn.taken.val.length ≤ pretax.val.length)
    (hpe : annual.on = true → ∀ b, b < drawn.taken.val.length → pretax.val[b]! = true →
      b < people.val.length)
    (hq : ∀ (b : ℕ) (q : Usize), annual.on = true → people.val[b]! = some q → q.val < 2)
    (hw : withheld.val.length = a.val) :
    books.ledger.cashflow_loop.body pretax level people drawn annual withheld a ⦃ r =>
      match r with
      | .cont (annual1, withheld1, a1) =>
          a.val < drawn.taken.val.length ∧ a1.val = a.val + 1 ∧ withheld1.val.length = a1.val ∧
          annual1.on = annual.on ∧ rowsOf annual1.leave = rowsOf annual.leave ∧
          cfLoop annual.on level.val pretax.val people.val a.val (drawn.taken.val.drop a.val)
              (cfS annual withheld true) =
            cfLoop annual.on level.val pretax.val people.val a1.val (drawn.taken.val.drop a1.val)
              (cfS annual1 withheld1 true)
      | .done (annual1, unfunded, traded, withheld1, f) =>
          unfunded = drawn.unfunded ∧ traded = drawn.traded ∧
          annual1.on = annual.on ∧ rowsOf annual1.leave = rowsOf annual.leave ∧
          ((f = none ∧ ¬ a.val < drawn.taken.val.length ∧ annual1 = annual ∧ withheld1 = withheld) ∨
           (f = some .Unfit ∧ a.val < drawn.taken.val.length ∧
            cfLoop annual.on level.val pretax.val people.val a.val (drawn.taken.val.drop a.val)
              (cfS annual withheld true) = cfS annual1 withheld1 false)) ⦄ := by
  unfold books.ledger.cashflow_loop.body
  simp only [alloc.vec.Vec.len, alloc.vec.Vec.index_slice_index]
  split
  · rename_i hlt
    have hlt' : a.val < drawn.taken.val.length := by simpa using hlt
    step with alloc.vec.Vec.index_usize_spec drawn.taken a hlt' as ⟨row, hrow⟩
    step with Array.index_usize_spec row 0#usize (by simp) as ⟨gross, hgross⟩
    step with Array.index_usize_spec row 1#usize (by simp) as ⟨held, hheld⟩
    have hbd := drawn.taken.property
    step with alloc.vec.Vec.push_spec withheld held (by scalar_tac) as ⟨w1, hw1⟩
    have hdrop : drawn.taken.val.drop a.val = row :: drawn.taken.val.drop (a.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt', hrow]
    have hg : gross.val = row.val[0]!.val := by
      rw [hgross]; simp
    have hh : held.val = row.val[1]!.val := by
      rw [hheld]; simp
    split
    · rename_i hgt
      have hgpos : 0 < gross.val := by scalar_tac
      have hpa : a.val < pretax.val.length := by omega
      step with alloc.vec.Vec.index_usize_spec pretax a hpa as ⟨b, hb⟩
      split
      · rename_i hbt
        have hpb : pretax.val[a.val]! = true := by rw [bang' _ _ hpa, ← hb, hbt]
        apply WP.spec_bind (distribute_spec annual people level a gross held
          (fun h => hpe h a.val hlt' hpb) (fun q h => hq a.val q h))
        rintro ⟨r, annual1⟩ ⟨hr, hon, hben, hw', hleave⟩
        simp only at hr hon hben hw' hleave
        have hmod : cfLoop annual.on level.val pretax.val people.val a.val
            (drawn.taken.val.drop a.val) (cfS annual withheld true) =
            (let run := distRun annual.on (Year.deflateU gross.val level.val)
              (Year.deflateU held.val level.val) (people.val[a.val]!) (rowsOf annual.benefits)
              annual.withheld.val
             if run.1 then cfLoop annual.on level.val pretax.val people.val (a.val + 1)
               (drawn.taken.val.drop (a.val + 1))
               ⟨run.2.1, run.2.2, withheld.val.map (·.val) ++ [held.val], true⟩
             else ⟨run.2.1, run.2.2, withheld.val.map (·.val) ++ [held.val], false⟩) := by
          rw [hdrop]
          simp only [cfLoop, cfS, ← hg, ← hh, hgpos, hpb, and_self, ite_true]
        have hwm : w1.val.map (·.val) = withheld.val.map (·.val) ++ [held.val] := by
          simp [hw1]
        by_cases hrun : (distRun annual.on (Year.deflateU gross.val level.val)
            (Year.deflateU held.val level.val) (people.val[a.val]!) (rowsOf annual.benefits)
            annual.withheld.val).1 = true
        · simp only [hrun, ite_true] at hr hmod
          subst hr
          step as ⟨a2, ha2⟩
          refine ⟨hlt', ha2, ?_, hon, hleave, ?_⟩
          · rw [hw1]; simp [hw, ha2]
          · rw [hmod, ha2]
            simp only [cfS, hben, hw', hwm]
        · simp only [hrun, Bool.false_eq_true, ite_false] at hr hmod
          subst hr
          apply (WP.spec_ok _).mpr
          refine ⟨rfl, rfl, hon, hleave, Or.inr ⟨rfl, hlt', ?_⟩⟩
          rw [hmod]
          simp only [cfS, hben, hw', hwm]
      · rename_i hbf
        have hpb : ¬ pretax.val[a.val]! = true := by rw [bang' _ _ hpa, ← hb]; simpa using hbf
        step as ⟨a2, ha2⟩
        refine ⟨hlt', ha2, ?_, ?_⟩
        · rw [hw1]; simp [hw, ha2]
        · rw [hdrop]
          simp only [cfLoop, cfS, ← hg, ← hh, hpb, ha2, hw1]
          simp
    · rename_i hgf
      have hgz : ¬ 0 < gross.val := by scalar_tac
      step as ⟨a2, ha2⟩
      refine ⟨hlt', ha2, ?_, ?_⟩
      · rw [hw1]; simp [hw, ha2]
      · rw [hdrop]
        simp only [cfLoop, cfS, ← hg, ← hh, hgz, false_and, ite_false, ha2]
        simp [hw1]
  · rename_i hlt
    have hlt' : ¬ a.val < drawn.taken.val.length := by simpa using hlt
    apply (WP.spec_ok _).mpr
    exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, hlt', rfl, rfl⟩⟩

theorem cashflow_loop_spec (pretax : alloc.vec.Vec Bool) (level : U64)
    (people : alloc.vec.Vec (Option Usize)) (drawn : books.postings.Drawn)
    (hp : drawn.taken.val.length ≤ pretax.val.length) (n : ℕ) :
    ∀ (annual : books.ledger.Annual) (withheld : alloc.vec.Vec U64) (a : Usize),
      drawn.taken.val.length - a.val = n → a.val ≤ drawn.taken.val.length →
      withheld.val.length = a.val →
      (annual.on = true → ∀ b, b < drawn.taken.val.length → pretax.val[b]! = true →
        b < people.val.length) →
      (∀ (b : ℕ) (q : Usize), annual.on = true → people.val[b]! = some q → q.val < 2) →
      books.ledger.cashflow_loop annual pretax level people drawn withheld a ⦃ res =>
        res.2.1 = drawn.unfunded ∧ res.2.2.1 = drawn.traded ∧ res.1.on = annual.on ∧
        rowsOf res.1.leave = rowsOf annual.leave ∧
        ((res.2.2.2.2 = none ∧ res.2.2.2.1.val.length = drawn.taken.val.length ∧
            cfS res.1 res.2.2.2.1 true =
              cfLoop annual.on level.val pretax.val people.val a.val (drawn.taken.val.drop a.val)
                (cfS annual withheld true)) ∨
          (res.2.2.2.2 = some .Unfit ∧
            cfS res.1 res.2.2.2.1 false =
              cfLoop annual.on level.val pretax.val people.val a.val (drawn.taken.val.drop a.val)
                (cfS annual withheld true))) ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro annual withheld a hn hle hwl hpe hq
    unfold books.ledger.cashflow_loop
    rw [loop]
    apply WP.spec_bind (cashflow_loop_body_spec pretax level people drawn annual withheld a hp hpe hq hwl)
    intro r hr
    cases r with
    | cont x =>
      obtain ⟨annual1, withheld1, a1⟩ := x
      obtain ⟨hlt, ha1, hw1, hon, hleave, hmod⟩ := hr
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      apply WP.spec_mono (ih n' (by omega) annual1 withheld1 a1 (by omega) (by omega) hw1
        (by rw [hon]; exact hpe) (by rw [hon]; exact hq))
      rintro res ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, by rw [h3, hon], by rw [h4, hleave], ?_⟩
      rw [hon] at h5
      rcases h5 with ⟨e1, e2, e3⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨e1, e2, by rw [e3, hmod]⟩
      · exact Or.inr ⟨e1, by rw [e2, hmod]⟩
    | done y =>
      obtain ⟨annual1, unfunded, traded, withheld1, f⟩ := y
      obtain ⟨hu, ht, hon, hleave, hd⟩ := hr
      apply (WP.spec_ok _).mpr
      refine ⟨hu, ht, hon, hleave, ?_⟩
      rcases hd with ⟨rfl, hlt, rfl, rfl⟩ | ⟨rfl, hlt, hm⟩
      · refine Or.inl ⟨rfl, by dsimp only; omega, ?_⟩
        rw [List.drop_eq_nil_of_le (by omega)]
        rfl
      · exact Or.inr ⟨rfl, hm.symm⟩

/-! ## 2. The cash flow -/

/-- What an `annual` is after the loop: the same switch and leave rows, the benefit rows and the
year's withheld of the loop's state. -/
def AnnualIs (A A0 : books.ledger.Annual) (s : CfS) : Prop :=
  A.on = A0.on ∧ rowsOf A.leave = rowsOf A0.leave ∧ rowsOf A.benefits = s.ben ∧
    A.withheld.val = s.w

/-- The accounts after a surplus of `c` cents was banked in account `t`: the same accounts, with
that one's cash `c` and nothing else of it changed. -/
def Banked (A A' : alloc.vec.Vec books.postings.Account) (t : ℕ) (x : books.postings.Account)
    (c : ℤ) : Prop :=
  A'.val.length = A.val.length ∧
    (∃ y, A'.val[t]? = some y ∧ y = { x with cash := y.cash } ∧ (y.cash.val : ℤ) = c) ∧
    ∀ j, j ≠ t → A'.val[j]? = A.val[j]?

theorem cashflow_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop}
    (hc : LotsContract I U LInv) (cash : books.ledger.Cash) (who : books.ledger.Who)
    (annual : books.ledger.Annual) (lots : L) (hI : LInv lots) (taxable month : Usize)
    (need : I128) (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool) (withhold : U64)
    (quote : Array U64 2#usize) (level : U64) (people : alloc.vec.Vec (Option Usize))
    (fee_rate : U64)
    (hneed : I128.min < need.val)
    (hsur : need.val ≤ 0 → -need.val ≤ (top : ℤ) → taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length)
    (hpre : cash.accounts.val.length ≤ pretax.val.length)
    (hpe : annual.on = true → ∀ b, b < cash.accounts.val.length → pretax.val[b]! = true →
      b < people.val.length)
    (hq : ∀ (b : ℕ) (q : Usize), annual.on = true → people.val[b]! = some q → q.val < 2) :
    books.ledger.cashflow I cash who annual lots taxable month need order pretax withhold quote
      level people fee_rate ⦃ p =>
      p.2.2.1 = { who with tax_month := month } ∧ LInv p.2.2.2.2 ∧
      -- a surplus (no need) is banked as the taxable account's cash
      (need.val ≤ 0 →
        ((top : ℤ) < -need.val →
          p.1 = .Err (.Refused .Range) ∧ p.2.1 = cash ∧ p.2.2.2.1 = annual ∧ p.2.2.2.2 = lots) ∧
        (-need.val ≤ (top : ℤ) → ∃ x, cash.accounts.val[taxable.val]? = some x ∧
          ((top : ℤ) < x.cash.val + -need.val →
            p.1 = .Err (.Refused .Range) ∧ p.2.1 = cash ∧ p.2.2.2.1 = annual ∧
              p.2.2.2.2 = lots) ∧
          ((x.cash.val : ℤ) + -need.val ≤ top →
            (∃ t, p.1 = .Ok t ∧ t.unfunded.val = 0 ∧ t.withheld.val = [] ∧ t.fee.val = 0) ∧
            Banked cash.accounts p.2.1.accounts taxable.val x (x.cash.val + -need.val) ∧
            p.2.1.bill = cash.bill ∧ p.2.1.overdue = cash.overdue ∧
            p.2.2.2.1 = annual ∧ p.2.2.2.2 = lots))) ∧
      -- a need is drawn from the accounts
      (0 < need.val →
        ((top : ℤ) < need.val →
          p.1 = .Err (.Refused .Range) ∧ p.2.1 = cash ∧ p.2.2.2.1 = annual ∧ p.2.2.2.2 = lots) ∧
        (need.val ≤ (top : ℤ) → ∃ (n : U64) (r : core.result.Result books.postings.Drawn books.postings.Fault)
            (v : alloc.vec.Vec books.postings.Account) (lots1 : L),
          n.val = need.val ∧
          books.postings.draw I cash.accounts taxable lots order pretax withhold quote n =
            .ok (r, v, lots1) ∧ p.2.2.2.2 = lots1 ∧
          (∀ f, r = .Err f →
            p.1 = .Err (.Refused f) ∧ p.2.1 = { cash with accounts := v } ∧ p.2.2.2.1 = annual) ∧
          (∀ d, r = .Ok d →
            AnnualIs p.2.2.2.1 annual (cfRun annual level pretax people d) ∧
              ((cfRun annual level pretax people d).ok = false → p.1 = .Err .Unfit ∧ p.2.1 = { cash with accounts := v }) ∧
              ((cfRun annual level pretax people d).ok = true →
                (feeV d.traded.val[0]!.val d.traded.val[1]!.val fee_rate.val = none →
                  p.1 = .Err (.Refused .Range) ∧ p.2.1 = { cash with accounts := v }) ∧
                (∀ c, feeV d.traded.val[0]!.val d.traded.val[1]!.val fee_rate.val = some c →
                  (∃ t, p.1 = .Ok t ∧ t.unfunded = d.unfunded ∧ t.withheld.val.map (·.val) = (cfRun annual level pretax people d).wh ∧
                    t.fee.val = c) ∧
                  p.2.1.accounts = v ∧ p.2.1.overdue = cash.overdue ∧
                  p.2.1.bill.val = clampV (cash.bill.val + c)))))) ⦄ := by
  unfold books.ledger.cashflow
  have hmax : (UScalar.hcast .I128 core.num.U64.MAX).val = (top : ℤ) := by
    rw [hcast128']; simp [core.num.U64.MAX, U64.rMax, top]
  simp only [lift, bind_ok]
  split
  · rename_i hn
    have hn' : need.val ≤ 0 := by scalar_tac
    step as ⟨surplus, hs⟩
    split
    · rename_i hgt
      have hgt' : (top : ℤ) < -need.val := by rw [← hs, ← hmax]; scalar_tac
      apply (WP.spec_ok _).mpr
      refine ⟨rfl, hI, fun _ => ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd h (by omega)⟩,
        fun h => absurd h (by omega)⟩
    · rename_i hle
      have hle' : -need.val ≤ (top : ℤ) := by rw [← hs, ← hmax]; scalar_tac
      have hx := hsur hn' hle'
      step with alloc.vec.Vec.index_usize_spec cash.accounts taxable hx as ⟨x, hx1⟩
      have hsv : (IScalar.hcast .U64 surplus).val = (-need.val).toNat := by
        simp only [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
        have : (0 : ℤ) ≤ surplus.val := by scalar_tac
        have : surplus.val < 2 ^ 64 := by rw [hs]; have : (top : ℤ) < 2 ^ 64 := by simp [top]
                                          omega
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      have hxo : cash.accounts.val[taxable.val]? = some x := by
        rw [hx1]; exact List.getElem?_eq_getElem hx
      have h := U64.checked_add_bv_spec x.cash (IScalar.hcast .U64 surplus)
      cases eq : x.cash.checked_add (IScalar.hcast .U64 surplus) with
      | none =>
        rw [eq] at h
        simp only at h
        apply (WP.spec_ok _).mpr
        have hov : (top : ℤ) < x.cash.val + -need.val := by
          rw [top_eq]; have : (U64.max : ℤ) < x.cash.val + (-need.val).toNat := by exact_mod_cast (hsv ▸ h)
          omega
        exact ⟨rfl, hI, fun _ => ⟨fun h => absurd h (by omega), fun _ =>
          ⟨x, hxo, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd h (by omega)⟩⟩,
          fun h => absurd h (by omega)⟩
      | some z =>
        rw [eq] at h
        obtain ⟨h1, h2, -⟩ := h
        apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec cash.accounts taxable hx)
        rintro ⟨a1, back⟩ ⟨ha1, hback⟩
        have ha1' : x = a1 := by rw [ha1, hx1]
        subst ha1'
        have hset : (back { x with cash := z }).val =
            cash.accounts.val.set taxable.val { x with cash := z } := by
          rw [hback]; simp [alloc.vec.Vec.set_val_eq]
        have hz : (z.val : ℤ) = x.cash.val + -need.val := by
          rw [h2, hsv]; omega
        have hfit : (x.cash.val : ℤ) + -need.val ≤ top := by
          rw [top_eq]; have : (x.cash.val : ℤ) + (-need.val).toNat ≤ U64.max := by exact_mod_cast (hsv ▸ h1)
          omega
        apply (WP.spec_ok _).mpr
        refine ⟨rfl, hI, fun _ => ⟨fun h => absurd h (by omega), fun _ =>
          ⟨x, hxo, fun h => absurd h (by omega), fun _ => ⟨⟨_, rfl, rfl, rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl⟩⟩⟩,
          fun h => absurd h (by omega)⟩
        refine ⟨by rw [hset]; simp, ⟨{ x with cash := z }, ?_, rfl, hz⟩, ?_⟩
        · rw [hset]; simp [hx]
        · intro j hj
          rw [hset]; simp [hj.symm]
  · rename_i hn
    have hn' : 0 < need.val := by scalar_tac
    split
    · rename_i hgt
      have hgt' : (top : ℤ) < need.val := by rw [← hmax]; scalar_tac
      apply (WP.spec_ok _).mpr
      exact ⟨rfl, hI, fun h => absurd h (by omega), fun _ => ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (by omega)⟩⟩
    · rename_i hle
      have hle' : need.val ≤ (top : ℤ) := by rw [← hmax]; scalar_tac
      have hnv : ((IScalar.hcast .U64 need).val : ℤ) = need.val := by
        simp only [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
        have : (top : ℤ) < 2 ^ 64 := by simp [top]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      apply WP.spec_bind (spec_eq (draw_laws I U hc cash.accounts taxable lots hI order pretax
        withhold quote (IScalar.hcast .U64 need) hord))
      rintro ⟨r, v, lots1⟩ ⟨⟨hLI1, hErr, hlaws⟩, heq⟩
      cases r with
      | Err f =>
        apply (WP.spec_ok _).mpr
        exact ⟨rfl, hLI1, fun h => absurd h (by omega), fun _ => ⟨fun h => absurd h (by omega),
          fun _ => ⟨_, _, v, lots1, hnv, heq, rfl, fun f' hf' => by cases hf'; exact ⟨rfl, rfl, rfl⟩,
            fun d hd => absurd hd (by simp)⟩⟩⟩
      | Ok d =>
        have hl := hlaws d rfl
        obtain ⟨-, hlenT, -⟩ := hl
        have hp' : d.taken.val.length ≤ pretax.val.length := by omega
        apply WP.spec_bind (cashflow_loop_spec pretax level people d hp' d.taken.val.length annual
          (alloc.vec.Vec.new U64) 0#usize (by simp) (by simp) (by simp)
          (fun h b hb hpb => hpe h b (by omega) hpb) hq)
        rintro ⟨annual1, i2, a, wh, failure⟩ ⟨hu, ht, hon, hleave, hres⟩
        dsimp only at hu ht hon hleave hres
        subst hu ht
        have hc0 : cfS annual (alloc.vec.Vec.new U64) true =
            ⟨rowsOf annual.benefits, annual.withheld.val, [], true⟩ := by simp [cfS]
        have h0 : (0#usize).val = 0 := by scalar_tac
        have hres' : (failure = none ∧ wh.val.length = d.taken.val.length ∧
              cfS annual1 wh true = cfRun annual level pretax people d) ∨
            (failure = some .Unfit ∧ cfS annual1 wh false = cfRun annual level pretax people d) := by
          rw [h0, List.drop_zero, hc0] at hres; exact hres
        clear hres
        cases failure with
        | some f =>
          rcases hres' with ⟨hf, -⟩ | ⟨hf, hs⟩
          · cases hf
          · cases hf
            have hok : (cfRun annual level pretax people d).ok = false := by rw [← hs]; rfl
            apply (WP.spec_ok _).mpr
            refine ⟨rfl, hLI1, fun h => absurd h (by omega), fun _ => ⟨fun h => absurd h (by omega),
              fun _ => ⟨_, _, v, lots1, hnv, heq, rfl, (fun f' hf' => by cases hf'),
                fun d' hd' => ?_⟩⟩⟩
            cases hd'
            refine ⟨⟨hon, hleave, ?_, ?_⟩, fun _ => ⟨rfl, rfl⟩, fun h => absurd (hok ▸ h) (by simp)⟩
            · rw [← hs]; rfl
            · rw [← hs]; rfl
        | none =>
          obtain ⟨-, hwl, hs⟩ := hres'.resolve_right (by rintro ⟨h, _⟩; cases h)
          have hok : (cfRun annual level pretax people d).ok = true := by rw [← hs]; rfl
          have hAn : AnnualIs annual1 annual (cfRun annual level pretax people d) :=
            ⟨hon, hleave, by rw [← hs]; rfl, by rw [← hs]; rfl⟩
          apply WP.spec_bind (fee_spec d.traded fee_rate)
          rintro r1 ⟨hc1, hf1⟩
          cases r1 with
          | Err f =>
            have hfr := hf1 f rfl
            subst hfr
            have hfn : feeV d.traded.val[0]!.val d.traded.val[1]!.val fee_rate.val = none := by
              simpa [cents] using hc1.symm
            apply (WP.spec_ok _).mpr
            refine ⟨rfl, hLI1, fun h => absurd h (by omega), fun _ => ⟨fun h => absurd h (by omega),
              fun _ => ⟨_, _, v, lots1, hnv, heq, rfl, (fun f' hf' => by cases hf'),
                fun d' hd' => ?_⟩⟩⟩
            cases hd'
            exact ⟨hAn, fun h => absurd (hok ▸ h) (by simp), fun _ => ⟨fun _ => ⟨rfl, rfl⟩,
              fun c hc => absurd (hfn ▸ hc) (by simp)⟩⟩
          | Ok c =>
            have hfits : I128.min ≤ cash.bill.val + (UScalar.hcast .I128 c).val ∧
                cash.bill.val + (UScalar.hcast .I128 c).val ≤ I128.max := by
              rw [hcast128']
              have h1 := cash.bill.hmin
              have h2 := cash.bill.hmax
              have h3 := c.hBounds
              constructor <;> scalar_tac
            apply WP.spec_bind (owe_spec cash.bill (UScalar.hcast .I128 c) hfits)
            intro i4 hi4
            apply (WP.spec_ok _).mpr
            refine ⟨rfl, hLI1, fun h => absurd h (by omega), fun _ => ⟨fun h => absurd h (by omega),
              fun _ => ⟨_, _, v, lots1, hnv, heq, rfl, (fun f' hf' => by cases hf'),
                fun d' hd' => ?_⟩⟩⟩
            cases hd'
            refine ⟨hAn, fun h => absurd (hok ▸ h) (by simp), fun _ => ⟨fun hn => ?_, fun c' hc' => ?_⟩⟩
            · rw [← hc1] at hn
              simp [cents] at hn
            · rw [← hc1] at hc'
              simp only [cents, Option.some.injEq] at hc'
              subst hc'
              refine ⟨⟨_, rfl, rfl, by rw [← congrArg CfS.wh hs]; rfl, rfl⟩, rfl, rfl, ?_⟩
              rw [hi4, hcast128']

/-! ## 3. What a successful cash flow does, in plain terms -/

/-- A figure step that went through: with the ledger off nothing is added; on, the deflated
withholding is added to the year's withheld. -/
theorem distRun_ok {on : Bool} {g h : Option ℕ} {q : Option Usize} {ben : List (List ℕ)} {w : ℕ}
    (hr : (distRun on g h q ben w).1 = true) :
    (on = false ∧ (distRun on g h q ben w).2.2 = w) ∨
    (on = true ∧ ∃ h', h = some h' ∧ (distRun on g h q ben w).2.2 = w + h') := by
  unfold distRun at hr ⊢
  cases on with
  | false => simp
  | true =>
    simp only [ite_true] at hr ⊢
    right
    refine ⟨trivial, ?_⟩
    cases g with
    | none => simp at hr
    | some g' =>
    cases h with
    | none => simp at hr
    | some h' =>
    cases q with
    | none => simp at hr
    | some q' =>
    refine ⟨h', rfl, ?_⟩
    cases hp : Figures.post ben q' 3#usize g' with
    | none => simp [hp] at hr
    | some ben' =>
      cases hs : sumV w h' with
      | none => simp [hp, hs] at hr
      | some w' => simp [hp, hs, (sumV_some hs).1]

/-- A loop that did not fail: it noted each account's withholding, and, when the ledger records
income, the year's withheld grew by the deflated withholdings of the accounts with a positive
gross that are pretax. -/
theorem cfLoop_ok (on : Bool) (level : ℕ) (pretax : List Bool) (people : List (Option Usize)) :
    ∀ (rows : List (Array U64 2#usize)) (a : ℕ) (s : CfS),
      (cfLoop on level pretax people a rows s).ok = true →
      (cfLoop on level pretax people a rows s).wh = s.wh ++ rows.map (fun r => r.val[1]!.val) ∧
      ∃ ds : ℕ → ℕ,
        (on = true → ∀ i, i < rows.length → 0 < (rowOf rows i).1 → pretax[a + i]! = true →
          Year.deflateU (rowOf rows i).2 level = some (ds (a + i))) ∧
        (cfLoop on level pretax people a rows s).w = s.w +
          (if on then ∑ i ∈ Finset.range rows.length,
            (if 0 < (rowOf rows i).1 ∧ pretax[a + i]! = true then ds (a + i) else 0) else 0) := by
  intro rows
  induction rows with
  | nil => intro a s h; exact ⟨by simp [cfLoop], fun _ => 0, by simp, by simp [cfLoop]⟩
  | cons r rest ih =>
    intro a s hok
    have hr0 : rowOf (r :: rest) 0 = (r.val[0]!.val, r.val[1]!.val) := by simp [rowOf]
    have hrs : ∀ i, rowOf (r :: rest) (i + 1) = rowOf rest i := by intro i; simp [rowOf]
    unfold cfLoop at hok ⊢
    simp only at hok ⊢
    by_cases hq : 0 < r.val[0]!.val ∧ pretax[a]! = true
    · rw [ite_eq_left hq] at hok ⊢
      by_cases hrun : (distRun on (Year.deflateU r.val[0]!.val level) (Year.deflateU r.val[1]!.val level)
          (people[a]!) s.ben s.w).1 = true
      · rw [ite_eq_left hrun] at hok ⊢
        obtain ⟨hwh, ds', hd', hw'⟩ := ih (a + 1) _ hok
        have hrow : rowOf (r :: rest) 0 = (r.val[0]!.val, r.val[1]!.val) := hr0
        rcases distRun_ok hrun with ⟨hoff, hw0⟩ | ⟨hon, h', hh', hw0⟩
        · subst hoff
          refine ⟨by simpa using hwh, ds', fun h => absurd h (by simp), ?_⟩
          simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hw' ⊢
          rw [hw']
          exact hw0
        · subst hon
          refine ⟨by simpa using hwh, fun x => if x = a then h' else ds' x, ?_, ?_⟩
          · intro _ i hi hg hp
            rcases i with _ | i
            · rw [hrow] at hg ⊢
              simpa using hh'
            · rw [hrs] at hg ⊢
              have e : a + (i + 1) = a + 1 + i := by omega
              rw [e] at hp ⊢
              have := hd' rfl i (by simpa using hi) hg hp
              simpa [show a + 1 + i ≠ a by omega] using this
          · simp only [ite_true] at hw' ⊢
            rw [hw', List.length_cons, Finset.sum_range_succ']
            have hF : ∀ i ∈ Finset.range rest.length,
                (if 0 < (rowOf (r :: rest) (i + 1)).1 ∧ pretax[a + (i + 1)]! = true then
                  (if a + (i + 1) = a then h' else ds' (a + (i + 1))) else 0) =
                (if 0 < (rowOf rest i).1 ∧ pretax[a + 1 + i]! = true then ds' (a + 1 + i) else 0) := by
              intro i _
              rw [hrs]
              have e : a + (i + 1) = a + 1 + i := by omega
              rw [e, ite_eq_right (by omega : ¬ a + 1 + i = a)]
            have hq' : 0 < (rowOf (r :: rest) 0).1 ∧ pretax[a + 0]! = true := by
              rw [hr0]; exact hq
            rw [Finset.sum_congr rfl hF, ite_eq_left hq', ite_eq_left (Nat.add_zero a)]
            rw [hw0]
            omega
      · rw [ite_eq_right hrun] at hok
        simp at hok
    · rw [ite_eq_right hq] at hok ⊢
      obtain ⟨hwh, ds', hd', hw'⟩ := ih (a + 1) _ hok
      have hq' : ¬ (0 < (rowOf (r :: rest) 0).1 ∧ pretax[a + 0]! = true) := by
        rw [hr0]; exact hq
      refine ⟨by simpa using hwh, ds', ?_, ?_⟩
      · intro hon i hi hg hp
        rcases i with _ | i
        · exact absurd ⟨hg, hp⟩ hq'
        · rw [hrs] at hg ⊢
          have e : a + (i + 1) = a + 1 + i := by omega
          rw [e] at hp ⊢
          exact hd' hon i (by simpa using hi) hg hp
      · rw [hw', List.length_cons, Finset.sum_range_succ', ite_eq_right hq']
        have hF : ∀ i ∈ Finset.range rest.length,
            (if 0 < (rowOf (r :: rest) (i + 1)).1 ∧ pretax[a + (i + 1)]! = true then ds' (a + (i + 1))
              else 0) =
            (if 0 < (rowOf rest i).1 ∧ pretax[a + 1 + i]! = true then ds' (a + 1 + i) else 0) := by
          intro i _
          rw [hrs, show a + (i + 1) = a + 1 + i by omega]
        rw [Finset.sum_congr rfl hF]
        rfl

theorem whold_get {w : List U64} {rows : List (Array U64 2#usize)}
    (h : w.map (·.val) = rows.map (fun r => r.val[1]!.val)) {j : ℕ} (hj : j < rows.length) :
    w[j]!.val = (rowOf rows j).2 := by
  have hl : w.length = rows.length := by simpa using congrArg List.length h
  have hj' : j < w.length := by omega
  have := congrArg (fun l => l[j]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
    Option.map_some, Option.some.injEq] at this
  have hw : w[j]! = w[j] := by simp [hj']
  rw [hw]
  simp only [rowOf, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  exact this

/-- What a cash flow that took a positive need and succeeded did, in plain terms (the laws of
the draw, `draw_laws`, carried through the cash flow; `gross j` is what account `j` gave up, of
which `t.withheld[j]` was withheld, and `paid j s` what the sales of its sleeve `s` paid):
the unfunded cents are the need less the net taken; each account's cash after, plus what was
taken from it, is its cash before plus what its sales paid; an account outside the order is
untouched; the unfunded part is positive only when every account in the order is empty; the fee
is that of the cents the taxable lots traded and is added to the bill, taken from no account
(there is no fee term in the cash of any account); and when the ledger records income the year's
withheld grew by the deflated withholding of each pretax account with a positive gross. -/
theorem cashflow_laws {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop}
    (hc : LotsContract I U LInv) (cash : books.ledger.Cash) (who : books.ledger.Who)
    (annual : books.ledger.Annual) (lots : L) (hI : LInv lots) (taxable month : Usize)
    (need : I128) (order : alloc.vec.Vec Usize) (pretax : alloc.vec.Vec Bool) (withhold : U64)
    (quote : Array U64 2#usize) (level : U64) (people : alloc.vec.Vec (Option Usize))
    (fee_rate : U64)
    (hneed : I128.min < need.val)
    (hsur : need.val ≤ 0 → -need.val ≤ top → taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length)
    (hpre : cash.accounts.val.length ≤ pretax.val.length)
    (hpe : annual.on = true → ∀ b, b < cash.accounts.val.length → pretax.val[b]! = true →
      b < people.val.length)
    (hq : ∀ (b : ℕ) (q : Usize), annual.on = true → people.val[b]! = some q → q.val < 2) :
    books.ledger.cashflow I cash who annual lots taxable month need order pretax withhold quote
      level people fee_rate ⦃ p =>
      0 < need.val → ∀ t, p.1 = .Ok t →
      ∃ (gross : ℕ → ℕ) (paid : ℕ → ℕ → ℕ),
        t.withheld.val.length = cash.accounts.val.length ∧
        (∀ j < cash.accounts.val.length, t.withheld.val[j]!.val ≤ gross j) ∧
        t.unfunded.val = need.val.toNat - ∑ j ∈ Finset.range cash.accounts.val.length,
          (gross j - t.withheld.val[j]!.val) ∧
        (∑ j ∈ Finset.range cash.accounts.val.length, (gross j - t.withheld.val[j]!.val)) ≤
          need.val.toNat ∧
        (∀ j < cash.accounts.val.length,
          cashAt p.2.1.accounts.val j + gross j = cashAt cash.accounts.val j + paid j 0 + paid j 1) ∧
        (∀ j < cash.accounts.val.length, (∀ x ∈ order.val, x.val ≠ j) →
          cashAt p.2.1.accounts.val j = cashAt cash.accounts.val j ∧
          (∀ s < 2, unitsOf p.2.1.accounts.val j s = unitsOf cash.accounts.val j s) ∧
          gross j = 0 ∧ t.withheld.val[j]!.val = 0) ∧
        (∀ j < cash.accounts.val.length, ∀ s < 2,
          (heldAt U taxable.val p.2.1.accounts.val p.2.2.2.2 j s =
              heldAt U taxable.val cash.accounts.val lots j s ∧ paid j s = 0) ∨
          (heldAt U taxable.val p.2.1.accounts.val p.2.2.2.2 j s <
              heldAt U taxable.val cash.accounts.val lots j s ∧
            PayP (decide (j = taxable.val))
              (heldAt U taxable.val cash.accounts.val lots j s -
                heldAt U taxable.val p.2.1.accounts.val p.2.2.2.2 j s)
              (quoteAt quote s) (paid j s))) ∧
        ((∀ x ∈ order.val, x.val ≠ taxable.val) →
          (∀ s < 2, U p.2.2.2.2 s = U lots s) ∧ ∀ s < 2, paid taxable.val s = 0) ∧
        (0 < t.unfunded.val → ∀ x ∈ order.val, cashAt p.2.1.accounts.val x.val = 0 ∧ ∀ s < 2,
          valueV (decide (x.val = taxable.val))
            (heldAt U taxable.val p.2.1.accounts.val p.2.2.2.2 x.val s) (quoteAt quote s) = some 0) ∧
        feeV (paid taxable.val 0) (paid taxable.val 1) fee_rate.val = some t.fee.val ∧
        p.2.1.bill.val = clampV (cash.bill.val + t.fee.val) ∧ p.2.1.overdue = cash.overdue ∧
        p.2.2.2.1.on = annual.on ∧
        (annual.on = false → p.2.2.2.1.withheld.val = annual.withheld.val) ∧
        (annual.on = true → ∃ ds : ℕ → ℕ,
          (∀ j < cash.accounts.val.length, 0 < gross j → pretax.val[j]! = true →
            Year.deflateU t.withheld.val[j]!.val level.val = some (ds j)) ∧
          p.2.2.2.1.withheld.val = annual.withheld.val +
            ∑ j ∈ Finset.range cash.accounts.val.length,
              (if 0 < gross j ∧ pretax.val[j]! = true then ds j else 0)) ⦄ := by
  apply WP.spec_mono (cashflow_spec I U hc cash who annual lots hI taxable month need order pretax
    withhold quote level people fee_rate hneed hsur hord hpre hpe hq)
  rintro p ⟨hwho, hLI, hsurp, hdraw⟩ hpos t hpt
  obtain ⟨hgt, hdr⟩ := hdraw hpos
  have hnt : need.val ≤ (top : ℤ) := by
    by_contra h
    obtain ⟨h1, -⟩ := hgt (by omega)
    rw [h1] at hpt
    cases hpt
  obtain ⟨n, r, v, lots1, hn, heq, hlots, herr, hok⟩ := hdr hnt
  have hdl := draw_laws I U hc cash.accounts taxable lots hI order pretax withhold quote n hord
  rw [heq] at hdl
  replace hdl := (WP.spec_ok _).mp hdl
  obtain ⟨-, -, hdl⟩ := hdl
  cases r with
  | Err f =>
    obtain ⟨h1, -⟩ := herr f rfl
    rw [h1] at hpt
    cases hpt
  | Ok d =>
    obtain ⟨hAn, hfail, hfin⟩ := hok d rfl
    have hs1 : (cfRun annual level pretax people d).ok = true := by
      by_contra h
      have := hfail (by simpa using h)
      rw [this.1] at hpt
      cases hpt
    obtain ⟨hnone, hsome⟩ := hfin hs1
    cases hfv : feeV d.traded.val[0]!.val d.traded.val[1]!.val fee_rate.val with
    | none =>
      obtain ⟨h1, -⟩ := hnone hfv
      rw [h1] at hpt
      cases hpt
    | some c =>
      obtain ⟨⟨t', ht', hu, hwh, hfee⟩, hacc, hov, hbill⟩ := hsome c hfv
      rw [ht'] at hpt
      cases hpt
      obtain ⟨hlenA, hlenT, hrows, hunf, hnetle, hout, hlotsOut, hunits, ⟨paid, hcons, hsl, htr⟩, hempty⟩ :=
        hdl d rfl
      obtain ⟨hwhl, ds, hds, hwv⟩ := cfLoop_ok annual.on level.val pretax.val people.val d.taken.val 0
        ⟨rowsOf annual.benefits, annual.withheld.val, [], true⟩ hs1
      have hwh' : t.withheld.val.map (·.val) = d.taken.val.map (fun r => r.val[1]!.val) := by
        rw [hwh]; exact hwhl.trans (List.nil_append _)
      have hrw : ∀ j, j < cash.accounts.val.length →
          t.withheld.val[j]!.val = (rowOf d.taken.val j).2 :=
        fun j hj => whold_get hwh' (by omega)
      have hnv : n.val = need.val.toNat := by omega
      have htw : t.withheld.val.length = cash.accounts.val.length := by
        have := congrArg List.length hwh'
        simpa [hlenT] using this
      have hww : p.2.2.2.1.withheld.val = annual.withheld.val +
          (if annual.on then ∑ i ∈ Finset.range d.taken.val.length,
            (if 0 < (rowOf d.taken.val i).1 ∧ pretax.val[0 + i]! = true then ds (0 + i) else 0)
            else 0) := by
        rw [hAn.2.2.2]; exact hwv
      refine ⟨fun j => (rowOf d.taken.val j).1, paid, htw, fun j hj => ?_, ?_, ?_, fun j hj => ?_,
        fun j hj hno => ?_, fun j hj s hs => ?_, fun hno => ?_, fun h x hx => ?_, ?_, ?_, hov,
        hAn.1, fun hoff => ?_, fun hon => ?_⟩
      · rw [hrw j hj]; exact hrows j hj
      · rw [hu, hunf, hnv]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by rw [hrw j (Finset.mem_range.1 hj)]
      · rw [← hnv]
        exact le_of_eq_of_le (Finset.sum_congr rfl fun j hj => by rw [hrw j (Finset.mem_range.1 hj)]) hnetle
      · rw [hacc]; exact hcons j hj
      · obtain ⟨c1, c2, c3⟩ := hout j hj hno
        refine ⟨by rw [hacc]; exact c1, fun s hs => by rw [hacc]; exact c2 s hs, by simp [c3], ?_⟩
        rw [hrw j hj, c3]
      · rw [hacc, hlots]; exact hsl j hj s hs
      · exact ⟨fun s hs => by rw [hlots]; exact (hlotsOut hno).1 s hs,
          fun s hs => by rw [← htr s hs]; exact (hlotsOut hno).2 s hs⟩
      · rw [hu] at h
        rw [hacc, hlots]
        exact hempty h x hx
      · rw [← htr 0 (by omega), ← htr 1 (by omega), hfee]; exact hfv
      · rw [hbill, hfee]
      · rw [hww]; simp [hoff]
      · refine ⟨ds, fun j hj hg hp => ?_, ?_⟩
        · rw [hrw j hj]
          simpa using hds hon j (by omega) hg (by simpa using hp)
        · rw [hww, hlenT]
          simp only [hon, ite_true, Nat.zero_add]

/-! ## 4. The month's payment -/

/-- A whole number of cents that fits the bill (an `i64`). -/
def InRange (x : ℤ) : Prop := lo ≤ x ∧ x ≤ hi

/-- What a month pays, in the order essential, flexible, extra, from what the accounts can spend
(`avail`), the income, the bill taken for settlement and the amounts asked. -/
def PaidOf (avail : ℕ) (income settlement : ℤ) (asked : Array U64 3#usize) : ℕ × ℕ × ℕ :=
  paidV (cashV avail income settlement) asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val

/-- What the accounts must supply (negative: what is left over): the settlement and what is
paid, less the income. -/
def NeedOf (P : ℕ × ℕ × ℕ) (income settlement : ℤ) : ℤ :=
  settlement + ((P.1 + P.2.1 + P.2.2 : ℕ) : ℤ) - income

theorem ledger_pay_spec {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop}
    (hc : LotsContract I U LInv) (cash : books.ledger.Cash) (who : books.ledger.Who)
    (annual : books.ledger.Annual) (lots : L) (hI : LInv lots) (taxable month : Usize)
    (income : I64) (asked : Array U64 3#usize) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool) (withhold : U64) (quote : Array U64 2#usize) (level : U64)
    (people : alloc.vec.Vec (Option Usize)) (fee_rate : U64)
    (htax : taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length)
    (hpre : cash.accounts.val.length ≤ pretax.val.length)
    (hpe : annual.on = true → ∀ b, b < cash.accounts.val.length → pretax.val[b]! = true →
      b < people.val.length)
    (hq : ∀ (b : ℕ) (q : Usize), annual.on = true → people.val[b]! = some q → q.val < 2) :
    books.ledger.pay I cash who annual lots taxable month income asked order pretax withhold quote
      level people fee_rate ⦃ p =>
      ∃ W : Array U64 2#usize, (∀ s < 2, W.val[s]!.val = lotsWorth (U lots s) (quoteAt quote s)) ∧
      (spendableV cash.accounts.val taxable.val W quote pretax.val withhold.val = none →
        p.1 = .Err (.Refused .Range) ∧ p.2.1 = { cash with bill := 0#i64 } ∧ p.2.2.1 = who ∧
          p.2.2.2.1 = annual ∧ p.2.2.2.2 = lots) ∧
      (∀ avail, spendableV cash.accounts.val taxable.val W quote pretax.val withhold.val = some avail →
        ∃ (nd : I128) (r1 : core.result.Result books.ledger.Taken books.ledger.Failure)
          (cash1 : books.ledger.Cash) (who1 : books.ledger.Who) (annual1 : books.ledger.Annual)
          (lots1 : L),
        nd.val = NeedOf (PaidOf avail income.val cash.bill.val asked) income.val cash.bill.val ∧
        books.ledger.cashflow I { cash with bill := 0#i64 } who annual lots taxable month nd order
          pretax withhold quote level people fee_rate = .ok (r1, cash1, who1, annual1, lots1) ∧
        p.2.2.1 = who1 ∧ p.2.2.2.1 = annual1 ∧ p.2.2.2.2 = lots1 ∧
        (∀ f, r1 = .Err f → p.1 = .Err f ∧ p.2.1 = cash1) ∧
        (∀ tk, r1 = .Ok tk →
          (InRange (cash1.bill.val + unpaidV cash.bill.val tk.unfunded.val) →
            (∃ pay, p.1 = .Ok pay ∧
              pay.essential.val = (PaidOf avail income.val cash.bill.val asked).1 ∧
              pay.flexible.val = (PaidOf avail income.val cash.bill.val asked).2.1 ∧
              pay.extra.val = (PaidOf avail income.val cash.bill.val asked).2.2 ∧
              pay.unfunded.val = tk.unfunded.val -
                olderV cash.bill.val cash1.overdue.val tk.unfunded.val ∧
              pay.withheld = tk.withheld ∧ pay.fee = tk.fee) ∧
            p.2.1.accounts = cash1.accounts ∧
            p.2.1.bill.val = cash1.bill.val + unpaidV cash.bill.val tk.unfunded.val ∧
            p.2.1.overdue.val = unpaidV cash.bill.val tk.unfunded.val) ∧
          (¬ InRange (cash1.bill.val + unpaidV cash.bill.val tk.unfunded.val) →
            p.1 = .Err (.Refused .Range) ∧ p.2.1 = cash1))) ⦄ := by
  unfold books.ledger.pay
  have hs0 : books.postings.STOCK.val = 0 := by simp [books.postings.STOCK]
  have hs1 : books.postings.BOND.val = 1 := by simp [books.postings.BOND]
  have hql : quote.val.length = 2 := quote.property
  step with Array.index_usize_spec quote books.postings.STOCK (by simp [hs0, hql]) as ⟨q0, hq0⟩
  obtain ⟨w0, hw0, hw0v⟩ := hc.worth lots hI books.postings.STOCK q0 (by simp [hs0])
  rw [hw0]
  simp only [bind_ok]
  step with Array.index_usize_spec quote books.postings.BOND (by simp [hs1, hql]) as ⟨q1, hq1⟩
  obtain ⟨w1, hw1, hw1v⟩ := hc.worth lots hI books.postings.BOND q1 (by simp [hs1])
  rw [hw1]
  simp only [bind_ok]
  have hWl : (Array.make 2#usize [w0, w1] (by simp)).val = [w0, w1] := rfl
  have hW : ∀ s < 2, (Array.make 2#usize [w0, w1] (by simp)).val[s]!.val =
      lotsWorth (U lots s) (quoteAt quote s) := by
    intro s hs
    rw [hWl]
    have hq0' : q0.val = quoteAt quote 0 := by simp [hq0, hs0, quoteAt]
    have hq1' : q1.val = quoteAt quote 1 := by simp [hq1, hs1, quoteAt]
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · simpa [hs0, hq0'] using hw0v
    · simpa [hs1, hq1'] using hw1v
  apply WP.spec_bind (spendable_spec cash.accounts taxable (Array.make 2#usize [w0, w1] (by simp))
    quote pretax withhold hpre)
  rintro r ⟨hr, hf⟩
  cases r with
  | Err f =>
    apply (WP.spec_ok _).mpr
    refine ⟨_, hW, fun _ => ⟨by rw [hf f rfl], rfl, rfl, rfl, rfl⟩, fun avail h => ?_⟩
    rw [h] at hr
    simp [cents] at hr
  | Ok v =>
    have hav : spendableV cash.accounts.val taxable.val (Array.make 2#usize [w0, w1] (by simp))
        quote pretax.val withhold.val = some v.val := by simpa [cents] using hr.symm
    have hal : asked.val.length = 3 := asked.property
    step with Array.index_usize_spec asked 0#usize (by simp [hal]) as ⟨i4, hi4⟩
    step with Array.index_usize_spec asked 1#usize (by simp [hal]) as ⟨i5, hi5⟩
    step with Array.index_usize_spec asked 2#usize (by simp [hal]) as ⟨i6, hi6⟩
    have e4 : i4.val = asked.val[0]!.val := by rw [hi4]; simp [hal]
    have e5 : i5.val = asked.val[1]!.val := by rw [hi5]; simp [hal]
    have e6 : i6.val = asked.val[2]!.val := by rw [hi6]; simp [hal]
    apply WP.spec_bind (payments_spec v income cash.bill i4 i5 i6)
    intro paid ⟨hpe', hpf', hpx', hpn⟩
    have hPa : PaidOf v.val income.val cash.bill.val asked =
        (paid.essential.val, paid.flexible.val, paid.extra.val) := by
      simp only [PaidOf, hpe', hpf', hpx', e4, e5, e6]
    have hneedv : paid.need.val = NeedOf (PaidOf v.val income.val cash.bill.val asked) income.val
        cash.bill.val := by
      rw [hPa]; simp only [NeedOf]; rw [hpn]
    have hlb : I128.min < paid.need.val := by
      have h1 := cash.bill.hmin
      have h2 := income.hmax
      have h3 := income.hmin
      rw [hneedv, hPa]
      simp only [NeedOf]
      have h4 : (0 : ℤ) ≤ ((paid.essential.val + paid.flexible.val + paid.extra.val : ℕ) : ℤ) :=
        by positivity
      rw [hPa] at *
      scalar_tac
    apply WP.spec_bind (spec_eq (cashflow_spec I U hc { cash with bill := 0#i64 } who annual lots
      hI taxable month paid.need order pretax withhold quote level people fee_rate hlb
      (fun _ _ => htax) hord hpre hpe hq))
    rintro ⟨r1, cash1, who1, annual1, lots1⟩ ⟨hpost, hceq⟩
    apply WP.spec_bind (core.result.Result.Insts.CoreOpsTry.branch.step_spec _)
    intro cf hcf
    cases r1 with
    | Err g =>
      dsimp only at hcf
      subst hcf
      dsimp only
      simp only [from_residual_same, bind_ok]
      apply (WP.spec_ok _).mpr
      refine ⟨Array.make 2#usize [w0, w1] (by simp), hW, (fun h => by rw [hav] at h; cases h), fun avail h => ?_⟩
      rw [hav] at h
      cases h
      exact ⟨paid.need, _, cash1, who1, annual1, lots1, hneedv, hceq, rfl, rfl, rfl,
        fun f hf => by cases hf; exact ⟨rfl, rfl⟩, fun tk htk => by cases htk⟩
    | Ok t =>
      dsimp only at hcf
      subst hcf
      dsimp only
      apply WP.spec_bind (carry_spec cash1.bill cash1.overdue cash.bill t.unfunded)
      rintro ⟨r2, i7, i8⟩ hcar
      cases r2 with
      | Ok v1 =>
        obtain ⟨v', hv', hrng, hv1, hi7, hi8⟩ | ⟨hbad, -⟩ := hcar
        · cases hv'
          apply (WP.spec_ok _).mpr
          refine ⟨Array.make 2#usize [w0, w1] (by simp), hW, (fun h => by rw [hav] at h; cases h), fun avail h => ?_⟩
          rw [hav] at h
          cases h
          refine ⟨paid.need, _, cash1, who1, annual1, lots1, hneedv, hceq, rfl, rfl, rfl,
            (fun f hf => by cases hf), fun tk htk => ?_⟩
          cases htk
          refine ⟨fun _ => ⟨⟨_, rfl, ?_, ?_, ?_, hv1, rfl, rfl⟩, rfl, hi7, hi8⟩,
            fun hout => absurd hrng hout⟩
          · rw [hPa]
          · rw [hPa]
          · rw [hPa]
        · cases hbad
      | Err f =>
        obtain ⟨v', hv', -⟩ | ⟨hbad, hnr, hbill, hover⟩ := hcar
        · cases hv'
        · cases hbad
          have hbill' : i7 = cash1.bill := hbill
          have hover' : i8 = cash1.overdue := hover
          subst hbill' hover'
          apply (WP.spec_ok _).mpr
          refine ⟨Array.make 2#usize [w0, w1] (by simp), hW, (fun h => by rw [hav] at h; cases h), fun avail h => ?_⟩
          rw [hav] at h
          cases h
          exact ⟨paid.need, _, cash1, who1, annual1, lots1, hneedv, hceq, rfl, rfl, rfl,
            (fun f hf => by cases hf), fun tk htk => by
              cases htk
              exact ⟨fun hin => absurd hin hnr, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- `carry_laws`, as a statement. -/
def CarryLaws (settlement : ℤ) (overdue unfunded : ℕ) : Prop :=
  unpaidV settlement unfunded ≤ unfunded ∧
    unpaidV settlement unfunded ≤ settlement.toNat ∧
    (settlement ≤ 0 → unpaidV settlement unfunded = 0 ∧
      unfunded - olderV settlement overdue unfunded = unfunded) ∧
    olderV settlement overdue unfunded ≤ unpaidV settlement unfunded ∧
    unfunded - olderV settlement overdue unfunded =
      (unfunded - unpaidV settlement unfunded) +
        min (unpaidV settlement unfunded) (freshV settlement overdue) ∧
    (settlement ≤ overdue → unfunded - olderV settlement overdue unfunded
      = unfunded - unpaidV settlement unfunded)

theorem carryLaws (settlement : ℤ) (overdue unfunded : ℕ) : CarryLaws settlement overdue unfunded :=
  carry_laws settlement overdue unfunded

theorem needOf_gt (income bill : I64) (P : ℕ × ℕ × ℕ) :
    I128.min < NeedOf P income.val bill.val := by
  have h1 := bill.hmin
  have h2 := income.hmax
  have h3 := income.hmin
  have h4 : (0 : ℤ) ≤ ((P.1 + P.2.1 + P.2.2 : ℕ) : ℤ) := by positivity
  simp only [NeedOf]
  scalar_tac

/-- What a month's payment guarantees when it succeeds. `P` is what is paid (`PaidOf`) and
`nd` the cents the accounts must supply (`NeedOf`, negative for a surplus); `u` is what the draw
could not supply.

(a) Priority: nothing is paid beyond what was asked; together the three payments are what was
asked or the cash allows, whichever is less; a flexible payment is made only when the essential
one was made in full, an extra one only when both were.
(b) Money: with a surplus (`nd ≤ 0`) nothing is drawn, withheld or charged, and the income is
the bill, the payments and what was banked in the taxable account. With a need, the net drawn
(`gross` less what was withheld, summed over the accounts) never passes the need, the unfunded
part is the need less the net, and income + net drawn + unfunded = bill + essential + flexible
+ extra, exactly.
(c) Arrears: what `carry` does with the unfunded part, as `carry_laws` says; the overdue part
is what was carried and is never more than the bill, which is the fee (held to the range of the
bill) and what was carried.
(d) A month whose income covers the bill and everything asked pays all of it, draws nothing,
withholds nothing, and banks the rest in the taxable account; the arrears are cleared. -/
theorem ledger_pay_laws {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop}
    (hc : LotsContract I U LInv) (cash : books.ledger.Cash) (who : books.ledger.Who)
    (annual : books.ledger.Annual) (lots : L) (hI : LInv lots) (taxable month : Usize)
    (income : I64) (asked : Array U64 3#usize) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool) (withhold : U64) (quote : Array U64 2#usize) (level : U64)
    (people : alloc.vec.Vec (Option Usize)) (fee_rate : U64)
    (htax : taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length)
    (hpre : cash.accounts.val.length ≤ pretax.val.length)
    (hpe : annual.on = true → ∀ b, b < cash.accounts.val.length → pretax.val[b]! = true →
      b < people.val.length)
    (hq : ∀ (b : ℕ) (q : Usize), annual.on = true → people.val[b]! = some q → q.val < 2) :
    books.ledger.pay I cash who annual lots taxable month income asked order pretax withhold quote
      level people fee_rate ⦃ p =>
      ∀ pay, p.1 = .Ok pay →
      ∃ (avail u : ℕ),
        (∃ W : Array U64 2#usize, (∀ s < 2, W.val[s]!.val = lotsWorth (U lots s) (quoteAt quote s)) ∧
          spendableV cash.accounts.val taxable.val W quote pretax.val withhold.val = some avail) ∧
        -- (a)
        pay.essential.val ≤ asked.val[0]!.val ∧ pay.flexible.val ≤ asked.val[1]!.val ∧
        pay.extra.val ≤ asked.val[2]!.val ∧
        pay.essential.val + pay.flexible.val + pay.extra.val =
          min (asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val)
            (cashV avail income.val cash.bill.val) ∧
        (pay.flexible.val ≠ 0 → pay.essential.val = asked.val[0]!.val) ∧
        (pay.extra.val ≠ 0 → pay.essential.val = asked.val[0]!.val ∧
          pay.flexible.val = asked.val[1]!.val) ∧
        -- (b)
        (NeedOf (PaidOf avail income.val cash.bill.val asked) income.val cash.bill.val ≤ 0 →
          u = 0 ∧ pay.withheld.val = [] ∧ pay.fee.val = 0 ∧
          (income.val : ℤ) = cash.bill.val + ((pay.essential.val + pay.flexible.val + pay.extra.val : ℕ) : ℤ) +
            ((cashAt p.2.1.accounts.val taxable.val : ℤ) - cashAt cash.accounts.val taxable.val) ∧
          (∀ j < cash.accounts.val.length, j ≠ taxable.val →
            cashAt p.2.1.accounts.val j = cashAt cash.accounts.val j) ∧
          p.2.2.2.1 = annual ∧ p.2.2.2.2 = lots) ∧
        (0 < NeedOf (PaidOf avail income.val cash.bill.val asked) income.val cash.bill.val →
          ∃ (gross : ℕ → ℕ) (paid : ℕ → ℕ → ℕ),
            (∀ j < cash.accounts.val.length, pay.withheld.val[j]!.val ≤ gross j) ∧
            (∀ j < cash.accounts.val.length,
              cashAt p.2.1.accounts.val j + gross j =
                cashAt cash.accounts.val j + paid j 0 + paid j 1) ∧
            (∀ j < cash.accounts.val.length, ∀ s < 2,
              (heldAt U taxable.val p.2.1.accounts.val p.2.2.2.2 j s =
                  heldAt U taxable.val cash.accounts.val lots j s ∧ paid j s = 0) ∨
              (heldAt U taxable.val p.2.1.accounts.val p.2.2.2.2 j s <
                  heldAt U taxable.val cash.accounts.val lots j s ∧
                PayP (decide (j = taxable.val))
                  (heldAt U taxable.val cash.accounts.val lots j s -
                    heldAt U taxable.val p.2.1.accounts.val p.2.2.2.2 j s)
                  (quoteAt quote s) (paid j s))) ∧
            u = (NeedOf (PaidOf avail income.val cash.bill.val asked) income.val cash.bill.val).toNat -
              ∑ j ∈ Finset.range cash.accounts.val.length, (gross j - pay.withheld.val[j]!.val) ∧
            (∑ j ∈ Finset.range cash.accounts.val.length, (gross j - pay.withheld.val[j]!.val)) ≤
              (NeedOf (PaidOf avail income.val cash.bill.val asked) income.val cash.bill.val).toNat ∧
            (income.val : ℤ) + ((∑ j ∈ Finset.range cash.accounts.val.length,
                (gross j - pay.withheld.val[j]!.val) : ℕ) : ℤ) + u =
              cash.bill.val + ((pay.essential.val + pay.flexible.val + pay.extra.val : ℕ) : ℤ)) ∧
        -- (c)
        CarryLaws cash.bill.val cash.overdue.val u ∧
        pay.unfunded.val = u - olderV cash.bill.val cash.overdue.val u ∧
        p.2.1.overdue.val = unpaidV cash.bill.val u ∧
        p.2.1.bill.val = clampV pay.fee.val + unpaidV cash.bill.val u ∧
        p.2.1.overdue.val ≤ p.2.1.bill.val ∧
        -- (d)
        (cash.bill.val + ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ) ≤ income.val →
          pay.essential.val = asked.val[0]!.val ∧ pay.flexible.val = asked.val[1]!.val ∧
          pay.extra.val = asked.val[2]!.val ∧ u = 0 ∧ pay.withheld.val = [] ∧ pay.fee.val = 0 ∧
          pay.unfunded.val = 0 ∧
          (cashAt p.2.1.accounts.val taxable.val : ℤ) = cashAt cash.accounts.val taxable.val +
            (income.val - cash.bill.val - ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ)) ∧
          (∀ j < cash.accounts.val.length, j ≠ taxable.val →
            cashAt p.2.1.accounts.val j = cashAt cash.accounts.val j) ∧
          p.2.2.2.2 = lots ∧ p.2.1.bill.val = 0 ∧ p.2.1.overdue.val = 0) ⦄ := by
  apply WP.spec_mono (ledger_pay_spec I U hc cash who annual lots hI taxable month income asked
    order pretax withhold quote level people fee_rate htax hord hpre hpe hq)
  rintro p ⟨W, hW, hnone, hsome⟩ pay hpay
  cases hsp : spendableV cash.accounts.val taxable.val W quote pretax.val withhold.val with
  | none =>
    obtain ⟨h1, -⟩ := hnone hsp
    rw [h1] at hpay
    cases hpay
  | some avail =>
    obtain ⟨nd, r1, cash1, who1, annual1, lots1, hnd, hceq, hwho, hann, hlots, herr, hok⟩ :=
      hsome avail hsp
    cases r1 with
    | Err f =>
      obtain ⟨h1, -⟩ := herr f rfl
      rw [h1] at hpay
      cases hpay
    | Ok tk =>
      obtain ⟨hin, hout⟩ := hok tk rfl
      by_cases hr : InRange (cash1.bill.val + unpaidV cash.bill.val tk.unfunded.val)
      swap
      · obtain ⟨h1, -⟩ := hout hr
        rw [h1] at hpay
        cases hpay
      obtain ⟨⟨pay', hp1, he, hf, hx, hu, hwi, hfe⟩, hacc, hbill, hover⟩ := hin hr
      rw [hp1] at hpay
      cases hpay
      have hlb : I128.min < nd.val := by rw [hnd]; exact needOf_gt _ _ _
      have hcs := cashflow_spec I U hc { cash with bill := 0#i64 } who annual lots hI taxable month
        nd order pretax withhold quote level people fee_rate hlb (fun _ _ => htax) hord hpre hpe hq
      rw [hceq] at hcs
      replace hcs := (WP.spec_ok _).mp hcs
      obtain ⟨-, -, hsurp, hdraw⟩ := hcs
      dsimp only at hsurp hdraw
      have hnd0 := hnd
      simp only [PaidOf, NeedOf] at he hf hx hnd
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := paid_properties (cashV avail income.val cash.bill.val)
        asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val
      have hcar := carryLaws cash.bill.val cash.overdue.val tk.unfunded.val
      have hcv : cashV avail income.val cash.bill.val =
          (avail + income.val - cash.bill.val).toNat := rfl
      have hD : (cash.bill.val + ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ) ≤
          income.val) → pay.essential.val = asked.val[0]!.val ∧ pay.flexible.val = asked.val[1]!.val ∧
          pay.extra.val = asked.val[2]!.val := by
        intro hd
        omega
      refine ⟨avail, tk.unfunded.val, ⟨W, hW, hsp⟩, by omega, by omega, by omega, by omega,
        fun h => by omega, fun h => by omega, ?_⟩
      rw [← hnd0]
      rcases le_or_gt nd.val 0 with hle | hgt
      · obtain ⟨hs1, hs2⟩ := hsurp hle
        have hn1 : ¬ ((top : ℤ) < -nd.val) := fun h => by obtain ⟨e, -⟩ := hs1 h; cases e
        obtain ⟨x, hx1, hr1, hr2⟩ := hs2 (by omega)
        have hn2 : ¬ ((top : ℤ) < x.cash.val + -nd.val) := fun h => by
          obtain ⟨e, -⟩ := hr1 h; cases e
        obtain ⟨⟨t, ht, hu0, hw0, hf0⟩, ⟨-, ⟨y, hy, -, hyc⟩, hoth⟩, hbill0, hov0, hann0, hlots0⟩ :=
          hr2 (by omega)
        cases ht
        have hb0 : cash1.bill.val = 0 := by rw [hbill0]; rfl
        have hov1 : cash1.overdue = cash.overdue := hov0
        have hunp : unpaidV cash.bill.val tk.unfunded.val = 0 := by simp [unpaidV, hu0]
        have hcA : cashAt cash.accounts.val taxable.val = x.cash.val := by simp [cashAt, hx1]
        have hcB : cashAt cash1.accounts.val taxable.val = y.cash.val := by simp [cashAt, hy]
        have hfee0 : clampV (pay.fee.val : ℤ) = 0 := by
          rw [hfe]; simp [hf0, clampV, lo, hi]
        have hD' := hD
        refine ⟨fun _ => ⟨hu0, by rw [hwi]; exact hw0, by rw [hfe]; exact hf0, ?_, ?_, ?_, ?_⟩,
          fun h => absurd h (by omega), hcar, ?_, ?_, ?_, ?_, fun hd => ?_⟩
        · rw [hacc, hcB, hcA]; omega
        · intro j hj hne
          rw [hacc]
          simp [cashAt, hoth j hne]
        · rw [hann, hann0]
        · rw [hlots, hlots0]
        · rw [hu, hov1]
        · exact hover
        · rw [hbill, hb0]; omega
        · rw [hover, hbill, hb0]; omega
        · obtain ⟨hE, hF, hX⟩ := hD hd
          refine ⟨hE, hF, hX, hu0, by rw [hwi]; exact hw0, by rw [hfe]; exact hf0, ?_, ?_, ?_, ?_,
            ?_, ?_⟩
          · rw [hu, hu0]; exact Nat.zero_sub _
          · rw [hacc, hcB, hcA]; omega
          · intro j hj hne
            rw [hacc]
            simp [cashAt, hoth j hne]
          · rw [hlots, hlots0]
          · have := hbill
            rw [hb0, hunp] at this
            simpa using this
          · have := hover
            rw [hunp] at this
            simpa using this
      · have hcl := cashflow_laws I U hc { cash with bill := 0#i64 } who annual lots hI taxable
          month nd order pretax withhold quote level people fee_rate hlb (fun _ _ => htax) hord
          hpre hpe hq
        rw [hceq] at hcl
        replace hcl := (WP.spec_ok _).mp hcl
        dsimp only at hcl
        obtain ⟨gross, paid, hwl, hwg, hunf, hnetl, hcons, -, hsl, -, -, hfeeq, hbl, hov2, -, -, -⟩ :=
          hcl hgt tk rfl
        have hov1 : cash1.overdue = cash.overdue := hov2
        have hb1 : cash1.bill.val = clampV (tk.fee.val : ℤ) := by
          rw [hbl]; simp
        have hfee1 : clampV (pay.fee.val : ℤ) = cash1.bill.val := by
          rw [hfe, hb1]
        have hclamp : 0 ≤ clampV (pay.fee.val : ℤ) := by
          simp only [clampV, lo, hi]; omega
        refine ⟨fun h => absurd h (by omega), fun _ => ⟨gross, paid, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcar,
          ?_, ?_, ?_, ?_, fun hd => ?_⟩
        · rw [hwi]; exact hwg
        · intro j hj
          rw [hacc]; exact hcons j hj
        · intro j hj s hs
          rw [hacc, hlots]; exact hsl j hj s hs
        · rw [hwi]; exact hunf
        · rw [hwi]; exact hnetl
        · rw [hwi]; omega
        · rw [hu, hov1]
        · exact hover
        · rw [hbill, ← hfee1]
        · rw [hover, hbill, ← hfee1]; omega
        · obtain ⟨hE, hF, hX⟩ := hD hd
          omega

end Merrillfront.Simulator.Ledger
