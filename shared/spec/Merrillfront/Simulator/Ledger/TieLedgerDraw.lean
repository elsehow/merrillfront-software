module

public import Merrillfront.Simulator.Ledger.TieAvail
public import Merrillfront.Simulator.Ledger.PayPosts

/-!
# The ledger's payment when cash must come from the accounts

When the income does not cover the bill and what is asked, and the accounts hold only cash (no
pretax account, nothing to sell), the ledger's payment draws what is needed from the accounts in the
order given, in the greedy way of `draw_greedy`. This file states the payment's result in the
greedy draw's terms: what is paid, each account's cash after, what is unfunded, and the bill and the
overdue that carry it.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger.TieLedger

open Merrillfront Merrillfront.Monthly Merrillfront.Simulator.Ledger

theorem partV_zero_units (r : ℕ) : partV 0 r = some 0 := by
  unfold partV
  rw [Nat.zero_mul, ratioV_ne (by unfold rate; omega)]
  simp [nearest]

theorem lotsWorth_zero_units (q : ℕ) : lotsWorth 0 q = 0 := by
  simp [lotsWorth, worthV_zero_units]

/-- The loop over the taken rows does not fail where no account is pretax. -/
theorem cfLoop_ok (level : ℕ) (pretax : List Bool) (people : List (Option Usize)) :
    ∀ (rows : List (Array U64 2#usize)) (a : ℕ) (s : CfS),
      (∀ i, i < rows.length → pretax[a + i]! = false) →
      (cfLoop level pretax people a rows s).ok = s.ok := by
  intro rows
  induction rows with
  | nil => intro a s _; rfl
  | cons r rest ih =>
    intro a s h
    have h0 : pretax[a]! = false := by simpa using h 0 (by simp)
    simp only [cfLoop, h0, Bool.false_eq_true, and_false, ↓reduceIte]
    rw [ih (a + 1) _ (fun i hi => by
      have := h (i + 1) (by simpa using hi)
      rwa [show a + (i + 1) = a + 1 + i by omega] at this)]

/-- What the accounts must supply of the month's payment: the bill and what is paid, less the income. -/
def payNeed (avail : ℕ) (income settlement : ℤ) (asked : Array U64 3#usize) : ℕ :=
  (NeedOf (PaidOf avail income settlement asked) income settlement).toNat

/-- **A payment the accounts must fund, when they hold only cash.** The accounts' cash after is the
greedy draw of what must be supplied over the order, and what is left unfunded is carried in the
bill and the overdue. What is paid is what the cash allows: the cash of all the accounts, plus the
income, less the bill. The hypotheses besides the call's own: the accounts can be added up (`hav`), no
account is pretax (`hnp`) and none holds anything to sell (`hnone`), the order lists each account
once (`hperm`), and the income does not cover the bill and all that is asked (`hshort`). -/
theorem ledger_pay_draw {L : Type} (I : books.postings.Lots L) (U : L → ℕ → ℕ) {LInv : L → Prop}
    (hc : LotsContract I U LInv) (cash : books.ledger.Cash) (who : books.ledger.Who)
    (annual : books.ledger.Annual) (lots : L) (hI : LInv lots) (taxable month : Usize)
    (income : I64) (asked : Array U64 3#usize) (order : alloc.vec.Vec Usize)
    (pretax : alloc.vec.Vec Bool) (withhold : U64) (quote : Array U64 2#usize) (level : U64)
    (people : alloc.vec.Vec (Option Usize)) (fee_rate : U64)
    (htax : taxable.val < cash.accounts.val.length)
    (hord : ∀ x ∈ order.val, x.val < cash.accounts.val.length ∧ x.val < pretax.val.length)
    (hpre : cash.accounts.val.length ≤ pretax.val.length)
    (hpe : ∀ b, b < cash.accounts.val.length → pretax.val[b]! = true →
      b < people.val.length)
    (hq : ∀ (b : ℕ) (q : Usize), people.val[b]! = some q → q.val < 2)
    (hav : ∀ W : Array U64 2#usize, (∀ s < 2, W.val[s]!.val = lotsWorth (U lots s) (quoteAt quote s)) →
      ∃ avail, spendableV cash.accounts.val taxable.val W quote pretax.val withhold.val = some avail)
    (hnp : ∀ b, b < cash.accounts.val.length → pretax.val[b]! = false)
    (hnone : ∀ j, j < cash.accounts.val.length → ∀ s, s < 2 →
      heldAt U taxable.val cash.accounts.val lots j s = 0)
    (hperm : (order.val.map (·.val)).Perm (List.range cash.accounts.val.length))
    (hshort : income.val < cash.bill.val +
      ((asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val : ℕ) : ℤ)) :
    books.ledger.pay I cash who annual lots taxable month income asked order pretax withhold quote
      level people fee_rate ⦃ p =>
      ∃ pay, p.1 = .Ok pay ∧ LInv p.2.2.2.2 ∧ (∀ s, s < 2 → U p.2.2.2.2 s = U lots s) ∧ pay.fee.val = 0 ∧
        pay.essential.val =
          (PaidOf (cash.accounts.val.map fun x => x.cash.val).sum income.val cash.bill.val asked).1 ∧
        pay.flexible.val =
          (PaidOf (cash.accounts.val.map fun x => x.cash.val).sum income.val cash.bill.val asked).2.1 ∧
        pay.extra.val =
          (PaidOf (cash.accounts.val.map fun x => x.cash.val).sum income.val cash.bill.val asked).2.2 ∧
        p.2.1.accounts.val.length = cash.accounts.val.length ∧
        (∀ j, j < cash.accounts.val.length → ∀ s, s < 2 →
          unitsOf p.2.1.accounts.val j s = unitsOf cash.accounts.val j s) ∧
        (∀ j, j < cash.accounts.val.length →
          cashAt p.2.1.accounts.val j =
            (greedyCash (cashAt cash.accounts.val) (order.val.map (·.val))
              (payNeed (cash.accounts.val.map fun x => x.cash.val).sum income.val cash.bill.val asked)).1 j) ∧
        pay.unfunded.val =
          (greedyCash (cashAt cash.accounts.val) (order.val.map (·.val))
              (payNeed (cash.accounts.val.map fun x => x.cash.val).sum income.val cash.bill.val asked)).2 -
            olderV cash.bill.val cash.overdue.val
              (greedyCash (cashAt cash.accounts.val) (order.val.map (·.val))
                (payNeed (cash.accounts.val.map fun x => x.cash.val).sum income.val cash.bill.val asked)).2 ∧
        p.2.1.bill.val = unpaidV cash.bill.val
          (greedyCash (cashAt cash.accounts.val) (order.val.map (·.val))
            (payNeed (cash.accounts.val.map fun x => x.cash.val).sum income.val cash.bill.val asked)).2 ∧
        p.2.1.overdue.val = unpaidV cash.bill.val
          (greedyCash (cashAt cash.accounts.val) (order.val.map (·.val))
            (payNeed (cash.accounts.val.map fun x => x.cash.val).sum income.val cash.bill.val asked)).2 ⦄ := by
  apply WP.spec_mono (ledger_pay_spec I U hc cash who annual lots hI taxable month income asked order
    pretax withhold quote level people fee_rate htax hord hpre hpe hq)
  rintro p ⟨W, hW, hnone', hsome⟩
  obtain ⟨avail, hsp⟩ := hav W hW
  obtain ⟨nd, r1, cash1, who1, annual1, lots1, hnd, hceq, hwho, hann, hlots, herr, hok⟩ := hsome avail hsp
  have hWz : ∀ s, s < 2 → W.val[s]!.val = 0 := fun s hs => by
    rw [hW s hs]
    have := hnone taxable.val htax s hs
    simp only [heldAt, ↓reduceIte] at this
    rw [quoteAt, this]
    exact lotsWorth_zero_units _
  have hU : ∀ j, j < cash.accounts.val.length → j ≠ taxable.val → ∀ s, s < 2 →
      unitsOf cash.accounts.val j s = 0 := fun j hj hne s hs => by
    have := hnone j hj s hs
    simpa [heldAt, hne] using this
  obtain ⟨havail, havtop⟩ := spendable_cash_only _ _ _ _ _ _ _ hnp hWz hU hsp
  subst havail
  set A := (cash.accounts.val.map fun x => x.cash.val).sum with hA
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := paid_properties (cashV A income.val cash.bill.val)
    asked.val[0]!.val asked.val[1]!.val asked.val[2]!.val
  have hcv : cashV A income.val cash.bill.val = (A + income.val - cash.bill.val).toNat := rfl
  have hndv : nd.val = cash.bill.val + ((min (asked.val[0]!.val + asked.val[1]!.val + asked.val[2]!.val)
      (cashV A income.val cash.bill.val) : ℕ) : ℤ) - income.val := by
    rw [hnd]; simp only [NeedOf, PaidOf]; rw [← a4]
  have hbd : cash.bill.val ≤ 2 ^ 63 - 1 := by scalar_tac
  have hid : -2 ^ 63 ≤ income.val := by scalar_tac
  have hit : income.val ≤ 2 ^ 63 - 1 := by scalar_tac
  have htop : (top : ℤ) = 2 ^ 64 - 1 := by simp [top]
  have hndv2 := hndv
  rw [hcv] at hndv2
  push_cast at hndv2 hshort
  have hnd0 : 0 ≤ nd.val := by omega
  have hndtop : nd.val ≤ top := by rw [htop]; omega
  have hlb : I128.min < nd.val := by rw [hnd]; exact needOf_gt _ _ _
  have hcs := cashflow_spec I U hc { cash with bill := 0#i64 } who annual lots hI taxable month
    nd order pretax withhold quote level people fee_rate hlb (fun _ _ => htax) hord hpre hpe hq
  rw [hceq] at hcs
  replace hcs := (WP.spec_ok _).mp hcs
  obtain ⟨-, hLI1, hsurp, hpos⟩ := hcs
  by_cases h0 : nd.val = 0
  · -- nothing to draw: the surplus is nothing
    have hNeed : payNeed A income.val cash.bill.val asked = 0 := by
      unfold payNeed; rw [← hnd]; omega
    rw [hNeed]
    obtain ⟨hs1, hs2⟩ := hsurp (by omega)
    obtain ⟨x, hx1, hr1, hr2⟩ := hs2 (by omega)
    have hxt := u64_le_top x.cash
    have hfit' : (x.cash.val : ℤ) + -nd.val ≤ top := by omega
    obtain ⟨⟨t, ht, hu0, hw0, hf0⟩, ⟨hlen, ⟨y, hy, hyx, hyc⟩, hoth⟩, hbill0, hov0, hann0, hlots0⟩ := hr2 hfit'
    cases ht
    have hunp : unpaidV cash.bill.val t.unfunded.val = 0 := by simp [unpaidV, hu0]
    have hrange : InRange (cash1.bill.val + unpaidV cash.bill.val t.unfunded.val) := by
      rw [hbill0, hunp]
      show InRange (0 + 0)
      simp [InRange, lo, hi]
    obtain ⟨⟨pay, hp1, he, hf, hx', hu, hwi, hfe⟩, hacc, hbill, hover⟩ := (hok t rfl).1 hrange
    have hlotsE : lots1 = lots := hlots0
    refine ⟨pay, hp1, ?_, ?_, ?_, he, hf, hx', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlots, hlotsE]; exact hI
    · intro s _; rw [hlots, hlotsE]
    · rw [hfe]; exact hf0
    · rw [hacc]; exact hlen
    · intro j hj s hs
      rw [hacc]
      by_cases hjt : j = taxable.val
      · subst hjt
        simp only [unitsOf, hy, hx1, Option.map_some, Option.getD_some]
        rw [hyx]; rfl
      · simp only [unitsOf, hoth j hjt]
    · intro j hj
      rw [hacc, greedyCash_zero]
      by_cases hjt : j = taxable.val
      · subst hjt
        simp only [cashAt, hy, hx1, Option.map_some, Option.getD_some]
        have := hyc
        omega
      · simp only [cashAt, hoth j hjt]
    · rw [hu, hu0, greedyCash_zero]; simp
    · rw [hbill, hbill0, hunp, greedyCash_zero]; simp [unpaidV]
    · rw [hover, hunp, greedyCash_zero]; simp [unpaidV]
  · have hpos0 : 0 < nd.val := by omega
    obtain ⟨-, hnt⟩ := hpos hpos0
    obtain ⟨n, r, v, lots2, hn, hdraw, hlots2, herrr, hokr⟩ := hnt (by omega)
    have hds := draw_spec I U hc cash.accounts taxable lots hI order pretax withhold quote n
      (quoteAt quote) (fun s hs => rfl) hord
    rw [hdraw] at hds
    replace hds := (WP.spec_ok _).mp hds
    obtain ⟨m1, r', hdm, hacc', hlen', hlrep, hcorr⟩ := hds
    have hnN : n.val = payNeed A income.val cash.bill.val asked := by
      unfold payNeed; rw [← hnd]; omega
    have hord' : ∀ a ∈ ordL order.val 0, a < cash.accounts.val.length := by
      intro a ha
      simp only [ordL, List.drop_zero, List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact (hord x hx).1
    have hordE : ordL order.val 0 = order.val.map (·.val) := by simp [ordL]
    have hnodup : (ordL order.val 0).Nodup := by
      rw [hordE]; exact hperm.nodup_iff.mpr (List.nodup_range)
    have hK : CashOk (mStart U cash.accounts.val lots n.val) := by
      intro j
      show (((cash.accounts.val[j]?).map fun x => x.cash.val).getD 0) ≤ top
      cases hj : cash.accounts.val[j]? with
      | none => simp [top]
      | some x => simpa using u64_le_top x.cash
    have hnTop : (mStart U cash.accounts.val lots n.val).need ≤ top := by
      show n.val ≤ top
      rw [top_eq]; exact (by scalar_tac)
    have hrt : ∀ a ∈ ordL order.val 0, (fun b => rateV pretax.val[b]! withhold.val) a = 0 := by
      intro a ha
      simp only [rateV, hnp a (hord' a ha), Bool.false_eq_true, ↓reduceIte]
    have hE : ∀ a ∈ ordL order.val 0, ∀ s, s < 2 →
        EmptyP (decide (a = taxable.val)) ((mStart U cash.accounts.val lots n.val).held taxable.val a s)
          (quoteAt quote s) := by
      intro a ha s hs
      have h0 := hnone a (hord' a ha) s hs
      have hh : (mStart U cash.accounts.val lots n.val).held taxable.val a s =
          heldAt U taxable.val cash.accounts.val lots a s := by
        simp only [MS.held, heldAt, mStart, unitsOf, hs, ↓reduceIte]
      rw [hh, h0]
      unfold EmptyP valueV
      by_cases hat : a = taxable.val
      · simp [hat, lotsWorth_zero_units]
      · simp [hat, worthV_zero_units]
    obtain ⟨m', hm', hcm, hnm, hum, hlm, htm⟩ := draw_greedy (tx := taxable.val) (q := quoteAt quote)
      (rt := fun b => rateV pretax.val[b]! withhold.val) (ordL order.val 0)
      (mStart U cash.accounts.val lots n.val) hnodup hK hnTop hrt hE (fun a _ => rfl)
    rw [hdm] at hm'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm'
    cases r with
    | Err f => have := (hcorr.2 f rfl).2; simp at this
    | Ok d =>
      obtain ⟨y, hy, hunf, htr, htkr⟩ := hcorr.1 d rfl
      obtain ⟨-, -, hokt⟩ := hokr d rfl
      have hcf : (cfRun annual level pretax people d).ok = true := by
        unfold cfRun
        rw [cfLoop_ok _ _ _ _ _ _ (fun i hi => by
          rw [Nat.zero_add]; exact hnp i (by have := htkr.1; omega))]
      have htr0 : d.traded.val[0]!.val = 0 := by
        rw [htr 0 (by omega)]; exact congrFun htm 0
      have htr1 : d.traded.val[1]!.val = 0 := by
        rw [htr 1 (by omega)]; exact congrFun htm 1
      have hfee : feeV d.traded.val[0]!.val d.traded.val[1]!.val fee_rate.val = some 0 := by
        rw [htr0, htr1]; simp [feeV, partV_zero_units, sumV]
      obtain ⟨⟨t, ht1, htu, htw, htf⟩, hAcc, hov, hbl⟩ := (hokt hcf).2 0 hfee
      cases ht1
      have hbill1 : cash1.bill.val = 0 := by rw [hbl]; simp [clampV, lo, hi]
      have hrange : InRange (cash1.bill.val + unpaidV cash.bill.val t.unfunded.val) := by
        unfold InRange lo hi
        rw [hbill1]
        unfold unpaidV
        omega
      obtain ⟨⟨pay, hp1, he, hf, hx', hu, hwi, hfe⟩, hacc, hbill, hover⟩ := (hok t rfl).1 hrange
      have hu0 : t.unfunded.val = (greedyCash (cashAt cash.accounts.val) (order.val.map (·.val))
          (payNeed A income.val cash.bill.val asked)).2 := by
        rw [htu, hunf, hnm, ← hnN, ← hordE]; rfl
      have hov1 : cash1.overdue.val = cash.overdue.val := by rw [hov]
      have hl12 : lots1 = lots2 := hlots2
      refine ⟨pay, hp1, ?_, ?_, ?_, he, hf, hx', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlots, hl12]; exact hlrep.inv
      · intro s hs
        rw [hlots, hl12, hlrep.units s hs, hlm]
        show (if s < 2 then U lots s else 0) = U lots s
        rw [ite_eq_left hs]
      · rw [hfe, htf]
      · rw [hacc, hAcc]; exact hlen'
      · intro j hj s hs
        rw [hacc, hAcc]
        obtain ⟨x, hx, -, hxu⟩ := hacc' j (by omega)
        have : unitsOf v.val j s = m1.units j s := by
          unfold unitsOf; rw [hx]; simp [hxu s hs]
        rw [this, hum]; rfl
      · intro j hj
        rw [hacc, hAcc]
        obtain ⟨x, hx, hxc, -⟩ := hacc' j (by omega)
        have : cashAt v.val j = m1.cash j := by
          unfold cashAt; rw [hx]; simp [hxc]
        rw [this, hcm, ← hnN, ← hordE]; rfl
      · rw [hu, ← hu0, hov1]
      · rw [hbill, hbill1, ← hu0]; simp
      · rw [hover, ← hu0]

end Merrillfront.Simulator.Ledger.TieLedger
