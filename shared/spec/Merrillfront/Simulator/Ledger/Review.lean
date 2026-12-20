module

public import Merrillfront.Simulator.Ledger.Flows

/-!
# The review plan

At a review the ledger plans, for each account, how many cents move between its stock and
its bond sleeve. First every account sweeps its spare cash (the cash above the floor for the
taxable account, all of it for the others) into bonds. Then `shift` cents of exchange toward
stocks (negative: toward bonds) are filled account by account, in the order given, each as far
as the account's stocks (selling) or its bonds and swept cash (buying) reach. This file states
the filling as a pure recursion, proves its laws, and proves the translated functions follow it.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.Simulator.Ledger

open Merrillfront.Rounding (nearest)

/-! ## The filling, in plain numbers -/

/-- What one account takes of the cents `left` still to exchange: all of them if its stocks
(to sell) and its bonds (to buy) allow, otherwise as far as they go. -/
def exchangeOf (left stock bonds : ℤ) : ℤ :=
  if left < -stock then -stock else if bonds < left then bonds else left

/-- A whole number held to the range of `i64`. -/
def fitsI64 (x : ℤ) : Prop := lo ≤ x ∧ x ≤ hi

instance (x : ℤ) : Decidable (fitsI64 x) := by unfold fitsI64; infer_instance

/-- Fill `left` account by account. An account is its stock value, its bond value and its swept
cash (none when a value overflows). Gives each account's exchange and what is left over; none
when a value is missing or an entry of the plan would not fit `i64`. -/
def fillV : ℤ → List (Option ℕ × Option ℕ × ℤ) → Option (List ℤ × ℤ)
  | left, [] => some ([], left)
  | left, (some s, some h, w) :: rest =>
      if fitsI64 (exchangeOf left s (h + w)) ∧ fitsI64 (w - exchangeOf left s (h + w)) then
        (fillV (left - exchangeOf left s (h + w)) rest).map fun p =>
          (exchangeOf left s (h + w) :: p.1, p.2)
      else none
  | _, _ :: _ => none

/-- What each listed account contributes to the filling, when every value is there. -/
def Entry (x : Option ℕ × Option ℕ × ℤ) (e : ℤ) : Prop :=
  ∃ (s h : ℕ) (w : ℤ), x = (some s, some h, w) ∧ -(s : ℤ) ≤ e ∧ e ≤ h + w ∧ fitsI64 e ∧ fitsI64 (w - e)

private theorem exchangeOf_cases (left s b : ℤ) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    (left < -s ∧ exchangeOf left s b = -s) ∨ (b < left ∧ exchangeOf left s b = b) ∨
    (-s ≤ left ∧ left ≤ b ∧ exchangeOf left s b = left) := by
  unfold exchangeOf
  split_ifs <;> omega

/-- The laws of the filling: one exchange per account, within the account's means; exchanges
and remainder add up to the shift; all have the sign of the shift and the remainder is no
larger than it; a remainder is left only when every account is at its bound; and an account
short of its bound leaves nothing for the later ones. -/
theorem fillV_laws (L : List (Option ℕ × Option ℕ × ℤ)) (hw : ∀ x ∈ L, 0 ≤ x.2.2) :
    ∀ (left : ℤ) (es : List ℤ) (rem : ℤ), fillV left L = some (es, rem) →
      List.Forall₂ Entry L es ∧ es.sum + rem = left ∧
      (0 ≤ left → (∀ e ∈ es, 0 ≤ e) ∧ 0 ≤ rem ∧ rem ≤ left) ∧
      (left ≤ 0 → (∀ e ∈ es, e ≤ 0) ∧ left ≤ rem ∧ rem ≤ 0) ∧
      (rem ≠ 0 → (0 < left → List.Forall₂ (fun x e => ∃ (s h : ℕ) (w : ℤ), x = (some s, some h, w) ∧
          e = (h : ℤ) + w) L es) ∧
        (left < 0 → List.Forall₂ (fun x e => ∃ (s h : ℕ) (w : ℤ), x = (some s, some h, w) ∧
          e = -(s : ℤ)) L es)) ∧
      (∀ (i k : ℕ), i < k → ∀ x e e', L[i]? = some x → es[i]? = some e → es[k]? = some e' →
        ((0 < left → ∀ (s h : ℕ) (w : ℤ), x = (some s, some h, w) → e < (h : ℤ) + w → e' = 0) ∧
         (left < 0 → ∀ (s h : ℕ) (w : ℤ), x = (some s, some h, w) → -(s : ℤ) < e → e' = 0))) := by
  induction L with
  | nil =>
    intro left es rem h
    simp only [fillV, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.nil, by simp, ?_, ?_, ?_, ?_⟩ <;> simp
  | cons x L ih =>
    intro left es rem h
    obtain ⟨s0, h0, w⟩ := x
    cases s0 with
    | none => simp [fillV] at h
    | some s =>
    cases h0 with
    | none => simp [fillV] at h
    | some hh =>
    have hw0 : 0 ≤ w := hw (some s, some hh, w) (by simp)
    have hwL : ∀ y ∈ L, 0 ≤ y.2.2 := fun y hy => hw y (by simp [hy])
    simp only [fillV] at h
    split_ifs at h with fit
    obtain ⟨⟨es', rem'⟩, hrest, hes⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hes
    obtain ⟨rfl, rfl⟩ := hes
    obtain ⟨F, S, P1, P2, E, O⟩ := ih hwL _ _ _ hrest
    set e := exchangeOf left s (hh + w) with he
    have hb : (0 : ℤ) ≤ hh + w := by omega
    have hs : (0 : ℤ) ≤ s := by omega
    have cs := exchangeOf_cases left s (hh + w) hs hb
    rw [← he] at cs
    have Z : left - e = 0 → es'.sum + rem' = 0 ∧ (∀ y ∈ es', y = 0) ∧ rem' = 0 := by
      intro z
      have a := P1 (by omega)
      have b := P2 (by omega)
      refine ⟨by omega, fun y hy => by have := a.1 y hy; have := b.1 y hy; omega, by omega⟩
    refine ⟨.cons ⟨s, hh, w, rfl, by omega, by omega, fit.1, fit.2⟩ F, by simp; omega, ?_, ?_, ?_, ?_⟩
    · intro hl
      obtain ⟨a1, a2, a3⟩ := P1 (by omega)
      refine ⟨?_, by omega, by omega⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · exact a1 y hy
    · intro hl
      obtain ⟨a1, a2, a3⟩ := P2 (by omega)
      refine ⟨?_, by omega, by omega⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · exact a1 y hy
    · intro hr
      constructor
      · intro hl
        have hlt : 0 < left - e := by omega
        have := (E (by omega)).1 (by omega)
        exact .cons ⟨s, hh, w, rfl, by omega⟩ this
      · intro hl
        have := (E (by omega)).2 (by omega)
        exact .cons ⟨s, hh, w, rfl, by omega⟩ this
    · intro i k hik y ey ey' hy hey hey'
      cases i with
      | zero =>
        cases k with
        | zero => omega
        | succ k' =>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hy hey hey'
          subst hy; subst hey
          have mem := List.mem_of_getElem? hey'
          constructor
          · intro hl s' h' w' hxy hlt
            simp only [Prod.mk.injEq, Option.some.injEq] at hxy
            obtain ⟨rfl, rfl, rfl⟩ := hxy
            exact (Z (by omega)).2.1 _ mem
          · intro hl s' h' w' hxy hlt
            simp only [Prod.mk.injEq, Option.some.injEq] at hxy
            obtain ⟨rfl, rfl, rfl⟩ := hxy
            exact (Z (by omega)).2.1 _ mem
      | succ i' =>
        cases k with
        | zero => omega
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hy hey hey'
          have O' := O i' k' (by omega) y ey ey' hy hey hey'
          have mem := List.mem_of_getElem? hey'
          have a := P1
          have b := P2
          constructor
          · intro hl s' h' w' hxy hlt
            by_cases pos : 0 < left - e
            · exact O'.1 pos s' h' w' hxy hlt
            · exact (Z (by omega)).2.1 _ mem
          · intro hl s' h' w' hxy hlt
            by_cases neg : left - e < 0
            · exact O'.2 neg s' h' w' hxy hlt
            · exact (Z (by omega)).2.1 _ mem

/-! ## The loops -/

/-- What the exchanges `es` of the listed accounts `os` add up to for account `j` (none listed
twice, so at most one term). -/
def exchangeFor (j : ℕ) : List ℕ → List ℤ → ℤ
  | a :: os, e :: es => (if a = j then e else 0) + exchangeFor j os es
  | _, _ => 0

theorem exchangeFor_snoc (j a : ℕ) (e : ℤ) : ∀ (os : List ℕ) (es : List ℤ), os.length = es.length →
    exchangeFor j (os ++ [a]) (es ++ [e]) = exchangeFor j os es + if a = j then e else 0
  | [], [], _ => by simp [exchangeFor]
  | o :: os, x :: es, h => by
    simp only [List.cons_append, exchangeFor]
    rw [exchangeFor_snoc j a e os es (by simpa using h)]
    ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem exchangeFor_absent (j : ℕ) : ∀ (os : List ℕ) (es : List ℤ), j ∉ os → exchangeFor j os es = 0
  | [], _, _ => by simp [exchangeFor]
  | o :: os, [], _ => by simp [exchangeFor]
  | o :: os, e :: es, h => by
    simp only [List.mem_cons, not_or] at h
    simp [exchangeFor, Ne.symm h.1, exchangeFor_absent j os es h.2]

/-- The numbers of the accounts in an order. -/
def ordNat (order : alloc.vec.Vec Usize) : List ℕ := order.val.map (·.val)

/-- What the filling needs of account `a`: its stock value, its bond value and its swept cash. -/
def entryAt (accounts : List books.postings.Account) (taxable : ℕ) (lots quote : Array U64 2#usize)
    (w : ℕ → ℤ) (a : ℕ) : Option ℕ × Option ℕ × ℤ :=
  match accounts[a]? with
  | none => (none, none, 0)
  | some acct => (sleeveAt (decide (a = taxable)) lots acct.units quote 0,
      sleeveAt (decide (a = taxable)) lots acct.units quote 1, w a)

private theorem stock_k : books.postings.STOCK.val = 0 := by simp [books.postings.STOCK]
private theorem bond_k : books.postings.BOND.val = 1 := by simp [books.postings.BOND]

private theorem hcast128' (x : U64) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  simp only [UScalar.hcast_val_eq]
  have : (x.val : ℤ) < 2 ^ 64 := by scalar_tac
  rw [Int.bmod_eq_of_le] <;> norm_num; omega

private theorem icast128 (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem u64_le_top (x : U64) : x.val ≤ top := by rw [top_eq]; scalar_tac

private theorem i128_lt {a b : I128} (h : a < b) : a.val < b.val := by scalar_tac

private theorem i128_nlt {a b : I128} (h : ¬ a < b) : ¬ a.val < b.val := by scalar_tac

theorem review_plan_loop1_spec (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots quote : Array U64 2#usize) (order : alloc.vec.Vec Usize)
    (plan : alloc.vec.Vec (Array I64 2#usize)) (left : I128) (w : ℕ → ℤ)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ hi)
    (hlen : plan.val.length = accounts.val.length)
    (hord : ∀ a ∈ ordNat order, a < accounts.val.length) (hnd : (ordNat order).Nodup)
    (hrows : ∀ j < accounts.val.length, ∃ arr r0 r1, plan.val[j]? = some arr ∧
      arr.val = [r0, r1] ∧ r0.val = 0 ∧ r1.val = w j)
    (hleft : lo ≤ left.val ∧ left.val ≤ -lo) :
    books.postings.review_plan_loop1 accounts taxable lots quote plan order left 0#usize ⦃ p =>
      let E := (ordNat order).map (entryAt accounts.val taxable.val lots quote w)
      (p.2 = none ∧ ∃ es rem, fillV left.val E = some (es, rem) ∧
        p.1.val.length = accounts.val.length ∧
        ∀ j < accounts.val.length, ∃ arr r0 r1, p.1.val[j]? = some arr ∧
          arr.val = [r0, r1] ∧ r0.val = exchangeFor j (ordNat order) es ∧
          r1.val = w j - exchangeFor j (ordNat order) es) ∨
      (p.2 = some .Range ∧ fillV left.val E = none) ⦄ := by
  unfold books.postings.review_plan_loop1
  set E := (ordNat order).map (entryAt accounts.val taxable.val lots quote w) with hE
  have olen : (ordNat order).length = order.val.length := by simp [ordNat]
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec (Array I64 2#usize) × I128 × Usize) => order.val.length - x.2.2.val)
    (inv := fun (x : alloc.vec.Vec (Array I64 2#usize) × I128 × Usize) =>
      x.2.2.val ≤ order.val.length ∧ x.1.val.length = accounts.val.length ∧
      lo ≤ x.2.1.val ∧ x.2.1.val ≤ -lo ∧
      ∃ es : List ℤ, es.length = x.2.2.val ∧
        fillV left.val E = (fillV x.2.1.val (E.drop x.2.2.val)).map (fun p => (es ++ p.1, p.2)) ∧
        ∀ j < accounts.val.length, ∃ arr r0 r1, x.1.val[j]? = some arr ∧
          arr.val = [r0, r1] ∧ r0.val = exchangeFor j ((ordNat order).take x.2.2.val) es ∧
          r1.val = w j - exchangeFor j ((ordNat order).take x.2.2.val) es)
  · rintro ⟨pl, lf, i⟩ ⟨le, plen, lb, ub, es, elen, tgt, rows⟩
    replace le : i.val ≤ order.val.length := le
    replace plen : pl.val.length = accounts.val.length := plen
    replace lb : lo ≤ lf.val := lb
    replace ub : lf.val ≤ -lo := ub
    replace elen : es.length = i.val := elen
    simp only [books.postings.review_plan_loop1.body]
    split
    · rename_i lt
      have hio : i.val < order.val.length := by simpa using lt
      simp only [alloc.vec.Vec.index_slice_index]
      step with alloc.vec.Vec.index_usize_spec order i hio as ⟨a, ha⟩
      have haE : (ordNat order)[i.val]? = some a.val := by
        simp [ordNat, List.getElem?_map, List.getElem?_eq_getElem hio, ha]
      have haL : a.val < accounts.val.length := hord _ (List.mem_of_getElem? haE)
      obtain ⟨acct, hacct⟩ : ∃ acct, accounts.val[a.val]? = some acct :=
        ⟨_, List.getElem?_eq_getElem haL⟩
      have hent : entryAt accounts.val taxable.val lots quote w a.val =
          (sleeveAt (decide (a.val = taxable.val)) lots acct.units quote 0,
           sleeveAt (decide (a.val = taxable.val)) lots acct.units quote 1, w a.val) := by
        simp [entryAt, hacct]
      have hdrop : E.drop i.val = entryAt accounts.val taxable.val lots quote w a.val ::
          E.drop (i.val + 1) := by
        have hl : i.val < E.length := by simp [hE, olen, hio]
        rw [List.drop_eq_getElem_cons hl]
        congr 1
        simp only [hE, List.getElem_map]
        congr 1
        exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans haE)
      rw [hdrop, hent] at tgt
      have notin : a.val ∉ (ordNat order).take i.val := by
        have h1 := List.nodup_append.mp (by rw [List.take_append_drop]; exact hnd :
          ((ordNat order).take i.val ++ (ordNat order).drop i.val).Nodup)
        have : a.val ∈ (ordNat order).drop i.val := by
          rw [List.mem_iff_getElem?]
          exact ⟨0, by simp [List.getElem?_drop, haE]⟩
        exact fun h => h1.2.2 a.val h a.val this rfl
      apply WP.spec_bind (value_of_spec accounts taxable lots quote a books.postings.STOCK acct hacct
        (by simp [stock_k]))
      intro o ho
      have ho' : o.map (·.val) = sleeveAt (decide (a.val = taxable.val)) lots acct.units quote 0 := by
        simpa [sleeveAt, stock_k] using ho
      cases o with
      | none =>
        simp only [WP.spec_ok]
        right
        refine ⟨trivial, ?_⟩
        simp only [Option.map_none] at ho'
        rw [← ho'] at tgt
        simpa [fillV] using tgt
      | some v =>
        simp only
        simp only [lift, bind_ok]
        apply WP.spec_bind (value_of_spec accounts taxable lots quote a books.postings.BOND acct hacct
          (by simp [bond_k]))
        intro o1 ho1
        have ho1' : o1.map (·.val) = sleeveAt (decide (a.val = taxable.val)) lots acct.units quote 1 := by
          simpa [sleeveAt, bond_k] using ho1
        cases o1 with
        | none =>
          simp only [WP.spec_ok]
          right
          refine ⟨trivial, ?_⟩
          simp only [Option.map_none] at ho1'
          rw [← ho1'] at tgt
          simp only [Option.map_some] at ho'
          rw [← ho'] at tgt
          simpa [fillV] using tgt
        | some v1 =>
          simp only [Option.map_some] at ho' ho1'
          rw [← ho', ← ho1'] at tgt
          simp only
          have hv : (UScalar.hcast .I128 v).val = (v.val : ℤ) := hcast128' v
          have hv1 : (UScalar.hcast .I128 v1).val = (v1.val : ℤ) := hcast128' v1
          obtain ⟨arr, r0, r1, hr1, hr2, hr3, hr4⟩ := rows a.val haL
          have z : exchangeFor a.val ((ordNat order).take i.val) es = 0 := exchangeFor_absent _ _ _ notin
          rw [z] at hr3 hr4
          have haP : a.val < pl.val.length := by omega
          apply WP.spec_bind (alloc.vec.Vec.index_usize_spec pl a haP)
          intro a1 ha1
          have a1eq : a1 = arr := by
            rw [ha1]; exact Option.some.inj ((List.getElem?_eq_getElem haP).symm.trans hr1)
          have hr2' : a1.val = [r0, r1] := by rw [a1eq]; exact hr2
          have hl2 : a1.val.length = 2 := by rw [hr2']; rfl
          apply WP.spec_bind (Array.index_usize_spec a1 books.postings.BOND (by simp [bond_k, hl2]))
          intro i2 hi2
          have hi2' : i2 = r1 := by rw [hi2]; simp [bond_k, hr2']
          subst hi2'
          step as ⟨bonds, hbonds⟩
          rw [hv1, icast128] at hbonds
          clear ho ho1 ho' ho1' hent hdrop hi2
          have wa : i2.val = w a.val := by rw [hr4]; ring
          have r0z : r0.val = 0 := hr3
          have hwa := hw a.val
          have hvt : v.val ≤ top := u64_le_top v
          have hv1t : v1.val ≤ top := u64_le_top v1
          have topv : (top : ℤ) = 2 ^ 64 - 1 := by unfold top; norm_num
          step as ⟨i4, hi4⟩
          rw [hv] at hi4
          apply WP.spec_bind (Pₘ := fun x : I128 => x.val = exchangeOf lf.val v.val (v1.val + w a.val))
          · split
            · rename_i c
              apply (WP.spec_ok _).mpr
              have : lf.val < i4.val := i128_lt c
              simp only [exchangeOf]; split_ifs <;> omega
            · rename_i c
              split
              · rename_i c2
                apply (WP.spec_ok _).mpr
                have : ¬ lf.val < i4.val := i128_nlt c
                have : bonds.val < lf.val := i128_lt c2
                simp only [exchangeOf]; split_ifs <;> omega
              · rename_i c2
                apply (WP.spec_ok _).mpr
                have : ¬ lf.val < i4.val := i128_nlt c
                have : ¬ bonds.val < lf.val := i128_nlt c2
                simp only [exchangeOf]; split_ifs <;> omega
          intro ex hex
          have exb : lo ≤ ex.val ∧ ex.val ≤ -lo := by
            have := exchangeOf_cases lf.val v.val (v1.val + w a.val) (by omega) (by omega)
            unfold lo at *; omega
          have exb' : -2 ^ 63 ≤ ex.val ∧ ex.val ≤ 2 ^ 63 := by unfold lo at exb; omega
          have lb' : -2 ^ 63 ≤ lf.val := by unfold lo at lb; omega
          have ub' : lf.val ≤ 2 ^ 63 := by unfold lo at ub; omega
          apply WP.spec_bind (Array.index_usize_spec a1 books.postings.STOCK (by simp [stock_k, hl2]))
          intro i5 hi5
          have hi5' : i5 = r0 := by rw [hi5]; simp [stock_k, hr2']
          subst hi5'
          step as ⟨i7, hi7⟩
          rw [icast128] at hi7
          apply WP.spec_bind (narrow_spec i7)
          rintro r ⟨hr, hf⟩
          have hex' : ex.val = exchangeOf lf.val v.val (v1.val + w a.val) := hex
          have e1 : fillV left.val E = (if fitsI64 ex.val ∧ fitsI64 (w a.val - ex.val) then
              (fillV (lf.val - ex.val) (List.drop (i.val + 1) E)).map (fun p => (es ++ ex.val :: p.1, p.2))
              else none) := by
            rw [tgt]
            simp only [fillV]
            rw [← hex']
            split_ifs <;> simp [Option.map_map, Function.comp_def]
          cases r with
          | Err f =>
            have := hf f rfl
            subst this
            simp only [signed, narrowV] at hr
            have nf : ¬ fitsI64 ex.val := by
              intro h
              have h' : lo ≤ i7.val ∧ i7.val ≤ hi := by rw [hi7, r0z]; simpa [fitsI64] using h
              simp [h'] at hr
            simp only [WP.spec_ok]
            right
            refine ⟨trivial, ?_⟩
            have nf' : ¬ (fitsI64 ex.val ∧ fitsI64 (w a.val - ex.val)) := fun h => nf h.1
            rw [e1]; simp only [nf', ↓reduceIte]
          | Ok v2 =>
            have fit1 : fitsI64 ex.val := by
              simp only [signed, narrowV] at hr
              split_ifs at hr with h
              rw [hi7, r0z] at h
              simpa [fitsI64] using h
            have v2e : v2.val = ex.val := by
              simp only [signed, narrowV] at hr
              split_ifs at hr with h
              rw [hi7, r0z] at h
              simp at hr
              omega
            apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec pl a haP)
            rintro ⟨a2, back⟩ ⟨ha2, hback⟩
            have a2e : a2 = a1 := by rw [ha2, ha1]
            have hbk : ∀ y, (back y).val = pl.val.set a.val y := by
              intro y; rw [hback]; simp [alloc.vec.Vec.set_val_eq]
            have hA2 : a2.val = [i5, i2] := by rw [a2e]; exact hr2'
            apply WP.spec_bind (Array.update_spec a2 books.postings.STOCK v2
              (by simp [stock_k, hA2]))
            intro a3 ha3
            have hA3 : a3.val = [v2, i2] := by
              rw [ha3, Array.set_val_eq, hA2, stock_k]; rfl
            have hlb : a.val < (back a3).val.length := by rw [hbk]; simpa using haP
            apply WP.spec_bind (alloc.vec.Vec.index_usize_spec (back a3) a hlb)
            intro a4 ha4
            have a4e : a4 = a3 := by rw [ha4]; simp [hbk]
            apply WP.spec_bind (Array.index_usize_spec a4 books.postings.BOND
              (by simp [bond_k, a4e, hA3]))
            intro i8 hi8
            have hi8' : i8 = i2 := by rw [hi8]; simp [bond_k, a4e, hA3]
            step as ⟨i10, hi10⟩
            rw [icast128, hi8'] at hi10
            apply WP.spec_bind (narrow_spec i10)
            rintro r1 ⟨hrr, hff⟩
            cases r1 with
            | Err f =>
              have := hff f rfl
              subst this
              simp only [signed, narrowV] at hrr
              have nf : ¬ fitsI64 (w a.val - ex.val) := by
                intro h
                have h' : lo ≤ i10.val ∧ i10.val ≤ hi := by rw [hi10, wa]; simpa [fitsI64] using h
                simp [h'] at hrr
              simp only [WP.spec_ok]
              right
              refine ⟨trivial, ?_⟩
              have nf' : ¬ (fitsI64 ex.val ∧ fitsI64 (w a.val - ex.val)) := fun h => nf h.2
              rw [e1]; simp only [nf', ↓reduceIte]
            | Ok v3 =>
              have fit2 : fitsI64 (w a.val - ex.val) := by
                simp only [signed, narrowV] at hrr
                split_ifs at hrr with h
                rw [hi10, wa] at h
                simpa [fitsI64] using h
              have v3e : v3.val = w a.val - ex.val := by
                simp only [signed, narrowV] at hrr
                split_ifs at hrr with h
                rw [hi10, wa] at hrr
                simp at hrr
                omega
              apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec (back a3) a hlb)
              rintro ⟨a5, back1⟩ ⟨ha5, hback1⟩
              have hbk1 : ∀ y, (back1 y).val = (back a3).val.set a.val y := by
                intro y; rw [hback1]; simp [alloc.vec.Vec.set_val_eq]
              have a5e : a5 = a3 := by rw [ha5]; simp [hbk]
              apply WP.spec_bind (Array.update_spec a5 books.postings.BOND v3
                (by simp [bond_k, a5e, hA3]))
              intro a6 ha6
              have hA6 : a6.val = [v2, v3] := by
                rw [ha6, Array.set_val_eq, a5e, hA3, bond_k]; rfl
              step as ⟨left1, hl1⟩
              have hi11 : i.val + 1 ≤ Usize.max := by
                have : i.val < order.val.length := hio
                have h : order.val.length ≤ Usize.max := order.property
                omega
              step as ⟨i11, hi11'⟩
              have hbl : (back1 a6).val.length = accounts.val.length := by
                rw [hbk1, hbk]; simp [plen]
              have htake : (ordNat order).take (i11.val) = (ordNat order).take i.val ++ [a.val] := by
                rw [hi11', List.take_add_one, haE]; rfl
              have tl : ((ordNat order).take i.val).length = es.length := by
                rw [elen]; simp [olen]; omega
              have hle : lf.val - ex.val = left1.val := hl1.symm
              have exs : (0 ≤ lf.val → 0 ≤ ex.val ∧ ex.val ≤ lf.val) ∧
                  (lf.val ≤ 0 → lf.val ≤ ex.val ∧ ex.val ≤ 0) := by
                have := exchangeOf_cases lf.val v.val (v1.val + w a.val) (by omega) (by omega)
                rw [hex'] at *
                unfold exchangeOf
                split_ifs <;> omega
              refine ⟨by omega, hbl, ?_, ?_, ⟨es ++ [ex.val], by simp [elen, hi11'], ?_, ?_⟩, by omega⟩
              · unfold lo at *; omega
              · unfold lo at *; omega
              · have hc : fitsI64 ex.val ∧ fitsI64 (w a.val - ex.val) := ⟨fit1, fit2⟩
                rw [e1]; simp only [hc]
                rw [hi11', ← hl1]
                rcases hrr : fillV (lf.val - ex.val) (List.drop (i.val + 1) E) with _ | ⟨p1, p2⟩
                · simp
                · simp
              · intro j hj
                rw [htake, exchangeFor_snoc _ _ _ _ _ tl]
                by_cases hja : j = a.val
                · subst hja
                  refine ⟨a6, v2, v3, ?_, hA6, ?_, ?_⟩
                  · rw [hbk1, hbk]; simp [haP]
                  · rw [z, v2e]; simp
                  · rw [z, v3e]; simp
                · obtain ⟨arr', q0, q1, g1, g2, g3, g4⟩ := rows j hj
                  refine ⟨arr', q0, q1, ?_, g2, ?_, ?_⟩
                  · rw [hbk1, hbk, List.getElem?_set_ne (Ne.symm hja), List.getElem?_set_ne (Ne.symm hja)]
                    exact g1
                  · rw [g3]; simp [Ne.symm hja]
                  · rw [g4]; simp [Ne.symm hja]
    · rename_i nlt
      have hge : order.val.length ≤ i.val := by
        have : ¬ i.val < order.val.length := fun h => nlt (by simpa using h)
        omega
      have hieq : i.val = order.val.length := by omega
      have hd : E.drop i.val = [] := by
        apply List.drop_of_length_le; simp [hE, olen]; omega
      have htk : (ordNat order).take i.val = ordNat order := by
        apply List.take_of_length_le; omega
      rw [hd] at tgt
      simp only [WP.spec_ok]
      left
      refine ⟨trivial, es, lf.val, ?_, plen, ?_⟩
      · rw [tgt]; simp [fillV]
      · rw [htk] at rows; exact rows
  · refine ⟨by simp, hlen, hleft.1, hleft.2, [], by simp, by simp, ?_⟩
    intro j hj
    obtain ⟨arr, r0, r1, h1, h2, h3, h4⟩ := hrows j hj
    exact ⟨arr, r0, r1, h1, h2, by simp [exchangeFor, h3], by simp [exchangeFor, h4]⟩

/-- The swept cash of account `j` as a number (0 for an index with no account). -/
def wOf (accounts : List books.postings.Account) (taxable floor j : ℕ) : ℤ :=
  match accounts[j]? with
  | some acct => (spareAt floor taxable j acct : ℤ)
  | none => 0

/-- The order the plan fills in: the buy order when `shift` is positive, else the sell order. -/
def reviewOrder (shift : I64) (buy sell : alloc.vec.Vec Usize) : alloc.vec.Vec Usize :=
  if shift > 0#i64 then buy else sell

private theorem wOf_bounds (accounts : List books.postings.Account) (taxable floor : ℕ)
    (h : ∀ j < accounts.length, ∀ acct, accounts[j]? = some acct →
      (spareAt floor taxable j acct : ℤ) ≤ hi) (j : ℕ) : 0 ≤ wOf accounts taxable floor j ∧
      wOf accounts taxable floor j ≤ hi := by
  unfold wOf
  cases hj : accounts[j]? with
  | none => simp; unfold hi; norm_num
  | some acct =>
    have hl : j < accounts.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hj; simp at hj
    exact ⟨by simp, h j hl acct hj⟩

theorem review_plan_spec (accounts : alloc.vec.Vec books.postings.Account) (taxable : Usize)
    (lots quote : Array U64 2#usize) (floor : U64) (shift : I64)
    (buy sell : alloc.vec.Vec Usize)
    (hord : ∀ a ∈ ordNat (reviewOrder shift buy sell), a < accounts.val.length)
    (hnd : (ordNat (reviewOrder shift buy sell)).Nodup) :
    books.postings.review_plan accounts taxable lots quote floor shift buy sell ⦃ r =>
      let E := (ordNat (reviewOrder shift buy sell)).map
        (entryAt accounts.val taxable.val lots quote (wOf accounts.val taxable.val floor.val))
      (∃ plan es rem, r = .Ok plan ∧ fillV shift.val E = some (es, rem) ∧
        plan.val.length = accounts.val.length ∧
        ∀ j < accounts.val.length, ∃ arr r0 r1, plan.val[j]? = some arr ∧
          arr.val = [r0, r1] ∧
          r0.val = exchangeFor j (ordNat (reviewOrder shift buy sell)) es ∧
          r1.val = wOf accounts.val taxable.val floor.val j -
            exchangeFor j (ordNat (reviewOrder shift buy sell)) es) ∨
      (r = .Err .Range ∧
        ((∃ j < accounts.val.length, ∃ acct, accounts.val[j]? = some acct ∧
            hi < (spareAt floor.val taxable.val j acct : ℤ)) ∨ fillV shift.val E = none)) ⦄ := by
  unfold books.postings.review_plan
  apply WP.spec_bind (review_plan_loop0_spec accounts taxable floor)
  rintro ⟨plan, fault⟩ h
  rcases h with ⟨hf, plen, rows⟩ | ⟨hf, j, hj, acct, hacct, hbig⟩
  · simp only at hf
    subst hf
    have hb : ∀ j < accounts.val.length, ∀ acct, accounts.val[j]? = some acct →
        (spareAt floor.val taxable.val j acct : ℤ) ≤ hi := by
      intro j hj acct hacct
      obtain ⟨acct', arr, h1, _, _, h4⟩ := rows j hj
      rw [hacct] at h1; cases h1; exact h4
    have hrw : ∀ j < accounts.val.length, ∃ arr r0 r1, plan.val[j]? = some arr ∧
        arr.val = [r0, r1] ∧ r0.val = 0 ∧ r1.val = wOf accounts.val taxable.val floor.val j := by
      intro j hj
      obtain ⟨acct, arr, h1, h2, h3, h4⟩ := rows j hj
      refine ⟨arr, ?_⟩
      cases hv : arr.val with
      | nil => rw [hv] at h3; simp at h3
      | cons x t =>
        cases t with
        | nil => rw [hv] at h3; simp at h3
        | cons y t2 =>
          cases t2 with
          | cons _ _ => rw [hv] at h3; simp at h3
          | nil =>
            rw [hv] at h3; simp at h3
            refine ⟨x, y, h2, rfl, h3.1, ?_⟩
            simp [wOf, h1, h3.2]
    have hleft : lo ≤ (IScalar.cast .I128 shift).val ∧ (IScalar.cast .I128 shift).val ≤ -lo := by
      rw [icast128]
      have h1 := shift.hmin
      have h2 := shift.hmax
      unfold lo; simp at h1 h2
      omega
    dsimp only
    have hro : (if shift > 0#i64 then (Result.ok buy : Result (alloc.vec.Vec Usize))
        else Result.ok sell) = Result.ok (reviewOrder shift buy sell) := by
      unfold reviewOrder; split <;> rfl
    rw [hro]
    simp only [lift, bind_ok]
    apply WP.spec_bind (review_plan_loop1_spec accounts taxable lots quote
      (reviewOrder shift buy sell) plan _ (wOf accounts.val taxable.val floor.val)
      (wOf_bounds _ _ _ hb) plen hord hnd hrw hleft)
    rintro ⟨plan1, fault1⟩ hp
    rcases hp with ⟨hf1, es, rem, hfill, plen1, rows1⟩ | ⟨hf1, hnone⟩
    · simp only at hf1
      subst hf1
      apply (WP.spec_ok _).mpr
      left
      rw [icast128] at hfill
      exact ⟨plan1, es, rem, rfl, hfill, plen1, rows1⟩
    · simp only at hf1
      subst hf1
      apply (WP.spec_ok _).mpr
      right
      rw [icast128] at hnone
      exact ⟨rfl, Or.inr hnone⟩
  · simp only at hf
    subst hf
    apply (WP.spec_ok _).mpr
    right
    exact ⟨rfl, Or.inl ⟨j, hj, acct, hacct, hbig⟩⟩

theorem exchangeFor_at (j : ℕ) : ∀ (os : List ℕ) (es : List ℤ), os.Nodup → os.length = es.length →
    ∀ (i : ℕ) (e : ℤ), os[i]? = some j → es[i]? = some e → exchangeFor j os es = e
  | [], _, _, _, i, e, h, _ => by simp at h
  | a :: os, [], _, h, _, _, _, _ => by simp at h
  | a :: os, e0 :: es, hnd, hl, i, e, h1, h2 => by
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      simp at h1 h2
      subst h1; subst h2
      simp [exchangeFor, exchangeFor_absent _ _ _ hnd.1]
    | succ k =>
      simp at h1 h2
      have hja : j ∈ os := List.mem_of_getElem? h1
      have hne : a ≠ j := fun h => hnd.1 (h ▸ hja)
      simp [exchangeFor, hne, exchangeFor_at j os es hnd.2 (by simpa using hl) k e h1 h2]

theorem exchangeFor_zero (j : ℕ) : ∀ (os : List ℕ) (es : List ℤ), (∀ e ∈ es, e = 0) →
    exchangeFor j os es = 0
  | [], _, _ => by simp [exchangeFor]
  | a :: os, [], _ => by simp [exchangeFor]
  | a :: os, e0 :: es, h => by
    simp only [exchangeFor]
    rw [h e0 (by simp), exchangeFor_zero j os es (fun e he => h e (by simp [he]))]
    simp

/-- The laws of the filling, as `fillV_laws` states them. -/
def FillLaws (L : List (Option ℕ × Option ℕ × ℤ)) (left : ℤ) (es : List ℤ) (rem : ℤ) : Prop :=
  List.Forall₂ Entry L es ∧ es.sum + rem = left ∧
  (0 ≤ left → (∀ e ∈ es, 0 ≤ e) ∧ 0 ≤ rem ∧ rem ≤ left) ∧
  (left ≤ 0 → (∀ e ∈ es, e ≤ 0) ∧ left ≤ rem ∧ rem ≤ 0) ∧
  (rem ≠ 0 → (0 < left → List.Forall₂ (fun x e => ∃ (s h : ℕ) (w : ℤ), x = (some s, some h, w) ∧
      e = (h : ℤ) + w) L es) ∧
    (left < 0 → List.Forall₂ (fun x e => ∃ (s h : ℕ) (w : ℤ), x = (some s, some h, w) ∧
      e = -(s : ℤ)) L es)) ∧
  (∀ (i k : ℕ), i < k → ∀ x e e', L[i]? = some x → es[i]? = some e → es[k]? = some e' →
    ((0 < left → ∀ (s h : ℕ) (w : ℤ), x = (some s, some h, w) → e < (h : ℤ) + w → e' = 0) ∧
     (left < 0 → ∀ (s h : ℕ) (w : ℤ), x = (some s, some h, w) → -(s : ℤ) < e → e' = 0)))

/-- What a successful review plan satisfies, for an order that lists each account at most once.
Row `j` is `[e, w j - e]`: stock and bond entries add up to the swept cash `w j`; an account not
in the order has `e = 0`; an account at position `i` of the order has `e = es[i]`. The filling
laws (`FillLaws`) hold for the entries of the order: each exchange lies within its account's
bounds (`Entry`), exchanges have the sign of `shift` and add up to `shift` less the remainder
`rem`, which has the sign of `shift`, is no larger than it, and is nonzero only if every listed
account is at its bound; an account is short of its bound only if all later exchanges are 0. -/
theorem review_plan_laws (accounts : List books.postings.Account) (taxable : ℕ)
    (lots quote : Array U64 2#usize) (w : ℕ → ℤ) (hw : ∀ j, 0 ≤ w j) (ord : List ℕ)
    (hnd : ord.Nodup) (shift : ℤ) (plan : List (Array I64 2#usize)) (es : List ℤ) (rem : ℤ)
    (hf : fillV shift (ord.map (entryAt accounts taxable lots quote w)) = some (es, rem))
    (hrows : ∀ j < accounts.length, ∃ arr r0 r1, plan[j]? = some arr ∧ arr.val = [r0, r1] ∧
      r0.val = exchangeFor j ord es ∧ r1.val = w j - exchangeFor j ord es) :
    es.length = ord.length ∧
    (∀ j < accounts.length, ∃ arr r0 r1, plan[j]? = some arr ∧ arr.val = [r0, r1] ∧
      r0.val + r1.val = w j ∧ (j ∉ ord → r0.val = 0 ∧ r1.val = w j) ∧
      ∀ (i : ℕ) (e : ℤ), ord[i]? = some j → es[i]? = some e → r0.val = e ∧ r1.val = w j - e) ∧
    FillLaws (ord.map (entryAt accounts taxable lots quote w)) shift es rem := by
  have hwE : ∀ x ∈ ord.map (entryAt accounts taxable lots quote w), 0 ≤ x.2.2 := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    unfold entryAt
    split
    · exact le_refl _
    · exact hw a
  have FL := fillV_laws _ hwE shift es rem hf
  have hlen : es.length = ord.length := by
    simpa using (List.Forall₂.length_eq FL.1).symm
  refine ⟨hlen, ?_, FL⟩
  intro j hj
  obtain ⟨arr, r0, r1, h1, h2, h3, h4⟩ := hrows j hj
  refine ⟨arr, r0, r1, h1, h2, by rw [h3, h4]; ring, ?_, ?_⟩
  · intro hn
    have z := exchangeFor_absent j ord es hn
    exact ⟨by rw [h3, z], by rw [h4, z]; ring⟩
  · intro i e hi he
    have z := exchangeFor_at j ord es hnd hlen.symm i e hi he
    exact ⟨by rw [h3, z], by rw [h4, z]⟩

/-- Without a shift the plan is only the sweep: every exchange is 0, nothing remains, and row
`j` is `[0, w j]`. -/
theorem review_plan_zero (accounts : List books.postings.Account) (taxable : ℕ)
    (lots quote : Array U64 2#usize) (w : ℕ → ℤ) (hw : ∀ j, 0 ≤ w j) (ord : List ℕ)
    (hnd : ord.Nodup) (plan : List (Array I64 2#usize)) (es : List ℤ) (rem : ℤ)
    (hf : fillV 0 (ord.map (entryAt accounts taxable lots quote w)) = some (es, rem))
    (hrows : ∀ j < accounts.length, ∃ arr r0 r1, plan[j]? = some arr ∧ arr.val = [r0, r1] ∧
      r0.val = exchangeFor j ord es ∧ r1.val = w j - exchangeFor j ord es) :
    rem = 0 ∧ (∀ e ∈ es, e = 0) ∧
    ∀ j < accounts.length, ∃ arr r0 r1, plan[j]? = some arr ∧ arr.val = [r0, r1] ∧
      r0.val = 0 ∧ r1.val = w j := by
  obtain ⟨-, -, ⟨-, -, P, N, -, -⟩⟩ := review_plan_laws accounts taxable lots quote w hw ord hnd
    0 plan es rem hf hrows
  have h1 := P (le_refl _)
  have h2 := N (le_refl _)
  have hr : rem = 0 := by omega
  have he : ∀ e ∈ es, e = 0 := fun e he => by
    have := h1.1 e he; have := h2.1 e he; omega
  refine ⟨hr, he, fun j hj => ?_⟩
  obtain ⟨arr, r0, r1, a1, a2, a3, a4⟩ := hrows j hj
  have z : exchangeFor j ord es = 0 := exchangeFor_zero j ord es he
  exact ⟨arr, r0, r1, a1, a2, by rw [a3, z], by rw [a4, z]; ring⟩

/-- Why an account must not be listed twice: the clamp reads the account's stock value, not
the entry already in the plan. Selling 10 cents with stocks worth 5, the first pick takes
`-5`; a second pick of the same account (still 5 to sell, bonds worth 7) takes `-5` again, so
the plan's stock entry would be `-10`, below the `-5` the stocks allow. -/
example : exchangeOf (-10) 5 7 = -5 ∧ exchangeOf (-10 - (-5)) 5 7 = -5 ∧ (-5 : ℤ) + -5 < -5 := by
  decide

end Merrillfront.Simulator.Ledger
