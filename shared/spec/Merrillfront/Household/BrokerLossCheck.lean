module

public import Merrillfront.Core.Extracted.Books

/-!
# The loss check of an order review

The order review books the rule's own basket and then checks each sale that is
at a loss. The check is integer code that Aeneas translates, and this file
proves it: when it accepts, no sale at a loss stands beside a purchase or a
recent acquisition that the rules of the review bar.

A sale is given in cents: the lot it sells, its gross proceeds, its commission
and the cost the booking released. Its Canadian result, when it has one, is the
proceeds after commission, which are below zero when the commission is larger
than the gross proceeds (`ca_negative`) and otherwise `ca_proceeds`, and the
three Canadian costs. A sale is at a loss in US dollars when
`gross < commission + cost`, and in Canadian dollars when the proceeds are below
zero or below one of the three costs. A lot is recent when its day is at most
`window` days from today, before or after.

When the check accepts, for every sale at a loss, of lot `k`: no purchase is of
the security of `k` or of one the pair list relates to it, and no recent lot is of that security or of a security
related to it (the pair is not listed); and, when the loss is a Canadian one,
no purchase and no recent lot is of the Canadian pool of `k`. A loss that is
only a US loss ignores the pool. The check does not fail, whatever it is given.
The caller supplies the lots' securities and pools, the related pairs and the
window. `bars_spec` is the same question of one lot, which the rule asks before it chooses. The
rule offers a lot whose loss
would be barred only when no sale of it could be at one, and `OneBasketHoldBack.lean` proves that the
check then never refuses the rule's basket.
-/

@[expose] public section

open Aeneas Aeneas.Std books.basket

namespace Merrillfront.BrokerCash.Native

/-- The sale is at a loss in US dollars: its gross proceeds are below its
commission and the cost released. -/
def UsLoss (s : Sale) : Prop :=
  s.gross.val < s.commission.val + s.cost.val

/-- The sale has a Canadian result and it is a loss: the proceeds after
commission are below zero or below one of the three costs. -/
def CaLoss (s : Sale) : Prop :=
  s.canadian = true ∧ (s.ca_negative = true ∨ s.ca_proceeds.val < s.ca_cost0.val ∨
    s.ca_proceeds.val < s.ca_cost1.val ∨ s.ca_proceeds.val < s.ca_cost2.val)

/-- A day is at most `window` days from `today`, before or after. -/
def Near (day today window : ℕ) : Prop :=
  day ≤ today + window ∧ today ≤ day + window

/-- What an accepted loss on `lot` guarantees: no purchase is of its security or
of a security the pair list relates to it; no lot acquired near today is of its security, or of a security `lot`'s security
is related to; and, when `ca` holds, no purchase and no recent lot is of its
pool. -/
def Cleared (lots : List HeldLot) (buys : List Bought) (related : List Related)
    (today window : ℕ) (lot : HeldLot) (ca : Prop) : Prop :=
  (∀ b ∈ buys, b.security.val ≠ lot.security.val) ∧
  (∀ b ∈ buys, ∀ p ∈ related, ¬ (p.a.val = lot.security.val ∧ p.b.val = b.security.val)) ∧
  (ca → ∀ b ∈ buys, b.pool.val ≠ lot.pool.val) ∧
  ∀ l ∈ lots, Near l.day.val today window →
    l.security.val ≠ lot.security.val ∧
    (∀ p ∈ related, ¬ (p.a.val = lot.security.val ∧ p.b.val = l.security.val)) ∧
    (ca → l.pool.val ≠ lot.pool.val)

private theorem exists_lt_succ {P : ℕ → Prop} {j : ℕ} :
    (∃ m, m < j + 1 ∧ P m) ↔ (∃ m, m < j ∧ P m) ∨ P j := by
  constructor
  · rintro ⟨m, hm, p⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
    · exact Or.inl ⟨m, h, p⟩
    · exact Or.inr p
  · rintro (⟨m, hm, p⟩ | p)
    · exact ⟨m, by omega, p⟩
    · exact ⟨j, by omega, p⟩

private theorem exists_idx_iff {α : Type} (l : List α) (P : α → Prop) :
    (∃ m, m < l.length ∧ ∃ t, l[m]? = some t ∧ P t) ↔ ∃ t ∈ l, P t := by
  constructor
  · rintro ⟨m, _, t, h, p⟩
    exact ⟨t, List.mem_of_getElem? h, p⟩
  · rintro ⟨t, ht, p⟩
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp ht
    exact ⟨m, (List.getElem?_eq_some_iff.mp hm).1, t, hm, p⟩

private theorem exists_idx_succ {α : Type} {l : List α} {j : ℕ} {s : α} (h : l[j]? = some s)
    (Q : α → Prop) :
    (∃ m, m < j + 1 ∧ ∃ t, l[m]? = some t ∧ Q t) ↔
      (∃ m, m < j ∧ ∃ t, l[m]? = some t ∧ Q t) ∨ Q s := by
  rw [exists_lt_succ]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨t, ht, q⟩
    rw [h] at ht
    cases ht
    exact q
  · intro q
    exact ⟨s, h, q⟩

private theorem us_loss_spec (s : Sale) : us_loss s ⦃ r => (r = true ↔ UsLoss s) ⦄ := by
  unfold us_loss UsLoss
  split
  · rename_i h
    simp only [WP.spec_ok]
    have : s.gross.val < s.commission.val := by scalar_tac
    simp only [true_iff]
    omega
  · rename_i h
    have le : s.commission.val ≤ s.gross.val := by scalar_tac
    step with U64.sub_spec le as ⟨d, hd, _⟩
    simp only [decide_eq_true_eq]
    scalar_tac

private theorem ca_loss_spec (s : Sale) : ca_loss s ⦃ r => (r = true ↔ CaLoss s) ⦄ := by
  unfold ca_loss CaLoss
  split
  · rename_i hc
    split
    · rename_i hn
      simp [hc, hn]
    · rename_i hn
      split
      · rename_i h0
        have : s.ca_proceeds.val < s.ca_cost0.val := by scalar_tac
        simp [hc, this]
      · rename_i h0
        split
        · rename_i h1
          have : s.ca_proceeds.val < s.ca_cost1.val := by scalar_tac
          simp [hc, this]
        · rename_i h1
          have n0 : ¬ s.ca_proceeds.val < s.ca_cost0.val := by scalar_tac
          have n1 : ¬ s.ca_proceeds.val < s.ca_cost1.val := by scalar_tac
          simp [hc, hn, n0, n1]
  · rename_i hc
    simp [hc]

theorem near_spec (day today window : U64) :
    near day today window ⦃ r => (r = true ↔ Near day.val today.val window.val) ⦄ := by
  unfold near Near
  split
  · rename_i h
    have le : day.val ≤ today.val := by scalar_tac
    step with U64.sub_spec le as ⟨d, hd, _⟩
    simp only [decide_eq_true_eq]
    scalar_tac
  · rename_i h
    have lt : today.val ≤ day.val := by scalar_tac
    step with U64.sub_spec lt as ⟨d, hd, _⟩
    simp only [decide_eq_true_eq]
    scalar_tac

private theorem ueq_iff {ty : UScalarTy} (a b : UScalar ty) : a = b ↔ a.val = b.val :=
  ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩

private theorem bars_purchase_spec (b : Bought) (security pool : Usize) (ca : Bool) :
    bars_purchase b security pool ca ⦃ r => (r = true ↔
      b.security.val = security.val ∨ (ca = true ∧ b.pool.val = pool.val)) ⦄ := by
  unfold bars_purchase
  split
  · rename_i h
    simp [(ueq_iff _ _).mp h]
  · rename_i h
    have h' : b.security.val ≠ security.val := fun e => h (UScalar.eq_of_val_eq e)
    split
    · rename_i hc
      simp [h', hc, ueq_iff]
    · rename_i hc
      simp [h', hc]

/-- Some purchase bars a loss on `security`, in `pool` when `ca` is set. -/
private theorem bought_bars_spec (buys : Slice Bought) (security pool : Usize) (ca : Bool) :
    bought_bars buys security pool ca ⦃ r => (r = true ↔ ∃ b ∈ buys.val,
      b.security.val = security.val ∨ (ca = true ∧ b.pool.val = pool.val)) ⦄ := by
  unfold bought_bars bought_bars_loop
  apply loop.spec_decr_nat (measure := fun (_, j) => buys.val.length - j.val)
    (inv := fun (found, j) => j.val ≤ buys.val.length ∧
      (found = true ↔ ∃ m, m < j.val ∧ ∃ s, buys.val[m]? = some s ∧
        (s.security.val = security.val ∨ (ca = true ∧ s.pool.val = pool.val))))
  · rintro ⟨found, j⟩ ⟨le, iff⟩
    simp only
    simp only [bought_bars_loop.body]
    split
    · have lt : j.val < buys.val.length := by scalar_tac
      step with Slice.index_usize_spec buys j lt as ⟨y, hy⟩
      have hy' : buys.val[j.val]? = some y := by simp [hy]
      apply WP.spec_bind (bars_purchase_spec y security pool ca)
      intro b hb
      split
      · rename_i eb
        simp only [bind_ok]
        step as ⟨k, hk⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk]
        simp only [true_iff]
        exact ⟨j.val, by omega, y, hy', hb.mp eb⟩
      · rename_i eb
        simp only [bind_ok]
        step as ⟨k, hk⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk, iff, exists_idx_succ hy']
        constructor
        · intro hf; exact Or.inl hf
        · rintro (hf | hf)
          · exact hf
          · exact absurd (hb.mpr hf) eb
    · have : j.val = buys.val.length := by scalar_tac
      rw [this] at iff
      simp only [WP.spec_ok]
      exact iff.trans (exists_idx_iff buys.val
        (fun s => s.security.val = security.val ∨ (ca = true ∧ s.pool.val = pool.val)))
  · simp

/-- Some listed pair relates `security` to `other`. -/
private theorem is_related_spec (related : Slice Related) (security other : Usize) :
    is_related related security other ⦃ r => (r = true ↔ ∃ p ∈ related.val,
      p.a.val = security.val ∧ p.b.val = other.val) ⦄ := by
  unfold is_related is_related_loop
  apply loop.spec_decr_nat (measure := fun (_, j) => related.val.length - j.val)
    (inv := fun (found, j) => j.val ≤ related.val.length ∧
      (found = true ↔ ∃ m, m < j.val ∧ ∃ s, related.val[m]? = some s ∧
        (s.a.val = security.val ∧ s.b.val = other.val)))
  · rintro ⟨found, j⟩ ⟨le, iff⟩
    simp only
    simp only [is_related_loop.body]
    split
    · have lt : j.val < related.val.length := by scalar_tac
      step with Slice.index_usize_spec related j lt as ⟨y, hy⟩
      have hy' : related.val[j.val]? = some y := by simp [hy]
      split
      · rename_i e1
        split
        · rename_i e2
          simp only [bind_ok]
          step as ⟨k, hk⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hk]
          simp only [true_iff]
          exact ⟨j.val, by omega, y, hy', by rw [e1, e2]; exact ⟨rfl, rfl⟩⟩
        · rename_i e2
          simp only [bind_ok]
          step as ⟨k, hk⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hk, iff, exists_idx_succ hy']
          constructor
          · intro hf; exact Or.inl hf
          · rintro (hf | hf)
            · exact hf
            · exact absurd (UScalar.eq_of_val_eq hf.2) e2
      · rename_i e1
        simp only [bind_ok]
        step as ⟨k, hk⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk, iff, exists_idx_succ hy']
        constructor
        · intro hf; exact Or.inl hf
        · rintro (hf | hf)
          · exact hf
          · exact absurd (UScalar.eq_of_val_eq hf.1) e1
    · have : j.val = related.val.length := by scalar_tac
      rw [this] at iff
      simp only [WP.spec_ok]
      exact iff.trans (exists_idx_iff related.val
        (fun s => s.a.val = security.val ∧ s.b.val = other.val))
  · simp

/-- The lot `l` is recent and bars a loss on `security`. -/
private theorem lot_bars_spec (l : HeldLot) (related : Slice Related) (security pool : Usize)
    (ca : Bool) (today window : U64) :
    lot_bars l related security pool ca today window ⦃ r => (r = true ↔
      Near l.day.val today.val window.val ∧ (l.security.val = security.val ∨
        (∃ p ∈ related.val, p.a.val = security.val ∧ p.b.val = l.security.val) ∨
        (ca = true ∧ l.pool.val = pool.val))) ⦄ := by
  unfold lot_bars
  apply WP.spec_bind (near_spec l.day today window)
  intro b hb
  split
  · rename_i eb
    have near := hb.mp eb
    split
    · rename_i e1
      simp [near, (ueq_iff _ _).mp e1]
    · rename_i e1
      have e1' : l.security.val ≠ security.val := fun e => e1 (UScalar.eq_of_val_eq e)
      apply WP.spec_bind (is_related_spec related security l.security)
      intro b1 hb1
      split
      · rename_i e2
        simp only [WP.spec_ok]
        simp [near, e1', hb1.mp e2]
      · rename_i e2
        have e2' : ¬ ∃ p ∈ related.val, p.a.val = security.val ∧ p.b.val = l.security.val :=
          fun h => e2 (hb1.mpr h)
        split
        · rename_i hc
          simp [near, e1', e2', hc, ueq_iff]
        · rename_i hc
          simp [near, e1', e2', hc]
  · rename_i eb
    have near : ¬ Near l.day.val today.val window.val := fun h => eb (hb.mpr h)
    simp [near]

/-- Some lot bars a loss on `security`. -/
private theorem held_bars_spec (lots : Slice HeldLot) (related : Slice Related)
    (security pool : Usize) (ca : Bool) (today window : U64) :
    held_bars lots related security pool ca today window ⦃ r => (r = true ↔
      ∃ l ∈ lots.val, Near l.day.val today.val window.val ∧ (l.security.val = security.val ∨
        (∃ p ∈ related.val, p.a.val = security.val ∧ p.b.val = l.security.val) ∨
        (ca = true ∧ l.pool.val = pool.val))) ⦄ := by
  unfold held_bars held_bars_loop
  apply loop.spec_decr_nat (measure := fun (_, j) => lots.val.length - j.val)
    (inv := fun (found, j) => j.val ≤ lots.val.length ∧
      (found = true ↔ ∃ m, m < j.val ∧ ∃ s, lots.val[m]? = some s ∧
        (Near s.day.val today.val window.val ∧ (s.security.val = security.val ∨
          (∃ p ∈ related.val, p.a.val = security.val ∧ p.b.val = s.security.val) ∨
          (ca = true ∧ s.pool.val = pool.val)))))
  · rintro ⟨found, j⟩ ⟨le, iff⟩
    simp only
    simp only [held_bars_loop.body]
    split
    · have lt : j.val < lots.val.length := by scalar_tac
      step with Slice.index_usize_spec lots j lt as ⟨y, hy⟩
      have hy' : lots.val[j.val]? = some y := by simp [hy]
      apply WP.spec_bind (lot_bars_spec y related security pool ca today window)
      intro b hb
      split
      · rename_i eb
        simp only [bind_ok]
        step as ⟨k, hk⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk]
        simp only [true_iff]
        exact ⟨j.val, by omega, y, hy', hb.mp eb⟩
      · rename_i eb
        simp only [bind_ok]
        step as ⟨k, hk⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk, iff, exists_idx_succ hy']
        constructor
        · intro hf; exact Or.inl hf
        · rintro (hf | hf)
          · exact hf
          · exact absurd (hb.mpr hf) eb
    · have : j.val = lots.val.length := by scalar_tac
      rw [this] at iff
      simp only [WP.spec_ok]
      exact iff.trans (exists_idx_iff lots.val
        (fun s => Near s.day.val today.val window.val ∧ (s.security.val = security.val ∨
          (∃ p ∈ related.val, p.a.val = security.val ∧ p.b.val = s.security.val) ∨
          (ca = true ∧ s.pool.val = pool.val))))
  · simp

/-- Some purchase is of a security that a listed pair relates to `security`. -/
private theorem bought_related_spec (buys : Slice Bought) (related : Slice Related) (security : Usize) :
    bought_related buys related security ⦃ r => (r = true ↔ ∃ b ∈ buys.val, ∃ p ∈ related.val,
      p.a.val = security.val ∧ p.b.val = b.security.val) ⦄ := by
  unfold bought_related bought_related_loop
  apply loop.spec_decr_nat (measure := fun (_, j) => buys.val.length - j.val)
    (inv := fun (found, j) => j.val ≤ buys.val.length ∧
      (found = true ↔ ∃ m, m < j.val ∧ ∃ s, buys.val[m]? = some s ∧
        ∃ p ∈ related.val, p.a.val = security.val ∧ p.b.val = s.security.val))
  · rintro ⟨found, j⟩ ⟨le, iff⟩
    simp only
    simp only [bought_related_loop.body]
    split
    · have lt : j.val < buys.val.length := by scalar_tac
      step with Slice.index_usize_spec buys j lt as ⟨y, hy⟩
      have hy' : buys.val[j.val]? = some y := by simp [hy]
      apply WP.spec_bind (is_related_spec related security y.security)
      intro b hb
      split
      · rename_i eb
        simp only [bind_ok]
        step as ⟨k, hk⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk]
        simp only [true_iff]
        exact ⟨j.val, by omega, y, hy', hb.mp eb⟩
      · rename_i eb
        simp only [bind_ok]
        step as ⟨k, hk⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk, iff, exists_idx_succ hy']
        constructor
        · intro hf; exact Or.inl hf
        · rintro (hf | hf)
          · exact hf
          · exact absurd (hb.mpr hf) eb
    · have : j.val = buys.val.length := by scalar_tac
      rw [this] at iff
      simp only [WP.spec_ok]
      exact iff.trans (exists_idx_iff buys.val
        (fun s => ∃ p ∈ related.val, p.a.val = security.val ∧ p.b.val = s.security.val))
  · simp

private theorem cleared_of {lots : List HeldLot} {buys : List Bought} {related : List Related}
    {today window : ℕ} {lot : HeldLot} {ca : Bool} {c : Prop} (hc : ca = true ↔ c)
    (n1 : ¬ ∃ b ∈ buys, b.security.val = lot.security.val ∨
      (ca = true ∧ b.pool.val = lot.pool.val))
    (n3 : ¬ ∃ b ∈ buys, ∃ p ∈ related, p.a.val = lot.security.val ∧ p.b.val = b.security.val)
    (n2 : ¬ ∃ l ∈ lots, Near l.day.val today window ∧ (l.security.val = lot.security.val ∨
      (∃ p ∈ related, p.a.val = lot.security.val ∧ p.b.val = l.security.val) ∨
      (ca = true ∧ l.pool.val = lot.pool.val))) :
    Cleared lots buys related today window lot c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb e
    exact n1 ⟨b, hb, Or.inl e⟩
  · intro b hb p hp e
    exact n3 ⟨b, hb, p, hp, e⟩
  · intro h b hb e
    exact n1 ⟨b, hb, Or.inr ⟨hc.mpr h, e⟩⟩
  · intro l hl near
    refine ⟨?_, ?_, ?_⟩
    · intro e
      exact n2 ⟨l, hl, near, Or.inl e⟩
    · intro p hp e
      exact n2 ⟨l, hl, near, Or.inr (Or.inl ⟨p, hp, e⟩)⟩
    · intro h e
      exact n2 ⟨l, hl, near, Or.inr (Or.inr ⟨hc.mpr h, e⟩)⟩

private theorem not_barred {lots : List HeldLot} {buys : List Bought} {related : List Related}
    {today window : ℕ} {lot : HeldLot} {ca : Bool} {c : Prop} (hc : ca = true ↔ c)
    (ok : Cleared lots buys related today window lot c) :
    (¬ ∃ b ∈ buys, b.security.val = lot.security.val ∨
      (ca = true ∧ b.pool.val = lot.pool.val)) ∧
    (¬ ∃ b ∈ buys, ∃ p ∈ related, p.a.val = lot.security.val ∧ p.b.val = b.security.val) ∧
    ¬ ∃ l ∈ lots, Near l.day.val today window ∧ (l.security.val = lot.security.val ∨
      (∃ p ∈ related, p.a.val = lot.security.val ∧ p.b.val = l.security.val) ∨
      (ca = true ∧ l.pool.val = lot.pool.val)) := by
  obtain ⟨o1, o2, o3, o4⟩ := ok
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb, e | ⟨h, e⟩⟩
    · exact o1 b hb e
    · exact o3 (hc.mp h) b hb e
  · rintro ⟨b, hb, p, hp, e⟩
    exact o2 b hb p hp e
  · rintro ⟨l, hl, near, e | ⟨p, hp, e⟩ | ⟨h, e⟩⟩
    · exact (o4 l hl near).1 e
    · exact (o4 l hl near).2.1 p hp e
    · exact (o4 l hl near).2.2 (hc.mp h) e

/-- **When a loss on one lot is barred**: exactly when it is not `Cleared`. -/
theorem bars_spec (lot : HeldLot) (ca : Bool) (lots : Slice HeldLot) (buys : Slice Bought)
    (related : Slice Related) (today window : U64) :
    bars lot ca lots buys related today window ⦃ r => r = true ↔
      ¬ Cleared lots.val buys.val related.val today.val window.val lot (ca = true) ⦄ := by
  unfold bars
  apply WP.spec_bind (bought_bars_spec buys lot.security lot.pool ca)
  intro b1 h1
  split
  · rename_i y
    simp only [WP.spec_ok, true_iff]
    exact fun ok => (not_barred Iff.rfl ok).1 (h1.mp y)
  rename_i n1
  apply WP.spec_bind (bought_related_spec buys related lot.security)
  intro b2 h2
  split
  · rename_i y
    simp only [WP.spec_ok, true_iff]
    exact fun ok => (not_barred Iff.rfl ok).2.1 (h2.mp y)
  rename_i n2
  refine WP.spec_mono (held_bars_spec lots related lot.security lot.pool ca today window) ?_
  intro b3 h3
  rw [h3]
  refine ⟨fun y ok => (not_barred Iff.rfl ok).2.2 y, fun no => ?_⟩
  by_contra n3
  exact no (cleared_of Iff.rfl (fun y => n1 (h1.mpr y)) (fun y => n2 (h2.mpr y)) n3)

/-- The sales, one at a time. -/
private theorem losses_loop_spec (sales : Slice Sale) (lots : Slice HeldLot)
    (buys : Slice Bought) (related : Slice Related) (today window : U64) :
    check_losses_loop sales lots buys related today window 0#usize ⦃ r =>
      r.1.val = 0 ↔ ∀ s ∈ sales.val, ∃ lot, lots.val[s.lot.val]? = some lot ∧
        (UsLoss s ∨ CaLoss s →
          Cleared lots.val buys.val related.val today.val window.val lot (CaLoss s)) ⦄ := by
  unfold check_losses_loop
  apply loop.spec_decr_nat (measure := fun i => sales.val.length - i.val)
    (inv := fun i => i.val ≤ sales.val.length ∧
      ∀ m, m < i.val → ∀ s, sales.val[m]? = some s → ∃ lot, lots.val[s.lot.val]? = some lot ∧
        (UsLoss s ∨ CaLoss s →
          Cleared lots.val buys.val related.val today.val window.val lot (CaLoss s)))
  · rintro i ⟨le, ok⟩
    simp only [check_losses_loop.body]
    split
    · have lt : i.val < sales.val.length := by scalar_tac
      step with Slice.index_usize_spec sales i lt as ⟨s, hs⟩
      have hs' : sales.val[i.val]? = some s := by simp [hs]
      split
      · rename_i outside
        simp only [WP.spec_ok]
        refine ⟨by simp, fun h => ?_⟩
        obtain ⟨_, e, _⟩ := h s (List.mem_of_getElem? hs')
        have := (List.getElem?_eq_some_iff.mp e).1
        scalar_tac
      · rename_i inside
        have inside' : s.lot.val < lots.val.length := by scalar_tac
        have hlot0 : ∃ lot, lots.val[s.lot.val]? = some lot :=
          ⟨_, List.getElem?_eq_getElem inside'⟩
        apply WP.spec_bind (ca_loss_spec s)
        intro ca hca
        apply WP.spec_bind (us_loss_spec s)
        intro us hus
        split
        · rename_i eus
          step with Slice.index_usize_spec lots s.lot inside' as ⟨lot, hlot⟩
          have hlot' : lots.val[s.lot.val]? = some lot := by simp [hlot]
          apply WP.spec_bind (bought_bars_spec buys lot.security lot.pool ca)
          intro b1 hb1
          split
          · rename_i y
            simp only [WP.spec_ok]
            refine ⟨by simp, fun h => ?_⟩
            obtain ⟨l, e, clear⟩ := h s (List.mem_of_getElem? hs')
            rw [hlot'] at e
            cases e
            exact absurd (hb1.mp y) (not_barred hca (clear (Or.inl (hus.mp eus)))).1
          · rename_i n1
            apply WP.spec_bind (bought_related_spec buys related lot.security)
            intro b4 hb4
            split
            · rename_i y
              simp only [WP.spec_ok]
              refine ⟨by simp, fun h => ?_⟩
              obtain ⟨l, e, clear⟩ := h s (List.mem_of_getElem? hs')
              rw [hlot'] at e
              cases e
              exact absurd (hb4.mp y) (not_barred hca (clear (Or.inl (hus.mp eus)))).2.1
            rename_i n4
            apply WP.spec_bind (held_bars_spec lots related lot.security lot.pool ca today window)
            intro b2 hb2
            split
            · rename_i y
              simp only [WP.spec_ok]
              refine ⟨by simp, fun h => ?_⟩
              obtain ⟨l, e, clear⟩ := h s (List.mem_of_getElem? hs')
              rw [hlot'] at e
              cases e
              exact absurd (hb2.mp y) (not_barred hca (clear (Or.inl (hus.mp eus)))).2.2
            · rename_i n2
              step as ⟨k, hk⟩
              refine ⟨by scalar_tac, ?_, by scalar_tac⟩
              intro m hm s' hs''
              rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [hk] at hm; exact hm) with h | h
              · exact ok m h s' hs''
              · subst h
                rw [hs'] at hs''
                cases hs''
                exact ⟨lot, hlot', fun _ => cleared_of hca (fun h => n1 (hb1.mpr h))
                  (fun h => n4 (hb4.mpr h)) (fun h => n2 (hb2.mpr h))⟩
        · rename_i eus
          split
          · rename_i eca
            step with Slice.index_usize_spec lots s.lot inside' as ⟨lot, hlot⟩
            have hlot' : lots.val[s.lot.val]? = some lot := by simp [hlot]
            apply WP.spec_bind (bought_bars_spec buys lot.security lot.pool ca)
            intro b1 hb1
            split
            · rename_i y
              simp only [WP.spec_ok]
              refine ⟨by simp, fun h => ?_⟩
              obtain ⟨l, e, clear⟩ := h s (List.mem_of_getElem? hs')
              rw [hlot'] at e
              cases e
              exact absurd (hb1.mp y) (not_barred hca (clear (Or.inr (hca.mp eca)))).1
            · rename_i n1
              apply WP.spec_bind (bought_related_spec buys related lot.security)
              intro b4 hb4
              split
              · rename_i y
                simp only [WP.spec_ok]
                refine ⟨by simp, fun h => ?_⟩
                obtain ⟨l, e, clear⟩ := h s (List.mem_of_getElem? hs')
                rw [hlot'] at e
                cases e
                exact absurd (hb4.mp y) (not_barred hca (clear (Or.inr (hca.mp eca)))).2.1
              rename_i n4
              apply WP.spec_bind
                (held_bars_spec lots related lot.security lot.pool ca today window)
              intro b2 hb2
              split
              · rename_i y
                simp only [WP.spec_ok]
                refine ⟨by simp, fun h => ?_⟩
                obtain ⟨l, e, clear⟩ := h s (List.mem_of_getElem? hs')
                rw [hlot'] at e
                cases e
                exact absurd (hb2.mp y) (not_barred hca (clear (Or.inr (hca.mp eca)))).2.2
              · rename_i n2
                step as ⟨k, hk⟩
                refine ⟨by scalar_tac, ?_, by scalar_tac⟩
                intro m hm s' hs''
                rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [hk] at hm; exact hm) with h | h
                · exact ok m h s' hs''
                · subst h
                  rw [hs'] at hs''
                  cases hs''
                  exact ⟨lot, hlot', fun _ => cleared_of hca (fun h => n1 (hb1.mpr h))
                    (fun h => n4 (hb4.mpr h)) (fun h => n2 (hb2.mpr h))⟩
          · rename_i eca
            step as ⟨k, hk⟩
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            intro m hm s' hs''
            rcases Nat.lt_succ_iff_lt_or_eq.mp (by rw [hk] at hm; exact hm) with h | h
            · exact ok m h s' hs''
            · subst h
              rw [hs'] at hs''
              cases hs''
              refine ⟨hlot0.choose, hlot0.choose_spec, fun h => ?_⟩
              exfalso
              rcases h with h | h
              · exact eus (hus.mpr h)
              · exact eca (hca.mpr h)
    · have : i.val = sales.val.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨fun _ s hs => ?_, fun _ => by simp⟩
      obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hs
      exact ok m (by have := (List.getElem?_eq_some_iff.mp hm).1; omega) s hm
  · exact ⟨by scalar_tac, fun m hm => by simp at hm⟩

/-- **When the loss check accepts**: exactly when every sale names a lot and every loss
among them is `Cleared`. -/
theorem check_losses_iff (sales : Slice Sale) (lots : Slice HeldLot)
    (buys : Slice Bought) (related : Slice Related) (today window : U64) :
    check_losses sales lots buys related today window ⦃ r => r.1.val = 0 ↔
      ∀ s ∈ sales.val, ∃ lot, lots.val[s.lot.val]? = some lot ∧
        (UsLoss s ∨ CaLoss s →
          Cleared lots.val buys.val related.val today.val window.val lot (CaLoss s)) ⦄ := by
  unfold check_losses
  exact losses_loop_spec sales lots buys related today window

/-- The loss check never fails. When it accepts (reason 0), for every sale `s`
that is at a loss (`UsLoss s ∨ CaLoss s`, the integer comparisons above), whose
lot is `lot`: no purchase is of the security of `lot`, and, when `s` is a Canadian
loss, none is of its pool; and every lot acquired within `window` days of
`today`, before or after, is not of that security, is not of a security that the
security of `lot` is related to, and, when `s` is a Canadian loss, is not of its
pool. -/
theorem check_losses_spec (sales : Slice Sale) (lots : Slice HeldLot)
    (buys : Slice Bought) (related : Slice Related) (today window : U64) :
    check_losses sales lots buys related today window ⦃ r => r.1.val = 0 →
      ∀ s ∈ sales.val, ∃ lot, lots.val[s.lot.val]? = some lot ∧
        (UsLoss s ∨ CaLoss s →
          (∀ b ∈ buys.val, b.security.val ≠ lot.security.val) ∧
          (∀ b ∈ buys.val, ∀ p ∈ related.val, ¬ (p.a.val = lot.security.val ∧ p.b.val = b.security.val)) ∧
          (CaLoss s → ∀ b ∈ buys.val, b.pool.val ≠ lot.pool.val) ∧
          ∀ l ∈ lots.val, Near l.day.val today.val window.val →
            l.security.val ≠ lot.security.val ∧
            (∀ p ∈ related.val, ¬ (p.a.val = lot.security.val ∧ p.b.val = l.security.val)) ∧
            (CaLoss s → l.pool.val ≠ lot.pool.val)) ⦄ := by
  exact WP.spec_mono (check_losses_iff sales lots buys related today window) fun _ h => h.mp

end Merrillfront.BrokerCash.Native
