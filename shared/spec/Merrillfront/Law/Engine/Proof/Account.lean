module

public import Merrillfront.Law.Engine.Proof.SalesAssembly
public import Merrillfront.Law.Engine.Proof.AtRate
public import Merrillfront.Law.Engine.Proof.Gifts
public import Merrillfront.Law.Engine.AccountYear

/-!
# The ledger's year in Rust is the specification's

`taxes::account::input` builds the engine's input for the owners who file
(`taxes::account::filing`). Its result means something (`InputValid`) and
reads as `AccountYear.toInput` of the ledger's year read
(`RustTaxes.accountYear`): `input_spec`. With `assess_spec`, the engine's
assessment of it is the specification's (`input_assess_spec`).

What each person carries is padded with zeros (`returns::carry_none`), which
`InputValid` asks of it; read, a list of zeros of any length is the empty list
(`carry_zeros`).
-/

@[expose] public section

open Aeneas Aeneas.Std
open Merrillfront.Law.Engine

namespace Merrillfront.Law.RustTaxes

/-! ## Reading the ledger's year -/

/-- A Rust owner, read. -/
def owner (o : taxes.account.Owner) : AccountOwner where
  born := date o.born
  died := o.died.map date
  wages := (o.wages.1.val, o.wages.2.val)
  interest := (o.interest.1.val, o.interest.2.val)
  dividends := (o.dividends.1.val, o.dividends.2.val)
  parentalEi := o.parental_ei.val
  topUp := o.top_up.val
  socialSecurity := o.social_security.val
  cpp := o.cpp.val
  oas := o.oas.val
  governmental := o.governmental.val
  usShort := o.us_short.val
  usLong := o.us_long.val
  canadaGain := o.canada_gain.val
  shortLoss := o.short_loss.val
  longLoss := o.long_loss.val
  canadaLoss := o.canada_loss.val
  withheld := o.withheld.val
  owing := o.owing.val
  sales := o.sales.val.map disposition

/-- A Rust year of the ledger with Canada's table `ct`, read. -/
def accountYear (ct : taxes.canada.Rates) (y : taxes.account.Year) : AccountYear :=
  ⟨y.year.val, y.owners.val.map owner, y.terminal.map date, y.fx.val, y.per.val, canadaRates ct⟩

variable {ct : taxes.canada.Rates}

/-! ## Two inputs with as many people -/

/-- A person among `a`, among `b` as many. -/
def castOpt {a b : ℕ} (h : a = b) (p : Option (Fin a)) : Option (Fin b) := p.map (Fin.cast h)

def castFacts {a b : ℕ} (h : a = b) (f : Facts (Fin a) Status) : Facts (Fin b) Status :=
  ⟨f.member, castOpt h f.spouse, f.status⟩

def castLegal {a b : ℕ} (h : a = b) (l : Legal (Fin a)) : Legal (Fin b) := ⟨l.taxes, castOpt h l.spouse⟩

def castClaim {a b : ℕ} (h : a = b) (c : Canada.GiftClaim (Fin a)) : Canada.GiftClaim (Fin b) :=
  ⟨castOpt h c.claimedBy, c.upTo⟩

def castPayment {a b : ℕ} (h : a = b) (q : Payment (Fin a) ℕ Item) : Payment (Fin b) ℕ Item :=
  ⟨q.person.cast h, q.date, q.account, q.amount, q.flow⟩

theorem castOpt_rfl {a : ℕ} (h : a = a) (p : Option (Fin a)) : castOpt h p = p := by cases p <;> rfl
theorem castFacts_rfl {a : ℕ} (h : a = a) (f : Facts (Fin a) Status) : castFacts h f = f := by
  cases f; simp [castFacts, castOpt_rfl]
theorem castLegal_rfl {a : ℕ} (h : a = a) (l : Legal (Fin a)) : castLegal h l = l := by
  cases l; simp [castLegal, castOpt_rfl]
theorem castClaim_rfl {a : ℕ} (h : a = a) (c : Canada.GiftClaim (Fin a)) : castClaim h c = c := by
  cases c; simp [castClaim, castOpt_rfl]
theorem castPayment_rfl {a : ℕ} (h : a = a) (q : Payment (Fin a) ℕ Item) : castPayment h q = q := by
  cases q; rfl
theorem map_castPayment_rfl {a : ℕ} (h : a = a) (l : List (Payment (Fin a) ℕ Item)) :
    l.map (castPayment h) = l := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [List.map_cons, ih, castPayment_rfl]

/-- Two inputs are one if they have as many people and say the same of each. -/
theorem input_ext {e e' : Engine.Input} (h : e.people = e'.people) (year : e.year = e'.year)
    (facts : ∀ p, castFacts h (e.facts p) = e'.facts (p.cast h))
    (born : ∀ p, e.born p = e'.born (p.cast h)) (wrapper : e.wrapper = e'.wrapper) (joint : e.joint = e'.joint)
    (jointBefore : e.jointBefore = e'.jointBefore)
    (claims : ∀ p, castClaim h (e.claims p) = e'.claims (p.cast h))
    (usView : ∀ p, castLegal h (e.usView p) = e'.usView (p.cast h))
    (canadaView : ∀ p, castLegal h (e.canadaView p) = e'.canadaView (p.cast h))
    (usShelters : e.usShelters = e'.usShelters) (canadaShelters : e.canadaShelters = e'.canadaShelters)
    (usFigures : e.usFigures = e'.usFigures) (canadaRates : e.canadaRates = e'.canadaRates)
    (paid : e.paid.map (castPayment h) = e'.paid)
    (usGains : ∀ p, e.usGains p = e'.usGains (p.cast h))
    (usCurrencyLoss : ∀ p, e.usCurrencyLoss p = e'.usCurrencyLoss (p.cast h))
    (usCurrencyGain : ∀ p, e.usCurrencyGain p = e'.usCurrencyGain (p.cast h))
    (usShortGain : ∀ p, e.usShortGain p = e'.usShortGain (p.cast h))
    (usShortLoss : ∀ p, e.usShortLoss p = e'.usShortLoss (p.cast h))
    (canadaGains : ∀ p, e.canadaGains p = e'.canadaGains (p.cast h))
    (sales : ∀ p, e.sales p = e'.sales (p.cast h)) (carried : ∀ p, e.carried p = e'.carried (p.cast h))
    (withheld : ∀ p, e.withheld p = e'.withheld (p.cast h)) : e = e' := by
  cases e
  cases e'
  dsimp only at h
  subst h
  simp only [Fin.cast_eq_self, castFacts_rfl, castClaim_rfl, castLegal_rfl,
    map_castPayment_rfl] at *
  simp only [Engine.Input.mk.injEq]
  exact ⟨year, trivial, heq_of_eq (funext facts), heq_of_eq (funext born), wrapper, joint, jointBefore,
    heq_of_eq (funext claims), heq_of_eq (funext usView), heq_of_eq (funext canadaView), usShelters,
    canadaShelters, usFigures, canadaRates, heq_of_eq paid, heq_of_eq (funext usGains),
    heq_of_eq (funext usCurrencyLoss), heq_of_eq (funext usCurrencyGain), heq_of_eq (funext usShortGain),
    heq_of_eq (funext usShortLoss), heq_of_eq (funext canadaGains), heq_of_eq (funext sales),
    heq_of_eq (funext carried), heq_of_eq (funext withheld)⟩

/-! ## Zeros carried are nothing carried -/

/-- A list of zeros of any length reads as nothing over `n` years. -/
theorem years_zeros (n k : ℕ) : years n (List.replicate k 0) = years n [] := by
  simp only [years, List.replicate_append_replicate, List.nil_append, List.take_replicate]
  congr 1
  omega

theorem years_of_zeros {n : ℕ} {l : List ℕ} (h : ∀ a ∈ l, a = 0) : years n l = years n [] := by
  rw [List.eq_replicate_iff.mpr ⟨rfl, h⟩, years_zeros]

/-- Every list a Rust carry holds is of zeros. -/
def zerosOnly (c : taxes.returns.Carry) : Prop :=
  (∀ k s, ∀ a ∈ nums (perSource id (perCategory id c.foreign k) s).left, a = 0) ∧
    (∀ a ∈ nums c.investment, a = 0) ∧ (∀ a ∈ nums c.minimum, a = 0) ∧ (∀ a ∈ nums c.gifts, a = 0)

/-- **Lists of zeros carry what empty lists do**: two Rust carries that say the
same but for their lists, which hold only zeros, whatever their lengths, read
the same. -/
theorem carry_zeros {c c' : taxes.returns.Carry} (hc : zerosOnly c) (hc' : zerosOnly c')
    (rooms : ∀ k s, (perSource id (perCategory id c.foreign k) s).room =
      (perSource id (perCategory id c'.foreign k) s).room)
    (rrsp : c.rrsp_room = c'.rrsp_room) (sponsor : c.sponsor_wages = c'.sponsor_wages)
    (owing : c.owing = c'.owing) (losses : c.us_losses = c'.us_losses)
    (canada : c.canada_losses = c'.canada_losses) : carry c = carry c' := by
  obtain ⟨f, i, m, g⟩ := hc
  obtain ⟨f', i', m', g'⟩ := hc'
  have zero_at : ∀ {l : List ℕ}, (∀ a ∈ l, a = 0) → ∀ a, l.getD a 0 = 0 := by
    intro l h a
    rw [List.getD_eq_getElem?_getD]
    cases e : l[a]? with
    | none => rfl
    | some v => exact h v (List.mem_of_getElem? e)
  simp only [carry, Carry.mk.injEq, rrsp, sponsor, owing, losses, canada]
  refine ⟨?_, funext fun a => by rw [zero_at i a, zero_at i' a], ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
  · funext k s
    have hk := rooms k s
    have l1 := years_of_zeros (n := 10) (f k s)
    have l2 := years_of_zeros (n := 10) (f' k s)
    cases k <;> cases s <;>
      simp only [perCategory, perSource, id, carried, US.Carried.mk.injEq] at hk l1 l2 ⊢ <;>
      exact ⟨l1.trans l2.symm, by rw [hk]⟩
  · simp only [forward, Forward.mk.injEq]
    exact (years_of_zeros m).trans (years_of_zeros m').symm
  · simp only [forward, Forward.mk.injEq]
    exact (years_of_zeros g).trans (years_of_zeros g').symm

/-! ## The pieces -/

@[step]
theorem half_up_spec (cents num den : U128) (npos : 0 < num.val) (pos : 0 < den.val)
    (fits : 2 * cents.val * num.val + den.val ≤ U128.max) (two : 2 * den.val ≤ U128.max) :
    taxes.currency.half_up cents num den ⦃ r => r.val = halfUp num.val den.val cents.val ⦄ := by
  unfold taxes.currency.half_up
  have h2 : 2 * cents.val * num.val ≤ U128.max := le_trans (Nat.le_add_right _ _) fits
  have h1 : 2 * cents.val ≤ U128.max := le_trans (Nat.le_mul_of_pos_right _ npos) h2
  step as ⟨a, ha⟩
  have : a.val * num.val ≤ U128.max := by rw [ha]; exact h2
  step as ⟨b, hb⟩
  have : b.val + den.val ≤ U128.max := by rw [hb, ha]; exact fits
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨r, hr⟩
  rw [hr, hc, hb, ha, hd]
  rfl

@[step]
theorem files_spec (died : Option taxes.Date) (year : U128) :
    taxes.account.files died year ⦃ b => b = (died.map date).all (year.val ≤ ·.year) ⦄ := by
  unfold taxes.account.files
  cases died <;> simp [date_year]

@[step]
theorem died_on_spec (o : taxes.account.Owner) (terminal : Option taxes.Date) :
    taxes.account.died_on o terminal ⦃ d => d = o.died.or terminal ⦄ := by
  unfold taxes.account.died_on
  cases o.died <;> simp

@[step]
theorem before_spec (died : Option taxes.Date) (year : U128) :
    taxes.account.before died year ⦃ b => b = (died.map date).any (·.year < year.val) ⦄ := by
  unfold taxes.account.before
  cases died <;> simp [date_year]

@[step]
theorem copy_sales_spec (v : alloc.vec.Vec taxes.returns.sales.Sale) :
    taxes.account.copy_sales v ⦃ r => r.val = v.val ⦄ := by
  unfold taxes.account.copy_sales taxes.account.copy_sales_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => v.length - i.val)
    (inv := fun (out, i) => i.val ≤ v.length ∧ out.val = v.val.take i.val)
  · rintro ⟨out, i⟩ ⟨le, out_eq⟩
    simp only
    unfold taxes.account.copy_sales_loop.body
    dsimp only
    split
    · have lt : i.val < v.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨a, a_eq⟩
      have room : out.val.length < Usize.max := by
        have := v.property; rw [out_eq]; simp only [alloc.vec.Vec.length] at lt; simp; omega
      step with alloc.vec.Vec.push_spec _ _ room as ⟨out1, out1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [out1_eq, out_eq, i1_eq, a_eq, List.take_succ_eq_append_getElem (by simpa using lt)]
    · have all : i.val = v.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [out_eq, all]
      simp
  · simp

/-- The engine's nothing carried, read, is nothing carried, and needs no
clamping. -/
@[step]
theorem carry_none_spec (accounts : Usize) :
    taxes.returns.carry_none accounts ⦃ c => carry c = Carry.none ∧ carryValid c ∧ zerosOnly c ⦄ := by
  unfold taxes.returns.carry_none
  step with zeros_spec 10#usize as ⟨v, v_eq⟩
  step with (show taxes.returns.carry_none_loop accounts (alloc.vec.Vec.new U128) 0#usize ⦃ r =>
      nums r = List.replicate accounts.val 0 ⦄ by
    unfold taxes.returns.carry_none_loop
    apply loop.spec_decr_nat (measure := fun (_, i) => accounts.val - i.val)
      (inv := fun (out, i) => i.val ≤ accounts.val ∧ nums out = List.replicate i.val 0)
    · rintro ⟨out, i⟩ ⟨le, out_eq⟩
      simp only
      unfold taxes.returns.carry_none_loop.body
      split
      · have lt : i.val < accounts.val := by scalar_tac
        have len : out.val.length = i.val := by simpa [nums] using congrArg List.length out_eq
        have room : out.val.length < Usize.max := by scalar_tac
        step with alloc.vec.Vec.push_spec _ _ room as ⟨out1, out1_eq⟩
        step as ⟨i1, i1_eq⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [nums_push _ _ _ out1_eq, out_eq, i1_eq, List.replicate_succ']
        rfl
      · have all : i.val = accounts.val := by scalar_tac
        simp only [WP.spec_ok]
        rw [out_eq, all]
    · simp [nums]) as ⟨inv, inv_eq⟩
  step with copy_carried_spec ⟨v, 0#u128⟩ as ⟨c, c_eq, c_len⟩
  step with zeros_spec 7#usize as ⟨m, m_eq⟩
  step with zeros_spec 5#usize as ⟨g, g_eq⟩
  have v_len : v.val.length = 10 := by simpa [nums] using congrArg List.length v_eq
  have zeros_of : ∀ {w : alloc.vec.Vec U128} {k : ℕ}, nums w = List.replicate k 0 → ∀ a ∈ nums w, a = 0 := by
    intro w k h a ha
    rw [h] at ha
    exact List.eq_of_mem_replicate ha
  have c_none : carried c = US.Carried.none := by
    rw [c_eq]
    simp only [carried, US.Carried.none, US.Carried.mk.injEq]
    rw [v_eq]
    exact ⟨years_eq List.length_replicate, rfl⟩
  have c_zero : ∀ a ∈ nums c.left, a = 0 := by
    have : years 10 (nums c.left) = years 10 (nums v) := by
      have := congrArg US.Carried.left c_eq
      simpa [carried] using this
    intro a ha
    have c_len' : (nums c.left).length = 10 := by simpa [nums, alloc.vec.Vec.length] using c_len.trans v_len
    rw [years_eq c_len', v_eq, years_eq List.length_replicate] at this
    rw [this] at ha
    exact List.eq_of_mem_replicate ha
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, zeros_of inv_eq, zeros_of m_eq, zeros_of g_eq⟩⟩
  · simp only [carry, Carry.none, Carry.mk.injEq]
    refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · funext k s; cases k <;> cases s <;> exact c_none
    · funext a
      rw [inv_eq, List.getD_eq_getElem?_getD]
      cases e : (List.replicate accounts.val 0)[a]? with
      | none => rfl
      | some w => exact List.eq_of_mem_replicate (List.mem_of_getElem? e)
    · simp only [forward, Forward.none, m_eq, Forward.mk.injEq]
      exact years_eq List.length_replicate
    · simp only [forward, Forward.none, g_eq, Forward.mk.injEq]
      exact years_eq List.length_replicate
  · intro k s; cases k <;> cases s <;> exact c_len.trans v_len
  · simpa [nums, alloc.vec.Vec.length] using congrArg List.length m_eq
  · simpa [nums, alloc.vec.Vec.length] using congrArg List.length g_eq
  · intro k s; cases k <;> cases s <;> exact c_zero

/-! ## What the ledger's figures are taken to be -/

/-- An owner's figures that enter arithmetic are at most `big`, their date of
birth is a day, and the year of their death at most `big`. -/
def ownerFits (o : taxes.account.Owner) : Prop :=
  o.wages.2.val ≤ big ∧ o.interest.2.val ≤ big ∧ o.dividends.2.val ≤ big ∧ o.canada_loss.val ≤ big ∧
    o.us_short.val.natAbs ≤ big ∧ o.us_long.val.natAbs ≤ big ∧ o.canada_gain.val.natAbs ≤ big ∧
    dateValid o.born ∧ ∀ d ∈ o.died, d.year.val ≤ big

/-- **The ledger's year is within the bounds of its arithmetic** (class (a)):
two owners at most, each within `big`; a rate of something over something,
each term at most 2⁶⁴; and Canada's table within the conversion's bound. -/
structure YearFits (ct : taxes.canada.Rates) (y : taxes.account.Year) : Prop where
  two : y.owners.length ≤ 2
  owners : ∀ o ∈ y.owners.val, ownerFits o
  fx : 0 < y.fx.val ∧ y.fx.val ≤ 2 ^ 64
  per : 0 < y.per.val ∧ y.per.val ≤ 2 ^ 64
  canada : AtFits y.fx.val ct

theorem fitsAt_big {fx c : ℕ} (hfx : fx ≤ 2 ^ 64) (hc : c ≤ big) : fitsAt fx c := by
  unfold fitsAt
  have := Nat.mul_le_mul hc hfx
  simp only [big] at this
  scalar_tac

theorem nearest_le_succ (n d : ℕ) : nearest n d ≤ n / d + 1 := by
  unfold nearest; dsimp only; split <;> omega

theorem atRate_le {fx per c : ℕ} (hfx : fx ≤ 2 ^ 64) (hc : c ≤ big) :
    Canada.atRate fx per c ≤ 2 ^ 120 + 1 := by
  unfold Canada.atRate
  have := nearest_le_succ (c * fx) per
  have : c * fx / per ≤ c * fx := Nat.div_le_self _ _
  have := Nat.mul_le_mul hc hfx
  simp only [big] at this
  omega

/-- The year's last day, in Rust. -/
def yearEndOf (y : taxes.account.Year) : taxes.Date := ⟨y.year, 12#u128, 31#u128⟩

theorem yearEnd_valid (y : taxes.account.Year) : dateValid (yearEndOf y) := by
  simp [dateValid, yearEndOf, daysIn_dec]

theorem yearEnd_read (y : taxes.account.Year) : date (yearEndOf y) = (accountYear ct y).yearEnd := by
  have v := yearEnd_valid y
  unfold date
  rw [dite_eq_left_of_eq_true (eq_true v)]
  rfl

/-! ## Who files -/

theorem files_read (y : taxes.account.Year) (o : taxes.account.Owner) :
    (accountYear ct y).files (owner o) = (o.died.map date).all (y.year.val ≤ ·.year) := rfl

@[step]
theorem filing_spec (y : taxes.account.Year) :
    taxes.account.filing y ⦃ f => (∀ i ∈ f.val, i.val < y.owners.length) ∧
      f.val.map (fun i => (y.owners.val.map owner)[i.val]?) = (accountYear ct y).filers.map some ∧
      f.length ≤ y.owners.length ⦄ := by
  unfold taxes.account.filing taxes.account.filing_loop
  apply loop.spec_decr_nat (measure := fun (_, k) => y.owners.length - k.val)
    (inv := fun (out, k) => k.val ≤ y.owners.length ∧ (∀ i ∈ out.val, i.val < k.val) ∧
      out.val.map (fun i => (y.owners.val.map owner)[i.val]?) =
        (((y.owners.val.map owner).take k.val).filter (accountYear ct y).files).map some ∧
      out.length ≤ k.val)
  · rintro ⟨out, k⟩ ⟨le, below, out_eq, len⟩
    simp only
    unfold taxes.account.filing_loop.body
    dsimp only
    split
    · have lt : k.val < y.owners.length := by scalar_tac
      have lt' : k.val < y.owners.val.length := by simpa [alloc.vec.Vec.length] using lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨o, o_eq⟩
      step as ⟨b, b_eq⟩
      have take_succ : (y.owners.val.map owner).take (k.val + 1) =
          (y.owners.val.map owner).take k.val ++ [owner o] := by
        rw [List.take_succ_eq_append_getElem (by simpa using lt')]
        simp [o_eq]
      split
      · have room : out.val.length < Usize.max := by
          have := y.owners.property; simp only [alloc.vec.Vec.length] at len lt; omega
        step with alloc.vec.Vec.push_spec _ _ room as ⟨out1, out1_eq⟩
        step as ⟨k1, k1_eq⟩
        have hf : (accountYear ct y).files (owner o) = true := by rw [files_read, ← b_eq]; assumption
        refine ⟨by omega, ?_, ?_, ?_, by omega⟩
        · intro i hi
          rw [out1_eq] at hi
          rcases List.mem_append.mp hi with h | h
          · have := below i h; omega
          · simp at h; rw [h]; omega
        · rw [out1_eq, k1_eq, take_succ, List.filter_append, List.map_append, List.map_append, out_eq]
          rw [List.map_singleton, List.getElem?_map, List.getElem?_eq_getElem lt', ← o_eq]
          simp [hf]
        · simp only [alloc.vec.Vec.length, out1_eq, List.length_append, List.length_singleton] at len ⊢; omega
      · step as ⟨k1, k1_eq⟩
        have hf : (accountYear ct y).files (owner o) = false := by
          rw [files_read, ← b_eq]; simpa using (by assumption : ¬b = true)
        refine ⟨by omega, fun i hi => by have := below i hi; omega, ?_, by omega, by omega⟩
        rw [k1_eq, take_succ, List.filter_append, List.map_append, out_eq]
        simp [hf]
    · have all : y.owners.length ≤ k.val := by scalar_tac
      simp only [WP.spec_ok]
      have take_all : (y.owners.val.map owner).take k.val = y.owners.val.map owner :=
        List.take_of_length_le (by simpa [alloc.vec.Vec.length] using all)
      refine ⟨fun i hi => by have := below i hi; omega, ?_, by omega⟩
      rw [out_eq, take_all]
      rfl
  · simp

@[step]
theorem died_last_year_spec (owners : alloc.vec.Vec taxes.account.Owner) (year : U128)
    (fits : ∀ o ∈ owners.val, ∀ d ∈ o.died, d.year.val ≤ big) :
    taxes.account.died_last_year owners year ⦃ b =>
      b = (owners.val.map owner).any (·.died.any (·.year + 1 = year.val)) ⦄ := by
  unfold taxes.account.died_last_year taxes.account.died_last_year_loop
  apply loop.spec_decr_nat (measure := fun k => owners.length - k.val)
    (inv := fun k => k.val ≤ owners.length ∧
      ((owners.val.map owner).take k.val).any (·.died.any (·.year + 1 = year.val)) = false)
  · rintro k ⟨le, none_yet⟩
    unfold taxes.account.died_last_year_loop.body
    dsimp only
    split
    · have lt : k.val < owners.length := by scalar_tac
      have lt' : k.val < owners.val.length := by simpa [alloc.vec.Vec.length] using lt
      step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨o, o_eq⟩
      have take_succ : (owners.val.map owner).take (k.val + 1) =
          (owners.val.map owner).take k.val ++ [owner o] := by
        rw [List.take_succ_eq_append_getElem (by simpa using lt')]
        simp [o_eq]
      have mem : o ∈ owners.val := by rw [o_eq]; exact List.getElem_mem _
      split
      · rename_i h
        step as ⟨k1, k1_eq⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [k1_eq, take_succ, List.any_append, none_yet]
        simp [owner, h]
      · rename_i d h
        have : d.year.val ≤ big := fits o mem d (by rw [h]; rfl)
        have : d.year.val + 1 ≤ U128.max := by simp only [big] at this; scalar_tac
        step as ⟨i1, i1_eq⟩
        split
        · rename_i same
          simp only [WP.spec_ok]
          have hd : (owner o).died.any (·.year + 1 = year.val) = true := by
            simp [owner, h, date_year]; rw [← i1_eq, same]
          symm
          rw [List.any_eq_true]
          exact ⟨owner o, List.mem_map.mpr ⟨o, mem, rfl⟩, hd⟩
        · rename_i differ
          step as ⟨k1, k1_eq⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [k1_eq, take_succ, List.any_append, none_yet]
          simp [owner, h, date_year]
          intro e; apply differ; scalar_tac
    · have all : owners.length ≤ k.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [List.take_of_length_le (by simpa [alloc.vec.Vec.length] using all)] at none_yet
      exact none_yet.symm
  · simp

/-! ## Gains and payments -/

theorem ordinary_val : taxes.account.ORDINARY.val = 0 := by unfold taxes.account.ORDINARY; rfl
theorem tfsa_val : taxes.account.TFSA.val = 2 := by unfold taxes.account.TFSA; rfl
theorem governmental_val : taxes.account.GOVERNMENTAL.val = 5 := by unfold taxes.account.GOVERNMENTAL; rfl
theorem hsa_val : taxes.account.HSA.val = 6 := by unfold taxes.account.HSA; rfl

theorem min_lt_of_big {g : I128} (h : g.val.natAbs ≤ big) : I128.min < g.val := by
  simp only [big] at h; scalar_tac

@[step]
theorem gain_at_spec (gain : I128) (num den : U128) (pos : 0 < den.val) (nb : num.val ≤ 2 ^ 64)
    (gb : gain.val.natAbs ≤ big) :
    taxes.account.gain_at gain num den ⦃ r => (r.val = if gain.val < 0 then
      -(Canada.atRate num.val den.val (-gain.val).toNat : ℤ) else Canada.atRate num.val den.val gain.val.toNat) ∧
      I128.min < r.val ⦄ := by
  unfold taxes.account.gain_at
  split
  · rename_i neg
    have low := min_lt_of_big gb
    step with loss_spec gain low as ⟨i, hi⟩
    have ib : i.val ≤ big := by rw [hi]; omega
    step with at_rate_spec i num den pos (fitsAt_big nb ib) as ⟨i1, hi1⟩
    have r_le : i1.val ≤ 2 ^ 120 + 1 := by rw [hi1]; exact atRate_le nb ib
    step with UScalar.hcast_inBounds_spec .I128 i1 (by scalar_tac) as ⟨i2, hi2⟩
    step as ⟨r, hr⟩
    refine ⟨?_, by scalar_tac⟩
    rw [ite_eq_left (by scalar_tac), hr, hi2, hi1, hi]
    simp
  · rename_i nonneg
    step as ⟨i, hi⟩
    have ib : i.val ≤ big := by rw [hi]; omega
    step with at_rate_spec i num den pos (fitsAt_big nb ib) as ⟨i1, hi1⟩
    have r_le : i1.val ≤ 2 ^ 120 + 1 := by rw [hi1]; exact atRate_le nb ib
    have h := UScalar.hcast_inBounds_spec .I128 i1 (by scalar_tac)
    simp only [lift, WP.spec_ok] at h ⊢
    rw [h, ite_eq_right (by scalar_tac), hi1, hi]
    exact ⟨rfl, by scalar_tac⟩

/-- The gains a person records, read, and what they need. -/
@[step]
theorem record_spec (gain : I128) (p : Usize) (d : taxes.Date) (hp : p.val < 3) :
    taxes.account.record gain p d ⦃ v => v.val.map realized =
      (if gain.val = 0 then [] else [⟨date d, p.val * 7, gain.val⟩]) ∧ ∀ r ∈ v.val, r.date = d ∧ r.gain = gain ⦄ := by
  unfold taxes.account.record
  split
  · rename_i nz
    step as ⟨i, hi⟩
    have : i.val + taxes.account.ORDINARY.val ≤ Usize.max := by rw [ordinary_val]; scalar_tac
    step as ⟨i1, hi1⟩
    have room : (alloc.vec.Vec.new taxes.Realized).val.length < Usize.max := by
      show 0 < Usize.max; scalar_tac
    step with alloc.vec.Vec.push_spec _ _ room as ⟨v, v_eq⟩
    have : gain.val ≠ 0 := by
      intro e; simp only [bne_iff_ne, ne_eq] at nz; apply nz; scalar_tac
    rw [v_eq, ite_eq_right this]
    simp [realized, hi1, hi, ordinary_val]
  · rename_i z
    simp only [WP.spec_ok, alloc.vec.Vec.new]
    have : gain.val = 0 := by simp at z; scalar_tac
    simp [this]

/-- What a list of Rust payments needs, among `n` people. -/
def PaidOk (n : ℕ) (paid : alloc.vec.Vec taxes.Payment) : Prop :=
  ∀ q ∈ paid.val, dateValid q.date ∧ q.person.val < n

theorem person_some {n : ℕ} (P : Fin n) (p : Usize) (hP : P.val = p.val) : person n p = some P := by
  unfold person; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext hP.symm

@[step]
theorem push_payment_spec {n : ℕ} (P : Fin n) (y : taxes.account.Year) (paid : alloc.vec.Vec taxes.Payment)
    (p place : Usize) (amount : U128) (f : taxes.Flow) (hP : P.val = p.val) (hn : n ≤ 3) (hplace : place.val < 7)
    (room : paid.length < Usize.max) :
    taxes.account.push_payment paid p (yearEndOf y) place amount f ⦃ paid1 =>
      paid1.val.filterMap (payment n) = paid.val.filterMap (payment n) ++
        (accountYear ct y).pay P amount.val place.val (flow f) ∧ (PaidOk n paid → PaidOk n paid1) ∧
      paid1.length ≤ paid.length + 1 ⦄ := by
  unfold taxes.account.push_payment
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with alloc.vec.Vec.push_spec paid _ (by scalar_tac) as ⟨paid1, paid1_eq⟩
    have nz : amount.val ≠ 0 := by scalar_tac
    refine ⟨?_, ?_, by simp only [alloc.vec.Vec.length, paid1_eq, List.length_append]; simp⟩
    · rw [paid1_eq, List.filterMap_append]
      simp only [AccountYear.pay, ite_eq_right nz, List.filterMap_cons, List.filterMap_nil, payment,
        person_some P p hP, Option.map_some, yearEnd_read (ct := ct), hi1, hi, hP]
    · intro ok q hq
      rw [paid1_eq] at hq
      rcases List.mem_append.mp hq with h | h
      · exact ok q h
      · simp only [List.mem_singleton] at h
        subst h
        exact ⟨yearEnd_valid y, by simp only; omega⟩
  · simp only [WP.spec_ok]
    have z : amount.val = 0 := by scalar_tac
    simp [AccountYear.pay, z]

@[step]
theorem push_income_spec {n : ℕ} (P : Fin n) (y : taxes.account.Year) (paid : alloc.vec.Vec taxes.Payment)
    (p : Usize) (i : taxes.Item) (us ca : U128) (hP : P.val = p.val) (hn : n ≤ 3)
    (room : paid.length + 3 < Usize.max) :
    taxes.account.push_income paid p (yearEndOf y) i us ca ⦃ paid1 =>
      paid1.val.filterMap (payment n) = paid.val.filterMap (payment n) ++
        (accountYear ct y).income P (item i) us.val ca.val ∧ (PaidOk n paid → PaidOk n paid1) ∧
      paid1.length ≤ paid.length + 3 ⦄ := by
  unfold taxes.account.push_income
  step as ⟨both, hb⟩
  step with push_payment_spec P y paid p _ both _ hP hn (by rw [ordinary_val]; omega) (by omega)
    as ⟨paid1, e1, ok1, l1⟩
  step as ⟨i1, hi1⟩
  step with push_payment_spec P y paid1 p _ i1 _ hP hn (by rw [tfsa_val]; omega) (by omega)
    as ⟨paid2, e2, ok2, l2⟩
  step as ⟨i2, hi2⟩
  step with push_payment_spec P y paid2 p _ i2 _ hP hn (by rw [hsa_val]; omega) (by omega)
    as ⟨paid3, e3, ok3, l3⟩
  refine ⟨?_, fun ok => ok3 (ok2 (ok1 ok)), by omega⟩
  rw [e3, e2, e1, hi2, hi1, hb]
  simp only [AccountYear.income, ordinary_val, tfsa_val, hsa_val, List.append_assoc]
  rfl

@[step]
theorem pay_spec {n : ℕ} (P : Fin n) (y : taxes.account.Year) (paid : alloc.vec.Vec taxes.Payment)
    (o : taxes.account.Owner) (p : Usize) (hP : P.val = p.val) (hn : n ≤ 3) (per : 0 < y.per.val)
    (fx : y.fx.val ≤ 2 ^ 64) (fits : ownerFits o) (room : paid.length + 15 < Usize.max) :
    taxes.account.pay paid y o p (yearEndOf y) ⦃ paid1 =>
      paid1.val.filterMap (payment n) = paid.val.filterMap (payment n) ++ (accountYear ct y).payments P (owner o) ∧
      (PaidOk n paid → PaidOk n paid1) ∧ paid1.length ≤ paid.length + 15 ⦄ := by
  obtain ⟨w, i, d, -⟩ := fits
  unfold taxes.account.pay
  rw [show o.interest = (o.interest.1, o.interest.2) from rfl,
    show o.dividends = (o.dividends.1, o.dividends.2) from rfl, show o.wages = (o.wages.1, o.wages.2) from rfl]
  step with at_rate_spec o.interest.2 y.fx y.per per (fitsAt_big fx i) as ⟨ri, hri⟩
  step with push_income_spec P y paid p _ o.interest.1 ri hP hn (by omega) as ⟨paid1, e1, ok1, l1⟩
  step with at_rate_spec o.dividends.2 y.fx y.per per (fitsAt_big fx d) as ⟨rd, hrd⟩
  step with push_income_spec P y paid1 p _ o.dividends.1 rd hP hn (by omega) as ⟨paid2, e2, ok2, l2⟩
  step with at_rate_spec o.wages.2 y.fx y.per per (fitsAt_big fx w) as ⟨rw', hrw⟩
  step with push_income_spec P y paid2 p _ o.wages.1 rw' hP hn (by omega) as ⟨paid3, e3, ok3, l3⟩
  step with push_payment_spec P y paid3 p _ o.parental_ei _ hP hn (by rw [ordinary_val]; omega) (by omega)
    as ⟨paid4, e4, ok4, l4⟩
  step with push_payment_spec P y paid4 p _ o.top_up _ hP hn (by rw [ordinary_val]; omega) (by omega)
    as ⟨paid5, e5, ok5, l5⟩
  step with push_payment_spec P y paid5 p _ o.social_security _ hP hn (by rw [ordinary_val]; omega) (by omega)
    as ⟨paid6, e6, ok6, l6⟩
  step with push_payment_spec P y paid6 p _ o.cpp _ hP hn (by rw [ordinary_val]; omega) (by omega)
    as ⟨paid7, e7, ok7, l7⟩
  step with push_payment_spec P y paid7 p _ o.oas _ hP hn (by rw [ordinary_val]; omega) (by omega)
    as ⟨paid8, e8, ok8, l8⟩
  step with push_payment_spec P y paid8 p _ o.governmental _ hP hn (by rw [governmental_val]; omega) (by omega)
    as ⟨paid9, e9, ok9, l9⟩
  refine ⟨?_, fun ok => ok9 (ok8 (ok7 (ok6 (ok5 (ok4 (ok3 (ok2 (ok1 ok)))))))), by omega⟩
  rw [e9, e8, e7, e6, e5, e4, e3, e2, e1, hri, hrd, hrw]
  simp only [AccountYear.payments, ordinary_val, governmental_val, List.append_assoc, owner]
  rfl

/-! ## A person -/

/-- What the `p`th filer of `n`, owner `o`, whose spouse would be owner `other`,
is to the engine in Rust, read, and what it needs. -/
structure Means (ct : taxes.canada.Rates) (y : taxes.account.Year) {n : ℕ} (P : Fin n) (o other : AccountOwner)
    (r : taxes.returns.Person) : Prop where
  facts : facts n r.facts = ⟨((accountYear ct y).diedOn o).all (y.year.val < ·.year),
    (accountYear ct y).spouse P o other, { usCitizen := true, residentInCanada := true, electsOutOfRollover := false }⟩
  usView : legal n r.us_view = ⟨true, (accountYear ct y).spouse P o other⟩
  canadaView : legal n r.canada_view = ⟨true, (accountYear ct y).spouse P o other⟩
  claim : r.claim = ⟨none, none⟩
  born : date r.born = o.born
  usGains : r.us_gains.val.map realized = (accountYear ct y).record o.usLong P
  canadaGains : r.canada_gains.val.map realized = (accountYear ct y).record ((accountYear ct y).gainAt o.canadaGain) P
  shortGain : r.us_short_gain.val = o.usShort.toNat
  shortLoss : r.us_short_loss.val = (-o.usShort).toNat
  currencyGain : r.us_currency_gain.val = 0
  currencyLoss : r.us_currency_loss.val = 0
  carried : carry r.carried = (accountYear ct y).carried o
  withheld : r.withheld.val = o.withheld
  bornValid : dateValid r.born
  spouses : (∀ q, r.facts.spouse = some q → q.val < n) ∧ r.us_view.spouse = r.facts.spouse ∧
    r.canada_view.spouse = r.facts.spouse
  gains : ∀ g ∈ r.us_gains.val ++ r.canada_gains.val, dateValid g.date ∧ I128.min < g.gain.val
  carryValid : carryValid r.carried

theorem diedOn_read (y : taxes.account.Year) (o : taxes.account.Owner) :
    (accountYear ct y).diedOn (owner o) = (o.died.or y.terminal).map date := by
  simp only [AccountYear.diedOn, owner, accountYear]
  cases o.died <;> rfl

@[step]
theorem person_spec (y : taxes.account.Year) (o other : taxes.account.Owner) (p n : Usize) {N : ℕ} (P : Fin N)
    (hP : P.val = p.val) (hN : N = n.val) (hn : n.val ≤ 2) (fits : ownerFits o) (fx : 0 < y.fx.val ∧ y.fx.val ≤ 2 ^ 64)
    (per : 0 < y.per.val ∧ y.per.val ≤ 2 ^ 64) :
    taxes.account.person y o other p n (yearEndOf y) ⦃ r => Means ct y P (owner o) (owner other) r ⦄ := by
  obtain ⟨-, -, -, cl, us, ul, cg, bv, -⟩ := fits
  have lt : p.val < n.val := by omega
  unfold taxes.account.person
  step as ⟨died, died_eq⟩
  let Y := accountYear ct y
  apply WP.spec_bind (Pₘ := fun s => s.bind (person N) = Y.spouse P (owner o) (owner other) ∧
    ∀ q, s = some q → q.val < N)
  · have read : ∀ d : Option taxes.Date, (d.map date).any (·.year < y.year.val) = Y.before (d.map date) :=
      fun _ => rfl
    split
    · rename_i two
      have two' : n.val = 2 := by scalar_tac
      step as ⟨d1, d1_eq⟩
      step as ⟨b, b_eq⟩
      split
      · rename_i hb
        simp only [WP.spec_ok, Option.bind_none, reduceCtorEq, false_imp_iff, implies_true, and_true]
        simp only [AccountYear.spouse]
        rw [dite_eq_right]
        rintro ⟨-, h, -⟩
        rw [diedOn_read, ← d1_eq, ← read, ← b_eq, hb] at h
        exact absurd h (by decide)
      · rename_i hb
        step as ⟨b1, b1_eq⟩
        split
        · rename_i hb1
          simp only [WP.spec_ok, Option.bind_none, reduceCtorEq, false_imp_iff, implies_true, and_true]
          simp only [AccountYear.spouse]
          rw [dite_eq_right]
          rintro ⟨-, -, h⟩
          rw [diedOn_read, ← died_eq, ← read, ← b1_eq, hb1] at h
          exact absurd h (by decide)
        · rename_i hb1
          step as ⟨i, i_eq⟩
          simp only [Option.bind_some, Option.some.injEq, forall_eq']
          refine ⟨?_, by omega⟩
          have c : N = 2 ∧ (!Y.before (Y.diedOn (owner other))) = true ∧ (!Y.before (Y.diedOn (owner o))) = true := by
            refine ⟨by omega, ?_, ?_⟩
            · rw [diedOn_read, ← d1_eq, ← read, ← b_eq]; simpa using hb
            · rw [diedOn_read, ← died_eq, ← read, ← b1_eq]; simpa using hb1
          simp only [AccountYear.spouse]
          rw [dite_eq_left_of_eq_true (eq_true c)]
          rw [person_some ⟨1 - P.val, by omega⟩ i (by simp only; omega)]
    · rename_i two
      simp only [WP.spec_ok, Option.bind_none, reduceCtorEq, false_imp_iff, implies_true, and_true]
      simp only [AccountYear.spouse]
      rw [dite_eq_right]
      rintro ⟨h, -⟩
      apply two
      scalar_tac
  rintro s ⟨s_eq, s_lt⟩
  apply WP.spec_bind (Pₘ := fun m => m = (Y.diedOn (owner o)).all (y.year.val < ·.year))
  · rw [diedOn_read, ← died_eq]
    cases died with
    | none => simp
    | some d => simp [date_year]
  rintro m m_eq
  step as ⟨i, i_eq⟩
  step as ⟨carried, c_eq, c_valid, _⟩
  have : 2 * o.canada_loss.val * y.fx.val + y.per.val ≤ U128.max := by
    have := Nat.mul_le_mul cl fx.2
    rw [Nat.mul_assoc]
    simp only [big] at this; scalar_tac
  step with half_up_spec o.canada_loss y.fx y.per fx.1 per.1 this (by scalar_tac) as ⟨i1, i1_eq⟩
  step with record_spec o.us_long p (yearEndOf y) (by omega) as ⟨v, v_eq, v_ok⟩
  step as ⟨i2, i2_eq⟩
  step with UScalar.cast_inBounds_spec .U64 i2 (by rw [i2_eq]; simp only [big] at us; scalar_tac) as ⟨i3, i3_eq⟩
  step with loss_spec o.us_short (min_lt_of_big us) as ⟨i4, i4_eq⟩
  step with UScalar.cast_inBounds_spec .U64 i4 (by rw [i4_eq]; simp only [big] at us; scalar_tac) as ⟨i5, i5_eq⟩
  step with gain_at_spec o.canada_gain y.fx y.per per.1 fx.2 cg as ⟨i6, i6_eq, i6_min⟩
  step with record_spec i6 p (yearEndOf y) (by omega) as ⟨v1, v1_eq, v1_ok⟩
  have spouse_read : s.bind (person N) = Y.spouse P (owner o) (owner other) := s_eq
  have rd : ∀ (g : ℤ) (gv : I128) (w : alloc.vec.Vec taxes.Realized), gv.val = g →
      w.val.map realized = (if gv.val = 0 then [] else [⟨date (yearEndOf y), p.val * 7, gv.val⟩]) →
      w.val.map realized = Y.record g P := by
    intro g gv w e hw
    rw [hw, e, yearEnd_read (ct := ct), hP]
    rfl
  refine ⟨?_, ?_, ?_, rfl, rfl, rd _ _ _ rfl v_eq, rd _ _ _ ?_ v1_eq, i3_eq.trans i2_eq, i5_eq.trans i4_eq,
    rfl, rfl, ?_, rfl, bv, ⟨s_lt, rfl, rfl⟩, ?_, c_valid⟩
  · simp only [facts, m_eq, spouse_read]; rfl
  · simp only [legal, spouse_read]; rfl
  · simp only [legal, spouse_read]; rfl
  · rw [i6_eq]; rfl
  · have h := c_eq
    simp only [carry, Carry.none, Carry.mk.injEq] at h
    obtain ⟨f, inv, mn, rr, sw, -, -, -, g⟩ := h
    simp only [carry, AccountYear.carried, Carry.none, Carry.mk.injEq, losses, owner, i1_eq]
    exact ⟨f, inv, mn, rr, sw, trivial, trivial, rfl, g⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨d, e⟩ := v_ok g h; rw [d, e]; exact ⟨yearEnd_valid y, min_lt_of_big ul⟩
    · obtain ⟨d, e⟩ := v1_ok g h; rw [d, e]; exact ⟨yearEnd_valid y, i6_min⟩

/-! ## The input -/

theorem wrappers_read : taxes.account.WRAPPERS.val.map wrapper = accounts := by
  unfold taxes.account.WRAPPERS; rfl

theorem wrappers_loop_spec (w : alloc.vec.Vec taxes.Wrapper) (room : w.length + 7 < Usize.max) :
    taxes.account.input_loop0_loop0 w 0#usize ⦃ w1 => w1.val = w.val ++ taxes.account.WRAPPERS.val ⦄ := by
  unfold taxes.account.input_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (_, i) => 7 - i.val)
    (inv := fun (out, i) => i.val ≤ 7 ∧ out.val = w.val ++ taxes.account.WRAPPERS.val.take i.val)
  · rintro ⟨out, i⟩ ⟨le, out_eq⟩
    simp only
    unfold taxes.account.input_loop0_loop0.body
    split
    · have lt : i.val < 7 := by scalar_tac
      have wl : i.val < taxes.account.WRAPPERS.length := by
        have := taxes.account.WRAPPERS.property; simp only [Array.length]; scalar_tac
      step with Array.index_usize_spec _ _ wl as ⟨x, x_eq⟩
      have room' : out.val.length < Usize.max := by
        rw [out_eq]; simp only [alloc.vec.Vec.length] at room; simp; omega
      step with alloc.vec.Vec.push_spec _ _ room' as ⟨out1, out1_eq⟩
      step as ⟨i1, i1_eq⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [out1_eq, out_eq, i1_eq, x_eq, List.append_assoc,
        List.take_succ_eq_append_getElem (by simpa using lt)]
    · have all : i.val = 7 := by scalar_tac
      simp only [WP.spec_ok]
      rw [out_eq, all, List.take_of_length_le (by simp)]
  · simp

theorem year_eta (y : taxes.account.Year) :
    taxes.account.Year.mk y.year y.owners y.terminal y.fx y.per = y := rfl

theorem yearEnd_eta (y : taxes.account.Year) : taxes.Date.mk y.year 12#u128 31#u128 = yearEndOf y := rfl

theorem owner_at {y : taxes.account.Year} {f : alloc.vec.Vec Usize}
    (hf : f.val.map (fun i => (y.owners.val.map owner)[i.val]?) = (accountYear ct y).filers.map some)
    (j : ℕ) (hj : j < f.val.length) (i : Usize) (i_eq : i = f.val[j]) (hi : i.val < y.owners.val.length)
    (hj' : j < (accountYear ct y).filers.length) :
    owner y.owners.val[i.val] = (accountYear ct y).filers[j] := by
  subst i_eq
  have := congrArg (·[j]?) hf
  simpa [List.getElem?_map, hj, hi, hj'] using this

/-- The `j`th filer, and the one who would be their spouse. -/
abbrev filer (ct : taxes.canada.Rates) (y : taxes.account.Year) (j : ℕ) (hj : j < (accountYear ct y).filers.length) : AccountOwner :=
  (accountYear ct y).filers[j]

abbrev partner (ct : taxes.canada.Rates) (y : taxes.account.Year) (j : ℕ) (hj : j < (accountYear ct y).filers.length) : AccountOwner :=
  (accountYear ct y).filers[(accountYear ct y).filers.length - 1 - j]'(by omega)

/-- The people the loop has made, read. -/
def Made (ct : taxes.canada.Rates) (y : taxes.account.Year) (k : ℕ) (people : alloc.vec.Vec taxes.returns.Person)
    (wrappers : alloc.vec.Vec taxes.Wrapper) (paid : alloc.vec.Vec taxes.Payment)
    (sales : alloc.vec.Vec (alloc.vec.Vec taxes.returns.sales.Sale)) : Prop :=
  k ≤ (accountYear ct y).filers.length ∧ people.val.length = k ∧
    (∀ j (hj : j < (accountYear ct y).filers.length) (hp : j < people.val.length),
      Means ct y (⟨j, hj⟩ : Fin (accountYear ct y).filers.length) (filer ct y j hj) (partner ct y j hj) people.val[j]) ∧
    wrappers.val.map wrapper = (List.replicate k accounts).flatten ∧
    paid.val.filterMap (payment (accountYear ct y).filers.length) =
      ((List.finRange (accountYear ct y).filers.length).take k).flatMap (fun P => (accountYear ct y).payments P (accountYear ct y).filers[P]) ∧
    PaidOk (accountYear ct y).filers.length paid ∧ paid.length ≤ 15 * k ∧
    sales.val.map (fun v => v.val.map disposition) = ((accountYear ct y).filers.take k).map (·.sales)

theorem input_loop_spec (y : taxes.account.Year) (f : alloc.vec.Vec Usize) (yf : YearFits ct y)
    (below : ∀ i ∈ f.val, i.val < y.owners.length)
    (hf : f.val.map (fun i => (y.owners.val.map owner)[i.val]?) = (accountYear ct y).filers.map some) :
    taxes.account.input_loop0 y.year y.owners y.terminal y.fx y.per f y.year (alloc.vec.Vec.len f)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
      ⦃ r => Made ct y (accountYear ct y).filers.length r.1 r.2.1 r.2.2.1 r.2.2.2 ⦄ := by
  have flen : f.val.length = (accountYear ct y).filers.length := by simpa using congrArg List.length hf
  have two : (accountYear ct y).filers.length ≤ 2 := by
    have := List.length_filter_le (accountYear ct y).files (accountYear ct y).owners
    simp only [AccountYear.filers] at this ⊢
    have := yf.two; simp only [accountYear, List.length_map, alloc.vec.Vec.length] at *; omega
  unfold taxes.account.input_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, p) => f.length - p.val)
    (inv := fun (people, wrappers, paid, sales, p) => Made ct y p.val people wrappers paid sales)
  · rintro ⟨people, wrappers, paid, sales, p⟩ ⟨le, plen, means, wr, pd, pok, plen', sl⟩
    simp only
    unfold taxes.account.input_loop0.body
    split
    · rename_i lt
      have lt' : p.val < f.val.length := by scalar_tac
      have ltN : p.val < (accountYear ct y).filers.length := by omega
      step with alloc.vec.Vec.index_usize_spec _ _ lt' as ⟨i4, i4_eq⟩
      have i4_lt : i4.val < y.owners.val.length := by
        have := below i4 (by rw [i4_eq]; exact List.getElem_mem _); simpa [alloc.vec.Vec.length] using this
      step with alloc.vec.Vec.index_usize_spec _ _ i4_lt as ⟨o1, o1_eq⟩
      step as ⟨i5, i5_eq⟩
      step as ⟨i6, i6_eq⟩
      have i6_lt : i6.val < f.val.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec _ _ i6_lt as ⟨i7, i7_eq⟩
      have i7_lt : i7.val < y.owners.val.length := by
        have := below i7 (by rw [i7_eq]; exact List.getElem_mem _); simpa [alloc.vec.Vec.length] using this
      step with alloc.vec.Vec.index_usize_spec _ _ i7_lt as ⟨other, other_eq⟩
      have o1_read : owner o1 = filer ct y p.val ltN := by
        rw [o1_eq]; exact owner_at hf _ lt' i4 i4_eq i4_lt ltN
      have other_read : owner other = partner ct y p.val ltN := by
        rw [other_eq]
        have e : i6.val = (accountYear ct y).filers.length - 1 - p.val := by scalar_tac
        simp only [partner]
        rw [owner_at hf _ i6_lt i7 i7_eq i7_lt (by omega)]
        simp only [e]
      have o1_mem : o1 ∈ y.owners.val := by rw [o1_eq]; exact List.getElem_mem _
      have fits := yf.owners o1 o1_mem
      have nlen : (alloc.vec.Vec.len f).val = (accountYear ct y).filers.length := by
        simp only [alloc.vec.Vec.len_val]; exact flen
      simp only [year_eta, yearEnd_eta]
      step with person_spec y o1 other p (alloc.vec.Vec.len f) (⟨p.val, ltN⟩ : Fin (accountYear ct y).filers.length)
        rfl nlen.symm (by omega) fits yf.fx yf.per as ⟨p1, p1_means⟩
      have room : people.val.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec _ _ room as ⟨people1, people1_eq⟩
      have wlen : wrappers.length = 7 * p.val := by
        have := congrArg List.length wr
        simp only [List.length_map, List.length_flatten, List.map_replicate, List.sum_replicate] at this
        simp only [alloc.vec.Vec.length, this, accounts]; simp; ring
      step with wrappers_loop_spec wrappers (by scalar_tac) as ⟨wrappers1, w1_eq⟩
      step with pay_spec (ct := ct) (⟨p.val, ltN⟩ : Fin (accountYear ct y).filers.length) y paid o1 p rfl (by omega) yf.per.1
        yf.fx.2 fits (by scalar_tac) as ⟨paid1, e1, ok1, l1⟩
      step as ⟨v1, v1_eq⟩
      have room' : sales.val.length < Usize.max := by
        have := congrArg List.length sl; simp at this; scalar_tac
      step with alloc.vec.Vec.push_spec _ _ room' as ⟨sales1, sales1_eq⟩
      step as ⟨p2, p2_eq⟩
      have l2 : paid1.length ≤ 15 * p2.val := by rw [p2_eq]; omega
      refine ⟨⟨by omega, by simp [people1_eq, plen, p2_eq], ?_, ?_, ?_, ok1 pok, l2, ?_⟩, ?_⟩
      · intro j hj hp
        have hp' : j < people.val.length + 1 := by simpa [people1_eq] using hp
        simp only [people1_eq]
        by_cases hjp : j < people.val.length
        · simp only [List.getElem_append_left hjp]; exact means j hj hjp
        · have : j = p.val := by omega
          subst this
          simp only [List.getElem_append_right (Nat.le_of_not_lt hjp), plen, Nat.sub_self,
            List.getElem_cons_zero]
          rw [← o1_read, ← other_read]
          exact p1_means
      · rw [w1_eq, List.map_append, wr, wrappers_read, p2_eq, List.replicate_succ', List.flatten_append]
        simp
      · rw [e1, pd, p2_eq, List.take_succ_eq_append_getElem (by simpa using ltN), List.flatMap_append, o1_read]
        simp
      · rw [sales1_eq, List.map_append, sl, p2_eq, List.take_succ_eq_append_getElem ltN, List.map_append]
        simp only [List.map_cons, List.map_nil, v1_eq]
        rw [show o1.sales.val.map disposition = (owner o1).sales from rfl, o1_read]
      · have : f.length = f.val.length := rfl
        rw [this, p2_eq]; omega
    · have all : p.val = (accountYear ct y).filers.length := by scalar_tac
      simp only [WP.spec_ok]
      show Made ct y _ people wrappers paid sales
      rw [← all]
      exact ⟨le, plen, means, wr, pd, pok, plen', sl⟩
  · dsimp only
    simp only [Made]
    refine ⟨by simp, rfl, fun j _ hp => by simp at hp, rfl, by simp, fun q hq => by simp at hq, by simp, by simp⟩

theorem facts_cast {a b : ℕ} (h : a = b) (f : taxes.Facts) : castFacts h (facts a f) = facts b f := by
  subst h; exact castFacts_rfl _ _

theorem legal_cast {a b : ℕ} (h : a = b) (l : taxes.Legal) : castLegal h (legal a l) = legal b l := by
  subst h; exact castLegal_rfl _ _

theorem claim_cast {a b : ℕ} (h : a = b) (c : taxes.returns.GiftClaim) :
    castClaim h (giftClaim a c) = giftClaim b c := by
  subst h; exact castClaim_rfl _ _

theorem paid_cast {a b : ℕ} (h : a = b) (l : List taxes.Payment) :
    (l.filterMap (payment a)).map (castPayment h) = l.filterMap (payment b) := by
  subst h; exact map_castPayment_rfl _ _

theorem us_shelters_read : shelters taxes.account.US_SHELTERS = usShelters := by
  funext w; unfold taxes.account.US_SHELTERS; cases w <;> rfl

theorem canada_shelters_read : shelters taxes.account.CANADA_SHELTERS = canadaShelters := by
  funext w; unfold taxes.account.CANADA_SHELTERS; cases w <;> rfl

/-- **The ledger's year in Rust is the specification's**: the engine's input
`taxes::account::input` builds for the owners who file means something, and
reads as `AccountYear.toInput`. -/
@[step]
theorem input_spec (y : taxes.account.Year) (f : alloc.vec.Vec Usize) (us : taxes.us.Figures) (yf : YearFits ct y)
    (fok : figuresOk us) (cok : canadaRatesOk ct) (below : ∀ i ∈ f.val, i.val < y.owners.length)
    (hf : f.val.map (fun i => (y.owners.val.map owner)[i.val]?) = (accountYear ct y).filers.map some) :
    taxes.account.input y f us ct ⦃ x => InputValid x ∧ input x = (accountYear ct y).toInput (figures us) ⦄ := by
  have flen : f.val.length = (accountYear ct y).filers.length := by simpa using congrArg List.length hf
  unfold taxes.account.input
  apply WP.spec_bind (input_loop_spec y f yf below hf)
  rintro ⟨people, ws, paid, sales⟩ ⟨-, plen, means, wr, pd, pok, -, sl⟩
  dsimp only at plen means wr pd pok sl
  simp only [List.take_length] at sl
  have two : (f.len = 2#usize) ↔ (accountYear ct y).filers.length = 2 := by
    constructor <;> intro h
    · have := congrArg UScalar.val h; simp only [alloc.vec.Vec.len_val] at this; scalar_tac
    · apply UScalar.eq_of_val_eq; simp only [alloc.vec.Vec.len_val]; scalar_tac
  apply WP.spec_bind (Pₘ := fun b => b = (decide ((accountYear ct y).filers.length = 2) || (accountYear ct y).owners.any (·.died.any (·.year + 1 = y.year.val))))
  · split
    · rename_i h; simp only [WP.spec_ok]; simp [two.mp h]
    · rename_i h
      step with died_last_year_spec y.owners y.year (fun o m => (yf.owners o m).2.2.2.2.2.2.2.2) as ⟨b, b_eq⟩
      rw [b_eq, show decide ((accountYear ct y).filers.length = 2) = false from decide_eq_false (fun e => h (two.mpr e)),
        Bool.false_or]
      rfl
  rintro b b_eq
  step with canada_at_spec ct y.fx y.per yf.fx.1 yf.per.1 yf.canada as ⟨r, r_eq, r_ok⟩
  have M : ∀ j (hj : j < people.val.length), Means ct y (⟨j, by omega⟩ : Fin (accountYear ct y).filers.length) (filer ct y j (by omega))
      (partner ct y j (by omega)) people.val[j] := fun j hj => means j (by omega) hj
  have mem : ∀ q ∈ people.val, ∃ j, ∃ hj : j < people.val.length, people.val[j] = q :=
    fun q hq => List.mem_iff_getElem.mp hq
  refine ⟨⟨fok, r_ok cok, trivial, ?_, fun q hq => (pok q hq).1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro q hq; obtain ⟨j, hj, rfl⟩ := mem q hq; exact (M j hj).bornValid
  · intro q hq; have := (pok q hq).2; simp only [alloc.vec.Vec.length]; omega
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := mem q hq
    obtain ⟨lt, us_eq, ca_eq⟩ := (M j hj).spouses
    have lt' : ∀ s, people.val[j].facts.spouse = some s → s.val < people.length := by
      intro s hs; have := lt s hs; simp only [alloc.vec.Vec.length]; omega
    exact ⟨lt', by rw [us_eq]; exact lt', by rw [ca_eq]; exact lt'⟩
  · intro q hq; obtain ⟨j, hj, rfl⟩ := mem q hq; exact (M j hj).gains
  · intro q hq; obtain ⟨j, hj, rfl⟩ := mem q hq; exact (M j hj).carryValid
  · intro q hq; obtain ⟨j, hj, rfl⟩ := mem q hq; intro c hc; rw [(M j hj).claim] at hc; cases hc
  have h : people.length = (accountYear ct y).filers.length := plen
  apply input_ext (e' := (accountYear ct y).toInput (figures us)) h
  · rfl
  · intro p; exact (facts_cast h _).trans (M p.val p.isLt).facts
  · intro p; exact (M p.val p.isLt).born
  · funext a; simp only [input, wrappers, wr, AccountYear.toInput]
  · simp only [input, AccountYear.toInput]; exact decide_eq_decide.mpr two
  · simp only [input, AccountYear.toInput, b_eq]; rfl
  · intro p
    have cl := (M p.val p.isLt).claim
    exact (claim_cast h _).trans (congrArg (giftClaim (accountYear ct y).filers.length) cl)
  · intro p; exact (legal_cast h _).trans (M p.val p.isLt).usView
  · intro p; exact (legal_cast h _).trans (M p.val p.isLt).canadaView
  · exact us_shelters_read
  · exact canada_shelters_read
  · rfl
  · simp only [input, AccountYear.toInput, r_eq]; rfl
  · exact (paid_cast h _).trans (by rw [pd, List.take_of_length_le (by simp)]; rfl)
  · intro p; exact (M p.val p.isLt).usGains
  · intro p; exact (M p.val p.isLt).currencyLoss
  · intro p; exact (M p.val p.isLt).currencyGain
  · intro p; exact (M p.val p.isLt).shortGain
  · intro p; exact (M p.val p.isLt).shortLoss
  · intro p; exact (M p.val p.isLt).canadaGains
  · intro p
    simp only [input, AccountYear.toInput]
    have hs := congrArg (·[p.val]?) sl
    simp only [List.getElem?_map] at hs
    have hp : p.val < (accountYear ct y).filers.length := (Fin.cast h p).isLt
    rw [hs, List.getElem?_eq_getElem hp]; rfl
  · intro p; exact (M p.val p.isLt).carried
  · intro p; exact (M p.val p.isLt).withheld

/-- **The filers' input** of the ledger's year: `filing` then `input`. -/
theorem filing_input_spec (y : taxes.account.Year) (us : taxes.us.Figures) (yf : YearFits ct y) (fok : figuresOk us)
    (cok : canadaRatesOk ct) :
    (do let f ← taxes.account.filing y; taxes.account.input y f us ct) ⦃ x =>
      InputValid x ∧ input x = (accountYear ct y).toInput (figures us) ⦄ := by
  step with filing_spec (ct := ct) y as ⟨f, below, hf, _⟩
  exact input_spec y f us yf fok cok below hf

/-- **The ledger's year, assessed, is the specification's**: what the engine
assesses of the input of the year is `Engine.Input.assess` of
`AccountYear.toInput`, for any reading of it the household's law describes. -/
theorem input_assess_spec (y : taxes.account.Year) (f : alloc.vec.Vec Usize) (us : taxes.us.Figures)
    (yf : YearFits ct y) (fok : figuresOk us) (cok : canadaRatesOk ct)
    (below : ∀ i ∈ f.val, i.val < y.owners.length)
    (hf : f.val.map (fun i => (y.owners.val.map owner)[i.val]?) = (accountYear ct y).filers.map some)
    {e : Engine.Input} (he : (accountYear ct y).toInput (figures us) = e) {g : Given (Fin e.people) ℕ}
    {ust : TaxTreatment e.year (Fin e.people) Wrapper Status US.Rates}
    {ca : TaxTreatment e.year (Fin e.people) Wrapper Status Canada.Rates}
    (hs : e.Small) (hd : e.Describes g ust ca) :
    (do let x ← taxes.account.input y f us ct; taxes.returns.assess x) ⦃ a =>
      assessed e.people a = e.assess g ust ca ∧ OutputValid e.people a ⦄ := by
  apply WP.spec_bind (input_spec y f us yf fok cok below hf)
  rintro x ⟨hv, hx⟩
  rw [← hx] at he
  subst he
  exact assess_spec hv hs hd

end Merrillfront.Law.RustTaxes
