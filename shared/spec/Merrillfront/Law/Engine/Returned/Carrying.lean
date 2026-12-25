module

public import Merrillfront.Law.Engine.Returned.USReturns

/-!
# Whatever the Rust says each person carries out of the year is the law's

One lemma for each function of `returns/carrying.rs`
(`Returns.Stage.carriedOut`).
-/

@[expose] public section

open Aeneas Aeneas.Std ControlFlow

namespace Merrillfront.Law.RustTaxes.Returned.Carrying

open taxes.returns.carrying taxes.returns.reading Returns Filing Reading USReturns

variable {x : taxes.returns.Input} {g : Given (Fin x.people.length) ℕ}
  {us : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status US.Rates}
  {ca : TaxTreatment (input x).year (Fin x.people.length) Wrapper Status Canada.Rates}
  {n : ℕ}

local notation "Paid" => paidIn x g
local notation "Cs" => Engine.Input.carried (input x)

/-! ## What a list by person says of one -/

theorem entry_of_ {T β : Type} {v : alloc.vec.Vec (Usize × T)} (read : T → β) {p : Usize} {P : Fin n} (hp : p.val = P.val) {o : Option T} (run : entry_of v p = .ok o) :
    o.map read = ((v.val.filterMap fun m => (person n m.1).map (·, read m.2)).find? (·.1 = P)).map (·.2) := by
  rw [find_loop v.val (·.val) (·.map read) (fun m => if m.1.val = p.val then some (read m.2) else none) ?_ run]
  · rw [UScalar.ofNatCore_val_eq, List.drop_zero]
    induction v.val with
    | nil => rfl
    | cons m l ih =>
      rw [List.findSome?_cons, List.filterMap_cons, ih]
      by_cases h : m.1.val < n
      · rw [show person n m.1 = some ⟨m.1.val, h⟩ from dite_eq_left h, Option.map_some, List.find?_cons]
        by_cases e : m.1.val = P.val <;> simp [hp, e, Fin.ext_iff]
      · rw [show person n m.1 = none from dite_eq_right h, ite_eq_right (by omega)]; rfl
  · rintro i o; unfold entry_of_loop.body; back; simp only [UScalar.eq_equiv]
    rintro (⟨h, a, b, hab, ⟨e, rfl⟩ | ⟨e, i', hi, rfl⟩⟩ | ⟨h, rfl⟩)
    · exact .inr ⟨a, b, hab, by simp [e]⟩
    · exact ⟨a, b, hab, hi, by simp [e]⟩
    · exact .inl ⟨by simpa using h, rfl⟩

variable {p : Usize} {ur : alloc.vec.Vec taxes.returns.UsReturn} {cr : alloc.vec.Vec (Option taxes.canada_year.Assessed)}

theorem find_entry {α β : Type} (l : List α) (f : α → List (Fin n × β)) (P : Fin n) :
    ((l.flatMap f).find? (·.1 = P)).map (·.2) = l.findSome? fun a => ((f a).find? (·.1 = P)).map (·.2) := by
  rw [List.find?_flatMap]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.findSome?_cons, List.findSome?_cons, ← ih]; cases (f a).find? (·.1 = P) <;> rfl

theorem elim_snd {α β γ : Type} (o : Option (α × β)) (d : γ) (f : β → γ) : (o.map (·.2)).elim d f = o.elim d fun x => f x.2 := by
  cases o <;> rfl

theorem moved_of_ {P : Fin n} (hp : p.val = P.val) {o : Option MovedAll} (run : moved_of ur p = .ok o) :
    o.map readMoved = (((ur.val.map (usReturn n)).flatMap (·.carried)).find? (·.1 = P)).map (·.2) := by
  rw [find_entry, List.findSome?_map]
  refine find_loop ur.val (·.val) (·.map readMoved) _ ?_ run
  rintro i o; unfold moved_of_loop.body; back
  rintro (⟨h, r, hr, o1, ho, h'⟩ | ⟨h, rfl⟩)
  · have ho := entry_of_ readMoved hp ho
    cases o1 with
    | none => revert h'; back; rintro ⟨i', hi, rfl⟩; exact ⟨r, hr, hi, ho.symm⟩
    | some m => revert h'; back; rintro rfl; exact .inr ⟨r, hr, ho, (congrArg Option.isSome ho).symm⟩
  · exact .inl ⟨by simpa using h, rfl⟩

theorem losses_of_ {P : Fin n} (hp : p.val = P.val) {o : Option taxes.us.Losses} (run : losses_of ur p = .ok o) :
    o.map losses = (((ur.val.map (usReturn n)).flatMap (·.losses)).find? (·.1 = P)).map (·.2) := by
  rw [find_entry, List.findSome?_map]
  refine find_loop ur.val (·.val) (·.map losses) _ ?_ run
  rintro i o; unfold losses_of_loop.body; back
  rintro (⟨h, r, hr, o1, ho, h'⟩ | ⟨h, rfl⟩)
  · have ho := entry_of_ losses hp ho
    cases o1 with
    | none => revert h'; back; rintro ⟨i', hi, rfl⟩; exact ⟨r, hr, hi, ho.symm⟩
    | some m => revert h'; back; rintro rfl; exact .inr ⟨r, hr, ho, (congrArg Option.isSome ho).symm⟩
  · exact .inl ⟨by simpa using h, rfl⟩

/-! ## What is left of what was carried -/

theorem copy_carried_ {c d : taxes.us.Carried} : taxes.us.copy_carried c = .ok d → carried d = carried c := by
  unfold taxes.us.copy_carried; back; rintro ⟨l, hl, rfl⟩; simp [carried, nums, Carry.copy_list hl]

theorem left_ {m : Option MovedAll} {c o : taxes.us.PerCategory (taxes.PerSource taxes.us.Carried)} : left m c = .ok o →
    perCategory (perSource carried) o = (m.map readMoved).elim (perCategory (perSource carried) c) fun x k s => (x k s).1 := by
  have one {k s r} : left_in m c k s = .ok r → carried r = (m.map readMoved).elim (perCategory (perSource carried) c) (fun x k s => (x k s).1) (category k) (source s) := by
    unfold left_in; cases m <;> back
    · rintro ⟨a, ha, b, hb, h⟩; rw [copy_carried_ h, USA.at_ hb, in_category_ ha]; cases k <;> cases s <;> rfl
    · rintro ⟨a, ha, b, b', hb, h⟩; have hb := congrArg Prod.fst (USA.at_ hb); dsimp only at hb
      rw [copy_carried_ h, hb, in_category_ ha]; cases k <;> cases s <;> rfl
  unfold left; back; rintro ⟨a, ha, b, hb, d, hd, a', ha', b', hb', d', hd', rfl⟩
  funext k s; cases k <;> cases s
  exacts [one ha, one hb, one hd, one ha', one hb', one hd']

theorem canada_out_ {r : Option taxes.canada_year.Assessed} {c o : taxes.canada_year.Carry} : canada_out r c = .ok o →
    canadaCarry o = (r.map canadaAssessed).elim { canadaCarry c with owing := 0 } (·.carries) := by
  unfold canada_out; cases r <;> back
  · rintro ⟨d, hd, rfl⟩; have := (Carry.copy_canada hd).1
    simp only [canadaCarry, Canada.Carry.mk.injEq] at this ⊢; simp [this]
  · intro h; exact (Carry.copy_canada h).1

/-! ## What each person carries out -/

/-- **What each person carries out of the year.** -/
theorem all_carried_out_ (hd : (input x).Describes g us ca) {sales : Fin x.people.length → List StockSales.Disposition}
    (hu : ur.val.map (usReturn x.people.length) = Stage.usReturns g us ca Paid (usGain g us) (caGain g ca) sales Cs)
    (hk : Table cr.val (Option.map canadaAssessed) (Stage.canada g us ca Paid (usGain g us) (caGain g ca) Cs))
    {o : alloc.vec.Vec taxes.returns.Carry} (run : all_carried_out x ur cr = .ok o) :
    Table o.val carry (Stage.carriedOut g us ca Paid (usGain g us) (caGain g ca) sales Cs) := by
  refine table_loop (List.finRange x.people.length) (·.2.val) (·.1.val) (·.val) _ ?_ run (by simp)
  rintro ⟨out, p⟩ o; unfold all_carried_out_loop.body; back
  rintro (⟨h, w, hw, m, hm, f, hf, l, hl, lo, hlo, r, hr', c, ho, out', hout, p', hp, rfl⟩ | ⟨h, rfl⟩)
  · refine ⟨⟨p.val, h⟩, _, by simp [h], hp, hout, ?_⟩
    have hm := moved_of_ (P := ⟨p.val, h⟩) rfl hm; have hl := losses_of_ (P := ⟨p.val, h⟩) rfl hl
    rw [hu] at hm hl
    have hf := left_ hf; rw [hm] at hf
    have hlo : losses lo = (l.map losses).elim (losses w.carried.us.losses) id := by
      cases l <;> (revert hlo; unfold losses_out; back; rintro rfl; rfl)
    rw [elim_snd] at hf; rw [hl, elim_snd] at hlo
    have hc := canada_out_ ho; rw [table_at (p := ⟨p.val, h⟩) hk hr'] at hc
    unfold Stage.carriedOut; rw [(of_person (P := ⟨p.val, h⟩) hd hw).2.2.2]
    exact (Carry.mk.injEq ..).mpr ⟨(US.Carry.mk.injEq ..).mpr ⟨hf, hlo⟩, hc⟩
  · exact ⟨by simpa using h, rfl⟩

end Merrillfront.Law.RustTaxes.Returned.Carrying
