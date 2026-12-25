module

public import Merrillfront.Core.Books.Proof.Trades

/-! # What the Rust books read of a record -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.RustBooks

variable {J : ℕ} {W : Type}

theorem entry_spec {r : books.Books} {b : RustSpecBooks J W} (rep : Represents J r b) (j : Fin J)
    (c person : Usize) (at_j : c.val = j.val) (k : books.Key) :
    books.Books.entry r c person k ⦃ e => e.1.val = sharesIn ((b.records j person.val).get (key k)) ∧
      e.2.val = basisIn ((b.records j person.val).get (key k)) ⦄ := by
  obtain ⟨lt, persons⟩ := country_at rep.2.2 c j at_j
  unfold books.Books.entry
  step with alloc.vec.Vec.index_usize_spec _ _ lt as ⟨pv, pv_eq⟩
  subst pv_eq
  split
  · have lt_p : person.val < (r.records.val[c.val]).length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec _ _ lt_p as ⟨v, v_eq⟩
    have v_rep : RecordRep v (b.records j person.val) := by
      have := persons person.val
      rw [List.getElem?_eq_getElem lt_p] at this
      simpa [v_eq] using this
    step with get_spec v k _ v_rep as ⟨found, found_eq⟩
    cases is_held : (b.records j person.val).get (key k) with
    | none =>
      have := got_none found_eq is_held
      subst this
      simp [sharesIn, basisIn]
    | some held =>
      obtain ⟨e, rfl, same_shares, same_cost⟩ := got_some found_eq is_held
      simp [sharesIn, basisIn, same_shares, same_cost]
  · have past : (r.records.val[c.val]).length ≤ person.val := by scalar_tac
    have empty : (b.records j person.val).entries = [] := by
      have := persons person.val
      rwa [List.getElem?_eq_none (by simpa using past)] at this
    simp [Record.get, empty, Record.find, sharesIn, basisIn]

theorem countries_spec (r : books.Books) : books.Books.countries r ⦃ n => n.val = r.records.length ⦄ := by
  simp [books.Books.countries]

end Merrillfront.RustBooks
