module

public import Merrillfront.Household.BrokerPostingProof
public import Merrillfront.Core.Books.Proof.Rules

/-!
# Execution of a rounded basket

The production interpreter runs the shared book primitives in order. A pool
capacity guard can stop it before an acquisition. On success the book is the
one obtained by executing the specified calls, with no second posting pass.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Merrillfront.BrokerCash.Native

private theorem bound {α β : Type} {m : Result α} {k : α → Result β} {r : β}
    (ok : Std.bind m k = .ok r) : ∃ a, m = .ok a ∧ k a = .ok r := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa [bind_tc_eq] using ok⟩
  | vis e tail => simp at ok
  | div => simp at ok

theorem post_agrees (J : ℕ) (date : Date) (book next : books.Books)
    (owner : Usize) (p : books.broker_cash.Posting) (report : Option books.Sale)
    (posted : books.broker_cash.post book owner p = .ok (.Ok report, next)) :
    BookCall.execute book (call (J := J) date p) = .ok (some next) := by
  cases p <;> simp only [books.broker_cash.post, call, BookCall.execute] at *
  · obtain ⟨⟨sale, after⟩, sold, h⟩ := bound posted
    cases sale <;> simp_all
    exact ⟨_, h.1.symm⟩
  · obtain ⟨after, credited, h⟩ := bound posted
    simp_all
  · obtain ⟨room, _, h⟩ := bound posted
    cases room <;> simp at h
    obtain ⟨⟨paid, after⟩, bought, res⟩ := bound h
    cases paid <;> simp_all
  · obtain ⟨⟨paid, after⟩, debited, h⟩ := bound posted
    cases paid <;> simp_all

open RustBooks

/-- Only a sale consumes a receipt. Its per-owner proceeds and released
basis must account for the exact gain changes in each book. -/
def ReceiptFor {J : ℕ} (changes : Fin J → ℕ → Change)
    (report : Option books.Sale) : BookCall J → Prop
  | .sell .. => ∃ s, report = some s ∧ SaleReports (parts s.proceeds) (s.costs.val.map parts) changes
  | _ => report = none

/-- Replay the abstract book, checking reports in order with none left over. -/
def Reported {J : ℕ} {W : Type} (b : RustSpecBooks J W) :
    List (BookCall J) → List books.Sale → Prop
  | [], reports => reports = []
  | first :: rest, reports =>
    ∃ next changes report tail,
      b.step first.posting.operation = some (next, changes) ∧
      ReceiptFor changes report first ∧ reports = report.toList ++ tail ∧
      Reported next rest tail

private theorem receipt_for {J : ℕ} {W : Type} (date : Date) (book next : books.Books)
    (owner : Usize) (p : books.broker_cash.Posting) (report : Option books.Sale)
    (posted : books.broker_cash.post book owner p = .ok (.Ok report, next))
    (b after : RustSpecBooks J W) (changes : Fin J → ℕ → Change)
    (rep : Represents J book b)
    (room : (call (J := J) date p).WithinBounds b book.accounts.length)
    (accepted : b.step (call date p).posting.operation = some (after, changes)) :
    ReceiptFor changes report (call date p) := by
  cases p <;> simp only [books.broker_cash.post, call, ReceiptFor] at *
  · rename_i a slot shares proceeds
    obtain ⟨⟨sale, closing⟩, sold, returned⟩ := bound posted
    cases sale with
    | none => simp at returned
    | some sale =>
      obtain ⟨lt, fits⟩ := room
      have spec := sell_spec rep a slot lt shares proceeds fits
      rw [sold, WP.spec_ok] at spec
      simp only [BookCall.posting, Posting.operation, Books.step] at accepted
      simp only [accepted, InPlaceReporting] at spec
      simp at returned
      exact returned.1 ▸ spec.2.1
  · obtain ⟨_, _, h⟩ := bound posted
    simp_all
  · obtain ⟨room, _, h⟩ := bound posted
    cases room <;> simp at h
    obtain ⟨⟨paid, _⟩, _, res⟩ := bound h
    cases paid <;> simp_all
  · obtain ⟨⟨paid, _⟩, _, h⟩ := bound posted
    cases paid <;> simp_all

private theorem appended (sales more : alloc.vec.Vec books.Sale) (report : Option books.Sale)
    (pushed : (match report with
      | none => Result.ok sales
      | some sale => alloc.vec.Vec.push sales sale) = .ok more) :
    more.val = sales.val ++ report.toList := by
  cases report with
  | none => simp_all
  | some sale =>
    simp only [alloc.vec.Vec.push] at pushed
    split at pushed <;> simp_all
    subst more
    exact alloc.vec.Vec.from_val _ _

private theorem execute_from (J : ℕ) (date : Date) (book closing : books.Books)
    (owner : Usize) (calls : Slice books.broker_cash.Posting)
    (sales reports : alloc.vec.Vec books.Sale) (i : Usize) (inside : i.val ≤ calls.val.length)
    (ran : books.broker_cash.execute_loop book owner calls sales i = .ok (.Ok reports, closing)) :
    BookCall.executeAll (J := J) book ((calls.val.drop i.val).map (call date)) =
      .ok (some closing) ∧
    ∀ {W : Type} (b : RustSpecBooks J W), Represents J book b →
      BookCall.PrefixBounds book.accounts.length b ((calls.val.drop i.val).map (call date)) →
      ∃ entries, reports.val = sales.val ++ entries ∧
        Reported b ((calls.val.drop i.val).map (call date)) entries := by
  induction h : calls.val.length - i.val using Nat.strong_induction_on generalizing book sales i with
  | ind n ih =>
    rw [books.broker_cash.execute_loop, loop.eq_1] at ran
    obtain ⟨out, stepOk, rest⟩ := bound ran
    simp only [books.broker_cash.execute_loop.body] at stepOk
    split at stepOk
    · have lt : i.val < calls.val.length := by scalar_tac
      obtain ⟨p, read, hpost⟩ := bound stepOk
      have index := Slice.index_usize_spec calls i lt
      rw [read, WP.spec_ok] at index
      obtain ⟨⟨result, next⟩, posted, afterPost⟩ := bound hpost
      cases result with
      | Err e => simp at afterPost; subst out; simp at rest
      | Ok report =>
        obtain ⟨more, pushed, increment⟩ := bound afterPost
        obtain ⟨j, advanced, hnext⟩ := bound increment
        have add := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
        rw [advanced, WP.spec_ok] at add
        simp at add
        simp at hnext
        subst out
        have tail := ih (calls.val.length - j.val) (by omega) next more j (by omega) rest rfl
        have executed := post_agrees J date book next owner p report posted
        rw [List.drop_eq_getElem_cons lt, List.map_cons, ←index, ←add]
        refine ⟨by simpa [BookCall.executeAll, executed] using tail.1, ?_⟩
        intro W b rep room
        obtain ⟨fits, future⟩ := room
        have result := BookCall.execute_spec _ book b rep fits
        rw [executed, WP.spec_ok] at result
        cases accepted : b.step (call date p).posting.operation with
        | none => simp [accepted, BookCall.Agrees] at result
        | some pair =>
          obtain ⟨after, changes⟩ := pair
          simp only [accepted, BookCall.Agrees] at result
          obtain ⟨entries, eq, checked⟩ := tail.2 after result.2 (result.1.symm ▸ future after changes accepted)
          exact ⟨report.toList ++ entries, by rw [eq, appended sales more report pushed, List.append_assoc],
            after, changes, report, entries, accepted,
            receipt_for date book next owner p report posted b after changes rep fits accepted, rfl, checked⟩
    · have he : i.val = calls.val.length := by scalar_tac
      simp at stepOk
      subst out
      simp at rest
      simp [he, BookCall.executeAll, rest, Reported]

theorem execute_agrees (J : ℕ) (date : Date) (book closing : books.Books)
    (owner : Usize) (calls : Slice books.broker_cash.Posting)
    (reports : alloc.vec.Vec books.Sale)
    (ran : books.broker_cash.execute book owner calls = .ok (.Ok reports, closing)) :
    BookCall.executeAll (J := J) book (calls.val.map (call date)) = .ok (some closing) := by
  simpa using (execute_from J date book closing owner calls _ reports 0#usize (by simp) ran).1

theorem reports_agree {J : ℕ} {W : Type} (date : Date) (book closing : books.Books)
    (owner : Usize) (calls : Slice books.broker_cash.Posting)
    (reports : alloc.vec.Vec books.Sale)
    (ran : books.broker_cash.execute book owner calls = .ok (.Ok reports, closing))
    (b : RustSpecBooks J W) (rep : Represents J book b)
    (room : BookCall.PrefixBounds book.accounts.length b (calls.val.map (call date))) :
    Reported b (calls.val.map (call date)) reports.val := by
  have proof := (execute_from J date book closing owner calls _ reports 0#usize (by simp) ran).2 b rep
  simpa using proof (by simpa using room)

/-- For an executed plan the cash checks in the Rust verifier succeed
under the primitive bounds and the two opening cash assumptions. -/
theorem executed_cash {J : ℕ} {W : Type} (date : Date) (m l owner : Usize) (day : U64)
    (sales : Slice books.broker_cash.SaleRow) (buys : Slice books.broker_cash.Purchase)
    (spread cash : U64) (room : 2 * sales.val.length + 2 * buys.val.length + 4 ≤ Usize.max)
    (plan : books.broker_cash.Plan)
    (built : books.broker_cash.plan m l day sales buys spread = .ok (some plan))
    (r closing : books.Books) (opening : RustSpecBooks J W)
    (represented : RustBooks.Represents J r opening)
    (bounded : BookCall.PrefixBounds r.accounts.length opening (plan.calls.val.map (call date)))
    (reports : alloc.vec.Vec books.Sale)
    (ran : books.broker_cash.execute r owner (alloc.vec.Vec.deref plan.calls) =
      .ok (.Ok reports, closing))
    (marksOpen : m.val < r.accounts.length) (limitsOpen : l.val < r.accounts.length)
    (different : Acct.of m ≠ Acct.of l)
    (marksCash : cash.val = opening.holdings.cash (Acct.of m))
    (limitsCash : cash.val = opening.holdings.cash (Acct.of l)) :
    (do
      let atMarks ← (view m cash plan.marked spread plan).check closing
      let atLimits ← (view l cash plan.limits spread plan).check closing
      .ok (atMarks, atLimits)) ⦃ ok => ok = (true, true) ⦄ := by
  apply plan_cash date m l day sales buys spread cash room plan built r closing opening
    represented bounded _ marksOpen limitsOpen different marksCash limitsCash
  simpa [alloc.vec.Vec.deref] using execute_agrees J date r closing owner plan.calls.deref reports ran

private theorem overflow_iff (x y : U64) :
    (x.checked_add y).isNone = true ↔ U64.max < x.val + y.val := by
  have spec := U64.checked_add_bv_spec x y
  cases h : x.checked_add y with
  | none => rw [h] at spec; simp [spec]
  | some z => rw [h] at spec; simp [not_lt.mpr spec.1]

/-- For the single-owner broker book, the capacity check visits exactly
the pooled jurisdictions. The two additions must both fit. -/
theorem pool_room_spec {J : ℕ} {W : Type} (r : books.Books) (b : RustSpecBooks J W)
    (account owner security : Usize) (quantity : U64) (costs : Slice U64)
    (rep : RustBooks.Represents J r b) (opened : account.val < r.accounts.length)
    (size : costs.val.length = J) :
    books.broker_cash.pool_room r account owner security quantity costs ⦃ ok =>
      ok = true ↔ ∀ j : Fin J, b.pools j (b.holdings.wrapper (Acct.of account)) = true →
        let pool := (b.records j owner.val).get (.pool security.val)
        sharesIn pool + quantity.val ≤ U64.max ∧
        basisIn pool + (costs.val[j.val]'(by omega)).val ≤ U64.max ⦄ := by
  unfold books.broker_cash.pool_room books.broker_cash.pool_room_loop
  apply loop.spec_decr_nat (measure := fun i => J - i.val)
    (inv := fun i => i.val ≤ J ∧ ∀ j : Fin J, j.val < i.val →
      b.pools j (b.holdings.wrapper (Acct.of account)) = true →
      let pool := (b.records j owner.val).get (.pool security.val)
      sharesIn pool + quantity.val ≤ U64.max ∧
        basisIn pool + (costs.val[j.val]'(by omega)).val ≤ U64.max)
  · rintro c ⟨le, earlier⟩
    simp only [books.broker_cash.pool_room_loop.body]
    split
    · have lt : c.val < costs.val.length := by scalar_tac
      let j : Fin J := ⟨c.val, by omega⟩
      step with RustBooks.pooled_spec rep j c account rfl opened as ⟨pooled, hp⟩
      split
      · step with RustBooks.entry_spec rep j c owner rfl (.Pool security) as ⟨held, basis, hh, hb⟩
        simp only [lift, bind_ok, overflow_iff]
        split
        · rename_i pooledTrue tooMany
          simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
          intro all
          exact (not_le_of_gt tooMany) (hh.symm ▸ (all j (hp ▸ pooledTrue)).1)
        · rename_i pooledTrue enough
          step with Slice.index_usize_spec costs c lt as ⟨cost, hc⟩
          split
          · rename_i tooMuch
            simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
            intro all
            apply (not_le_of_gt tooMuch)
            rw [hb, hc]
            exact (all j (hp ▸ pooledTrue)).2
          · rename_i fits
            step as ⟨next, hn⟩
            refine ⟨by omega, ?_, by omega⟩
            intro k hk pooledHere
            by_cases prev : k.val < c.val
            · exact earlier k prev pooledHere
            have eq : k = j := Fin.ext (by dsimp [j]; omega)
            subst k
            rw [hh] at enough
            rw [hb, hc] at fits
            exact ⟨le_of_not_gt enough, le_of_not_gt fits⟩
      · rename_i no
        step as ⟨next, hn⟩
        refine ⟨by omega, ?_, by omega⟩
        intro k hk pooledHere
        by_cases prev : k.val < c.val
        · exact earlier k prev pooledHere
        have eq : k = j := Fin.ext (by dsimp [j]; omega)
        subst k
        exact False.elim (no (hp.trans pooledHere))
    · have he : c.val = J := by scalar_tac
      simp only [WP.spec_ok, true_iff]
      exact fun j => earlier j (by omega)
  · simp
end Merrillfront.BrokerCash.Native
