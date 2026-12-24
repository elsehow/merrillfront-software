module

public import Merrillfront.Law.TaxYear

/-!
# What the US recognizes of a gain on currency

§988: "any foreign currency gain or loss attributable to a section 988
transaction shall be computed separately and treated as ordinary income or
loss" ((a)(1)(A)), and a disposition of nonfunctional currency is one
((c)(1)(C)), but not "a personal transaction" ((e)(1)): one whose expenses do
not meet §162 or §212 ((e)(3)). Of a personal one, "no gain shall be
recognized ... The preceding sentence shall not apply if the gain which would
otherwise be recognized on the transaction exceeds $200" ((e)(2)): a gain of
$200 or less is not recognized, and one over $200 is, all of it. Cash spent is
a personal transaction; cash exchanged in an account held to invest is one
under §212, ordinary (`US.recognized`). **Our reading**: a personal
transaction's loss is not recognized, as a loss on property held for personal
use; §165(c) was not supplied.
-/

@[expose] public section

namespace Merrillfront.Law

/-- A disposition of currency to the US: personal, as cash spent, or under
§212, as cash exchanged in an account held to invest. -/
inductive Purpose where
  | personal
  | investment
deriving DecidableEq, Repr

/-- §988(e)(2)'s $200, in US cents. -/
def US.personalExclusion : ℤ := 200_00

/-- What the US recognizes of the gain, in US cents, on one disposition of
Canadian dollars: of a personal transaction, a gain over $200, all of it, and
nothing else (§988(e)(2); a loss **our reading**); of an investment one, the
gain or loss, ordinary (§988(a)(1)(A), (c)(1)(C)). -/
def US.recognized : Purpose → ℤ → ℤ
  | .personal, gain => if US.personalExclusion < gain then gain else 0
  | .investment, gain => gain

/-! ## Examples: the statutes' arithmetic on invented amounts -/

/-- §988(e)(2): spending Canadian dollars at a $200.00 gain recognizes
nothing; at $200.01, all of it; a personal loss nothing; an investment
exchange's $150.00 gain or loss in full. -/
example : US.recognized .personal 200_00 = 0 ∧ US.recognized .personal 200_01 = 200_01 ∧
    US.recognized .personal (-50_00) = 0 ∧ US.recognized .investment 150_00 = 150_00 ∧
    US.recognized .investment (-150_00) = -150_00 := by decide

end Merrillfront.Law
