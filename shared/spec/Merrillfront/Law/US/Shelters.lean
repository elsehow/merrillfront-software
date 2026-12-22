module

public import Merrillfront.Law.Facts

/-!
# Accounts the US shelters

Which wrappers the US shelters: a country taxes nothing in an account it
shelters as it happens. This is **our reading**, not yet encoded from the
statute text: IRC §408 (IRAs), §529 (qualified tuition programs),
§223 (HSAs), and, for an RRSP, Article XVIII(7) of the treaty with Canada with
Rev. Proc. 2014-55. A TFSA is not sheltered: for a US citizen it is an
ordinary account.

An employer's plan is sheltered from the text. What a 401(k)'s trust,
"exempt from tax under section 501(a)", distributes is "taxable to the
distributee, in the taxable year of the distributee in which distributed,
under section 72" (§402(a)), and a 403(b) is read alike (§403(b) was not
supplied). What a governmental §457(b) plan defers, "and any income
attributable to the amounts so deferred", is "includible in gross income only
for the taxable year in which such compensation or other income" is paid
(§457(a)(1)(A)), its trust "treated as an organization exempt from taxation
under section 501(a)" (§457(g)(2)(A)).

## Examples

Every example here is from our reading. None is from the statute text or from
official guidance: no official worked example says which accounts the US
shelters outright. Rev. Rul. 2008-5 bears on an IRA, through a wash sale: a
loss replaced in the taxpayer's IRA is disallowed and the IRA's basis is not
increased, which is a loss denied, as `shelters .ira` gives. It needs lots
beside the books, and is run in `Simulator/Register/Examples.lean`.
-/

@[expose] public section

namespace Merrillfront.Law.US

/-- Whether the US shelters an account with this wrapper. **Our reading:** an
IRA, a 529 plan and an HSA, and, under the treaty with Canada, an RRSP; not a
TFSA or an ordinary account. From the text: a 401(k) or 403(b) (§402(a))
and a governmental §457(b) plan (§457(a)(1)(A), (g)(2)(A)); a Roth IRA, in
which nothing accrued is taxed and a qualified distribution is not includible
in gross income (§408A(d)(1), (2)), whatever its owner elects in Canada. -/
def shelters : Wrapper → Bool
  | .ordinary | .tfsa => false
  | .rrsp | .ira | .plan529 | .hsa | .elective | .governmental | .rothIra _ _ _ => true

/-! ## Examples, from our reading -/

/-- A TFSA is not sheltered in the US (Canada shelters it). -/
example : shelters .tfsa = false := by decide

/-- An RRSP and an IRA are sheltered (as they are in Canada). -/
example : shelters .rrsp ∧ shelters .ira := by decide

/-- A 529 plan and an HSA are sheltered (and are not in Canada). -/
example : shelters .plan529 ∧ shelters .hsa := by decide

/-- An ordinary account is not (nor is it in Canada). -/
example : shelters .ordinary = false := by decide

/-- A 401(k) and a governmental §457(b) plan are, from the text: nothing in
them is income until it is distributed or paid. -/
example : shelters .elective ∧ shelters .governmental := by decide

/-- A Roth IRA is sheltered, with or without an election in Canada. -/
example : shelters (.rothIra false true false) := by decide

/-- Claiming the US shelters a TFSA fails. -/
example : shelters .tfsa ≠ true := by decide

end Merrillfront.Law.US
