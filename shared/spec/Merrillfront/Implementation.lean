import Merrillfront.AccountType

/-!
# What it means to implement the classifiers

This is the `Impl` structure from the NFA exercise, at the smallest size that
still shows the idea.

`AccountTypeImpl Member T` is a request to whoever writes the implementation.
`T` is their own representation of an account type; for the real code it will
be the Rust enum as Aeneas translates it. To build a value of this structure
they must supply the functions and prove the three properties. Lean accepts no
value without the proofs.

Rust functions translated by Aeneas return a `Result`, because Rust can panic.
The real contract will say so. This sketch leaves it out to stay free of
dependencies.
-/

namespace Merrillfront

/-- An implementation of the account-type classifiers over a representation `T`. -/
structure AccountTypeImpl (Member T : Type) where
  /-- Every account type has a representation. -/
  encode : AccountType Member → T
  isUnrestrictedFunding : T → Bool
  drainTier : T → Nat
  /-- Different account types get different representations. Without this, an
  implementation could represent every account type the same way. -/
  encode_injective : ∀ a b, encode a = encode b → a = b
  isUnrestrictedFunding_spec :
    ∀ t, isUnrestrictedFunding (encode t) = true ↔ t.IsUnrestrictedFunding
  drainTier_spec : ∀ t, drainTier (encode t) = t.drainTier

namespace AccountTypeImpl

variable {Member T : Type}

/-- The contract can be met: the specification implements itself. A contract
nobody could satisfy would be worthless, and Lean would not tell us. -/
def reference : AccountTypeImpl Member (AccountType Member) where
  encode := id
  isUnrestrictedFunding t := decide t.IsUnrestrictedFunding
  drainTier := AccountType.drainTier
  encode_injective _ _ h := h
  isUnrestrictedFunding_spec t := by simp
  drainTier_spec _ := rfl

/-- What we proved about the specification holds for every implementation,
whatever its representation: tax is paid from unrestricted accounts first. -/
theorem drainTier_lt_of_unrestricted (impl : AccountTypeImpl Member T)
    (a b : AccountType Member)
    (ha : impl.isUnrestrictedFunding (impl.encode a) = true)
    (hb : impl.isUnrestrictedFunding (impl.encode b) = false) :
    impl.drainTier (impl.encode a) < impl.drainTier (impl.encode b) := by
  rw [impl.drainTier_spec, impl.drainTier_spec]
  apply AccountType.drainTier_lt_of_unrestricted
  · exact (impl.isUnrestrictedFunding_spec a).mp ha
  · simp [← impl.isUnrestrictedFunding_spec, hb]

end AccountTypeImpl

end Merrillfront
