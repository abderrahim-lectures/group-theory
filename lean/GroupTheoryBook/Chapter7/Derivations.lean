import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.End

/-! # Chapter 7: Extensions and cohomology

Lean 4 companion for Chapter 7 of the book rewrite.  Each declaration states
a result from the chapter and is proved in Mathlib v4.36.0.
-/

namespace GroupTheoryBook.Chapter7

open Subgroup

section Derivation

variable {Q A : Type*} [Group Q] [AddCommGroup A] [DistribMulAction Q A]

/-- A derivation (crossed homomorphism) from `Q` to `A`. -/
def IsDerivation (d : Q → A) : Prop := ∀ x y : Q, d (x * y) = x • d y + d x

/-- Every derivation sends `1` to `0`. -/
theorem IsDerivation.one {d : Q → A} (hd : IsDerivation d) : d 1 = 0 := by
  -- Apply the derivation rule to `1 * 1 = 1`.
  have h := hd 1 1
  simpa using h.symm

/-- A derivation sends an inverse to the negative of the twisted value. -/
theorem IsDerivation.inv {d : Q → A} (hd : IsDerivation d) (x : Q) :
    d x⁻¹ = -(x⁻¹ • d x) := by
  -- Apply the rule to `x⁻¹ * x = 1` and use `d 1 = 0`.
  have h := hd x⁻¹ x
  rw [inv_mul_cancel, hd.one] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h.symm

/-- The kernel of a derivation is a subgroup of `Q`. -/
def derivationKer {d : Q → A} (hd : IsDerivation d) : Subgroup Q where
  carrier := {x | d x = 0}
  one_mem' := hd.one
  mul_mem' {x y} hx hy := by
    change d x = 0 at hx
    change d y = 0 at hy
    change d (x * y) = 0
    -- The derivative of a product is zero when both pieces are zero.
    rw [hd x y, hx, hy, smul_zero, add_zero]
  inv_mem' {x} hx := by
    change d x = 0 at hx
    change d x⁻¹ = 0
    -- The inverse value is a scalar multiple of zero, hence zero.
    rw [hd.inv x, hx, smul_zero, neg_zero]

/-- Lemma 7.75(iv): `d(x) = d(y)` exactly when `x⁻¹ y` lies in the kernel. -/
theorem derivation_eq_iff {d : Q → A} (hd : IsDerivation d) (x y : Q) :
    d x = d y ↔ x⁻¹ * y ∈ derivationKer hd := by
  show d x = d y ↔ d (x⁻¹ * y) = 0
  -- Expand `d (x⁻¹ * y)` with the derivation rule.
  rw [hd x⁻¹ y, hd.inv x]
  constructor
  · intro h
    -- The two terms are opposite, so their sum is zero.
    rw [h]
    exact add_neg_cancel _
  · intro h
    have h2 : x⁻¹ • d y = x⁻¹ • d x := by
      have h1 : x⁻¹ • d y - x⁻¹ • d x = 0 := by
        simpa [sub_eq_add_neg] using h
      exact sub_eq_zero.mp h1
    -- Apply `x • ·` to both sides to remove `x⁻¹`.
    have h3 := congrArg (x • ·) h2
    simpa [mul_smul] using h3.symm

/-- The principal derivation determined by `a ∈ A`. -/
def principalDerivation (a : A) : Q → A := fun x => a - x • a

/-- Example 7.18: every principal derivation is a derivation. -/
theorem principal_isDerivation (a : A) :
    IsDerivation (principalDerivation (Q := Q) a) := by
  intro x y
  -- Expand both sides and rearrange the four terms.
  simp [principalDerivation, mul_smul, sub_eq_add_neg, add_assoc, add_left_comm,
    add_comm]

end Derivation

end GroupTheoryBook.Chapter7
