import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Divisible

/-!
# Chapter 10: Direct sums and direct products

The universal properties of direct sums and direct products, and the
description of homs out of a direct sum.
-/

namespace GroupTheoryBook.Chapter10

universe u v

/-- Theorem 10.9: the universal property of the direct sum. -/
theorem directSum_universal {ι : Type u} {A : ι → Type v} [DecidableEq ι]
    [∀ i, AddCommGroup (A i)] (H : Type*) [AddCommGroup H] (φ : ∀ i, A i →+ H) :
    ∃! f : (DirectSum ι A) →+ H, ∀ i, f.comp (DirectSum.of A i) = φ i := by
  refine ⟨DirectSum.toAddMonoid φ, ?_, ?_⟩
  · intro i
    ext x
    -- On the `i`-th summand the induced map is `φ i`.
    exact DirectSum.toAddMonoid_of φ i x
  · intro f hf
    -- Two maps agree if they agree on every summand.
    refine DirectSum.addHom_ext fun i y => ?_
    rw [DirectSum.toAddMonoid_of]
    exact congrFun (congrArg DFunLike.coe (hf i)) y

/-- Theorem 10.10: the universal property of the direct product. -/
theorem directProduct_universal {ι : Type u} {A : ι → Type v} [∀ i, AddCommGroup (A i)]
    (H : Type*) [AddCommGroup H] (φ : ∀ i, H →+ A i) :
    ∃! f : H →+ (∀ i, A i), ∀ i, (Pi.evalAddMonoidHom A i).comp f = φ i := by
  refine ⟨AddMonoidHom.pi φ, ?_, ?_⟩
  · intro i
    ext x
    rfl
  · intro f hf
    -- Equality of maps into a product is checked coordinate by coordinate.
    ext x i
    exact congrFun (congrArg DFunLike.coe (hf i)) x

/-- Theorem 10.52: a homomorphism from a direct sum is a family of
homomorphisms from the summands. -/
def directSumHomEquiv {ι : Type u} {A : ι → Type v} [DecidableEq ι]
    [∀ i, AddCommGroup (A i)] (G : Type*) [AddCommGroup G] :
    ((DirectSum ι A) →+ G) ≃+ (∀ i, A i →+ G) where
  toFun f i := f.comp (DirectSum.of A i)
  invFun φ := DirectSum.toAddMonoid φ
  left_inv f := by
    -- Check the two sides on every summand.
    refine DirectSum.addHom_ext fun i y => ?_
    show (DirectSum.toAddMonoid (fun i => f.comp (DirectSum.of A i)))
      (DirectSum.of A i y) = f.comp (DirectSum.of A i) y
    rw [DirectSum.toAddMonoid_of]
  right_inv φ := by
    funext i
    ext y
    show (DirectSum.toAddMonoid φ) (DirectSum.of A i y) = φ i y
    rw [DirectSum.toAddMonoid_of]
  map_add' f g := by
    ext i x
    rfl

end GroupTheoryBook.Chapter10
