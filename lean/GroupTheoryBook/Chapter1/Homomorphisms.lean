/-
# GroupTheoryBook.Chapter1.Homomorphisms

A group homomorphism preserves identity, inverses, and integer powers.
-/
import Mathlib.Algebra.Group.Hom.Basic

/-! # Chapter 1: Groups and Homomorphisms

What a group homomorphism preserves.
-/
namespace GroupTheoryBook.Chapter1

universe u

noncomputable section

/-- Theorem 1.13: a homomorphism preserves 1, inverses and integer powers. -/
theorem homomorphism_preserves {G H : Type u} [Group G] [Group H]
    (f : G →* H) (a : G) (n : ℤ) :
    f 1 = 1 ∧ f a⁻¹ = (f a)⁻¹ ∧ f (a ^ n) = f a ^ n :=
  ⟨map_one f, map_inv f a, map_zpow f a n⟩

end

end GroupTheoryBook.Chapter1
