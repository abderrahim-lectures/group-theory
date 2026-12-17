import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Chapter 3: Cayley's regular representation

Lean companion for Chapter 3 of Rotman's *An Introduction to the Theory of
Groups*. This file defines the left regular representation of a group and
proves that it is injective.
-/

namespace GroupTheoryBook.Chapter3

/-- The left regular representation of a group `G`. -/
def leftRegularHom (G : Type*) [Group G] : G →* Equiv.Perm G :=
  MulAction.toPermHom G G

/-- Theorem 3.12 (Cayley): the left regular representation is injective. -/
theorem leftRegularHom_injective (G : Type*) [Group G] :
    Function.Injective (leftRegularHom G) := by
  intro a b h
  -- Compare the two permutations at the identity element.
  have h1 : leftRegularHom G a (1 : G) = leftRegularHom G b 1 := by rw [h]
  simpa [leftRegularHom] using h1

end GroupTheoryBook.Chapter3
