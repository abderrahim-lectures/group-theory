import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Chapter 3: Cycle types

Lean companion for Chapter 3 of Rotman's *An Introduction to the Theory of
Groups*. This file records that conjugation preserves the cycle type of a
permutation and that two permutations are conjugate exactly when their cycle
types agree.
-/

namespace GroupTheoryBook.Chapter3

/-- Lemma 3.4: conjugation preserves the cycle type of a permutation. -/
theorem cycleType_conj_eq {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α} : (τ * σ * τ⁻¹).cycleType = σ.cycleType :=
  -- This is Mathlib's conjugation invariance of the cycle type.
  Equiv.Perm.cycleType_conj

/-- Theorem 3.5: two permutations are conjugate if and only if they have the
same cycle type. -/
theorem isConj_iff_cycleType_eq {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α} : IsConj σ τ ↔ σ.cycleType = τ.cycleType :=
  -- Mathlib classifies conjugacy in a symmetric group by cycle type.
  Equiv.Perm.isConj_iff_cycleType_eq

end GroupTheoryBook.Chapter3
