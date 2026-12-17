import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Chapter 3: Alternating groups

Lean companion for Chapter 3 of Rotman's *An Introduction to the Theory of
Groups*. This file records the simplicity of the alternating groups, first
on five letters and then on all `n ≥ 5`.
-/

namespace GroupTheoryBook.Chapter3

/-- Lemma 3.8: the alternating group on five letters is simple. -/
theorem alternatingGroup_five_isSimple :
    IsSimpleGroup (alternatingGroup (Fin 5)) :=
  -- The bound 5 ≤ 5 holds by computation, so simplicity follows.
  alternatingGroup.isSimpleGroup (by simp)

/-- Theorem 3.11: the alternating group on `n` letters is simple for `n ≥ 5`. -/
theorem alternatingGroup_isSimple {n : ℕ} (hn : 5 ≤ n) :
    IsSimpleGroup (alternatingGroup (Fin n)) :=
  -- Convert the bound 5 ≤ n to the form Mathlib expects.
  alternatingGroup.isSimpleGroup (by simpa using hn)

end GroupTheoryBook.Chapter3
