import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Chapter 4: The two groups of order 8

Lean companion for Chapter 4 of Rotman's *An Introduction to the Theory of
Groups*. This file records the orders of the quaternion group and the dihedral
group of order 8, and that the dihedral group is not commutative.
-/

namespace GroupTheoryBook.Chapter4

/-- The quaternion group `Q` of order 8 as presented in the text. -/
theorem quaternionGroup_two_card : Fintype.card (QuaternionGroup 2) = 8 := by
  -- Mathlib has the cardinality of the quaternion group on two generators.
  rw [QuaternionGroup.card]

/-- The dihedral group `D_8` has order 8. -/
theorem dihedralGroup_four_card : Fintype.card (DihedralGroup 4) = 8 := by
  -- Mathlib has the cardinality of the dihedral group of degree 4.
  rw [DihedralGroup.card]

/-- The dihedral group `D_8` is not abelian, unlike the group of order 4. -/
theorem dihedralGroup_four_not_commutative : ¬ IsMulCommutative (DihedralGroup 4) :=
  -- Evaluation produces two elements that do not commute.
  DihedralGroup.not_commutative (by decide) (by decide)

end GroupTheoryBook.Chapter4
