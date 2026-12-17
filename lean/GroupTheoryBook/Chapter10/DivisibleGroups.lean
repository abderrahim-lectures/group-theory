import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Divisible

/-!
# Chapter 10: Divisible groups

Quotients of divisible groups stay divisible.
-/

namespace GroupTheoryBook.Chapter10

universe u v

/-- Example 10.6: every quotient of a divisible group is divisible. -/
theorem quotient_divisible_surjective (G : Type u) [AddCommGroup G] [DivisibleBy G ℕ]
    (S : AddSubgroup G) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (fun y : G ⧸ S => n • y) := by
  -- The quotient group inherits divisibility from `G`.
  have : DivisibleBy (G ⧸ S) ℕ := QuotientAddGroup.divisibleBy S
  exact DivisibleBy.surjective_smul (G ⧸ S) ℕ hn

end GroupTheoryBook.Chapter10
