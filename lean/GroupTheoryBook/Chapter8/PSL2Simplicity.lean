import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.FieldTheory.Finite.Basic

namespace GroupTheoryBook.Chapter8

open Matrix

section SimplePSL2

/-- Theorem 8.13: `PSL(2, F)` is simple when `|F| ≥ 4`. -/
theorem PSL2_simple_finite (K : Type*) [Field K] [Finite K] (hK : 4 ≤ Nat.card K) :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) :=
  Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hK

/-- Corollary 8.14: `PSL(2, F)` is simple when `F` has an element `a` with
`a ≠ 0` and `a ^ 2 ≠ 1`. -/
theorem PSL2_simple_of_exists (K : Type*) [Field K]
    (h : ∃ a : K, a ≠ 0 ∧ a ^ 2 ≠ 1) :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) :=
  Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' h

end SimplePSL2

end GroupTheoryBook.Chapter8
