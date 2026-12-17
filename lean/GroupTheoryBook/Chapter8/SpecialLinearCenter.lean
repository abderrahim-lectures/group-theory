import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.FieldTheory.Finite.Basic

namespace GroupTheoryBook.Chapter8

open Matrix

/-- Theorem 8.9(ii): the center of `SL(m, K)` consists of scalar matrices
whose scalar is an `m`-th root of unity. -/
theorem center_SL (K : Type*) [Field K] (m : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin m) K) :
    A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin m) K) ↔
      ∃ r : K, r ^ m = 1 ∧
        Matrix.scalar (Fin m) r = (A : Matrix (Fin m) (Fin m) K) := by
  -- Mathlib's center criterion states exactly the scalar matrices.
  simpa using Matrix.SpecialLinearGroup.mem_center_iff (n := Fin m) (R := K) (A := A)

end GroupTheoryBook.Chapter8
