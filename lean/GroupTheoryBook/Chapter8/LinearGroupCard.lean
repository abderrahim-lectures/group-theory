import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.FieldTheory.Finite.Basic

namespace GroupTheoryBook.Chapter8

open Matrix

section LinearGroupCard

variable (K : Type*) [Field K] [Fintype K]

/-- Theorem 8.5: the order of `GL(m, q)`. -/
theorem card_GL (m : ℕ) :
    Nat.card (GL (Fin m) K) =
      ∏ i : Fin m, (Fintype.card K ^ m - Fintype.card K ^ (i : ℕ)) :=
  Matrix.card_GL_field m

/-- Theorem 8.11: `|SL(m, q)| = |GL(m, q)| / (q - 1)`. -/
theorem card_SL (m : ℕ) [NeZero m] :
    Nat.card (Matrix.SpecialLinearGroup (Fin m) K) =
      (∏ i : Fin m, (Fintype.card K ^ m - Fintype.card K ^ (i : ℕ))) /
        (Fintype.card K - 1) :=
  Matrix.card_SL_field m

end LinearGroupCard

end GroupTheoryBook.Chapter8
