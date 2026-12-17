import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.FieldTheory.Finite.Basic

namespace GroupTheoryBook.Chapter8

open Matrix

section FiniteFieldCard

/-- Corollary 8.2: a finite field has `p ^ n` elements. -/
theorem finite_field_card (K : Type*) [Field K] [Fintype K] :
    ∃ p : ℕ, p.Prime ∧ ∃ n : ℕ, 0 < n ∧ Fintype.card K = p ^ n := by
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' K
  -- The exponent `n` is positive.
  exact ⟨p, hp, n, n.pos, hcard⟩

end FiniteFieldCard

end GroupTheoryBook.Chapter8
