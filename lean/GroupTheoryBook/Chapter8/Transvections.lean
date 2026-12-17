import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.FieldTheory.Finite.Basic

namespace GroupTheoryBook.Chapter8

open Matrix

section Transvections

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Lemma 8.19(i): two transvections with the same functional compose by adding
their vectors. -/
theorem transvection_comp_left (f : Module.Dual K V) (v w : V) (hw : f w = 0) :
    (LinearMap.transvection f v).comp (LinearMap.transvection f w) =
      LinearMap.transvection f (v + w) :=
  LinearMap.transvection.comp_of_left_eq hw

/-- Lemma 8.19(i): two transvections with the same vector compose by adding
their functionals. -/
theorem transvection_comp_right (f g : Module.Dual K V) (v : V) (hf : f v = 0) :
    (LinearMap.transvection f v).comp (LinearMap.transvection g v) =
      LinearMap.transvection (f + g) v :=
  LinearMap.transvection.comp_of_right_eq hf

/-- Lemma 8.19(ii): scaling the functional equals scaling the vector. -/
theorem transvection_smul (f : Module.Dual K V) (v : V) (a : K) :
    LinearMap.transvection (a • f) v = LinearMap.transvection f (a • v) := by
  ext x
  -- Reduce to a scalar identity on the value at `x`.
  rw [LinearMap.transvection.apply, LinearMap.transvection.apply, LinearMap.smul_apply]
  simp only [smul_eq_mul]
  -- Swap the two scalar factors.
  rw [smul_smul, mul_comm]

end Transvections

end GroupTheoryBook.Chapter8
