import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Divisible

/-!
# Chapter 10: Torsion subgroups

The quotient of an abelian group by its torsion subgroup is torsion-free.
-/

namespace GroupTheoryBook.Chapter10

universe u v

/-- Theorem 10.1: the quotient by the torsion subgroup is torsion-free. -/
theorem quotient_torsion_torsionFree (G : Type u) [AddCommGroup G] :
    IsAddTorsionFree (G ⧸ AddCommGroup.torsion G) := by
  -- Mathlib already provides this instance.
  infer_instance

end GroupTheoryBook.Chapter10
