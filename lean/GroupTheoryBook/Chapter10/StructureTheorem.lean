import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Divisible

/-!
# Chapter 10: Structure of finitely generated abelian groups

The decomposition of a finitely generated abelian group into free and
cyclic torsion parts, and the finite case.
-/

namespace GroupTheoryBook.Chapter10

universe u v

/-- Theorem 10.20: the structure theorem for finitely generated abelian
groups. -/
theorem fg_abelian_structure (G : Type u) [AddCommGroup G] [AddGroup.FG G] :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (p : ι → ℕ)
      (_ : ∀ i, Nat.Prime (p i)) (e : ι → ℕ),
      Nonempty (G ≃+ ((Fin n →₀ ℤ) × (DirectSum ι fun i => ZMod (p i ^ e i)))) :=
  -- Mathlib states the same decomposition with prime power cyclic factors.
  AddCommGroup.equiv_free_prod_directSum_zmod G

/-- Corollary 10.22: every finite abelian group is a direct sum of cyclic
groups. -/
theorem finite_abelian_basis (G : Type u) [AddCommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ), (∀ i, 1 < n i) ∧
      Nonempty (G ≃+ (DirectSum ι fun i => ZMod (n i))) :=
  -- Use the finite abelian direct sum decomposition from Mathlib.
  AddCommGroup.equiv_directSum_zmod_of_finite' G

end GroupTheoryBook.Chapter10
