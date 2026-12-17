import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.End

/-! # Chapter 7: Extensions and cohomology

Lean 4 companion for Chapter 7 of the book rewrite.  Each declaration states
a result from the chapter and is proved in Mathlib v4.36.0.
-/

namespace GroupTheoryBook.Chapter7

open Subgroup

section Inn

variable {G : Type*} [Group G]

/-- The kernel of conjugation `G → Aut(G)` is the center of `G`. -/
theorem conj_ker_eq_center :
    (MulAut.conj : G →* MulAut G).ker = Subgroup.center G := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro hg h
    have h1 : g * h * g⁻¹ = h := by
      have := congrArg (fun f : MulAut G => f h) hg
      simpa [MulAut.conj_apply] using this
    -- Rewrite `h` as `g * h * g⁻¹`, then regroup the product.
    calc h * g = (g * h * g⁻¹) * g := by rw [h1]
      _ = g * h := by simp [mul_assoc]
  · intro hg
    ext h
    rw [MulAut.conj_apply]
    -- Move `g` to the right using `hg : g * h = h * g`.
    calc g * h * g⁻¹ = h * g * g⁻¹ := by rw [← hg h]
      _ = h := by simp

noncomputable section

/-- Theorem 7.1(ii): `G/Z(G)` is isomorphic to the group of inner
automorphisms of `G`. -/
def innEquiv :
    (G ⧸ Subgroup.center G) ≃* (MulAut.conj : G →* MulAut G).range :=
  (QuotientGroup.quotientMulEquivOfEq conj_ker_eq_center.symm).trans
    (QuotientGroup.quotientKerEquivRange (MulAut.conj : G →* MulAut G))

end

end Inn

end GroupTheoryBook.Chapter7
