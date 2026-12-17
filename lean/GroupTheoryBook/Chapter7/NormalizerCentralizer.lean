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

section NIC

variable {G : Type*} [Group G]

/-- The conjugation map `N_G(H) → Aut(H)` factors through `C_G(H)`. -/
noncomputable def nicHom (H : Subgroup G) :
    (normalizer (H : Set G) : Type _) ⧸
      (centralizer (H : Set G)).subgroupOf (normalizer (H : Set G)) →* MulAut H :=
  QuotientGroup.lift ((centralizer (H : Set G)).subgroupOf (normalizer (H : Set G)))
    H.normalizerMonoidHom (by
      -- Elements of `C_G(H)` fix `H`, so they lie in the kernel.
      intro x hx
      rw [Subgroup.normalizerMonoidHom_ker]
      exact hx)

/-- Theorem 7.1(i): `N_G(H)/C_G(H)` embeds into `Aut(H)`. -/
theorem nic_lemma (H : Subgroup G) : Function.Injective (nicHom H) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | _ x =>
    have hx : x ∈ H.normalizerMonoidHom.ker := by
      rw [MonoidHom.mem_ker]
      simpa [nicHom] using hq
    -- The kernel of the normalizer map is the centralizer of `H`.
    rw [Subgroup.normalizerMonoidHom_ker] at hx
    exact (QuotientGroup.eq_one_iff x).mpr hx

end NIC

end GroupTheoryBook.Chapter7
