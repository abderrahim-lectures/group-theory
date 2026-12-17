import Mathlib

/-!
# GroupTheoryBook.Chapter6.NormalEndomorphisms

Lean companion for Chapter 6, Finite Direct Products: normal endomorphisms
of a group and their closure properties.
-/

namespace GroupTheoryBook.Chapter6

open scoped DirectSum

universe u v

/-- An endomorphism is normal when it commutes with every conjugation. -/
def NormalEndomorphism {G : Type*} [Group G] (φ : G →* G) : Prop :=
  ∀ a x : G, φ (a * x * a⁻¹) = a * φ x * a⁻¹

/-- A composite of normal endomorphisms is normal. -/
theorem normalEndomorphism_comp {G : Type*} [Group G] {φ ψ : G →* G}
    (hφ : NormalEndomorphism φ) (hψ : NormalEndomorphism ψ) :
    NormalEndomorphism (φ.comp ψ) := by
  intro a x
  simp only [MonoidHom.comp_apply]
  rw [hψ a x, hφ a (ψ x)]

/-- The image of a normal subgroup under a normal endomorphism is normal. -/
theorem normalEndomorphism_map_normal {G : Type*} [Group G] (φ : G →* G)
    (hφ : NormalEndomorphism φ) (H : Subgroup G) [H.Normal] :
    (H.map φ).Normal := by
  refine ⟨fun n hn g => ?_⟩
  -- Write the element of the image as φ h, then conjugate inside the image.
  rcases hn with ⟨h, hh, rfl⟩
  rw [← hφ g h]
  exact ⟨g * h * g⁻¹, Subgroup.Normal.conj_mem (H := H) h hh g, rfl⟩

/-- The inverse of a normal automorphism is normal. -/
theorem normalEndomorphism_inv {G : Type*} [Group G] (e : G ≃* G)
    (he : NormalEndomorphism e.toMonoidHom) :
    NormalEndomorphism e.symm.toMonoidHom := by
  intro a x
  apply e.injective
  change e (e.symm (a * x * a⁻¹)) = e (a * e.symm x * a⁻¹)
  rw [e.apply_symm_apply]
  -- Apply e on both sides and use the normality of e.
  simpa using (he a (e.symm x)).symm

/-- A pointwise product of two normal endomorphisms is normal. -/
theorem normalEndomorphism_pointwise_mul {G : Type*} [Group G] {φ ψ : G →* G}
    (hφ : NormalEndomorphism φ) (hψ : NormalEndomorphism ψ) :
    ∀ a x : G,
      φ (a * x * a⁻¹) * ψ (a * x * a⁻¹) = a * (φ x * ψ x) * a⁻¹ := by
  intro a x
  rw [hφ a x, hψ a x]
  calc
    a * φ x * a⁻¹ * (a * ψ x * a⁻¹) =
        a * φ x * (a⁻¹ * a) * ψ x * a⁻¹ := by
      -- Regroup the four factors so that a⁻¹ * a stands together.
      simp only [mul_assoc]
    _ = a * (φ x * ψ x) * a⁻¹ := by
      rw [inv_mul_cancel, mul_one]
      simp only [mul_assoc]

/-- For a finite group, an endomorphism is injective iff it is surjective. -/
theorem normalEndomorphism_injective_iff_surjective_finite {G : Type*} [Group G]
    [Finite G] (φ : G →* G) : Function.Injective φ ↔ Function.Surjective φ :=
  Finite.injective_iff_surjective

end GroupTheoryBook.Chapter6
