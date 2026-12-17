import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Divisible

/-!
# Chapter 10: Free abelian groups

Universal properties of free abelian groups, their projective property,
subgroups of free abelian groups of finite rank, and homs out of `ℤ`.
-/

namespace GroupTheoryBook.Chapter10

universe u v

/-- Theorem 10.11: the universal property of a free abelian group. -/
theorem freeAbelian_universal {X : Type u} {G : Type v} [AddCommGroup G] (f : X → G) :
    ∃! φ : FreeAbelianGroup X →+ G, ∀ x, φ (FreeAbelianGroup.of x) = f x := by
  refine ⟨FreeAbelianGroup.lift f, fun x => FreeAbelianGroup.lift_apply_of f x, ?_⟩
  intro φ hφ
  -- Two maps from a free abelian group agree when they agree on generators.
  exact FreeAbelianGroup.lift_ext φ (FreeAbelianGroup.lift f)
    (fun x => (hφ x).trans (FreeAbelianGroup.lift_apply_of f x).symm)

/-- Corollary 10.12: every abelian group is a quotient of a free abelian group. -/
theorem exists_surjective_freeAbelian (G : Type u) [AddCommGroup G] :
    ∃ φ : FreeAbelianGroup G →+ G, Function.Surjective φ := by
  refine ⟨FreeAbelianGroup.lift id, fun g => ⟨FreeAbelianGroup.of g, ?_⟩⟩
  -- The lift of the identity sends each generator to itself.
  exact FreeAbelianGroup.lift_apply_of id g

/-- Theorem 10.15: free abelian groups have the projective property. -/
theorem freeAbelian_projective {X : Type u} {B C : Type v} [AddCommGroup B]
    [AddCommGroup C] (β : B →+ C) (hβ : Function.Surjective β)
    (α : FreeAbelianGroup X →+ C) :
    ∃ γ : FreeAbelianGroup X →+ B, β.comp γ = α := by
  classical
  -- Choose a preimage in `B` for each generator of the free group.
  have h : ∀ x : X, ∃ b : B, β b = α (FreeAbelianGroup.of x) :=
    fun x => hβ (α (FreeAbelianGroup.of x))
  refine ⟨FreeAbelianGroup.lift fun x => (h x).choose, ?_⟩
  refine FreeAbelianGroup.lift_ext _ _ fun x => ?_
  rw [AddMonoidHom.comp_apply, FreeAbelianGroup.lift_apply_of]
  exact (h x).choose_spec

/-- Corollary 10.16: if `G/H` is free abelian, then `H` is a direct summand. -/
theorem kernel_isDirectSummand_of_free_quotient {G : Type u} {X : Type u}
    [AddCommGroup G] (β : G →+ FreeAbelianGroup X) (hβ : Function.Surjective β) :
    ∃ K : AddSubgroup G, β.ker ⊓ K = ⊥ ∧ β.ker ⊔ K = ⊤ := by
  classical
  -- A section of `β` comes from the projective property.
  obtain ⟨γ, hγ⟩ :=
    freeAbelian_projective β hβ (AddMonoidHom.id (FreeAbelianGroup X))
  have hγβ : ∀ y : FreeAbelianGroup X, β (γ y) = y := fun y => by
    have := congrFun (congrArg DFunLike.coe hγ) y
    simpa using this
  refine ⟨AddMonoidHom.range γ, ?_, ?_⟩
  · -- The kernel meets the range of the section only at zero.
    rw [eq_bot_iff]
    intro x hx
    rw [AddSubgroup.mem_inf] at hx
    obtain ⟨hxker, hxk⟩ := hx
    rw [AddMonoidHom.mem_range] at hxk
    obtain ⟨y, hy⟩ := hxk
    have hx0 : β (γ y) = 0 := by
      rw [hy]
      exact (AddMonoidHom.mem_ker).mp hxker
    have hy0 : y = 0 := by
      rw [hγβ y] at hx0
      exact hx0
    simp [← hy, hy0]
  · -- Every element splits as a kernel part plus a range part.
    rw [eq_top_iff]
    intro x _
    have hmem : γ (β x) ∈ AddMonoidHom.range γ := ⟨β x, rfl⟩
    have hker : x - γ (β x) ∈ β.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hγβ, sub_self]
    have hx : x = (x - γ (β x)) + γ (β x) := by abel
    rw [hx]
    exact AddSubgroup.add_mem _
      (AddSubgroup.mem_sup_left hker) (AddSubgroup.mem_sup_right hmem)

/-- Theorem 10.17: every subgroup of a free abelian group of finite rank is
free abelian. -/
theorem subgroup_free_of_finite_rank (n : ℕ) (H : AddSubgroup (Fin n → ℤ)) :
    ∃ m : ℕ, Nonempty (H ≃+ (Fin m → ℤ)) := by
  classical
  -- Over a PID every submodule of a free module has a basis.
  obtain ⟨m, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin n))
    (AddSubgroup.toIntSubmodule H)
  exact ⟨m, ⟨b.equivFun.toAddEquiv⟩⟩

/-- Example 10.17: `Hom(ℤ, G) ≃ G`. -/
def homIntEquiv (G : Type u) [AddCommGroup G] : (ℤ →+ G) ≃+ G where
  toFun f := f 1
  invFun g := zmultiplesHom G g
  left_inv f := by
    -- A hom from `ℤ` is determined by its value at `1`.
    refine AddMonoidHom.ext fun n => ?_
    simpa using (AddMonoidHom.apply_int G f n).symm
  right_inv g := by
    simp [zmultiplesHom]
  map_add' f g := rfl

end GroupTheoryBook.Chapter10
