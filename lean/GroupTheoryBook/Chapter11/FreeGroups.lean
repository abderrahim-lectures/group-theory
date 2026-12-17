/-
Chapter 11: Free Groups and Free Products.
Lean companion for the chapter of the group theory book.
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace GroupTheoryBook.Chapter11

universe u v

/-- Theorem 11.1: the universal property of a free group. -/
theorem freeGroup_universal {X : Type u} {G : Type v} [Group G] (f : X → G) :
    ∃! φ : FreeGroup X →* G, ∀ x : X, φ (FreeGroup.of x) = f x := by
  -- Existence: the lift of f sends each generator to its image.
  refine ⟨FreeGroup.lift f, ?_, ?_⟩
  · intro x
    -- The lift of f agrees with f on the generators.
    exact FreeGroup.lift_apply_of
  · intro φ hφ
    -- Two homomorphisms that agree on generators are equal.
    refine FreeGroup.ext_hom φ (FreeGroup.lift f) fun a => ?_
    rw [hφ a, FreeGroup.lift_apply_of]

/-- Theorem 11.1: a reduced word is unique in its class. -/
theorem reduced_word_unique {X : Type u} {L₁ L₂ : List (X × Bool)}
    (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂)
    (h : FreeGroup.mk L₁ = FreeGroup.mk L₂) : L₁ = L₂ := by
  -- Both reduced words reduce to the same reduced word M.
  rcases FreeGroup.Red.exact.mp h with ⟨M, hM₁, hM₂⟩
  -- A reduced word equal to M represents M itself.
  have e₁ : M = L₁ := (FreeGroup.IsReduced.red_iff_eq h₁).mp hM₁
  have e₂ : M = L₂ := (FreeGroup.IsReduced.red_iff_eq h₂).mp hM₂
  exact e₁.symm.trans e₂

/-- Corollary 11.2: every group is a quotient of a free group. -/
theorem group_quotient_free (G : Type u) [Group G] :
    ∃ (R : Subgroup (FreeGroup G)) (_ : R.Normal),
      Nonempty (G ≃* FreeGroup G ⧸ R) := by
  -- Evaluate a free group on its own generators.
  let φ : FreeGroup G →* G := FreeGroup.lift id
  -- Every element of G is the image of its generator.
  have hφ : Function.Surjective φ := by
    intro g
    exact ⟨FreeGroup.of g, by exact FreeGroup.lift_apply_of⟩
  -- The first isomorphism theorem gives G ≃* FreeGroup G ⧸ ker φ.
  refine ⟨MonoidHom.ker φ, inferInstance, ?_⟩
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective (φ := φ) hφ).symm⟩

/-- Corollary 11.5: a basis of a free group generates the group. -/
theorem freeGroup_generated_by_basis {X : Type u} :
    Subgroup.closure (Set.range (FreeGroup.of : X → FreeGroup X)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  -- Induction over the construction of x from the generators.
  refine FreeGroup.induction_on x ?_ ?_ ?_ ?_
  · exact Subgroup.one_mem _
  · intro a
    -- Each generator lies in the closure of the generators.
    exact Subgroup.subset_closure ⟨a, rfl⟩
  · intro a _
    -- The closure is closed under inverses.
    exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨a, rfl⟩)
  · intro a b ha hb
    -- The closure is closed under products.
    exact Subgroup.mul_mem _ ha hb

/-- Example 11.1: the free group on one generator is infinite cyclic. -/
def freeGroupUnitEquivInt : FreeGroup Unit ≃* Multiplicative ℤ :=
  -- Mathlib identifies FreeGroup Unit with the integers.
  FreeGroup.mulEquivIntOfUnique

end GroupTheoryBook.Chapter11
