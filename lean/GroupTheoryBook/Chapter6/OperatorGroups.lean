import Mathlib

/-!
# GroupTheoryBook.Chapter6.OperatorGroups

Lean companion for Chapter 6, Finite Direct Products: operator groups
(omega-groups), admissible subgroups and omega-maps.
-/

namespace GroupTheoryBook.Chapter6

open scoped DirectSum

universe u v

/-- An operator group is a group with a family of endomorphisms indexed
by a set `Ω`. -/
structure OmegaGroup (Ω : Type*) (G : Type*) [Group G] where
  act : Ω → G → G
  act_mul : ∀ (ω : Ω) (g h : G), act ω (g * h) = act ω g * act ω h

/-- Every operator fixes the identity of an omega-group. -/
theorem omegaGroup_act_one (Ω : Type*) {G : Type*} [Group G] (X : OmegaGroup Ω G)
    (ω : Ω) : X.act ω 1 = 1 := by
  have h := X.act_mul ω 1 1
  rw [one_mul] at h
  -- Multiply by the inverse to cancel the repeated value X.act ω 1.
  calc X.act ω 1 = (X.act ω 1)⁻¹ * (X.act ω 1 * X.act ω 1) := by
        rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = (X.act ω 1)⁻¹ * X.act ω 1 := by rw [← h]
    _ = 1 := inv_mul_cancel _

/-- A subgroup is admissible when it is closed under all operators. -/
def IsAdmissible (Ω : Type*) {G : Type*} [Group G] (X : OmegaGroup Ω G)
    (H : Subgroup G) : Prop :=
  ∀ ω : Ω, ∀ h ∈ H, X.act ω h ∈ H

/-- The intersection of two admissible subgroups is admissible. -/
theorem isAdmissible_inf (Ω : Type*) {G : Type*} [Group G] (X : OmegaGroup Ω G)
    {H K : Subgroup G} (hH : IsAdmissible Ω X H) (hK : IsAdmissible Ω X K) :
    IsAdmissible Ω X (H ⊓ K) := by
  intro ω x hx
  exact ⟨hH ω x hx.1, hK ω x hx.2⟩

/-- An omega-map is a group homomorphism that commutes with the
operators. -/
structure OmegaMap (Ω : Type*) {G H : Type*} [Group G] [Group H]
    (X : OmegaGroup Ω G) (Y : OmegaGroup Ω H) where
  toMonoidHom : G →* H
  map_act : ∀ (ω : Ω) (g : G), toMonoidHom (X.act ω g) = Y.act ω (toMonoidHom g)

/-- The kernel of an omega-map is an admissible subgroup. -/
theorem omegaMap_ker_admissible (Ω : Type*) {G H : Type*} [Group G] [Group H]
    (X : OmegaGroup Ω G) (Y : OmegaGroup Ω H) (φ : OmegaMap Ω X Y) :
    IsAdmissible Ω X φ.toMonoidHom.ker := by
  intro ω g hg
  change φ.toMonoidHom (X.act ω g) = 1
  rw [φ.map_act ω g]
  have hg' : φ.toMonoidHom g = 1 := hg
  rw [hg']
  -- The operator fixes the identity of the target omega-group.
  exact omegaGroup_act_one Ω Y ω

end GroupTheoryBook.Chapter6
