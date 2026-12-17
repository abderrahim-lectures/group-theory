import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Chapter 9: Orbits and the orbit-stabilizer theorem

Orbits of a group action are equal or disjoint, and the orbit-stabilizer
formula counts a transitive finite `G`-set.
-/

namespace GroupTheoryBook.Chapter9

universe u v

/-- Orbit-stabilizer theorem: for a transitive finite `G`-set of degree `n`,
`|G| = n |G_x|`. -/
theorem card_eq_degree_mul_card_stabilizer
    (G : Type u) (X : Type v) [Group G] [MulAction G X] [Fintype G] [Fintype X]
    [MulAction.IsPretransitive G X] (x : X) :
    Nat.card G = Nat.card X * Nat.card (MulAction.stabilizer G x) := by
  classical
  -- Write every cardinality as a finite type cardinality.
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := G) (X := X) x
  -- The orbit of `x` is the whole type `X` by transitivity.
  have hx : Fintype.card (MulAction.orbit G x) = Fintype.card X := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, MulAction.orbit_eq_univ]
    exact Nat.card_congr (Equiv.Set.univ X)
  rw [← hx]
  exact h.symm

/-- Orbits of a `G`-set are equal or separate (Theorem 9.1). -/
theorem orbit_eq_or_separate
    (G : Type u) (X : Type v) [Group G] [MulAction G X] (x y : X) :
    MulAction.orbit G x = MulAction.orbit G y ∨
      Disjoint (MulAction.orbit G x) (MulAction.orbit G y) := by
  by_cases h : y ∈ MulAction.orbit G x
  · -- If `y` lies in the orbit of `x`, the two orbits are equal.
    left
    exact MulAction.orbit_eq_iff.mpr (MulAction.mem_orbit_symm.mp h)
  · -- Otherwise the two orbits are disjoint.
    right
    rw [Set.disjoint_left]
    intro z hzx hzy
    apply h
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hzx
    obtain ⟨g', hg'⟩ := MulAction.mem_orbit_iff.mp hzy
    refine ⟨g'⁻¹ * g, ?_⟩
    -- Move `g'⁻¹` past `g` to bring `x` to `y`.
    calc (g'⁻¹ * g) • x = g'⁻¹ • (g • x) := by rw [mul_smul]
      _ = g'⁻¹ • (g' • y) := by rw [hg']
      _ = y := by rw [← mul_smul, inv_mul_cancel, one_smul]

end GroupTheoryBook.Chapter9
