import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Chapter 3: Coset actions

Lean companion for Chapter 3 of Rotman's *An Introduction to the Theory of
Groups*. This file defines the action of a group on its left cosets, locates
the kernel in the subgroup, and embeds a simple group into a symmetric group.
-/

namespace GroupTheoryBook.Chapter3

/-- The homomorphism of `G` into the permutations of the left cosets of `H`. -/
def cosetActionHom (G : Type*) [Group G] (H : Subgroup G) : G →* Equiv.Perm (G ⧸ H) :=
  MulAction.toPermHom G (G ⧸ H)

/-- Theorem 3.14: the kernel of the action on the cosets of `H` lies in `H`. -/
theorem cosetActionHom_ker_le (G : Type*) [Group G] (H : Subgroup G) :
    (cosetActionHom G H).ker ≤ H := by
  -- The kernel is Mathlib's normal core of H.
  rw [cosetActionHom, ← Subgroup.normalCore_eq_ker]
  exact Subgroup.normalCore_le H

/-- Corollary 3.15: a simple group with a proper subgroup `H` embeds into the
permutations of the cosets of `H`. -/
theorem cosetActionHom_injective {G : Type*} [Group G] [IsSimpleGroup G]
    (H : Subgroup G) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
  -- An injective homomorphism has trivial kernel.
  rw [← MonoidHom.ker_eq_bot_iff]
  -- A simple group has no proper nontrivial normal subgroup.
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal
    (MulAction.toPermHom G (G ⧸ H)).ker).resolve_right ?_
  intro htop
  -- If the kernel were everything, then H would be everything.
  apply hH
  rw [eq_top_iff]
  intro g _
  have hmem : g ∈ (MulAction.toPermHom G (G ⧸ H)).ker := by rw [htop]; trivial
  -- The kernel lies in the normal core, which lies in H.
  rw [← Subgroup.normalCore_eq_ker] at hmem
  exact Subgroup.normalCore_le H hmem

end GroupTheoryBook.Chapter3
