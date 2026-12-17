import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Chapter 4: The Frattini argument

Lean companion for Chapter 4 of Rotman's *An Introduction to the Theory of
Groups*. This file records the Frattini argument for a normal subgroup and a
Sylow subgroup inside it.
-/

namespace GroupTheoryBook.Chapter4

/-- Theorem 4.18 (Frattini argument): if `N` is normal in `G` and `P` is a
Sylow `p`-subgroup of `G` inside `N`, then `G = N_G(P) N`. -/
theorem frattini_argument {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {N : Subgroup G} [N.Normal] (P : Sylow p G) (hP : P ≤ N) :
    Subgroup.normalizer (P : Set G) ⊔ N = ⊤ :=
  -- This is Mathlib's normalizer product form of the Frattini argument.
  Sylow.normalizer_sup_eq_top' P hP

end GroupTheoryBook.Chapter4
