import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Chapter 3: Orbits, stabilizers, and Burnside's lemma

Lean companion for Chapter 3 of Rotman's *An Introduction to the Theory of
Groups*. This file records the orbit-stabilizer count and Burnside's lemma,
which counts orbits from fixed points.
-/

namespace GroupTheoryBook.Chapter3

/-- Theorem 3.19: the size of the orbit of `x` equals the index of the
stabilizer of `x`. -/
theorem orbit_ncard_eq_index_stabilizer {G X : Type*} [Group G] [MulAction G X]
    (x : X) : (MulAction.orbit G x).ncard = (MulAction.stabilizer G x).index :=
  -- Mathlib states the same count with the two sides swapped.
  (MulAction.index_stabilizer G x).symm

/-- Theorem 3.22 (Burnside's lemma): the sum of the numbers of fixed points
equals the number of orbits times the group order. -/
theorem burnside_lemma {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X]
    [Fintype (MulAction.orbitRel.Quotient G X)]
    [∀ g : G, Fintype (MulAction.fixedBy X g)] :
    (∑ g : G, Fintype.card (MulAction.fixedBy X g)) =
      Fintype.card (MulAction.orbitRel.Quotient G X) * Fintype.card G :=
  -- This is Mathlib's counting lemma for fixed points and orbits.
  MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

end GroupTheoryBook.Chapter3
