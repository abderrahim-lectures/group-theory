import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Chapter 3: Conjugacy classes

Lean companion for Chapter 3 of Rotman's *An Introduction to the Theory of
Groups*. This file defines conjugacy classes, describes the singleton class
by the center, and counts a class by the index of its centralizer.
-/

namespace GroupTheoryBook.Chapter3

/-- The conjugacy class of an element `a` in a group `G`. -/
def conjugacyClass {G : Type*} [Group G] (a : G) : Set G :=
  { y : G | ∃ g : G, g * a * g⁻¹ = y }

/-- A rewrite rule: `y` lies in the conjugacy class of `a` exactly when `y`
is a conjugate of `a`. -/
@[simp]
theorem mem_conjugacyClass {G : Type*} [Group G] {a y : G} :
    y ∈ conjugacyClass a ↔ ∃ g : G, g * a * g⁻¹ = y :=
  Iff.rfl

/-- An element is the only member of its conjugacy class exactly when it lies
in the center. -/
theorem conjugacyClass_eq_singleton_iff_mem_center {G : Type*} [Group G] (a : G) :
    conjugacyClass a = {a} ↔ a ∈ Subgroup.center G := by
  constructor
  · intro h
    -- It is enough to prove that g * a = a * g for every g.
    rw [Subgroup.mem_center_iff]
    intro g
    -- The conjugate g * a * g⁻¹ belongs to the conjugacy class.
    have hmem : g * a * g⁻¹ ∈ conjugacyClass a := ⟨g, rfl⟩
    rw [h, Set.mem_singleton_iff] at hmem
    -- Rewrite g * a as (g * a * g⁻¹) * g.
    calc
      g * a = (g * a * g⁻¹) * g := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = a * g := by rw [hmem]
  · intro h
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      rw [Set.mem_singleton_iff]
      -- Every g commutes with a, so g * a * g⁻¹ = a.
      have hg : g * a = a * g := (Subgroup.mem_center_iff.mp h g)
      rw [hg, mul_assoc, mul_inv_cancel, mul_one]
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      -- The identity conjugates a to a.
      exact ⟨1, by simp⟩

/-- Theorem 3.2: the number of conjugates of `a` equals the index of its
centralizer. -/
theorem card_conjugacyClass_eq_index_centralizer {G : Type*} [Group G] [Finite G]
    (a : G) :
    (conjugacyClass a).ncard = (Subgroup.centralizer {a}).index := by
  -- The conjugacy class is the set of conjugates of a.
  have h : conjugacyClass a = conjugatesOf a := by
    ext y
    rw [mem_conjugacyClass, conjugatesOf, Set.mem_ofPred_eq, isConj_iff]
  rw [h]
  -- Mathlib counts conjugates by the index of the centralizer.
  exact (Subgroup.index_centralizer_eq_ncard a).symm

end GroupTheoryBook.Chapter3
