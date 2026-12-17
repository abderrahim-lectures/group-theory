import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Divisible

/-!
# Chapter 10: Pure subgroups

Purity of a subgroup, the torsion-free quotient case, and lifting elements
of order `n` from a quotient.
-/

namespace GroupTheoryBook.Chapter10

universe u v

/-- Definition 10.13: a subgroup `S` is pure if `S ∩ nG = nS` for every
natural number `n`. -/
def IsPure {G : Type u} [AddCommGroup G] (S : AddSubgroup G) : Prop :=
  ∀ (n : ℕ) (s : G), s ∈ S → (∃ g : G, n • g = s) → ∃ s' ∈ S, n • s' = s

/-- Example 10.10: if `G/S` is torsion-free, then `S` is pure. -/
theorem isPure_of_quotient_torsionFree {G : Type u} [AddCommGroup G]
    (S : AddSubgroup G) [IsAddTorsionFree (G ⧸ S)] : IsPure S := by
  intro n s hs hdiv
  obtain ⟨g, rfl⟩ := hdiv
  by_cases hn : n = 0
  · -- For `n = 0` the zero element is a witness.
    subst hn
    exact ⟨0, S.zero_mem, by simp⟩
  · -- For `n ≠ 0`, `n • g` lies in `S`, so `g + S` is killed by `n`.
    have hq : n • (QuotientAddGroup.mk g : G ⧸ S) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul S]
      exact (QuotientAddGroup.eq_zero_iff (N := S) (n • g)).mpr hs
    have hzero : (QuotientAddGroup.mk g : G ⧸ S) = 0 := by
      refine IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (n := n) hn
        (add_comm _ _) ?_
      rw [hq, nsmul_zero]
    have hgS : g ∈ S := (QuotientAddGroup.eq_zero_iff (N := S) g).mp hzero
    exact ⟨g, hgS, rfl⟩

/-- Lemma 10.32: for a pure subgroup `S` and an element of `G/S` killed by
`n`, there is a lift that is also killed by `n`. -/
theorem pure_lift_order {G : Type u} [AddCommGroup G] (S : AddSubgroup G)
    (hS : IsPure S) {n : ℕ} (_hn : n ≠ 0) (y : G ⧸ S) (hy : n • y = 0) :
    ∃ x : G, QuotientAddGroup.mk x = y ∧ n • x = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hxeq : (QuotientAddGroup.mk (n • x) : G ⧸ S) = 0 := by
    rw [QuotientAddGroup.mk_nsmul S]
    exact hy
  -- The element `n • x` lies in `S`.
  have hxS : n • x ∈ S := (QuotientAddGroup.eq_zero_iff (N := S) (n • x)).mp hxeq
  obtain ⟨s', hs', hns'⟩ := hS n (n • x) hxS ⟨x, rfl⟩
  -- Subtract `s'` from `x` to kill `n` without changing the coset.
  refine ⟨x - s', ?_, ?_⟩
  · have hs0 : (QuotientAddGroup.mk s' : G ⧸ S) = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := S) s').mpr hs'
    rw [QuotientAddGroup.mk_sub S, hs0, sub_zero]
  · rw [nsmul_sub, hns', sub_self]

end GroupTheoryBook.Chapter10
