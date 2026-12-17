import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Chapter 4: The Sylow theorems

Lean companion for Chapter 4 of Rotman's *An Introduction to the Theory of
Groups*. This file records the Sylow theorems: the count modulo `p`, the
conjugacy of Sylow subgroups, the normal case, the order of a Sylow subgroup,
and the existence of subgroups of prime power order.
-/

namespace GroupTheoryBook.Chapter4

/-- Theorem 4.12(ii): the number of Sylow `p`-subgroups is congruent to `1`
modulo `p`. -/
theorem sylow_card_modEq_one (p : ℕ) (G : Type*) [Group G] [Fact p.Prime]
    [Finite (Sylow p G)] : Nat.card (Sylow p G) ≡ 1 [MOD p] :=
  -- This is Mathlib's congruence count for Sylow subgroups.
  card_sylow_modEq_one p G

/-- Theorem 4.12(i): any two Sylow `p`-subgroups are conjugate. -/
theorem sylow_conjugate {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    [Finite (Sylow p G)] (P Q : Sylow p G) : ∃ g : G, g • P = Q := by
  -- All Sylow p-subgroups form one orbit under G.
  have hQ : Q ∈ MulAction.orbit G P := by
    rw [Sylow.orbit_eq_top P]
    trivial
  exact MulAction.mem_orbit_iff.mp hQ

/-- Corollary 4.13: a Sylow `p`-subgroup is normal exactly when it is the
unique Sylow `p`-subgroup. -/
theorem unique_sylow_iff_normal {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    [Finite (Sylow p G)] (P : Sylow p G) :
    Subsingleton (Sylow p G) ↔ (P : Subgroup G).Normal := by
  constructor
  · intro h
    -- Show that every g normalizes P, using the unique Sylow subgroup.
    rw [← Subgroup.normalizer_eq_top_iff]
    rw [eq_top_iff]
    intro g _
    exact Sylow.smul_eq_iff_mem_normalizer.mp (Subsingleton.elim (g • P) P)
  · intro hP
    -- A normal Sylow subgroup is fixed by every conjugation.
    constructor
    intro Q R
    have hQP : Q = P := by
      obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G P Q
      rw [← ha]
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (by
        change a ∈ Subgroup.normalizer ((P : Subgroup G) : Set G)
        rw [Subgroup.normalizer_eq_top_iff.mpr hP]
        trivial)
    have hRP : R = P := by
      obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G P R
      rw [← ha]
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (by
        change a ∈ Subgroup.normalizer ((P : Subgroup G) : Set G)
        rw [Subgroup.normalizer_eq_top_iff.mpr hP]
        trivial)
    rw [hQP, hRP]

/-- Theorem 4.14: a Sylow `p`-subgroup of a group of order `p ^ e * m`, with
`p` not dividing `m`, has order `p ^ e`. -/
theorem sylow_card_eq_prime_pow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {e m : ℕ} (hcard : Nat.card G = p ^ e * m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card P = p ^ e := by
  -- The exponent of p in |G| is e.
  have hfac : Nat.factorization (Nat.card G) p = e := by
    rw [hcard]
    rw [Nat.factorization_mul (pow_ne_zero e (Fact.out : p.Prime).ne_zero) (by
      intro h; rw [h, mul_zero] at hcard; exact Nat.card_pos.ne' hcard)]
    -- p does not divide m, so only the first factor contributes.
    rw [Finsupp.add_apply, Nat.factorization_pow_self (Fact.out : p.Prime),
      Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
  rw [Sylow.card_eq_multiplicity, hfac]

/-- Corollary 4.15: if `p ^ k` divides the order of a finite group `G`, then
`G` has a subgroup of order `p ^ k`. -/
theorem exists_subgroup_card_prime_pow {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hdvd : p ^ n ∣ Nat.card G) :
    ∃ K : Subgroup G, Nat.card K = p ^ n :=
  -- This is Mathlib's Sylow existence theorem for prime power order.
  Sylow.exists_subgroup_card_pow_prime p hdvd

end GroupTheoryBook.Chapter4
