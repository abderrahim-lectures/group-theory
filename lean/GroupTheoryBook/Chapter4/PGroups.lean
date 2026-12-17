import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Chapter 4: Properties of finite p-groups

Lean companion for Chapter 4 of Rotman's *An Introduction to the Theory of
Groups*. This file records the order description of `p`-groups, their
nontrivial centers, the abelian groups of order `p ^ 2`, and the normalizer
and maximal subgroup properties.
-/

namespace GroupTheoryBook.Chapter4

/-- Corollary 4.3: a finite group is a `p`-group if and only if its order is a
power of `p`. -/
theorem isPGroup_iff_card_prime_pow {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] : IsPGroup p G ↔ ∃ n : ℕ, Nat.card G = p ^ n :=
  -- This is Mathlib's order description of finite p-groups.
  IsPGroup.iff_card

/-- Theorem 4.4: a nontrivial finite `p`-group has a nontrivial center. -/
theorem center_nontrivial_of_pGroup {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) [Nontrivial G] [Finite G] :
    Nontrivial (Subgroup.center G) :=
  -- The center is nontrivial for every nontrivial finite p-group.
  hG.center_nontrivial

/-- Corollary 4.5: every group of order `p ^ 2` is abelian. -/
theorem isMulCommutative_of_card_eq_prime_sq {G : Type*} [Group G] {p : ℕ}
    [Fact p.Prime] (hG : Nat.card G = p ^ 2) : IsMulCommutative G :=
  -- Every group of order p ^ 2 is commutative.
  IsPGroup.isMulCommutative_of_card_eq_prime_sq hG

/-- Theorem 4.6(i): a proper subgroup of a finite `p`-group is strictly
contained in its normalizer. -/
theorem proper_subgroup_lt_normalizer {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hG : IsPGroup p G) {H : Subgroup G} (hH : H ≠ ⊤) :
    H < Subgroup.normalizer (H : Set G) := by
  -- Write |G| = p ^ n and |H| = p ^ s.
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨s, hs⟩ := IsPGroup.iff_card.mp (hG.to_subgroup H)
  -- Lagrange's theorem gives s ≤ n.
  have hle : s ≤ n := by
    have hdvd : p ^ s ∣ p ^ n := by
      rw [← hs, ← hn]
      exact H.card_subgroup_dvd_card
    exact (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp
      (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos n) hdvd)
  -- If s = n, then H = G, which is excluded.
  have hslt : s < n := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      apply hH
      rw [Subgroup.eq_top_of_card_eq H (by rw [hs, hn, h])]
  -- The normalizer has order divisible by p ^ (s + 1).
  have hdvd : p ^ (s + 1) ∣ Nat.card G := by
    rw [hn]
    exact pow_dvd_pow p hslt
  have hN_dvd : p ^ (s + 1) ∣ Nat.card (Subgroup.normalizer (H : Set G)) :=
    Sylow.prime_pow_dvd_card_normalizer hdvd hs
  have hN_pos : 0 < Nat.card (Subgroup.normalizer (H : Set G)) := Nat.card_pos
  have hN_ge : p ^ (s + 1) ≤ Nat.card (Subgroup.normalizer (H : Set G)) :=
    Nat.le_of_dvd hN_pos hN_dvd
  -- Compare |H| = p ^ s with |N_G(H)| ≥ p ^ (s + 1).
  have hpow_lt : p ^ s < p ^ (s + 1) :=
    pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt (Nat.lt_succ_self s)
  have hcard_lt : Nat.card H < Nat.card (Subgroup.normalizer (H : Set G)) := by
    rw [hs]
    exact lt_of_lt_of_le hpow_lt hN_ge
  -- H lies in its normalizer and the two orders differ.
  refine lt_of_le_of_ne Subgroup.le_normalizer ?_
  intro heq
  have hcard_eq : Nat.card H = Nat.card (Subgroup.normalizer (H : Set G)) :=
    congrArg (fun K : Subgroup G => Nat.card K) heq
  rw [hcard_eq] at hcard_lt
  exact lt_irrefl _ hcard_lt

/-- Theorem 4.6(ii): every maximal subgroup of a finite `p`-group is normal
and has index `p`. -/
theorem maximal_subgroup_normal_index_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hG : IsPGroup p G) {H : Subgroup G} (hH : IsCoatom H) :
    H.Normal ∧ H.index = p := by
  -- A p-group is nilpotent, which gives the normalizer step below.
  have : Group.IsNilpotent G := hG.isNilpotent
  constructor
  · -- A maximal subgroup is proper, so its normalizer is larger.
    have hlt : H < Subgroup.normalizer (H : Set G) :=
      proper_subgroup_lt_normalizer hG hH.1
    have htop : Subgroup.normalizer (H : Set G) = ⊤ := hH.2 _ hlt
    exact Subgroup.normalizer_eq_top_iff.mp htop
  · -- Mathlib identifies coatoms of p-groups with subgroups of index p.
    exact (IsPGroup.isCoatom_iff_index_eq_prime hG).mp hH

end GroupTheoryBook.Chapter4
