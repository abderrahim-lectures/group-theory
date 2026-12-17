import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Chapter 4: Cauchy's theorem

Lean companion for Chapter 4 of Rotman's *An Introduction to the Theory of
Groups*. This file records Cauchy's theorem and its abelian case: a finite
group whose order is divisible by a prime `p` has an element of order `p`.
-/

namespace GroupTheoryBook.Chapter4

/-- Lemma 4.1: a finite abelian group whose order is divisible by `p`
contains an element of order `p`. -/
theorem abelian_exists_orderOf_prime {G : Type*} [CommGroup G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hdvd : p ∣ Nat.card G) : ∃ x : G, orderOf x = p :=
  -- Mathlib states the lemma for a general group, so it covers this case.
  exists_prime_orderOf_dvd_card' p hdvd

/-- Theorem 4.2 (Cauchy): a finite group whose order is divisible by `p`
contains an element of order `p`. -/
theorem cauchy_element_orderOf {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hdvd : p ∣ Nat.card G) : ∃ x : G, orderOf x = p :=
  -- This is Mathlib's Cauchy theorem on elements of prime order.
  exists_prime_orderOf_dvd_card' p hdvd

end GroupTheoryBook.Chapter4
