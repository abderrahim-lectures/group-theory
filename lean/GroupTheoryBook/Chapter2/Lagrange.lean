/-
# GroupTheoryBook.Chapter2.Lagrange

Lagrange's theorem, order of an element, and groups of prime order.
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Chapter 2: The Isomorphism Theorems

Lagrange's theorem, its corollaries on element order and prime order, and
Fermat's little theorem in ZMod p.
-/
namespace GroupTheoryBook.Chapter2

universe u

noncomputable section

/-- Theorem 2.11 (Lagrange): the order of a subgroup divides the group order. -/
theorem lagrange {G : Type u} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card H ∣ Nat.card G ∧ H.index = Nat.card G / Nat.card H :=
  ⟨⟨H.index, by rw [← H.card_mul_index, mul_comm]⟩, H.index_eq_card_div⟩

/-- Corollary 2.12: the order of an element divides the group order. -/
theorem order_dvd_card {G : Type u} [Group G] [Finite G] (a : G) :
    orderOf a ∣ Nat.card G :=
  orderOf_dvd_natCard a

/-- Corollary 2.13: a group of prime order is cyclic. -/
theorem cyclic_of_prime_card {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    (h : Nat.card G = p) : IsCyclic G :=
  isCyclic_of_prime_card h

/-- Corollary 2.14 (Fermat): a ^ p = a in ZMod p. -/
theorem fermat_little (p : ℕ) [Fact p.Prime] (a : ZMod p) : a ^ p = a :=
  ZMod.pow_card a

end

end GroupTheoryBook.Chapter2
