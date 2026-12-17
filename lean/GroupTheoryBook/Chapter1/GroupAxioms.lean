/-
# GroupTheoryBook.Chapter1.GroupAxioms

Uniqueness of the identity and inverses, the short group axioms, and powers.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.MinimalAxioms

/-! # Chapter 1: Groups and Homomorphisms

Uniqueness of the identity and inverses, the short axioms for a group, and
laws of integer powers.
-/
namespace GroupTheoryBook.Chapter1

universe u

noncomputable section

/-- Theorem 1.10: the identity of a group is unique. -/
theorem identity_unique {G : Type u} [Group G] (e : G) (he : ∀ x : G, e * x = x) :
    e = 1 :=
  (mul_one e).symm.trans (he 1)

/-- Theorem 1.10: the inverse of an element of a group is unique. -/
theorem inverse_unique {G : Type u} [Group G] {a b c : G}
    (hab : a * b = 1) (hca : c * a = 1) : b = c := by
  -- Rewrite b through the left identity, then replace c * a by 1.
  calc b = 1 * b := (one_mul b).symm
    _ = (c * a) * b := by rw [hca]
    _ = c * (a * b) := by rw [mul_assoc]
    _ = c * 1 := by rw [hab]
    _ = c := mul_one c

/-- Theorem 1.12: a semigroup with a left identity and left inverses is a group. -/
@[instance_reducible]
def groupOfLeftIdentityAndLeftInverse {G : Type u} [Mul G]
    (assoc : ∀ a b c : G, (a * b) * c = a * (b * c))
    (e : G) (one_mul : ∀ a : G, e * a = a)
    (inv : ∀ a : G, ∃ b : G, b * a = e) : Group G :=
  -- Choose a left inverse for each element.
  letI : One G := ⟨e⟩
  letI : Inv G := ⟨fun a => Classical.choose (inv a)⟩
  -- The chosen left inverses supply the left inverse axiom.
  haveI : Group G :=
    Group.ofLeftAxioms assoc one_mul fun a => Classical.choose_spec (inv a)
  inferInstance

/-- Corollary 1.9 and Exercise 1.30: laws of integer powers. -/
theorem powers_add_and_mul {G : Type u} [Group G] (a : G) (m n : ℤ) :
    a ^ (m + n) = a ^ m * a ^ n ∧ (a ^ m) ^ n = a ^ (m * n) :=
  ⟨zpow_add a m n, (zpow_mul a m n).symm⟩

end

end GroupTheoryBook.Chapter1
