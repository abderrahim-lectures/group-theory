/-
# GroupTheoryBook.Chapter1.PermutationSign

The sign homomorphism on permutations and the sign of a transposition.
-/
import Mathlib.GroupTheory.Perm.Sign

/-! # Chapter 1: Groups and Homomorphisms

The sign map on permutations and the sign of a transposition.
-/
namespace GroupTheoryBook.Chapter1

universe u

noncomputable section

/-- Theorem 1.6: the sign map is a homomorphism. -/
theorem sign_mul {α : Type u} [DecidableEq α] [Fintype α] (σ τ : Equiv.Perm α) :
    Equiv.Perm.sign (σ * τ) = Equiv.Perm.sign σ * Equiv.Perm.sign τ :=
  map_mul Equiv.Perm.sign σ τ

/-- A transposition has sign -1. -/
theorem sign_swap {α : Type u} [DecidableEq α] [Fintype α] {x y : α} (h : x ≠ y) :
    Equiv.Perm.sign (Equiv.swap x y) = -1 :=
  Equiv.Perm.sign_swap h

end

end GroupTheoryBook.Chapter1
