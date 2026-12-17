/-
# GroupTheoryBook.Chapter1.Permutations

Permutations of a type and their decomposition into disjoint cycles.
-/
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! # Chapter 1: Groups and Homomorphisms

Permutations of a type, their products, and cycle decompositions.
-/
namespace GroupTheoryBook.Chapter1

universe u

noncomputable section

/-- Definition 1.1: a permutation of a type X is a bijection X -> X. -/
def permutation (X : Type u) := Equiv.Perm X

/-- Exercise 1.3: composition of permutations is associative. -/
theorem perm_mul_assoc {X : Type u} (σ τ υ : Equiv.Perm X) :
    (σ * τ) * υ = σ * (τ * υ) :=
  mul_assoc σ τ υ

/-- Theorem 1.1: every permutation is a product of pairwise disjoint cycles. -/
theorem factor_into_disjoint_cycles {α : Type u} [DecidableEq α] [Fintype α]
    (σ : Equiv.Perm α) :
    (∀ c ∈ σ.cycleFactorsFinset, c.IsCycle) ∧
    (σ.cycleFactorsFinset : Set (Equiv.Perm α)).Pairwise Equiv.Perm.Disjoint ∧
    σ.cycleFactorsFinset.noncommProd id σ.cycleFactorsFinset_mem_commute = σ :=
  ⟨fun _ hc => (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1,
    Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ,
    Equiv.Perm.cycleFactorsFinset_noncommProd σ⟩

end

end GroupTheoryBook.Chapter1
