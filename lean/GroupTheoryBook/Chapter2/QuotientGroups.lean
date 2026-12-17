/-
# GroupTheoryBook.Chapter2.QuotientGroups

Normal kernels, quotient group size, and the commutator subgroup.
-/
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Chapter 2: The Isomorphism Theorems

Normal kernels, the size of a quotient group, the quotient map, and the
commutator subgroup.
-/
namespace GroupTheoryBook.Chapter2

universe u

noncomputable section

/-- Example 2.2: the kernel of a homomorphism is normal. -/
theorem normal_kernel {G H : Type u} [Group G] [Group H] (f : G →* H) :
    f.ker.Normal :=
  inferInstance

/-- Theorem 2.21: the quotient group has as many elements as the index. -/
theorem quotient_card {G : Type u} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] : Nat.card (G ⧸ N) = N.index :=
  (Subgroup.index_eq_card N).symm

/-- Corollary 2.22: the natural map is surjective with kernel N. -/
theorem quotient_mk_surjective_kernel {G : Type u} [Group G] (N : Subgroup G)
    [N.Normal] :
    Function.Surjective (QuotientGroup.mk' N) ∧ (QuotientGroup.mk' N).ker = N :=
  ⟨QuotientGroup.mk'_surjective N, QuotientGroup.ker_mk' N⟩

/-- Theorem 2.23: the commutator subgroup is normal, and G/H is abelian iff
G' ≤ H. -/
theorem commutator_theorem (G : Type u) [Group G] :
    (commutator G).Normal ∧
      ∀ (H : Subgroup G) [H.Normal],
        IsMulCommutative (G ⧸ H) ↔ commutator G ≤ H :=
  ⟨inferInstance, fun H _ =>
    Subgroup.Normal.quotient_commutative_iff_commutator_le (N := H)⟩

end

end GroupTheoryBook.Chapter2
