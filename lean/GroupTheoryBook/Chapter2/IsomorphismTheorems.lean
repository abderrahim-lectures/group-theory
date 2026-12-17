/-
# GroupTheoryBook.Chapter2.IsomorphismTheorems

The first, second, third, and correspondence isomorphism theorems, and the
quotient of a product.
-/
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Chapter 2: The Isomorphism Theorems

The first, second, third, and correspondence isomorphism theorems, and the
quotient of a direct product by a product of subgroups.
-/
namespace GroupTheoryBook.Chapter2

universe u

noncomputable section

/-- Theorem 2.24 (First Isomorphism Theorem). -/
def first_isomorphism {G H : Type u} [Group G] [Group H]
    (f : G →* H) : G ⧸ f.ker ≃* f.range :=
  QuotientGroup.quotientKerEquivRange f

/-- Theorem 2.26 (Second Isomorphism Theorem). -/
def second_isomorphism {G : Type u} [Group G] (N T : Subgroup G)
    [N.Normal] : T ⧸ N.subgroupOf T ≃* (T ⊔ N : Subgroup G) ⧸ N.subgroupOf (T ⊔ N) :=
  QuotientGroup.quotientInfEquivProdNormalQuotient T N

/-- Theorem 2.27 (Third Isomorphism Theorem). -/
def third_isomorphism {G : Type u} [Group G] (N M : Subgroup G)
    [N.Normal] [M.Normal] (h : N ≤ M) :
    (G ⧸ N) ⧸ M.map (QuotientGroup.mk' N) ≃* G ⧸ M :=
  QuotientGroup.quotientQuotientEquivQuotient N M h

/-- Theorem 2.28 (Correspondence Theorem). -/
def correspondenceTheorem {G : Type u} [Group G] (K : Subgroup G) [K.Normal] :
    Subgroup (G ⧸ K) ≃o Set.Ici K :=
  QuotientGroup.comapMk'OrderIso K

/-- Theorem 2.30: (G × H)/(A × B) is isomorphic to (G/A) × (H/B). -/
def product_quotient {G H : Type u} [Group G] [Group H]
    (A : Subgroup G) (B : Subgroup H) [A.Normal] [B.Normal] :
    (G × H) ⧸ (A.prod B) ≃* (G ⧸ A) × (H ⧸ B) :=
  QuotientGroup.prodMulEquiv A B

end

end GroupTheoryBook.Chapter2
