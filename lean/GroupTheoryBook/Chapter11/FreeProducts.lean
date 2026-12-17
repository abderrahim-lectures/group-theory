/-
Chapter 11: Free Groups and Free Products.
Lean companion for the chapter of the group theory book.
-/
import Mathlib.GroupTheory.Coprod.Basic

namespace GroupTheoryBook.Chapter11

/-- Theorem 11.50: the free product of two groups has the universal property. -/
theorem freeProduct_universal {A B P : Type*} [Group A] [Group B] [Group P]
    (f : A →* P) (g : B →* P) :
    ∃! φ : Monoid.Coprod A B →* P,
      φ.comp Monoid.Coprod.inl = f ∧ φ.comp Monoid.Coprod.inr = g := by
  -- Existence: lift f and g to the free product.
  refine ⟨Monoid.Coprod.lift f g, ⟨?_, ?_⟩, ?_⟩
  · exact Monoid.Coprod.lift_comp_inl f g
  · exact Monoid.Coprod.lift_comp_inr f g
  · intro φ hφ
    -- A homomorphism out of a coproduct is fixed by its two restrictions.
    exact Monoid.Coprod.hom_ext hφ.1 hφ.2

end GroupTheoryBook.Chapter11
