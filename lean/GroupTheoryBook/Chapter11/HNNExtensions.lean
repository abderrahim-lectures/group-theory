/-
Chapter 11: Free Groups and Free Products.
Lean companion for the chapter of the group theory book.
-/
import Mathlib.GroupTheory.HNNExtension

namespace GroupTheoryBook.Chapter11

/-- Theorem 11.78: the universal property of an HNN extension. -/
theorem hnn_universal {G H : Type*} [Group G] [Group H]
    (A B : Subgroup G) (φ : A ≃* B) (f : G →* H) (t : H)
    (h : ∀ a : A, t * f ↑a = f (φ a : G) * t) :
    ∃! F : HNNExtension G A B φ →* H,
      F.comp HNNExtension.of = f ∧ F HNNExtension.t = t := by
  -- Existence: lift f and send the stable letter to t.
  refine ⟨HNNExtension.lift f t h, ⟨?_, ?_⟩, ?_⟩
  · -- The lift agrees with f on the base group.
    exact MonoidHom.ext fun g => HNNExtension.lift_of f t h g
  · -- The lift sends the stable letter to t.
    exact HNNExtension.lift_t f t h
  · intro F hF
    -- A homomorphism out of an HNN extension is fixed by its base and t.
    refine HNNExtension.hom_ext ?_ ?_
    · rw [hF.1]
      exact MonoidHom.ext fun g => (HNNExtension.lift_of f t h g).symm
    · rw [hF.2, HNNExtension.lift_t]

end GroupTheoryBook.Chapter11
