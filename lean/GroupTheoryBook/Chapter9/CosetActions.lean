import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Chapter 9: Transitive actions and coset spaces

A transitive `G`-set is isomorphic to the coset space `G/G_x`.
-/

namespace GroupTheoryBook.Chapter9

universe u v

noncomputable section

/-- A transitive `G`-set is isomorphic to the coset `G`-set `G/G_x`
(Theorem 9.20). -/
def orbitEquivCosets
    (G : Type u) (X : Type v) [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x : X) :
    X ≃ G ⧸ MulAction.stabilizer G x :=
  -- Each `y` lies in the orbit of `x` because the action is transitive.
  (Equiv.ofBijective (fun y : X => (⟨y, by
      rw [MulAction.orbit_eq_univ]; trivial⟩ : MulAction.orbit G x))
    ⟨fun _ _ h => congrArg Subtype.val h, fun ⟨y, _⟩ => ⟨y, rfl⟩⟩).trans
    (MulAction.orbitEquivQuotientStabilizer G x)

end

end GroupTheoryBook.Chapter9
