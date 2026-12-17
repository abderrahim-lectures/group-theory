/-
Chapter 11: Free Groups and Free Products.
Lean companion for the chapter of the group theory book.
-/
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

namespace GroupTheoryBook.Chapter11

universe u

/-- Theorem 11.44: every subgroup of a free group is free. -/
theorem nielsen_schreier {X : Type u} (H : Subgroup (FreeGroup X)) :
    IsFreeGroup H :=
  -- This is the Nielsen-Schreier theorem in Mathlib.
  Subgroup.isFreeGroupOfIsFreeGroup H

end GroupTheoryBook.Chapter11
