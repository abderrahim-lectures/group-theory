import Mathlib

/-!
# GroupTheoryBook.Chapter5.DerivedSeries

Lean companion for Chapter 5, Normal Series: the derived series of a group
and its relation to solvability and the lower central series.
-/

namespace GroupTheoryBook.Chapter5

/-- A group is solvable iff some term of its derived series is trivial. -/
theorem solvable_iff_derivedSeries_trivial (G : Type*) [Group G] :
    Group.IsSolvable G ↔ ∃ n : ℕ, Subgroup.derivedSeries G n = ⊥ :=
  Group.isSolvable_def G

/-- Every term of the derived series is a characteristic subgroup. -/
theorem derivedSeries_characteristic (G : Type*) [Group G] (n : ℕ) :
    (Subgroup.derivedSeries G n).Characteristic :=
  Subgroup.derivedSeries_characteristic G n

/-- The derived series lies below the lower central series. -/
theorem derivedSeries_le_lowerCentralSeries (G : Type*) [Group G] (n : ℕ) :
    Subgroup.derivedSeries G n ≤ (⊤ : Subgroup G).lowerCentralSeries n :=
  Subgroup.derivedSeries_le_lowerCentralSeries_top (G := G) n

end GroupTheoryBook.Chapter5
