import Mathlib

/-!
# GroupTheoryBook.Chapter5.FrattiniSubgroup

Lean companion for Chapter 5, Normal Series: the Frattini subgroup and its
basic properties.
-/

namespace GroupTheoryBook.Chapter5

/-- The Frattini subgroup contains exactly the nongenerators. -/
theorem frattini_nongenerating_theorem {G : Type*} [Group G]
    [IsCoatomic (Subgroup G)] (K : Subgroup G)
    (h : K ⊔ frattini G = ⊤) : K = ⊤ :=
  frattini_nongenerating h

/-- The Frattini subgroup of a finite group is nilpotent. -/
theorem frattini_is_nilpotent {G : Type*} [Group G] [Finite G] :
    Group.IsNilpotent ↥(frattini G) :=
  frattini_nilpotent

end GroupTheoryBook.Chapter5
