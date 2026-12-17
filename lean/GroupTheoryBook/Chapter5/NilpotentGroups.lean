import Mathlib

/-!
# GroupTheoryBook.Chapter5.NilpotentGroups

Lean companion for Chapter 5, Normal Series: nilpotent groups, finite
p-groups and the normalizer condition.
-/

namespace GroupTheoryBook.Chapter5

/-- Every finite p-group is nilpotent. -/
theorem pgroup_is_nilpotent {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact (Nat.Prime p)] (h : IsPGroup p G) : Group.IsNilpotent G :=
  h.isNilpotent

/-- Every finite p-group is solvable. -/
theorem pgroup_is_solvable {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact (Nat.Prime p)] (h : IsPGroup p G) : Group.IsSolvable G :=
  -- A nilpotent group is solvable, so pass the nilpotence instance along.
  haveI := h.isNilpotent
  inferInstance

/-- Every nilpotent group is solvable. -/
theorem nilpotent_is_solvable (G : Type*) [Group G] [Group.IsNilpotent G] :
    Group.IsSolvable G :=
  inferInstance

/-- Every nilpotent group satisfies the normalizer condition. -/
theorem normalizer_condition_of_nilpotent {G : Type*} [Group G]
    [Group.IsNilpotent G] : NormalizerCondition G :=
  Group.normalizerCondition_of_isNilpotent

end GroupTheoryBook.Chapter5
