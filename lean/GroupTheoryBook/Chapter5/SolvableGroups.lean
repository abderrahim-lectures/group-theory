import Mathlib

/-!
# GroupTheoryBook.Chapter5.SolvableGroups

Lean companion for Chapter 5, Normal Series: basic properties of solvable
groups, their subgroups, quotients and extensions.
-/

namespace GroupTheoryBook.Chapter5

/-- The symmetric group on at least five letters is not solvable. -/
theorem perm_not_solvable (n : ℕ) (hn : 5 ≤ n) :
    ¬ Group.IsSolvable (Equiv.Perm (Fin n)) := by
  apply Equiv.Perm.not_isSolvable
  simpa using hn

/-- Every subgroup of a solvable group is solvable. -/
theorem subgroup_solvable {G : Type*} [Group G] [Group.IsSolvable G]
    (H : Subgroup G) : Group.IsSolvable H :=
  inferInstance

/-- Every quotient of a solvable group is solvable. -/
theorem quotient_solvable {G : Type*} [Group G] [Group.IsSolvable G]
    (H : Subgroup G) [H.Normal] : Group.IsSolvable (G ⧸ H) :=
  inferInstance

/-- If a normal subgroup and its quotient are solvable, then the group is
solvable. -/
theorem solvable_extension {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    [Group.IsSolvable H] [Group.IsSolvable (G ⧸ H)] :
    Group.IsSolvable G :=
  Group.isSolvable_of_subgroup_quotient H

/-- A simple group is solvable iff it is abelian. -/
theorem simple_solvable_iff_comm (G : Type*) [Group G] [IsSimpleGroup G] :
    (∀ a b : G, a * b = b * a) ↔ Group.IsSolvable G :=
  IsSimpleGroup.comm_iff_isSolvable

end GroupTheoryBook.Chapter5
