import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Chapter 9: Faithful and transitive actions

Faithful actions, `k`-transitive actions and the link from double
transitivity to primitivity.
-/

namespace GroupTheoryBook.Chapter9

universe u v

/-- A `G`-set is faithful when only the identity fixes every point. -/
def IsFaithfulAction (G : Type u) (X : Type v) [Group G] [MulAction G X] : Prop :=
  ∀ g : G, (∀ x : X, g • x = x) → g = 1

/-- A `G`-set is `k`-transitive when every ordered list of `k` distinct points
can be moved to every other such list. -/
def IsKTransitiveAction (G : Type u) (X : Type v) [Group G] [MulAction G X]
    (k : ℕ) : Prop :=
  MulAction.IsMultiplyPretransitive G X k

/-- A doubly transitive `G`-set is primitive (Theorem 9.12). -/
theorem twoTransitive_imp_primitive
    (G : Type u) (X : Type v) [Group G] [MulAction G X]
    (h : IsKTransitiveAction G X 2) : MulAction.IsPreprimitive G X :=
  -- Double transitivity gives preprimitivity directly in Mathlib.
  (MulAction.isPreprimitive_of_is_two_pretransitive h : MulAction.IsPreprimitive G X)

end GroupTheoryBook.Chapter9
