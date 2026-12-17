/-
Chapter 12: The Word Problem.
Lean companion for the chapter of the group theory book.
-/
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.FreeGroup.Basic

namespace GroupTheoryBook.Chapter12

universe u

/-- Theorem 12.2 (free case): a word in a free group is trivial exactly when
its free reduction is empty. -/
theorem free_word_eq_one_iff {α : Type u} [DecidableEq α] (L : List (α × Bool)) :
    FreeGroup.mk L = 1 ↔ FreeGroup.reduce L = [] := by
  constructor
  · intro h
    -- A trivial element has an empty reduced word.
    have h' : (FreeGroup.mk L).toWord = [] := FreeGroup.toWord_eq_nil_iff.mpr h
    rw [FreeGroup.toWord_mk] at h'
    exact h'
  · intro h
    -- The reverse direction uses the same equivalence.
    apply FreeGroup.toWord_eq_nil_iff.mp
    rw [FreeGroup.toWord_mk]
    exact h

/-- Lemma 12.11 (free reduction): an elementary cancellation step does not
change the element of the free group. -/
theorem reduction_preserves_element {α : Type u} {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.Red.Step L₁ L₂) : FreeGroup.mk L₁ = FreeGroup.mk L₂ :=
  -- Quotient soundness: equivalent words represent the same element.
  Quot.sound h

end GroupTheoryBook.Chapter12
