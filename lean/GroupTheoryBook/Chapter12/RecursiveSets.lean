/-
Chapter 12: The Word Problem.
Lean companion for the chapter of the group theory book.
-/
import Mathlib.Computability.Halting

namespace GroupTheoryBook.Chapter12

/-- Definition 12.5: Post's theorem, a set is recursive exactly when it and
its complement are recursively enumerable. -/
theorem recursive_iff_re_and_compl_re (E : Set ℕ) :
    ComputablePred (fun n => n ∈ E) ↔
      REPred (fun n => n ∈ E) ∧ REPred (fun n => n ∉ E) :=
  -- Post's theorem is this equivalence in Mathlib.
  ComputablePred.computable_iff_re_compl_re'

/-- Theorem 12.1: the halting set is recursively enumerable and not
recursive. -/
theorem halting_set_not_recursive :
    REPred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) ∧
      ¬ ComputablePred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) :=
  -- The first part gives r.e.; the second part gives not recursive.
  ⟨ComputablePred.halting_problem_re 0, ComputablePred.halting_problem 0⟩

end GroupTheoryBook.Chapter12
