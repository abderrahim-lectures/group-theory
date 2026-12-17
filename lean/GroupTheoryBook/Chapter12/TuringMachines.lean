/-
Chapter 12: The Word Problem.
Lean companion for the chapter of the group theory book.
-/
import Mathlib.Data.Finset.Card

namespace GroupTheoryBook.Chapter12

/-- The action of a quadruple: print a symbol, move right, or move left. -/
inductive QuadKind (Q S : Type) where
  | print (s t : S) (q' : Q)
  | right (s : S) (q' : Q)
  | left (s : S) (q' : Q)

/-- Definition 12.1: a quadruple starts with a state and a scanned symbol,
and then prescribes one of the three moves. -/
structure Quad (Q S : Type) where
  q : Q
  s : S
  kind : QuadKind Q S

/-- A Turing machine is a finite set of quadruples (Definition 12.1). -/
structure TuringMachine (Q S : Type) where
  quads : Finset (Quad Q S)

/-- Does a quadruple start with state `q` and scanned symbol `s`? -/
def quadStarts {Q S : Type} [DecidableEq Q] [DecidableEq S]
    (d : Quad Q S) (q : Q) (s : S) : Bool :=
  -- Compare the state first, then the scanned symbol.
  decide (d.q = q) && decide (d.s = s)

/-- A machine is deterministic when each state and read symbol starts at most
one quadruple. -/
def turingMachineDeterministic {Q S : Type} [DecidableEq Q] [DecidableEq S]
    (T : TuringMachine Q S) : Prop :=
  -- Keep the quadruples that start at q and s; at most one may remain.
  ∀ (q : Q) (s : S), (T.quads.filter fun d => quadStarts d q s).card ≤ 1

/-- The empty machine is deterministic. -/
theorem turingMachine_empty_deterministic (Q S : Type) [DecidableEq Q] [DecidableEq S] :
    turingMachineDeterministic (⟨∅⟩ : TuringMachine Q S) := by
  intro q s
  -- Filtering the empty set leaves nothing.
  have h : ((∅ : Finset (Quad Q S)).filter (fun d => quadStarts d q s)).card = 0 := by
    exact Finset.card_empty
  rw [h]
  -- Zero is at most one.
  exact Nat.zero_le 1

end GroupTheoryBook.Chapter12
