import Mathlib

/-!
# GroupTheoryBook.Chapter6.ModulesOverPIDs

Lean companion for Chapter 6, Finite Direct Products: the structure theorem
for finitely generated torsion modules over a PID and cyclic modules.
-/

namespace GroupTheoryBook.Chapter6

open scoped DirectSum

universe u v

/-- A finite torsion module over a PID is a direct sum of cyclic modules
of prime-power annihilator. -/
theorem module_equiv_directSum_pid {R : Type u} {M : Type v} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.IsTorsion R M) :
    ∃ (ι : Type u) (_ : Fintype ι) (p : ι → R) (_ : ∀ i, Irreducible (p i))
      (e : ι → ℕ), Nonempty (M ≃ₗ[R] ⨁ i : ι, R ⧸ R ∙ p i ^ e i) :=
  Module.equiv_directSum_of_isTorsion hM

noncomputable section

/-- A cyclic module is a quotient of the ring by the order ideal of a
generator. -/
def cyclic_module_equiv_quotient (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] (x : M) :
    (R ⧸ Ideal.torsionOf R M x) ≃ₗ[R] Submodule.span R {x} :=
  Ideal.quotTorsionOfEquivSpanSingleton R M x

end

end GroupTheoryBook.Chapter6
