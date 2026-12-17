import Mathlib

/-!
# GroupTheoryBook.Chapter6.FiniteAbelianGroups

Lean companion for Chapter 6, Finite Direct Products: the basis theorem for
finite abelian groups, the Chinese remainder isomorphism and the cyclic
group of units modulo an odd prime power.
-/

namespace GroupTheoryBook.Chapter6

open scoped DirectSum

universe u v

/-- Every finite abelian group is a direct sum of cyclic groups of order
greater than one (the basis theorem). -/
theorem finite_abelian_directSum_cyclic (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ), (∀ i, 1 < n i) ∧
      Nonempty (G ≃+ DirectSum ι (fun i => ZMod (n i))) :=
  AddCommGroup.equiv_directSum_zmod_of_finite' G

/-- Every finite abelian group is a direct sum of primary cyclic groups
(the basis theorem, primary form). -/
theorem finite_abelian_primary_directSum_cyclic (G : Type*) [AddCommGroup G]
    [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, Nat.Prime (p i))
      (e : ι → ℕ), Nonempty (G ≃+ DirectSum ι (fun i => ZMod (p i ^ e i))) :=
  AddCommGroup.equiv_directSum_zmod_of_finite G

/-- If `m` and `n` are coprime, then `ZMod (m * n)` is a product of
`ZMod m` and `ZMod n`. -/
theorem zmod_mul_equiv_prod {m n : ℕ} (h : Nat.Coprime m n) :
    Nonempty (ZMod (m * n) ≃+* ZMod m × ZMod n) :=
  ⟨ZMod.chineseRemainder h⟩

/-- The group of units modulo an odd prime power is cyclic. -/
theorem units_odd_prime_power_cyclic (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (n : ℕ) : IsCyclic (ZMod (p ^ n))ˣ :=
  ZMod.isCyclic_units_of_prime_pow p hp hp2 n

end GroupTheoryBook.Chapter6
