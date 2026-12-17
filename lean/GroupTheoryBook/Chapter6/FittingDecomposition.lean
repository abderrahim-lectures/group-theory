import Mathlib

/-!
# GroupTheoryBook.Chapter6.FittingDecomposition

Lean companion for Chapter 6, Finite Direct Products: the Fitting
decomposition of a linear map on a finite-dimensional vector space.
-/

namespace GroupTheoryBook.Chapter6

open scoped DirectSum

universe u v

/-- Fitting decomposition for a linear map on a finite-dimensional vector
space. -/
theorem fitting_decomposition {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) :
    ∃ n : ℕ, IsCompl (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n)) := by
  -- Eventual behavior at the top of the filter gives one suitable exponent.
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (LinearMap.eventually_isCompl_ker_pow_range_pow f)
  exact ⟨n, hn n le_rfl⟩

end GroupTheoryBook.Chapter6
