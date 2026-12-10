module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import TauCeti.RingTheory.Semisimple.Star

/-! The algebraic part of the finite-dimensional matrix-block decomposition. -/
public section
namespace FiniteMemory

/-- Pinned Tau Ceti's proper-star radical theorem and Mathlib's Wedderburn–Artin theorem
give the underlying matrix blocks. Star compatibility and order are separate conclusions. -/
theorem exists_matrix_blocks_of_proper_star (A : Type*) [Ring A] [StarRing A]
    [IsProperStar A] [Algebra ℂ A] [FiniteDimensional ℂ A] :
    ∃ (r : ℕ) (n : Fin r → ℕ), (∀ i, NeZero (n i)) ∧
      Nonempty (A ≃ₐ[ℂ] Π i, Matrix (Fin (n i)) (Fin (n i)) ℂ) := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  letI : IsSemisimpleRing A := TauCeti.isSemisimpleRing_of_isProperStar A
  exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A

end FiniteMemory
