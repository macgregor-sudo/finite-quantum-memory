module

public import FiniteMemory.Albert.TwoFrames
public import AcceptedRootAtomAdapter
public import NativeHankelRank
public import NativeAtomSpanning

/-! Cyclic and lexicographic coordinates of the upper off-diagonal entries for the Albert algebra
from `albert-sequential-measurements`. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential

/-- The diagonal and cyclic octonionic entries. The carrier stores the upper entries in order 12, 13, 23. -/
def fromPaperCoordinates (ξ : Fin 3 → ℝ) (x₁ x₂ x₃ : Octonion) : Albert :=
  (ξ, ![x₃, octonionConj x₂, x₁])

theorem fromPaperCoordinates_entries (ξ : Fin 3 → ℝ) (x₁ x₂ x₃ : Octonion) :
    albertMatrix (fromPaperCoordinates ξ x₁ x₂ x₃) =
      ![![octonionScalar (ξ 0), x₃, octonionConj x₂],
        ![octonionConj x₃, octonionScalar (ξ 1), x₁],
        ![x₂, octonionConj x₁, octonionScalar (ξ 2)]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> try rfl
  exact octonionConj_conj x₂

theorem fromPaperCoordinates_trace (ξ : Fin 3 → ℝ) (x₁ x₂ x₃ : Octonion) :
    albertTrace (fromPaperCoordinates ξ x₁ x₂ x₃) = ξ 0 + ξ 1 + ξ 2 :=
  Fin.sum_univ_three ξ

theorem fromPaperCoordinates_cubic (ξ : Fin 3 → ℝ) (x₁ x₂ x₃ : Octonion) :
    albertCubicNorm (fromPaperCoordinates ξ x₁ x₂ x₃) =
      ξ 0 * ξ 1 * ξ 2 - ξ 0 * octNormSq x₁ - ξ 1 * octNormSq x₂ - ξ 2 * octNormSq x₃ +
        2 * octonionReal (octonionMul (octonionMul x₁ x₂) x₃) := by
  have h : octDot (octonionMul x₃ x₁) (octonionConj x₂) =
      octonionReal (octonionMul (octonionMul x₁ x₂) x₃) := by
    unfold octDot
    rw [octonionConj_conj, octonionReal_mul_associative,
      octonionReal_mul_comm x₃ (octonionMul x₁ x₂)]
  change ξ 0 * ξ 1 * ξ 2 - ξ 0 * octNormSq x₁ - ξ 1 * octNormSq (octonionConj x₂) -
      ξ 2 * octNormSq x₃ + 2 * octDot (octonionMul x₃ x₁) (octonionConj x₂) = _
  rw [octNormSq_conj, h]

/-- The cubic norm in any frame is the product of its diagonal coefficients. -/
theorem cubicNorm_frame_diagonal (F : NativeJordanFrame) (a : Fin 3 → ℝ) :
    albertCubicNorm (∑ i, a i • F.atom i) = ∏ i, a i := by
  obtain ⟨g, hg⟩ := native_frame_to_standardFrame F
  rw [← g.map_cubicNorm, map_sum]
  simp only [map_smul, hg]
  rw [← NativeAnalysis.diagonalElement_eq_sum_atoms, Fin.prod_univ_three]
  change a 0 * a 1 * a 2 - a 0 * octNormSq 0 - a 1 * octNormSq 0 -
    a 2 * octNormSq 0 + 2 * octDot (octonionMul 0 0) 0 = _
  have hz : octNormSq (0 : Octonion) = 0 := octDot_zero_left 0
  simp [hz, octDot_zero_right]

theorem native_dimension : Module.finrank ℝ Albert = 27 :=
  AlbertSequential.native_finrank

def diagonalFrame : NativeJordanFrame where
  atom := diagAtom
  atoms := diagAtom_isAtom
  orthogonal _ _ := diagAtom_orthogonal
  sum_unit := diagAtom_sum_eq_unit

example :
    ∃ W : ComplexWindow, (∀ i, W.Contains (diagonalFrame.atom i)) ∧
      ∀ i, W.Contains (diagonalFrame.atom i) := by
  exact two_frames_common_complex_window diagonalFrame diagonalFrame

end FiniteMemory.Albert
