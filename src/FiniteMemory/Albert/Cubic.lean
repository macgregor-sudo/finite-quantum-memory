module

public import FiniteMemory.Albert.Coordinates

/-! Under the quadratic representation `U_f` the cubic norm is multiplied by the square of the cubic
norm of `f`. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential AlbertSequential.NativeAnalysis

theorem quadraticMap_diagonal_coords (a : Fin 3 → ℝ) (x : Albert) :
    quadraticMap (diagonalElement a) x =
      (fun i => (a i)^2 * x.1 i,
        ![(a 0*a 1) • x.2 0, (a 0*a 2) • x.2 1, (a 1*a 2) • x.2 2]) := by
  have htwo (y : Albert) : (2 : ℕ) • y = (2 : ℝ) • y := by
    rw [two_nsmul, two_smul]
  unfold quadraticMap
  rw [htwo, diagonal_square, jordanMul_diagonal a (jordanMul (diagonalElement a) x),
    jordanMul_diagonal (fun i => (a i)^2) x, jordanMul_diagonal a x]
  apply Prod.ext
  · funext i
    change 2 * (a i * (a i * x.1 i)) - (a i)^2 * x.1 i = (a i)^2 * x.1 i
    ring
  · funext i
    fin_cases i
    · change (2 : ℝ) • (((a 0+a 1)/2 : ℝ) • (((a 0+a 1)/2 : ℝ) • x.2 0)) -
        (((a 0)^2+(a 1)^2)/2 : ℝ) • x.2 0 = (a 0*a 1) • x.2 0
      module
    · change (2 : ℝ) • (((a 0+a 2)/2 : ℝ) • (((a 0+a 2)/2 : ℝ) • x.2 1)) -
        (((a 0)^2+(a 2)^2)/2 : ℝ) • x.2 1 = (a 0*a 2) • x.2 1
      module
    · change (2 : ℝ) • (((a 1+a 2)/2 : ℝ) • (((a 1+a 2)/2 : ℝ) • x.2 2)) -
        (((a 1)^2+(a 2)^2)/2 : ℝ) • x.2 2 = (a 1*a 2) • x.2 2
      module

private theorem cubicNorm_diagonal (a : Fin 3 → ℝ) :
    albertCubicNorm (diagonalElement a) = a 0*a 1*a 2 := by
  change a 0*a 1*a 2 - a 0 * octNormSq 0 - a 1 * octNormSq 0 - a 2 * octNormSq 0 +
    2 * octDot (octonionMul 0 0) 0 = _
  simp [show octNormSq (0 : Octonion) = 0 from octDot_zero_left 0, octDot_zero_right]

private theorem cubicNorm_quadratic_diagonal (a : Fin 3 → ℝ) (x : Albert) :
    albertCubicNorm (quadraticMap (diagonalElement a) x) =
      (albertCubicNorm (diagonalElement a))^2 * albertCubicNorm x := by
  rw [quadraticMap_diagonal_coords, cubicNorm_diagonal]
  change (a 0)^2 * x.1 0 * ((a 1)^2 * x.1 1) * ((a 2)^2 * x.1 2) -
    (a 0)^2 * x.1 0 * octNormSq ((a 1*a 2) • x.2 2) -
    (a 1)^2 * x.1 1 * octNormSq ((a 0*a 2) • x.2 1) -
    (a 2)^2 * x.1 2 * octNormSq ((a 0*a 1) • x.2 0) +
    2 * octDot (octonionMul ((a 0*a 1) • x.2 0) ((a 1*a 2) • x.2 2))
      ((a 0*a 2) • x.2 1) = _
  simp only [albertCubicNorm, octNormSq_smul, octonionMul_smul_left, octonionMul_smul_right,
    octDot_smul_left, octDot_smul_right]
  ring

theorem cubicNorm_smul (r : ℝ) (x : Albert) :
    albertCubicNorm (r • x) = r^3 * albertCubicNorm x := by
  change r*x.1 0 * (r*x.1 1) * (r*x.1 2) - r*x.1 0 * octNormSq (r • x.2 2) -
    r*x.1 1 * octNormSq (r • x.2 1) - r*x.1 2 * octNormSq (r • x.2 0) +
    2 * octDot (octonionMul (r • x.2 0) (r • x.2 2)) (r • x.2 1) = _
  simp only [albertCubicNorm, octNormSq_smul, octonionMul_smul_left, octonionMul_smul_right,
    octDot_smul_left, octDot_smul_right]
  ring

theorem cubicNorm_quadraticMap (a x : Albert) :
    albertCubicNorm (quadraticMap a x) = (albertCubicNorm a)^2 * albertCubicNorm x := by
  obtain ⟨g,d,hg⟩ := nativeDiagonalization a
  calc
    albertCubicNorm (quadraticMap a x) =
        albertCubicNorm (quadraticMap (diagonalElement d) (g.linearEquiv x)) := by
      rw [← g.map_cubicNorm (quadraticMap a x), g.map_quadraticMap, hg]
    _ = (albertCubicNorm (diagonalElement d))^2 * albertCubicNorm (g.linearEquiv x) :=
      cubicNorm_quadratic_diagonal d (g.linearEquiv x)
    _ = _ := by rw [← hg, g.map_cubicNorm, g.map_cubicNorm]

end FiniteMemory.Albert
