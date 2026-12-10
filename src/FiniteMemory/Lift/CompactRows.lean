module

public import FiniteMemory.Lift.CompactCoordinates

/-! The unitary coordinate matrices of the oriented triality action. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential AlbertSequential.WindowProbability
open scoped Matrix BigOperators

def rowPair {n : Type*} [Fintype n] (x y : n → ℂ) : ℂ :=
  ∑ k, x k * star (y k)

private theorem rowPair_smul_left {n : Type*} [Fintype n] (c : ℂ) (x y : n → ℂ) :
    rowPair (c • x) y = c * rowPair x y := by
  simp [rowPair, Finset.mul_sum, mul_assoc, smul_eq_mul]

private theorem rowPair_single {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    rowPair (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) = if i = j then 1 else 0 := by
  simp [rowPair, Pi.single_apply, mul_ite, eq_comm]

private theorem rowPair_C_re (x y : Octonion) :
    (rowPair (rowC x) (rowC y)).re = octDot x y := by
  rw [octDot_eq_coords]
  simp [rowPair, Fin.sum_univ_four, rowC, Complex.mul_re, Complex.add_re]
  ring

theorem planeTriality_rowC_pairing (g : PlaneTriality) (x y : Octonion) :
    rowPair (rowC (g.slot13 x)) (rowC (g.slot13 y)) = rowPair (rowC x) (rowC y) := by
  apply Complex.ext
  · rw [rowPair_C_re, rowPair_C_re]
    exact g.slot13_dot x y
  · have h : octDot (g.slot13 (octonionMul octI x)) (g.slot13 y) =
        octDot (octonionMul octI x) y := g.slot13_dot _ _
    rw [PlaneTriality.slot13_commutes_i, ← rowPair_C_re, ← rowPair_C_re,
      rowC_mul_octI, rowC_mul_octI, rowPair_smul_left, rowPair_smul_left] at h
    simp [Complex.mul_re] at h
    exact h

def trialityMatrixC (g : PlaneTriality) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun j k => complexRowTransform g (Pi.single j 1) k

theorem rowC_vecMul_trialityMatrixC (g : PlaneTriality) (x : Octonion) :
    rowC x ᵥ* trialityMatrixC g = rowC (g.slot13 x) := by
  let F := complexRowTransform g
  have h (z : Fin 4 → ℂ) : (∑ i, z i • Pi.single i (1 : ℂ)) = z := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite, smul_eq_mul]
  funext j
  calc
    (rowC x ᵥ* trialityMatrixC g) j = F (∑ i, (rowC x i) • Pi.single i 1) j := by
      simp [Matrix.vecMul, dotProduct, trialityMatrixC, F, map_sum, Finset.sum_apply, smul_eq_mul]
    _ = rowC (g.slot13 x) j := by rw [h]; exact congrFun (complexRowTransform_rowC g x) j

theorem trialityMatrixC_mul_conjTranspose (g : PlaneTriality) :
    trialityMatrixC g * (trialityMatrixC g)ᴴ = 1 := by
  apply Matrix.ext
  intro i j
  let x : Octonion := rowCCoordinates.symm (Pi.single i 1)
  let y : Octonion := rowCCoordinates.symm (Pi.single j 1)
  have hx : rowC x = Pi.single i 1 := rowCCoordinates.apply_symm_apply _
  have hy : rowC y = Pi.single j 1 := rowCCoordinates.apply_symm_apply _
  have hxi : trialityMatrixC g i = rowC (g.slot13 x) := by
    change complexRowTransform g (Pi.single i 1) = _
    rw [← hx, complexRowTransform_rowC]
    rfl
  have hyj : trialityMatrixC g j = rowC (g.slot13 y) := by
    change complexRowTransform g (Pi.single j 1) = _
    rw [← hy, complexRowTransform_rowC]
    rfl
  rw [Matrix.one_apply]
  change rowPair (trialityMatrixC g i) (trialityMatrixC g j) = _
  rw [hxi,hyj,planeTriality_rowC_pairing,hx,hy,rowPair_single]

theorem trialityMatrixC_conjTranspose_mul (g : PlaneTriality) :
    (trialityMatrixC g)ᴴ * trialityMatrixC g = 1 :=
  mul_eq_one_comm.mp (trialityMatrixC_mul_conjTranspose g)


private theorem rowPair_B_re (x y : Octonion) :
    (rowPair (rowB x) (rowB y)).re = octDot x y := by
  rw [octDot_eq_coords]
  simp [rowPair, Fin.sum_univ_succ, rowB, Complex.mul_re, Complex.add_re]
  ring

private theorem rowPair_B_im (x y : Octonion) :
    (rowPair (rowB x) (rowB y)).im = x.1.imI * y.1.re - x.1.re * y.1.imI := by
  simp [rowPair, Fin.sum_univ_succ, rowB, Complex.mul_im, Complex.add_im]
  ring

private theorem octDot_one (x : Octonion) : octDot x octOne = x.1.re := by
  rw [octDot_eq_coords]
  simp [octOne,octonionScalar]

private theorem octDot_i (x : Octonion) : octDot x octI = x.1.imI := by
  rw [octDot_eq_coords]
  simp [octI]

private theorem slot12_plane_coords (g : PlaneTriality) (x : Octonion) :
    (g.slot12 x).1.re = g.realPart * x.1.re - g.imagPart * x.1.imI ∧
      (g.slot12 x).1.imI = g.imagPart * x.1.re + g.realPart * x.1.imI := by
  have h₁ := g.slot12_dot x octOne
  have h₂ := g.slot12_dot x octI
  rw [g.slot12_one, octDot_add_right, octDot_smul_right, octDot_smul_right,
    octDot_one, octDot_i, octDot_one] at h₁
  rw [g.slot12_i, octDot_add_right, octDot_smul_right, octDot_smul_right,
    octDot_one, octDot_i, octDot_i] at h₂
  constructor
  · linear_combination g.realPart * h₁ - g.imagPart * h₂ - (g.slot12 x).1.re * g.unit_norm
  · linear_combination g.imagPart * h₁ + g.realPart * h₂ - (g.slot12 x).1.imI * g.unit_norm

theorem planeTriality_rowB_pairing (g : PlaneTriality) (x y : Octonion) :
    rowPair (rowB (g.slot12 x)) (rowB (g.slot12 y)) = rowPair (rowB x) (rowB y) := by
  apply Complex.ext
  · rw [rowPair_B_re,rowPair_B_re]
    exact g.slot12_dot x y
  · rw [rowPair_B_im,rowPair_B_im,(slot12_plane_coords g x).1,(slot12_plane_coords g x).2,
      (slot12_plane_coords g y).1,(slot12_plane_coords g y).2]
    linear_combination (x.1.imI*y.1.re - x.1.re*y.1.imI) * g.unit_norm

def rowBLinear : Octonion →ₗ[ℝ] (Fin 7 → ℂ) where
  toFun := rowB
  map_add' x y := funext (rowB_add x y)
  map_smul' r x := by
    funext j
    exact (rowB_smul r x j).trans Complex.real_smul.symm

theorem rowB_leftBasis (j : Fin 7) : rowB (leftBasis j) = Pi.single j 1 := by
  funext k
  fin_cases j <;> fin_cases k <;> apply Complex.ext <;>
    norm_num [Pi.single_apply,rowB,leftBasis,octI,octJ,octK,octL,octS,octR,octT]

private theorem rowB_octOne : rowB octOne = Complex.I • Pi.single (0 : Fin 7) 1 := by
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp [rowB,octOne,octonionScalar,Pi.smul_apply,smul_eq_mul]

private theorem leftBasis_zero : leftBasis (0 : Fin 7) = -octI := by
  have hf : (-(octI : Octonion)).1 = -octI.1 := rfl
  have hs : (-(octI : Octonion)).2 = -octI.2 := rfl
  apply Prod.ext
  · rw [hf]
    apply Quaternion.ext <;> simp [leftBasis,octI]
  · rw [hs]
    apply Quaternion.ext <;> simp [leftBasis,octI]

private theorem rowB_octI : rowB octI = -(Pi.single (0 : Fin 7) 1) := by
  have h := rowB_leftBasis 0
  rw [leftBasis_zero] at h
  change rowBLinear (-octI) = _ at h
  rw [map_neg] at h
  exact neg_eq_iff_eq_neg.mp h

def trialityMatrixB (g : PlaneTriality) : Matrix (Fin 7) (Fin 7) ℂ :=
  fun j => rowB (g.slot12 (leftBasis j))

private theorem rowB_triality_one (g : PlaneTriality) :
    rowB (g.slot12 octOne) = Complex.I • trialityMatrixB g 0 := by
  change rowBLinear (g.slot12 octOne) = Complex.I • rowBLinear (g.slot12 (leftBasis 0))
  rw [leftBasis_zero, map_neg, map_neg, g.slot12_one, g.slot12_i,
    map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  change g.realPart • rowB octOne + g.imagPart • rowB octI =
    Complex.I • -((-g.imagPart) • rowB octOne + g.realPart • rowB octI)
  rw [rowB_octOne,rowB_octI]
  funext j
  by_cases h : j = 0
  · subst j
    apply Complex.ext <;> simp [Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im]
  · simp [Pi.smul_apply,h,smul_eq_mul]

private theorem rowB_triality_basis (g : PlaneTriality) (i : Fin 8) :
    rowB (standardOctonionBasis i) ᵥ* trialityMatrixB g =
      rowB (g.slot12 (standardOctonionBasis i)) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change rowB octOne ᵥ* trialityMatrixB g = rowB (g.slot12 octOne)
    rw [rowB_octOne,Matrix.smul_vecMul,Matrix.single_one_vecMul,rowB_triality_one]
    rfl
  · by_cases hj : j = 0
    · subst j
      change rowB octI ᵥ* trialityMatrixB g = rowB (g.slot12 octI)
      rw [rowB_octI,Matrix.neg_vecMul,Matrix.single_one_vecMul]
      change -rowBLinear (g.slot12 (leftBasis 0)) = rowBLinear (g.slot12 octI)
      rw [leftBasis_zero,map_neg,map_neg,neg_neg]
    · have hb : standardOctonionBasis j.succ = leftBasis j := by
        fin_cases j <;> first | contradiction | rfl
      rw [hb,rowB_leftBasis,Matrix.single_one_vecMul]
      rfl

theorem rowB_vecMul_trialityMatrixB (g : PlaneTriality) (x : Octonion) :
    rowB x ᵥ* trialityMatrixB g = rowB (g.slot12 x) := by
  let T := ((trialityMatrixB g).vecMulLinear.restrictScalars ℝ).comp rowBLinear
  let S := rowBLinear.comp g.slot12.toLinearMap
  have hx := oct_basis_sum x
  change T x = S x
  calc
    T x = T (∑ i : Fin 8, octonionChartCoordinates.symm x i • standardOctonionBasis i) :=
      congrArg T hx.symm
    _ = S (∑ i : Fin 8, octonionChartCoordinates.symm x i • standardOctonionBasis i) := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul,map_smul]
      exact congrArg (fun z : Fin 7 → ℂ => octonionChartCoordinates.symm x i • z)
        (rowB_triality_basis g i)
    _ = S x := congrArg S hx

theorem trialityMatrixB_mul_conjTranspose (g : PlaneTriality) :
    trialityMatrixB g * (trialityMatrixB g)ᴴ = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.one_apply]
  change rowPair (rowB (g.slot12 (leftBasis i))) (rowB (g.slot12 (leftBasis j))) = _
  rw [planeTriality_rowB_pairing,rowB_leftBasis,rowB_leftBasis,rowPair_single]

theorem trialityMatrixB_conjTranspose_mul (g : PlaneTriality) :
    (trialityMatrixB g)ᴴ * trialityMatrixB g = 1 :=
  mul_eq_one_comm.mp (trialityMatrixB_mul_conjTranspose g)

end FiniteMemory.Lift
