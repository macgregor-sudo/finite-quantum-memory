module

public import FiniteMemory.Twelve.Defs
public import FiniteMemory.Amplitudes.AlbertClosureCases
public import FiniteMemory.Amplitudes.DenseAlbertFixed
public import FiniteMemory.Chains.PaddedUnits
public import BlockA.GlennieBimodule

/-!
The congruence action `ψ(M) X = M X Mᴴ` of complex `3 × 3` matrices on the Albert algebra
(through the embedding `ℂ ⊂ 𝕆`), its multiplicativity, and its agreement with the quadratic
representation `U_H` for Hermitian `H`, for Lemma 6.8.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Psi

open AlbertSequential AlbertSequential.AppF AlbertSequential.HorizonFive

theorem albertCoordinates_add' (X Y : Fin 3 → Fin 3 → Octonion) :
    albertCoordinates (X + Y) = albertCoordinates X + albertCoordinates Y := by
  apply Prod.ext <;> funext k <;> fin_cases k <;> rfl

theorem albertCoordinates_smul' (r : ℝ) (X : Fin 3 → Fin 3 → Octonion) :
    albertCoordinates (r • X) = r • albertCoordinates X := by
  apply Prod.ext <;> funext k <;> fin_cases k <;> rfl

/-- The octonion matrix `M Z Mᴴ`. -/
def congr3 (M : ComplexMatrix3) (Z : Fin 3 → Fin 3 → Octonion) : Fin 3 → Fin 3 → Octonion :=
  octonionMatrixMul (octonionMatrixMul (matCtoO M) Z) (matCtoO M.conjTranspose)

theorem congr3_hermitian (M : ComplexMatrix3) {Z : Fin 3 → Fin 3 → Octonion}
    (hZ : IsOctHermitian Z) : IsOctHermitian (congr3 M Z) := by
  unfold IsOctHermitian congr3
  rw [octMatConjTranspose_mul, octMatConjTranspose_mul, octMatConjTranspose_matCtoO,
    octMatConjTranspose_matCtoO, Matrix.conjTranspose_conjTranspose, hZ,
    octonionMatrixMul_C_O_C]

theorem congr3_mul (M N : ComplexMatrix3) (Z : Fin 3 → Fin 3 → Octonion) :
    congr3 M (congr3 N Z) = congr3 (M * N) Z := by
  unfold congr3
  rw [octonionMatrixMul_C_O_C, octonionMatrixMul_C_C_O, octonionMatrixMul_O_C_C,
    Matrix.conjTranspose_mul]

/-- `ψ(M)`: the congruence `X ↦ M X Mᴴ` in Albert coordinates. -/
def psiFun (M : ComplexMatrix3) (z : Albert) : Albert :=
  albertCoordinates (congr3 M (albertMatrix z))

theorem albertMatrix_psiFun (M : ComplexMatrix3) (z : Albert) :
    albertMatrix (psiFun M z) = congr3 M (albertMatrix z) :=
  albertMatrix_albertCoordinates_of_isOctHermitian
    (congr3_hermitian M (octMatConjTranspose_albertMatrix z))

theorem psiFun_mul (M N : ComplexMatrix3) (z : Albert) :
    psiFun M (psiFun N z) = psiFun (M * N) z := by
  rw [psiFun, albertMatrix_psiFun, congr3_mul]
  rfl

/-- `ψ(M)` as a linear endomorphism. -/
def psi (M : ComplexMatrix3) : Module.End ℝ Albert where
  toFun := psiFun M
  map_add' x y := by
    simp only [psiFun, congr3, albertMatrix_add, octonionMatrixMul_add_left,
      octonionMatrixMul_add_right, albertCoordinates_add']
  map_smul' r x := by
    simp only [psiFun, congr3, albertMatrix_smul, octonionMatrixMul_smul_left,
      octonionMatrixMul_smul_right, albertCoordinates_smul', RingHom.id_apply]

@[simp] theorem psi_apply (M : ComplexMatrix3) (z : Albert) : psi M z = psiFun M z := rfl

theorem psi_mul (M N : ComplexMatrix3) : psi (M * N) = psi M * psi N := by
  ext1 z
  exact (psiFun_mul M N z).symm

/-- For Hermitian `H`, the quadratic representation of its Albert image is `ψ(H)`. -/
theorem quadraticMap_window (H : Hermitian3) (z : Albert) :
    quadraticMap (standardComplexWindow.embedding H) z = psiFun (H : ComplexMatrix3) z := by
  apply albertMatrix_injective
  have hU : quadraticMap (standardComplexWindow.embedding H) z =
      Upol nativeOps (standardComplexWindow.embedding H) (standardComplexWindow.embedding H) z := by
    simp only [quadraticMap, Upol, nativeOps, two_smul]
  rw [hU, Upol_standardComplexWindow, albertMatrix_psiFun, congr3,
    show (H : ComplexMatrix3).conjTranspose = H from H.prop]
  funext i j
  simp only [Pi.smul_apply, Pi.add_apply]
  module

theorem psi_one : psi 1 = 1 := by
  ext1 z
  have h1 : standardComplexWindow.embedding (1 : Hermitian3) = albertUnit := by
    apply albertMatrix_injective
    rw [albertMatrix_standardComplexWindow, albertMatrix_albertUnit]
    rfl
  have h := quadraticMap_window 1 z
  rw [h1] at h
  rw [psi_apply, show ((1 : Hermitian3) : ComplexMatrix3) = 1 from rfl] at *
  rw [← h, quadraticMap, jordanMul_albertUnit_left, jordanMul_albertUnit_left,
    jordanMul_albertUnit_left, jordanMul_albertUnit_left, two_smul, add_sub_cancel_right]
  rfl

/-! ## Real matrices and two letters of the nine-letter process -/

open FiniteMemory.Albert FiveTest

/-- Real matrices as complex ones. -/
abbrev cplx : Matrix (Fin 3) (Fin 3) ℝ →+* ComplexMatrix3 := (Complex.ofRealHom).mapMatrix

theorem cplx_conjTranspose (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (cplx A).conjTranspose = cplx A.transpose := by
  ext i j
  simp [Matrix.conjTranspose_apply]

theorem cplx_isHermitian {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A) :
    cplx A ∈ Hermitian3 := by
  change star (cplx A) = cplx A
  rw [Matrix.star_eq_conjTranspose, cplx_conjTranspose, hA]

/-- `ψ` on real matrices, a monoid homomorphism. -/
def psiR : Matrix (Fin 3) (Fin 3) ℝ →* Module.End ℝ Albert where
  toFun A := psi (cplx A)
  map_one' := by rw [map_one, psi_one]
  map_mul' A B := by rw [map_mul, psi_mul]

/-- `1 + c` for the letter `(0,1)`; the next definition, `P11`, is `1 + c` for `(1,1)`. -/
def P01 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 2, 0; 0, 0, 1]
def P11 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![59/50, 15/50, 12/50; 15/50, 75/50, 20/50; 12/50, 20/50, 66/50]
/-- The inverse `1 - c/2` of `P01`; the next definition, `Q11`, is that of `P11`. -/
def Q01 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1/2, 0; 0, 0, 1]
def Q11 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![91/100, -15/100, -12/100; -15/100, 75/100, -20/100; -12/100, -20/100, 84/100]

theorem P01_Q01 : P01 * Q01 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P01, Q01, Matrix.mul_apply, Fin.sum_univ_three]
theorem P11_Q11 : P11 * Q11 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P11, Q11, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem atom11_coordinates :
    rationalFrameCoordinates 1 1 =
      ⟨9/50, 1/2, 8/25, QO.one.smul (3/10), QO.one.smul (6/25), QO.one.smul (2/5)⟩ := by
  decide +kernel

@[simp] theorem alb_add_fst (x y : Albert) (i : Fin 3) : (x + y).1 i = x.1 i + y.1 i := rfl
@[simp] theorem alb_add_snd (x y : Albert) (i : Fin 3) : (x + y).2 i = x.2 i + y.2 i := rfl
@[simp] theorem alb_smul_fst (r : ℝ) (x : Albert) (i : Fin 3) : (r • x).1 i = r * x.1 i := rfl
@[simp] theorem alb_smul_snd (r : ℝ) (x : Albert) (i : Fin 3) : (r • x).2 i = r • x.2 i := rfl
@[simp] theorem oct_zero_fst : (0 : Octonion).1 = 0 := rfl
@[simp] theorem oct_zero_snd : (0 : Octonion).2 = 0 := rfl
@[simp] theorem oct_add_fst (x y : Octonion) : (x + y).1 = x.1 + y.1 := rfl
@[simp] theorem oct_add_snd (x y : Octonion) : (x + y).2 = x.2 + y.2 := rfl
@[simp] theorem oct_smul_fst (r : ℝ) (x : Octonion) : (r • x).1 = r • x.1 := rfl
@[simp] theorem oct_smul_snd (r : ℝ) (x : Octonion) : (r • x).2 = r • x.2 := rfl

theorem oct_ext {x y : Octonion} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2

theorem window_P01 :
    standardComplexWindow.embedding ⟨cplx P01, cplx_isHermitian (by
      ext i j; fin_cases i <;> fin_cases j <;> rfl)⟩ =
      albertUnit + nineLetterAtom (0, 1) := by
  apply albert_ext' <;> simp only [alb_add_fst, alb_add_snd] <;>
    simp [standardComplexWindow, complexHermToAlbert, complexToOctonion, P01, nineLetterAtom,
      rationalFrames, diagonalFrame, diagAtom, albertUnit] <;> norm_num

theorem window_P11 :
    standardComplexWindow.embedding ⟨cplx P11, cplx_isHermitian (by
      ext i j; fin_cases i <;> fin_cases j <;> rfl)⟩ =
      albertUnit + nineLetterAtom (1, 1) := by
  rw [nineLetterAtom, ← rationalFrameCoordinates_cast, atom11_coordinates]
  apply albert_ext' <;> simp only [alb_add_fst, alb_add_snd] <;>
    simp [standardComplexWindow, complexHermToAlbert, P11, albertUnit,
      castA, castO, castQ, QO.one, QO.scalar, QO.smul, QQ.smul, QQ.zero] <;> norm_num <;>
    exact (zero_add _).symm

theorem nineLetterMap_01 : nineLetterMap (0, 1) = (1 / 18 : ℝ) • psiR P01 := by
  ext1 x
  rw [nineLetterMap_apply, ← window_P01, quadraticMap_window]
  rfl

theorem nineLetterMap_11 : nineLetterMap (1, 1) = (1 / 18 : ℝ) • psiR P11 := by
  ext1 x
  rw [nineLetterMap_apply, ← window_P11, quadraticMap_window]
  rfl

/-! ## Transport to the Albert algebra with its trace inner product, and the letters rescaled to
determinant one -/

open FiniteMemory.Chains FiniteMemory.Tools FiniteMemory.Jordan

/-- Conjugation by the coordinate equivalence. -/
abbrev T : Module.End ℝ Albert ≃ₐ[ℝ] AlbertEnd := Native.coordinateEquiv.conjAlgEquiv ℝ

theorem unit_val (a : NineLetter) :
    (nineLetterExponentUnit a : AlbertEnd) = nineLetterExponentScalar⁻¹ • T (nineLetterMap a) := by
  have hk := nineLetterExponentScalar_pos
  have h : T (nineLetterMap a) = nineLetterExponentScalar • (nineLetterExponentUnit a : AlbertEnd) := by
    ext1 y
    rw [LinearEquiv.conjAlgEquiv_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [nineLetterMap_exponential, LinearEquiv.apply_symm_apply]
    simp [nineLetterExponentUnit, coe_expEndUnit]
  rw [h, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

/-- `ψ` transported to the Albert algebra with its trace inner product. -/
def Phi0 : Matrix (Fin 3) (Fin 3) ℝ →* AlbertEnd := T.toMonoidHom.comp psiR

theorem unit_val_P (a : NineLetter) (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : nineLetterMap a = (1 / 18 : ℝ) • psiR P) :
    (nineLetterExponentUnit a : AlbertEnd) =
      (nineLetterExponentScalar⁻¹ * (1 / 18)) • Phi0 P := by
  rw [unit_val, hP, map_smul, smul_smul]
  rfl

theorem unit_inv_val_P (a : NineLetter) (P Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : nineLetterMap a = (1 / 18 : ℝ) • psiR P) (hPQ : P * Q = 1) :
    (((nineLetterExponentUnit a)⁻¹ : AlbertEndˣ) : AlbertEnd) =
      (nineLetterExponentScalar⁻¹ * (1 / 18))⁻¹ • Phi0 Q := by
  have hs : (nineLetterExponentScalar⁻¹ * (1 / 18 : ℝ)) ≠ 0 := by
    have := nineLetterExponentScalar_pos; positivity
  have h1 : (nineLetterExponentUnit a : AlbertEnd) *
      ((nineLetterExponentScalar⁻¹ * (1 / 18))⁻¹ • Phi0 Q) = 1 := by
    rw [unit_val_P a P hP, smul_mul_smul_comm, mul_inv_cancel₀ hs, one_smul, ← map_mul, hPQ,
      map_one]
  calc (((nineLetterExponentUnit a)⁻¹ : AlbertEndˣ) : AlbertEnd)
      = (((nineLetterExponentUnit a)⁻¹ : AlbertEndˣ) : AlbertEnd) *
          ((nineLetterExponentUnit a : AlbertEnd) *
            ((nineLetterExponentScalar⁻¹ * (1 / 18))⁻¹ • Phi0 Q)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- The commutator of the letters `(0,1)` and `(1,1)`, each rescaled to determinant one. -/
def commUnit : AlbertEndˣ :=
  nineLetterExponentUnit (0, 1) * nineLetterExponentUnit (1, 1) *
    (nineLetterExponentUnit (0, 1))⁻¹ * (nineLetterExponentUnit (1, 1))⁻¹

theorem commUnit_val : (commUnit : AlbertEnd) = Phi0 (P01 * P11 * Q01 * Q11) := by
  have hs : (nineLetterExponentScalar⁻¹ * (1 / 18 : ℝ)) ≠ 0 := by
    have := nineLetterExponentScalar_pos; positivity
  simp only [commUnit, Units.val_mul]
  rw [unit_val_P _ _ nineLetterMap_01, unit_val_P _ _ nineLetterMap_11,
    unit_inv_val_P _ _ _ nineLetterMap_01 P01_Q01, unit_inv_val_P _ _ _ nineLetterMap_11 P11_Q11]
  simp only [smul_mul_smul_comm, map_mul]
  have hk := nineLetterExponentScalar_pos
  rw [show (nineLetterExponentScalar⁻¹ * (1 / 18 : ℝ)) * (nineLetterExponentScalar⁻¹ * (1 / 18)) *
      (nineLetterExponentScalar⁻¹ * (1 / 18))⁻¹ * (nineLetterExponentScalar⁻¹ * (1 / 18))⁻¹ = 1 by
    field_simp, one_smul]

end FiniteMemory.Twelve.Psi
