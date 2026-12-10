/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Tools.EndExponential
public import FiniteMemory.Tools.ExponentialSum
public import FiniteMemory.Tools.RelativeZariski
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace FiniteMemory.Tools

open MvPolynomial NormedSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponential of a real matrix as an element of the general linear group. -/
noncomputable def expMatrixUnit (X : Matrix ι ι ℝ) : (Matrix ι ι ℝ)ˣ :=
  (Matrix.isUnit_exp X).unit

@[simp] theorem coe_expMatrixUnit (X : Matrix ι ι ℝ) :
    (expMatrixUnit X : Matrix ι ι ℝ) = exp X := (Matrix.isUnit_exp X).unit_spec

omit [Fintype ι] in
private theorem eval_exp_diagonal_of_eval_nat (d : ι → ℝ) (p : MvPolynomial (ι × ι) ℝ)
    (h : ∀ n : ℕ, eval (matrixEntries (Matrix.diagonal fun i => Real.exp ((n : ℝ) * d i))) p = 0)
    (t : ℝ) : eval (matrixEntries (Matrix.diagonal fun i => Real.exp (t * d i))) p = 0 := by
  let coord (ij : ι × ι) : ExponentialSum :=
    if ij.1 = ij.2 then AddMonoidAlgebra.single (d ij.1) 1 else 0
  let P : ExponentialSum := aeval coord p
  have heval (u : ℝ) : ExponentialSum.eval u P =
      eval (matrixEntries (Matrix.diagonal fun i => Real.exp (u * d i))) p := by
    change ExponentialSum.eval u (aeval coord p) = aeval _ p
    rw [comp_aeval_apply]
    suffices he : (fun ij => ExponentialSum.eval u (coord ij)) =
        matrixEntries (Matrix.diagonal fun i => Real.exp (u * d i)) by rw [he]
    funext ij
    obtain ⟨i, j⟩ := ij
    by_cases hij : i = j <;> simp [coord, matrixEntries, hij]
  have hP : P = 0 := P.eq_zero_of_eval_nat (fun n => (heval n.val).trans (h n.val))
  rw [← heval, hP, map_zero]

/-- A diagonalizable real generator has its exponential path in the relative
Zariski closure of the nonnegative integer powers of its exponential. -/
theorem exp_smul_mem_matrixZariskiClosure_powers (X : Matrix ι ι ℝ)
    (hdiag : ∃ U : (Matrix ι ι ℝ)ˣ, ∃ d : ι → ℝ,
      X = (U : Matrix ι ι ℝ) * Matrix.diagonal d * (↑U⁻¹ : Matrix ι ι ℝ))
    (t : ℝ) : expMatrixUnit (t • X) ∈
      matrixZariskiClosure (Set.range fun n : ℕ => expMatrixUnit X ^ n) := by
  obtain ⟨U, d, rfl⟩ := hdiag
  let Y : Matrix ι ι ℝ := (U : Matrix ι ι ℝ) * Matrix.diagonal d * (↑U⁻¹ : Matrix ι ι ℝ)
  let L : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
    (LinearMap.mulRight ℝ (↑U⁻¹ : Matrix ι ι ℝ)).comp (LinearMap.mulLeft ℝ (U : Matrix ι ι ℝ))
  have hexp (u : ℝ) : exp (u • Y) = L (Matrix.diagonal fun i => Real.exp (u * d i)) := by
    have hsmul : u • Y = (U : Matrix ι ι ℝ) * (u • Matrix.diagonal d) *
        (↑U⁻¹ : Matrix ι ι ℝ) := by
      simp only [Y, mul_smul_comm, smul_mul_assoc]
    rw [hsmul, Matrix.exp_units_conj, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    simp only [Real.exp_eq_exp_ℝ, Pi.exp_def, L, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Pi.smul_apply, smul_eq_mul]
  intro p hp
  obtain ⟨q, hq⟩ := exists_eval_linear L p
  rw [coe_expMatrixUnit, hexp, ← hq]
  apply eval_exp_diagonal_of_eval_nat d q
  intro n
  rw [hq, ← hexp, Nat.cast_smul_eq_nsmul ℝ, Matrix.exp_nsmul, ← coe_expMatrixUnit]
  exact hp (expMatrixUnit Y ^ n) ⟨n, rfl⟩

/-- The real diagonalizable exponential path lies in the relative Zariski closure
of the integer powers of its unit exponential. -/
theorem exp_smul_mem_matrixZariskiClosure_zpowers (X : Matrix ι ι ℝ)
    (hdiag : ∃ U : (Matrix ι ι ℝ)ˣ, ∃ d : ι → ℝ,
      X = (U : Matrix ι ι ℝ) * Matrix.diagonal d * (↑U⁻¹ : Matrix ι ι ℝ))
    (t : ℝ) : expMatrixUnit (t • X) ∈
      matrixZariskiClosure (Set.range fun n : ℤ => expMatrixUnit X ^ n) := by
  refine matrixZariskiClosure_mono ?_ (exp_smul_mem_matrixZariskiClosure_powers X hdiag t)
  rintro _ ⟨n, rfl⟩
  exact ⟨n, by simp⟩

section Endomorphisms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open scoped Matrix.Norms.Operator in
theorem matrix_expEnd (b : Module.Basis ι ℝ V) (X : Module.End ℝ V) :
    LinearMap.toMatrixAlgEquiv b (expEnd X) = exp (LinearMap.toMatrixAlgEquiv b X) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
  let E := e.symm.trans (LinearMap.toMatrixAlgEquiv b)
  have hE : Continuous E := E.toLinearMap.continuous_of_finiteDimensional
  have h := NormedSpace.map_exp E hE (e X)
  simpa [E, expEnd, e] using! h

theorem matrixUnit_expEndUnit (b : Module.Basis ι ℝ V) (X : Module.End ℝ V) :
    matrixUnit b (expEndUnit X) = expMatrixUnit (LinearMap.toMatrixAlgEquiv b X) := by
  apply Units.ext
  change LinearMap.toMatrixAlgEquiv b (expEndUnit X : Module.End ℝ V) = _
  rw [coe_expEndUnit, coe_expMatrixUnit, matrix_expEnd]

/-- The real exponential path belongs to the relative Zariski closure of the
integer powers of its time-one unit whenever its generator has a real eigenbasis. -/
theorem exp_smul_mem_relativeZariskiClosure_zpowers {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι ℝ V) (bEigen : Module.Basis κ ℝ V)
    (X : Module.End ℝ V) (d : κ → ℝ) (hEigen : ∀ i, X (bEigen i) = d i • bEigen i)
    (t : ℝ) : expEndUnit (t • X) ∈
      relativeZariskiClosure b (Set.range fun n : ℤ => expEndUnit X ^ n) := by
  rw [relativeZariskiClosure_eq b bEigen]
  let Y := LinearMap.toMatrixAlgEquiv bEigen X
  have hY : Y = Matrix.diagonal d := by
    ext i j
    change LinearMap.toMatrixAlgEquiv bEigen X i j = _
    rw [LinearMap.toMatrixAlgEquiv_apply, hEigen j, map_smul, Module.Basis.repr_self]
    by_cases hij : i = j <;> simp [hij]
  have hYPowers : matrixUnit bEigen '' (Set.range fun n : ℤ => expEndUnit X ^ n) =
      Set.range fun n : ℤ => expMatrixUnit Y ^ n := by
    ext g
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨h, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, by rw [map_zpow, matrixUnit_expEndUnit]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨expEndUnit X ^ n, ⟨n, rfl⟩, by rw [map_zpow, matrixUnit_expEndUnit]⟩
  change matrixUnit bEigen (expEndUnit (t • X)) ∈ matrixZariskiClosure _
  rw [matrixUnit_expEndUnit, map_smul, hYPowers]
  exact exp_smul_mem_matrixZariskiClosure_zpowers Y ⟨1, d, by simpa using hY⟩ t

end Endomorphisms

end FiniteMemory.Tools
