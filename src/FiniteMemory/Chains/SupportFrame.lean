module

public import FiniteMemory.Chains.RankSupport
public import FiniteMemory.Corner.Schwarz
public import FiniteMemory.Corner.NormBound
public import Bridge.Matrix

@[expose] public section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

namespace FiniteMemory.Chains

open AlbertSequential

theorem frameProjection_complement_positive {d r : ℕ} (J : Rect d r) (hJ : Jᴴ * J = 1) :
    (1 - J * Jᴴ).PosSemidef := by
  let Q := J * Jᴴ
  have hH : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_mul]
  have hE : Q * Q = Q := by
    change (J * Jᴴ) * (J * Jᴴ) = _
    calc
      _ = J * (Jᴴ * J) * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hJ, Q]
  have h : (1-Q)ᴴ * (1-Q) = 1-Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, hE]
    simp
  change (1-Q).PosSemidef
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem frame_complement_trace_zero {d r : ℕ} {X : Square d}
    (J : Rect d r) (hJ : Jᴴ * J = 1) (hX : J * (Jᴴ * X * J) * Jᴴ = X) :
    (1 - J * Jᴴ) * X = 0 := by
  conv_lhs => rw [← hX]
  calc
    _ = ((1-J*Jᴴ) * J) * (Jᴴ * X * J) * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by
      have he : (1 - J*Jᴴ) * J = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hJ, Matrix.mul_one, sub_self]
      simp [he]

theorem compressed_reconstruct_of_dominated {d r : ℕ} {X Y : Square d}
    (J : Rect d r) (hJ : Jᴴ * J = 1) (hY : J * (Jᴴ * Y * J) * Jᴴ = Y)
    (hX : X.PosSemidef) (hXY : (Y-X).PosSemidef) :
    J * (Jᴴ * X * J) * Jᴴ = X := by
  let P := 1 - J * Jᴴ
  let Q := J * Jᴴ
  have hPH : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hYh : Y.IsHermitian := by
    have h := hX.add hXY
    have he : X + (Y-X) = Y := by abel
    rw [he] at h
    exact h.isHermitian
  have hYP : Y * P = 0 := by
    have h : (P * Y)ᴴ = 0ᴴ := congrArg Matrix.conjTranspose (frame_complement_trace_zero J hJ hY)
    simpa only [Matrix.conjTranspose_mul, hPH, hYh.eq, Matrix.conjTranspose_zero] using h
  have hXP : X * P = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    apply mulVec_eq_zero_of_pos_bound hX hXY
    rw [Matrix.mulVec_mulVec, hYP, Matrix.zero_mulVec]
  have hPX : P * X = 0 := by
    have h := congrArg Matrix.conjTranspose hXP
    simpa only [Matrix.conjTranspose_mul, hPH, hX.isHermitian.eq, Matrix.conjTranspose_zero] using h
  have hl : Q * X = X := by
    change (1-Q)*X = 0 at hPX
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at hPX
  have hr : X * Q = X := by
    change X*(1-Q) = 0 at hXP
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at hXP
  calc
    _ = Q * X * Q := by simp only [Q, Matrix.mul_assoc]
    _ = _ := by rw [hl, hr]

theorem trace_compress_of_reconstruct {d r : ℕ} (J : Rect d r) {X : Square d}
    (hX : J * (Jᴴ * X * J) * Jᴴ = X) (Y : Square d) :
    Matrix.trace ((Jᴴ * X * J) * (Jᴴ * Y * J)) = Matrix.trace (X*Y) := by
  let B := Jᴴ * X * J
  change Matrix.trace (B * (Jᴴ * Y * J)) = _
  calc
    _ = Matrix.trace ((B * Jᴴ * Y) * J) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (J * (B * Jᴴ * Y)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((J * B * Jᴴ) * Y) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [show J * B * Jᴴ = X from hX]

theorem trace_pos_mul_lower {r : ℕ} {B Z : Square r} {μ : ℝ}
    (hB : (B - (μ : ℂ) • (1 : Square r)).PosSemidef) (hZ : Z.PosSemidef) :
    μ * Z.trace.re ≤ (B * Z).trace.re := by
  have h := Complex.nonneg_iff.mp (AlbertChallenge.Bridge.trace_mul_nonneg hB hZ)
  have hformula : ((B - (μ : ℂ) • (1 : Square r)) * Z).trace.re =
      (B * Z).trace.re - μ * Z.trace.re := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, Matrix.trace_smul]
    change _ - ((μ : ℂ) * Z.trace).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hformula] at h
  exact sub_nonneg.mp h.1

theorem trace_pos_mul_eq_zero {r : ℕ} {B Z : Square r} {μ : ℝ}
    (hμ : 0 < μ) (hB : (B - (μ : ℂ) • (1 : Square r)).PosSemidef) (hZ : Z.PosSemidef)
    (he : (B*Z).trace.re = 0) : Z = 0 := by
  apply hZ.trace_eq_zero_iff.mp
  apply Complex.ext
  · have h := trace_pos_mul_lower hB hZ
    rw [he] at h
    have hz := (Complex.nonneg_iff.mp hZ.trace_nonneg).1
    change Z.trace.re = 0
    exact le_antisymm (nonpos_of_mul_nonpos_right h hμ) hz
  · exact (Complex.nonneg_iff.mp hZ.trace_nonneg).2.symm

end FiniteMemory.Chains
