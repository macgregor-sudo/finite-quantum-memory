module

public import FiniteMemory.Chains.RecurrentUnitary
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section
noncomputable section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Pointwise
open Filter Topology

namespace FiniteMemory.Chains

private theorem matrix_norm_of_nonneg_le {d : ℕ} (A : Square d) {c : ℝ} (hc : 0 ≤ c)
    (hA : A.PosSemidef) : ‖A‖ ≤ c ↔ (c • (1 : Square d) - A).PosSemidef := by
  rw [CStarAlgebra.norm_le_iff_le_algebraMap A hc hA.nonneg, Algebra.algebraMap_eq_smul_one, Matrix.le_iff]

private theorem isometry_norm_le {d r : ℕ} (K : Rect d r) (hK : Kᴴ*K=1) : ‖K‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self K
  rw [hK] at h
  have h1 : ‖(1 : Square r)‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ Matrix.PosSemidef.one.nonneg).mpr le_rfl
  nlinarith only [h, h1, norm_nonneg K]

private theorem frameProjection_hermitian {d r : ℕ} (K : Rect d r) : (K*Kᴴ)ᴴ = K*Kᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private theorem frameProjection_idempotent {d r : ℕ} (K : Rect d r) (hK : Kᴴ*K=1) :
    (K*Kᴴ)*(K*Kᴴ) = K*Kᴴ := by
  calc
    _ = (K*(Kᴴ*K))*Kᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hK, Matrix.mul_one]

private theorem frameProjection_complement_idempotent {d r : ℕ} (K : Rect d r) (hK : Kᴴ*K=1) :
    (1-K*Kᴴ)*(1-K*Kᴴ) = 1-K*Kᴴ := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    frameProjection_idempotent K hK]
  abel

private theorem frameProjection_complement_norm_le {d r : ℕ} (K : Rect d r) (hK : Kᴴ*K=1) :
    ‖1-K*Kᴴ‖ ≤ 1 := by
  apply (matrix_norm_of_nonneg_le _ zero_le_one (frameProjection_complement_positive K hK)).mpr
  simpa only [one_smul, sub_sub_cancel] using Matrix.posSemidef_self_mul_conjTranspose K

private theorem inverse_norm_le_of_lower {r : ℕ} {B : Square r} {μ : ℝ}
    (hμ : 0 < μ) (h : (B - (μ : ℂ) • (1 : Square r)).PosSemidef) : ‖B⁻¹‖ ≤ μ⁻¹ := by
  have hB : B.PosDef := by
    have h' := compression_posDef (J := (1 : Square r)) hμ (by
      simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h)
    simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h'
  let u := hB.isUnit.unit
  have hu : (u : Square r) = B := hB.isUnit.unit_spec
  have hui : ((u⁻¹ : (Square r)ˣ) : Square r) = B⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← hu]
    exact u.inv_mul
  have hSpec : spectrum ℝ B⁻¹ = (spectrum ℝ B)⁻¹ := by
    rw [← hui, ← spectrum.map_inv u, hu]
  have hlow : (algebraMap ℝ (Square r)) μ ≤ B := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff]
    exact h
  have hpos := hB.posSemidef.inv.nonneg
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (inv_nonneg.mpr hμ.le) hpos).mpr
  apply (le_algebraMap_iff_spectrum_le (IsSelfAdjoint.of_nonneg hpos)).mpr
  intro t ht
  rw [hSpec, Set.mem_inv] at ht
  have hh := (algebraMap_le_iff_le_spectrum (IsSelfAdjoint.of_nonneg hB.posSemidef.nonneg)).mp hlow _ ht
  have hi := (inv_le_inv₀ (hμ.trans_le hh) hμ).mpr hh
  rwa [inv_inv] at hi

/-- A one-sided factor estimate. For the support application, the inverse is extended
by zero outside the outgoing support. -/
theorem norm_oneSided_of_rangeInverse {A : Type*} [NormedRing A]
    (P Q X Y S : A) (a : ℝ)
    (hP : X * S = P) (hQ : Q * Y = Y)
    (hp : ‖1-Q‖ ≤ 1) (hS : ‖S‖ ≤ a) :
    ‖(1-Q)*P‖ ≤ a*‖X-Y‖ := by
  have hzero : (1-Q)*Y = 0 := by rw [sub_mul, one_mul, hQ, sub_self]
  have heq : (1-Q)*P = ((1-Q)*(X-Y))*S := by
    rw [← hP, ← mul_assoc, mul_sub, hzero, sub_zero]
  calc
    ‖(1-Q)*P‖ = ‖((1-Q)*(X-Y))*S‖ := congrArg norm heq
    _ ≤ ‖(1-Q)*(X-Y)‖ * ‖S‖ := norm_mul_le _ _
    _ ≤ (‖(1-Q)‖ * ‖X-Y‖) * ‖S‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖X-Y‖ * ‖S‖ := by
      have h := mul_le_mul_of_nonneg_right hp (norm_nonneg (X-Y))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg S)
    _ ≤ a*‖X-Y‖ := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hS (norm_nonneg (X-Y))

private theorem norm_selfAdjoint_conjugate {r : ℕ} {X Y : Square r} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (u : (Square r)ˣ) (h : Y = ↑u * X * ↑u⁻¹) : ‖Y‖ = ‖X‖ := by
  have hsp : spectrum ℂ Y = spectrum ℂ X := h ▸ spectrum.units_conjugate
  have hρ : spectralRadius ℂ Y = spectralRadius ℂ X := by
    simp only [spectralRadius_eq_of_unital, hsp]
  have hX' : IsSelfAdjoint X := hX
  have hY' : IsSelfAdjoint Y := hY
  rw [← hY'.toReal_spectralRadius_complex_eq_norm, ← hX'.toReal_spectralRadius_complex_eq_norm, hρ]

private theorem norm_supportProjection_sub_le_oneSide {d r : ℕ} (K J : Rect d r)
    (hK : Kᴴ*K = 1) (hJ : Jᴴ*J = 1) (hC : IsUnit (Jᴴ*K)) :
    ‖K*Kᴴ - J*Jᴴ‖ ≤ ‖(1-J*Jᴴ)*K‖ := by
  let P := K*Kᴴ
  let Q := J*Jᴴ
  let S := (1-Q)*K
  let T := (1-P)*J
  let C := Jᴴ*K
  have hPH : Pᴴ = P := frameProjection_hermitian K
  have hQH : Qᴴ = Q := frameProjection_hermitian J
  have hP₂ : P*P = P := frameProjection_idempotent K hK
  have hQ₂ : Q*Q = Q := frameProjection_idempotent J hJ
  have hP₃ : (1-P)*(1-P) = 1-P := frameProjection_complement_idempotent K hK
  have hQ₃ : (1-Q)*(1-Q) = 1-Q := frameProjection_complement_idempotent J hJ
  have hPcH : (1-P)ᴴ = 1-P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have hQcH : (1-Q)ᴴ = 1-Q := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQH]
  have hC' : Cᴴ = Kᴴ*J := by simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hS : Sᴴ*S = 1-Cᴴ*C := by
    rw [show S = (1-Q)*K from rfl, Matrix.conjTranspose_mul, hQcH]
    calc
      _ = Kᴴ * ((1-Q)*(1-Q)) * K := by simp only [Matrix.mul_assoc]
      _ = Kᴴ * (1-Q) * K := by rw [hQ₃]
      _ = _ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hK, hC', C, Q, Matrix.mul_assoc]
  have hT : Tᴴ*T = 1-C*Cᴴ := by
    rw [show T = (1-P)*J from rfl, Matrix.conjTranspose_mul, hPcH]
    calc
      _ = Jᴴ * ((1-P)*(1-P)) * J := by simp only [Matrix.mul_assoc]
      _ = Jᴴ * (1-P) * J := by rw [hP₃]
      _ = _ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hJ, hC', C, P, Matrix.mul_assoc]
  let u := hC.unit
  have hu : (u : Square r) = C := hC.unit_spec
  have hsim : Tᴴ*T = (u : Square r) * (Sᴴ*S) * ((u⁻¹ : (Square r)ˣ) : Square r) := by
    rw [hS, hT, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hu]
    have hi : (u : Square r) * ((u⁻¹ : (Square r)ˣ) : Square r) = 1 := u.mul_inv
    rw [hi]
    simp only [Matrix.mul_assoc, hi, Matrix.mul_one]
  have hnorm_eq : ‖Tᴴ*T‖ = ‖Sᴴ*S‖ := norm_selfAdjoint_conjugate
    (Matrix.posSemidef_conjTranspose_mul_self S).isHermitian
    (Matrix.posSemidef_conjTranspose_mul_self T).isHermitian u hsim
  have hnormT : ‖T*Tᴴ‖ = ‖S‖^2 := by
    calc
      _ = ‖Tᴴ*T‖ := by
        have hh := Matrix.l2_opNorm_conjTranspose_mul_self Tᴴ
        rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hh
        exact hh.trans (Matrix.l2_opNorm_conjTranspose_mul_self T).symm
      _ = _ := by rw [hnorm_eq, Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
  let a := ‖S‖^2
  have ha : 0 ≤ a := sq_nonneg _
  have hSS : (a • (1 : Square r) - Sᴴ*S).PosSemidef :=
    (matrix_norm_of_nonneg_le _ ha (Matrix.posSemidef_conjTranspose_mul_self S)).mp (by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, show a = ‖S‖*‖S‖ from pow_two _])
  have hTT : (a • (1 : Square d) - T*Tᴴ).PosSemidef :=
    (matrix_norm_of_nonneg_le _ ha (Matrix.posSemidef_self_mul_conjTranspose T)).mp hnormT.le
  have hL : (a • P - K*(Sᴴ*S)*Kᴴ).PosSemidef := by
    have h := hSS.mul_mul_conjTranspose_same K
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, P] using h
  have hTmat : T*Tᴴ = (1-P)*Q*(1-P) := by
    rw [show T = (1-P)*J from rfl, Matrix.conjTranspose_mul, hPcH]
    simp only [Q, Matrix.mul_assoc]
  have hR : (a • (1-P) - T*Tᴴ).PosSemidef := by
    have h := hTT.mul_mul_conjTranspose_same (1-P)
    rw [hPcH, Matrix.mul_sub (1-P) (a • (1 : Square d)) (T*Tᴴ), Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP₃] at h
    convert h using 2
    rw [hTmat]
    calc
      _ = ((1-P)*(1-P))*Q*((1-P)*(1-P)) := by rw [hP₃]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hSmat : K*(Sᴴ*S)*Kᴴ = P-P*Q*P := by
    rw [hS, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hC']
    dsimp only [C]
    simp only [P, Q, Matrix.mul_assoc]
  have hSq : (P-Q)ᴴ*(P-Q) = K*(Sᴴ*S)*Kᴴ + T*Tᴴ := by
    rw [Matrix.conjTranspose_sub, hPH, hQH, hSmat, hTmat]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP₂, hQ₂]
    abel
  have hLower : (a • (1 : Square d) - (P-Q)ᴴ*(P-Q)).PosSemidef := by
    rw [hSq]
    have h := hL.add hR
    rw [sub_add_sub_comm, ← smul_add, add_sub_cancel] at h
    exact h
  have hbound := (matrix_norm_of_nonneg_le _ ha (Matrix.posSemidef_conjTranspose_mul_self (P-Q))).mpr hLower
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hbound
  change ‖P-Q‖ ≤ ‖S‖
  change ‖P-Q‖ * ‖P-Q‖ ≤ ‖S‖^2 at hbound
  nlinarith only [hbound, norm_nonneg (P-Q), norm_nonneg S]

/-- The exact support-projection perturbation constant on equal-dimensional
supports with invertible cross-overlap. That overlap is eventually invertible
for convergent isometric supports at a maximal-rank recurrent position. -/
theorem supportProjection_modulus_of_invertibleCross {d r : ℕ} {X Y : Square d}
    (K J : Rect d r) (hK : Kᴴ*K = 1) (hJ : Jᴴ*J = 1) (hC : IsUnit (Jᴴ*K))
    (hX : K*(Kᴴ*X*K)*Kᴴ = X) (hY : J*(Jᴴ*Y*J)*Jᴴ = Y)
    {μ : ℝ} (hμ : 0 < μ) (hLower : (Kᴴ*X*K - (μ : ℂ) • (1 : Square r)).PosSemidef) :
    ‖K*Kᴴ - J*Jᴴ‖ ≤ μ⁻¹ * ‖X-Y‖ := by
  let P := K*Kᴴ
  let Q := J*Jᴴ
  let B := Kᴴ*X*K
  let pinv := K*B⁻¹*Kᴴ
  have hB : B.PosDef := compression_posDef hμ hLower
  have hi : B*B⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit)
  have hp : X*pinv = P := calc
    _ = (K*B*Kᴴ)*(K*B⁻¹*Kᴴ) := congrArg (fun Z : Square d => Z*pinv) hX.symm
    _ = K * (B * (Kᴴ*K) * B⁻¹) * Kᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hK, Matrix.mul_one, hi, Matrix.mul_one]
  have hq : Q*Y = Y := by
    have hz := frame_complement_trace_zero J hJ hY
    change (1-Q)*Y = 0 at hz
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hz
    exact hz.symm
  have hnK := isometry_norm_le K hK
  have hnKh : ‖Kᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hNorm : ‖pinv‖ ≤ μ⁻¹ := calc
    _ ≤ ‖K*B⁻¹‖ * ‖Kᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖K‖ * ‖B⁻¹‖) * ‖Kᴴ‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ‖B⁻¹‖ := by
      have h₁ := mul_le_mul_of_nonneg_right hnK (norm_nonneg B⁻¹)
      have h₂ := mul_le_mul_of_nonneg_left hnKh (norm_nonneg B⁻¹)
      have h₁' := mul_le_mul_of_nonneg_right h₁ (norm_nonneg Kᴴ)
      simp only [one_mul] at h₁'
      simp only [mul_one] at h₂
      exact h₁'.trans h₂
    _ ≤ _ := inverse_norm_le_of_lower hμ hLower
  have hOne := norm_oneSided_of_rangeInverse P Q X Y pinv μ⁻¹ hp hq
    (frameProjection_complement_norm_le J hJ) hNorm
  apply (norm_supportProjection_sub_le_oneSide K J hK hJ hC).trans
  change ‖(1-Q)*K‖ ≤ _
  have hFact : ((1-Q)*P)*K = (1-Q)*K := by
    calc
      _ = ((1-Q)*K)*(Kᴴ*K) := by simp only [P, Matrix.mul_assoc]
      _ = _ := by rw [hK, Matrix.mul_one]
  rw [← hFact]
  calc
    _ ≤ ‖(1-Q)*P‖ * ‖K‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖(1-Q)*P‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hnK (norm_nonneg ((1-Q)*P))
    _ ≤ _ := hOne

/-- For convergent equal-dimensional isometric frames, the sharp support-projection
bound holds eventually without a quantitative alignment hypothesis. -/
theorem supportProjection_modulus_eventually {d r : ℕ} {X : Square d} (Y : ℕ → Square d)
    (K : Rect d r) (J : ℕ → Rect d r) (hJK : Tendsto J atTop (𝓝 K))
    (hK : Kᴴ*K = 1) (hX : K*(Kᴴ*X*K)*Kᴴ = X)
    (hJ : ∀ n, (J n)ᴴ * J n = 1 ∧ J n * ((J n)ᴴ * Y n * J n) * (J n)ᴴ = Y n)
    {μ : ℝ} (hμ : 0 < μ) (hLower : (Kᴴ*X*K - (μ : ℂ) • (1 : Square r)).PosSemidef) :
    ∀ᶠ n in atTop, ‖J n * (J n)ᴴ - K*Kᴴ‖ ≤ μ⁻¹ * ‖Y n-X‖ := by
  have hc : Continuous (fun Z : Rect d r => ((Zᴴ*K) : Square r).det) := by fun_prop
  have hl := (hc.tendsto K).comp hJK
  change Tendsto (fun n => ((J n)ᴴ*K).det) atTop (𝓝 ((Kᴴ*K).det)) at hl
  rw [hK, Matrix.det_one] at hl
  have he : ∀ᶠ n in atTop, ((J n)ᴴ*K).det ≠ 0 := hl.eventually
    (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))
  filter_upwards [he] with n hn
  have hi := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  rw [norm_sub_rev (J n * (J n)ᴴ) (K*Kᴴ), norm_sub_rev (Y n) X]
  exact supportProjection_modulus_of_invertibleCross K (J n) hK (hJ n).1 hi hX (hJ n).2 hμ hLower

/-- At a maximal-rank recurrent position, the original support and the returning
supports obey the exact `1/μ` operator-norm bound, where `μ` is the smallest
positive eigenvalue on the original support. -/
theorem exists_recurrent_supportProjection_modulus {A : Type*} [Fintype A] {d : ℕ}
    (p : WordLaw A) (hs : p.Stationary) (hstream : (stationaryStreamSet p d).Nonempty) :
    ∃ M : Set (TwoSidedChoiData A d),
      Minimal (· ∈ InvariantClosedWithin (twoSidedSet p d) (twoSidedShift^[6])) M ∧
      ∃ R ∈ M, R ∈ twoSidedSet p d ∧ (∀ Z ∈ M, (Z.1 0).rank ≤ (R.1 0).rank) ∧
      ∃ (m : ℕ → ℕ) (J : ℕ → Rect d (R.1 0).rank) (K : Rect d (R.1 0).rank),
        StrictMono m ∧ Tendsto (fun n => (twoSidedShift^[6])^[m n] R) atTop (𝓝 R) ∧
        Tendsto J atTop (𝓝 K) ∧ Kᴴ*K = 1 ∧ K*(Kᴴ*R.1 0*K)*Kᴴ = R.1 0 ∧
        (∀ n, (R.1 (6*m n:ℕ)).rank = (R.1 0).rank ∧ (J n)ᴴ * J n = 1 ∧
          J n * ((J n)ᴴ * R.1 (6*m n:ℕ) * J n) * (J n)ᴴ = R.1 (6*m n:ℕ)) ∧
        ∃ (hB : (Kᴴ*R.1 0*K).PosDef) (μ : ℝ), 0 < μ ∧
          IsLeast (Set.range hB.isHermitian.eigenvalues) μ ∧
          ∀ᶠ n in atTop, ‖J n * (J n)ᴴ - K*Kᴴ‖ ≤ μ⁻¹ * ‖R.1 (6*m n:ℕ) - R.1 0‖ := by
  obtain ⟨M, hM, R, hRM, hR, hmax, m, J, K, hm, hret, hJK, hK, hX, hJ⟩ :=
    exists_recurrentCutSupport_in_minimal p hs hstream
  let X := R.1 0
  have hσ := (hR.1.1 0).1
  have hne : X ≠ 0 := by
    intro hz
    have ht := (hR.1.1 0).2
    change X.trace = 1 at ht
    rw [hz, Matrix.trace_zero] at ht
    exact zero_ne_one ht
  obtain ⟨S⟩ := exists_faithfulSupport X hσ hne
  have hB := compression_posDef_of_reconstruct hσ K hX
  obtain ⟨μ, hμ, hmin, hLower⟩ := posDef_spectral_gap S.rank_positive hB
  exact ⟨M, hM, R, hRM, hR, hmax, m, J, K, hm, hret, hJK, hK, hX, hJ, hB, μ, hμ, hmin,
    supportProjection_modulus_eventually (fun n => R.1 (6*m n:ℕ)) K J hJK hK hX
      (fun n => (hJ n).2) hμ hLower⟩

end FiniteMemory.Chains
