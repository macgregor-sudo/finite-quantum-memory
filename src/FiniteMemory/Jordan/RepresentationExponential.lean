module

public import FiniteMemory.Jordan.SpectralHermitian
public import FiniteMemory.Jordan.DerivationExponential

/-! Infinitesimal Hermitian covariance integrates along each operator
exponential. Both congruences then hold for every finite factorization. -/

@[expose] public section
noncomputable section

open FiniteMemory.Tools Module NormedSpace

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem traceAdjoint_expEnd (Z : End ℝ E) : J.traceAdjoint (expEnd Z) = expEnd (J.traceAdjoint Z) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e := End.toContinuousLinearMap (𝕜 := ℝ) E
  let B : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (e.toLinearMap.comp (J.traceAdjointLinear.comp e.symm.toLinearMap)).toContinuousLinearMap
  have hB (T : End ℝ E) : B (e T) = e (J.traceAdjoint T) := by
    change e (J.traceAdjoint (e.symm (e T))) = _
    rw [e.symm_apply_apply]
  have hone : B 1 = 1 := by
    calc
      B 1 = B (e 1) := congrArg B (map_one e).symm
      _ = e (J.traceAdjoint 1) := hB 1
      _ = 1 := by rw [J.traceAdjoint_one, map_one]
  have hmul (T A : E →L[ℝ] E) : B (T * A) = B A * B T := by
    obtain ⟨T, rfl⟩ := e.surjective T
    obtain ⟨A, rfl⟩ := e.surjective A
    rw [← map_mul, hB, hB, hB, J.traceAdjoint_mul, map_mul]
  have hpow (T : E →L[ℝ] E) (n : ℕ) : B (T ^ n) = (B T) ^ n := by
    induction n with
    | zero => simp only [pow_zero, hone]
    | succ n ih => rw [pow_succ', hmul, ih, pow_succ]
  apply e.injective
  rw [← hB]
  change B (e (e.symm (exp (e Z)))) = e (e.symm (exp (e (J.traceAdjoint Z))))
  rw [e.apply_symm_apply, e.apply_symm_apply, ← hB]
  let A := e Z
  change B (exp A) = exp (B A)
  have h := B.hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hh := exp_series_hasSum_exp' (𝕂 := ℝ) (B A)
  simp only [map_smul, hpow] at h
  exact h.unique hh

/-- View the map `φ_s` as a continuous complex operator. -/
def continuousRepresentationCandidate (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) : E →L[ℝ] (V →L[ℂ] V) :=
  (((End.toContinuousLinearMap (𝕜 := ℂ) V).toLinearMap.restrictScalars ℝ).comp
    (J.representationCandidate hJ s)).toContinuousLinearMap

theorem continuousRepresentationCandidate_exp_of_covariance (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (Z : J.reducedStructureLie) (b : End ℂ V)
    (hcovar : ∀ y, J.representationCandidate hJ s (Z.val y) =
      s Z * J.representationCandidate hJ s y + J.representationCandidate hJ s y * b) (x : E) :
    let e := End.toContinuousLinearMap (𝕜 := ℂ) V
    J.continuousRepresentationCandidate hJ s (expEnd Z.val x) =
      exp (e (s Z)) * J.continuousRepresentationCandidate hJ s x * exp (e b) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℝ (V →L[ℂ] V) := .restrictScalars ℝ ℂ _
  let : NormedAlgebra ℚ (V →L[ℂ] V) := .restrictScalars ℚ ℝ _
  let e := End.toContinuousLinearMap (𝕜 := ℂ) V
  let T := End.toContinuousLinearMap (𝕜 := ℝ) E Z.val
  let A := e (s Z)
  let B := e b
  let P := J.continuousRepresentationCandidate hJ s
  have hcov (y : E) : P (T y) = A * P y + P y * B := by
    change e (J.representationCandidate hJ s (Z.val y)) = _
    rw [hcovar, map_add, map_mul, map_mul]
    rfl
  let F (t : ℝ) : E →L[ℝ] E := exp (t • T)
  let Q (t : ℝ) := P (F t x)
  let G (t : ℝ) := exp (t • (-A))
  let H (t : ℝ) := exp (t • (-B))
  have hQ (t : ℝ) : HasDerivAt Q (A * Q t + Q t * B) t := by
    have hT : HasDerivAt F (T * F t) t := hasDerivAt_exp_smul_const' T t
    have hx := hT.clm_apply (hasDerivAt_const t x)
    simp only [map_zero, add_zero, mul_apply_eq_comp] at hx
    have hy := P.hasFDerivAt.comp_hasDerivAt t hx
    change HasDerivAt Q (P (T (F t x))) t at hy
    rwa [hcov] at hy
  have hG (t : ℝ) : HasDerivAt G (-(G t * A)) t := by
    simpa only [G, mul_neg] using hasDerivAt_exp_smul_const (-A) t
  have hH (t : ℝ) : HasDerivAt H (-(B * H t)) t := by
    simpa only [H, neg_mul] using hasDerivAt_exp_smul_const' (-B) t
  let R (t : ℝ) := G t * Q t * H t
  have hR (t : ℝ) : HasDerivAt R 0 t := by
    have h := ((hG t).mul (hQ t)).mul (hH t)
    have hzero : (-(G t * A) * Q t + G t * (A * Q t + Q t * B)) * H t +
        (G * Q) t * -(B * H t) = 0 := by
      change (-(G t * A) * Q t + G t * (A * Q t + Q t * B)) * H t +
        (G t * Q t) * -(B * H t) = 0
      noncomm_ring
    rwa [hzero] at h
  have h := is_const_of_deriv_eq_zero (fun t => (hR t).differentiableAt)
    (fun t => (hR t).deriv) 1 0
  have hr : exp (-A) * P (expEnd Z.val x) * exp (-B) = P x := by
    have hpoint : expEnd Z.val x = exp T x := rfl
    rw [hpoint]
    simpa only [R, G, H, Q, F, zero_smul, one_smul, exp_zero, one_mul, mul_one,
      one_apply_eq_self] using h
  have hA : exp A * exp (-A) = 1 := by
    rw [← exp_add_of_commute (Commute.refl A).neg_right, add_neg_cancel, exp_zero]
  have hB : exp (-B) * exp B = 1 := by
    rw [← exp_add_of_commute (Commute.refl B).neg_left, neg_add_cancel, exp_zero]
  have hh := congrArg (fun C => exp A * C * exp B) hr
  change exp A * (exp (-A) * P (expEnd Z.val x) * exp (-B)) * exp B = _ at hh
  rw [← mul_assoc _ _ (exp (-B)), ← mul_assoc (exp A) (exp (-A)), hA, one_mul,
    mul_assoc (P (expEnd Z.val x)), hB, mul_one] at hh
  exact hh

theorem continuousRepresentationCandidate_exp (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hc : J.CompatibleHermitian s)
    (hp : J.PreservesJordanProduct (J.representationCandidate hJ s))
    (Z : J.reducedStructureLie) (x : E) :
    let A := End.toContinuousLinearMap (𝕜 := ℂ) V (s Z)
    J.continuousRepresentationCandidate hJ s (expEnd Z.val x) =
      exp A * J.continuousRepresentationCandidate hJ s x * star (exp A) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let e := End.toContinuousLinearMap (𝕜 := ℂ) V
  have hstar : e ((s Z).adjoint) = star (e (s Z)) := by
    apply ContinuousLinearMap.coe_injective
    exact (ContinuousLinearMap.adjoint_toLinearMap (e (s Z))).symm
  have h := J.continuousRepresentationCandidate_exp_of_covariance hJ s Z (s Z).adjoint
    (J.representationCandidate_covariance hJ s hc hp Z) x
  change _ = exp (e (s Z)) * _ * exp (e ((s Z).adjoint)) at h
  rwa [hstar,← star_exp] at h

theorem continuousRepresentationCandidate_adjoint_exp (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hc : J.CompatibleHermitian s)
    (hp : J.PreservesJordanProduct (J.representationCandidate hJ s))
    (Z : J.reducedStructureLie) (x : E) :
    let A := End.toContinuousLinearMap (𝕜 := ℂ) V (s Z)
    J.continuousRepresentationCandidate hJ s (J.traceAdjoint (expEnd Z.val) x) =
      star (exp A) * J.continuousRepresentationCandidate hJ s x * exp A := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let e := End.toContinuousLinearMap (𝕜 := ℂ) V
  have hstar : e (s (J.reducedAdjoint Z)) = star (e (s Z)) := by
    rw [← hc]
    apply ContinuousLinearMap.coe_injective
    exact (ContinuousLinearMap.adjoint_toLinearMap (e (s Z))).symm
  rw [J.traceAdjoint_expEnd]
  change J.continuousRepresentationCandidate hJ s (expEnd (J.reducedAdjoint Z).val x) = _
  rw [J.continuousRepresentationCandidate_exp hJ s hc hp, hstar, ← star_exp, star_star]

theorem continuousRepresentationCandidate_exp_products (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hc : J.CompatibleHermitian s)
    (hp : J.PreservesJordanProduct (J.representationCandidate hJ s))
    (zs : List J.reducedStructureLie) (x : E) :
    let g := (zs.map fun Z => expEnd Z.val).prod
    let U := (zs.map fun Z => exp (End.toContinuousLinearMap (𝕜 := ℂ) V (s Z))).prod
    let P := J.continuousRepresentationCandidate hJ s
    P (g x) = U * P x * star U ∧
      P (J.traceAdjoint g x) = star U * P x * U := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  induction zs generalizing x with
  | nil => simp [one_apply_eq_self, J.traceAdjoint_one]
  | cons Z zs ih =>
    simp only [List.map_cons, List.prod_cons, J.traceAdjoint_mul, mul_apply_eq_comp, star_mul]
    constructor
    · rw [J.continuousRepresentationCandidate_exp hJ s hc hp, (ih x).1]
      noncomm_ring
    · rw [(ih _).2, J.continuousRepresentationCandidate_adjoint_exp hJ s hc hp]
      noncomm_ring

end FiniteMemory.Jordan.EuclideanJordanData
