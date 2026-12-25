/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.EmbeddingTrace
public import FiniteMemory.Stationary.Gauge

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open AlbertSequential Module
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {d : ℕ}
  (ι : FaithfulHermitianJordanEmbedding J.product d)

include ι in
theorem embedding_dim_pos (hJ : J.IsSimple) : 0 < d := by
  by_contra! hd
  have hd := Nat.eq_zero_of_le_zero hd
  subst d
  apply hJ.1
  apply ι.injective
  exact Subsingleton.elim _ _

theorem rank_pos_of_simple (hJ : J.IsSimple) : 0 < J.rank := by
  have h := J.traceForm_self_pos hJ.1
  rw [J.traceForm_unit, J.trace_unit] at h
  exact_mod_cast h

theorem embedding_inverse_congruence (g : (End ℝ E)ˣ) (V : (ComplexMatrix d)ˣ)
    (hV : ∀ x, matrixCongruence V.val (ι.map x) = ι.map (g.val x)) (x : E) :
    matrixCongruence (V⁻¹).val (ι.map x) = ι.map ((g⁻¹).val x) := by
  have h : g.val ((g⁻¹).val x) = x := by
    change (g.val * (g⁻¹).val) x = x
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq_self]
  calc
    _ = matrixCongruence (V⁻¹).val (ι.map (g.val ((g⁻¹).val x))) := by rw [h]
    _ = _ := by
      rw [← hV ((g⁻¹).val x), ← matrixCongruence_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      simp

/-- The forward congruence by an invertible matrix determines the adjoint congruence on the
Jordan image. The inverse acts on the quadratic representation of the image of the unit. -/
theorem embedding_adjoint_congruence (hJ : J.IsSimple) (g : (End ℝ E)ˣ)
    (V : (ComplexMatrix d)ˣ)
    (hV : ∀ x, matrixCongruence V.val (ι.map x) = ι.map (g.val x)) (y : E) :
    matrixCongruence V.val.conjTranspose (ι.map y) = ι.map (J.traceAdjoint g.val y) := by
  have hUnit : ι.map (g.val J.unit) = V.val * V.val.conjTranspose := by
    rw [← hV, ι.unit, matrixCongruence_apply, Matrix.mul_one]
  let z := (g⁻¹).val (J.product.quadraticRepresentation (g.val J.unit) y)
  have hz : ι.map z = matrixCongruence V.val.conjTranspose (ι.map y) := by
    change ι.map ((g⁻¹).val (J.product.quadraticRepresentation (g.val J.unit) y)) = _
    rw [← embedding_inverse_congruence ι g V hV, ι.map_quadratic, hUnit]
    simp only [matrixCongruence_apply, Matrix.conjTranspose_conjTranspose]
    have h1 : (V⁻¹).val * V.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h2 : V.val.conjTranspose * (V⁻¹).val.conjTranspose = 1 := by
      rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
    calc
      _ = ((V⁻¹).val * V.val) * (V.val.conjTranspose * ι.map y * V.val) *
          (V.val.conjTranspose * (V⁻¹).val.conjTranspose) := by noncomm_ring
      _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have hc : ((d : ℝ) / (J.rank : ℝ)) ≠ 0 :=
    (div_pos (Nat.cast_pos.mpr (embedding_dim_pos ι hJ)) (Nat.cast_pos.mpr (rank_pos_of_simple hJ))).ne'
  have hpair (x : E) : J.traceForm z x = J.traceForm (J.traceAdjoint g.val y) x := by
    apply mul_left_cancel₀ hc
    rw [← embedding_gram ι hJ, J.traceAdjoint_pair, ← embedding_gram ι hJ, hz, ← hV]
    simp only [matrixCongruence_apply, Matrix.conjTranspose_conjTranspose, matrixTrace, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm V.val.conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [← hz]
  congr 1
  exact J.traceBilinForm_nondegenerate.1 (z - J.traceAdjoint g.val y) (fun x => by
    simp only [map_sub, LinearMap.sub_apply, traceBilinForm_apply, hpair, sub_self]) |> sub_eq_zero.mp

variable {A : Type*} {p : WordLaw A} {L : LinearModel p E}

/-- Invertible representatives of the cone actions with the nonnegative letter scalars. -/
structure JordanCongruenceLetters (L : LinearModel p E) where
  action : A → (End ℝ E)ˣ
  scale : A → ℝ
  scale_nonneg : ∀ a, 0 ≤ scale a
  letter_eq : ∀ a, L.letter a = scale a • (action a).val
  amplitude : A → (ComplexMatrix d)ˣ
  covariance : ∀ a x, matrixCongruence (amplitude a).val (ι.map x) = ι.map ((action a).val x)

variable [Fintype A]

/-- A Jordan representation gives a CP realization of the function of dimension equal to its size
once the letter congruences and the common interior sign of the fixed data have been obtained. -/
theorem exists_cpRealization_of_embedding (hJ : J.IsSimple) (C : JordanCongruenceLetters ι L)
    {u : E} (hu : u ∈ J.interiorCone) (hstart : L.start ∈ J.cone)
    (hread : ∀ x, L.readout x = J.traceForm u x)
    (hN : L.Normalized) (hS : L.Stationary) :
    ∃ Q : CPRealization p d, Q.Normalized ∧ Q.Stationary := by
  let r : ℝ := (d : ℝ) / (J.rank : ℝ)
  have hr : 0 < r := div_pos (Nat.cast_pos.mpr (embedding_dim_pos ι hJ))
    (Nat.cast_pos.mpr (rank_pos_of_simple hJ))
  have hfixed : (∑ a, C.scale a • J.traceAdjoint (C.action a).val u) = u := by
    apply sub_eq_zero.mp
    apply J.traceBilinForm_nondegenerate.1
    intro x
    have h := LinearMap.congr_fun hN x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, C.letter_eq, LinearMap.smul_apply, hread] at h
    change (∑ a, J.traceBilinForm u (C.scale a • (C.action a).val x)) = J.traceForm u x at h
    simpa only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, traceBilinForm_apply, J.traceAdjoint_pair, sub_eq_zero] using h
  have hdual : (r⁻¹ • ι.map u).PosDef := by
    have h := embedding_posDef ι hu
    exact h.smul (inv_pos.mpr hr)
  let D : CongruenceDatum L d := {
    embed := ι.map
    start_pos := embedding_posSemidef ι hstart
    dual := r⁻¹ • ι.map u
    dual_pos := hdual
    dual_eval := fun x => by
      rw [Matrix.smul_mul]
      change matrixTraceLinear d (r⁻¹ • (ι.map u * ι.map x)) = _
      rw [map_smul, matrixTraceLinear_apply, hread, embedding_gram ι hJ, smul_eq_mul]
      change r⁻¹ * (r * J.traceForm u x) = _
      rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    scale := C.scale
    scale_nonneg := C.scale_nonneg
    amplitude := fun a => (C.amplitude a).val
    primal_act := fun a x => by
      rw [C.covariance, C.letter_eq, LinearMap.smul_apply, map_smul]
    dual_fixed := by
      have h (a : A) : (C.amplitude a).val.conjTranspose * (r⁻¹ • ι.map u) * (C.amplitude a).val =
          r⁻¹ • ι.map (J.traceAdjoint (C.action a).val u) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        simpa only [matrixCongruence_apply, Matrix.conjTranspose_conjTranspose] using
          embedding_adjoint_congruence ι hJ _ _ (C.covariance a) u
      have he (a : A) : C.scale a • (r⁻¹ • ι.map (J.traceAdjoint (C.action a).val u)) =
          r⁻¹ • ι.map (C.scale a • J.traceAdjoint (C.action a).val u) := by
        rw [map_smul, smul_comm]
      simp only [h, he, ← Finset.smul_sum, ← map_sum, hfixed] }
  obtain ⟨_, _, Q, _, _, _, _, _, hQN, hQS⟩ := D.exists_normalized_stationary hS
  exact ⟨Q, hQN, hQS⟩

end FiniteMemory.Jordan.EuclideanJordanData
