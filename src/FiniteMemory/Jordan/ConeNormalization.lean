module

public import FiniteMemory.Jordan.ConeGroup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Pointwise order-unit normalization of the cone automorphisms.
The logarithm here is the spectral logarithm of a single interior point. -/

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Tools Module Filter
open scoped BigOperators Topology

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

theorem Frame.diagonal_interiorCone_pos {n : ℕ} (F : J.Frame n) (a : Fin n → ℝ)
    (ha : F.diagonal a ∈ J.interiorCone) (i : Fin n) : 0 < a i := by
  let f : ℝ → E := fun t => F.diagonal a - t • F.atom i
  have hf : Continuous f := continuous_const.sub (continuous_id.smul continuous_const)
  have hzero : f 0 ∈ J.interiorCone := by simpa only [f, zero_smul, sub_zero] using ha
  have hnear : f ⁻¹' J.interiorCone ∈ 𝓝 (0 : ℝ) :=
    hf.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hzero)
  obtain ⟨d, hd, hdnear⟩ := Metric.mem_nhds_iff.mp hnear
  have hdhalf : d / 2 ∈ Metric.ball (0 : ℝ) d := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (half_pos hd).le]
    linarith
  have hmem : f (d / 2) ∈ J.cone := interior_subset (hdnear hdhalf)
  have hpair := J.traceForm_idempotent_cone_nonnegative (F.isAtom i).1 hmem
  change 0 ≤ J.traceBilinForm (F.atom i) (F.diagonal a - (d / 2 : ℝ) • F.atom i) at hpair
  simp only [map_sub, map_smul, smul_eq_mul, traceBilinForm_apply] at hpair
  rw [Frame.traceForm_atom_diagonal J F a i, traceForm, (F.isAtom i).1,
    J.trace_atom (F.isAtom i), mul_one] at hpair
  linarith

theorem Frame.diagonal_mem_interiorCone_iff {n : ℕ} (F : J.Frame n) (a : Fin n → ℝ) :
    F.diagonal a ∈ J.interiorCone ↔ ∀ i, 0 < a i := by
  refine ⟨Frame.diagonal_interiorCone_pos J F a, fun hpos => ?_⟩
  let b (i : Fin n) := Real.log (a i)
  have hunit : expEnd (J.product.product (F.diagonal b)) J.unit = F.diagonal a := by
    rw [← F.sum_eq_unit, map_sum, Frame.diagonal]
    apply Finset.sum_congr rfl
    intro i _
    change expEnd (J.product.product (F.diagonal b)) (F.atom i) = a i • F.atom i
    rw [expEnd_apply_eigenvector _ _ _ (F.mul_diagonal_atom b i)]
    change Real.exp (Real.log (a i)) • F.atom i = a i • F.atom i
    rw [Real.exp_log (hpos i)]
  have h := J.exp_multiplication_openConeAutomorphism (F.diagonal b)
  have hmem := (h J.unit).mpr J.unit_mem_interiorCone
  rwa [coe_expEndUnit, hunit] at hmem

theorem exists_multiplication_exp_unit (x : E) (hx : x ∈ J.interiorCone) :
    ∃ h : E, expEnd (J.product.product h) J.unit = x := by
  obtain ⟨n, F, a, ha⟩ := J.spectral_resolution x
  change x = F.diagonal a at ha
  have hpos (i : Fin n) : 0 < a i := Frame.diagonal_interiorCone_pos J F a (ha ▸ hx) i
  let b (i : Fin n) := Real.log (a i)
  refine ⟨F.diagonal b, ?_⟩
  rw [← F.sum_eq_unit, map_sum, ha, Frame.diagonal]
  apply Finset.sum_congr rfl
  intro i _
  change expEnd (J.product.product (F.diagonal b)) (F.atom i) = a i • F.atom i
  rw [expEnd_apply_eigenvector _ _ _ (F.mul_diagonal_atom b i)]
  change Real.exp (Real.log (a i)) • F.atom i = a i • F.atom i
  rw [Real.exp_log (hpos i)]

theorem orderUnit_normalization {g : (End ℝ E)ˣ} (hg : g ∈ J.openConeAutomorphisms) :
    ∃ h : E, ∃ k : (End ℝ E)ˣ, k ∈ J.openConeAutomorphisms ∧
      k.val J.unit = J.unit ∧ g = expEndUnit (J.product.product h) * k := by
  have gx : g.val J.unit ∈ J.interiorCone := (hg J.unit).mpr J.unit_mem_interiorCone
  obtain ⟨h, hh⟩ := J.exists_multiplication_exp_unit _ gx
  let u := expEndUnit (J.product.product h)
  have hu : u ∈ J.openConeAutomorphisms := J.exp_multiplication_openConeAutomorphism h
  have hue : u.val J.unit = g.val J.unit := by
    change (expEndUnit (J.product.product h)).val J.unit = _
    rw [coe_expEndUnit, hh]
  refine ⟨h, u⁻¹ * g, J.openConeAutomorphisms.mul_mem (J.openConeAutomorphisms.inv_mem hu) hg,
    ?_, ?_⟩
  · change u⁻¹.val (g.val J.unit) = J.unit
    rw [← hue, ← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_apply_eq_self]
  · change g = u * (u⁻¹ * g)
    simp

end FiniteMemory.Jordan.EuclideanJordanData
