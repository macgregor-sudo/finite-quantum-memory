module

public import FiniteMemory.Discussion.QuaternionicConeLie
public import FiniteMemory.Discussion.QuaternionicConeKernel
public import FiniteMemory.Jordan.ConeGroupTopology
public import FiniteMemory.Jordan.TraceAdjoint
public import FiniteMemory.Capacity.GramRetraction
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.Topology.Algebra.Quaternion.Symplectic.SimplyConnected

/-! Quaternionic special linear congruence is exactly the group `G` of the cone. -/

@[expose] public section
noncomputable section

open scoped Quaternion FiniteMemory Matrix.Norms.L2Operator ComplexOrder
open Module NormedSpace FiniteMemory.Jordan FiniteMemory.Tools

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℍ[ℝ] n)

local notation "M" => ComplexMatrix (2*n)
local notation "Q" => Matrix (Fin n) (Fin n) ℍ[ℝ]
local notation "H" => selfAdjoint.submodule ℝ Q
local notation "F" => quaternionicBlockRepresentation n
local notation "Γ" => C.quaternionCongruenceUnits
local notation "ι" => C.quaternionicEmbedding
local notation "GL" => (End ℝ E)ˣ

local instance : TopologicalSpace GL := endUnitTopology
local instance : IsTopologicalGroup GL := isTopologicalGroup_induced (endUnitToContinuous (V := E))

private theorem quaternionCongruenceUnits_openCone (hJ : J.IsSimple) (V : Qˣ) :
    Γ V ∈ J.openConeAutomorphisms := by
  have hpos (W : Qˣ) (x : E) (hx : x ∈ J.cone) : (Γ W).val x ∈ J.cone := by
    rw [← EuclideanJordanData.embeddingAdjoint_embed (ι) hJ ((Γ W).val x)]
    apply EuclideanJordanData.embeddingAdjoint_preserves_cone
    rw [C.quaternionicUnitAmplitude_intertwines,congruenceLinear_apply,Matrix.star_eq_conjTranspose]
    exact (EuclideanJordanData.embedding_posSemidef (ι) hx).mul_mul_conjTranspose_same _
  apply J.mem_openConeAutomorphisms_of_cone_iff
  intro x
  refine ⟨fun h => ?_,hpos V x⟩
  have h := hpos V⁻¹ _ h
  rw [← mul_apply_eq_comp,← Units.val_mul,← map_mul,inv_mul_cancel,map_one,
    Units.val_one,one_apply_eq_self] at h
  exact h

private theorem continuous_quaternionCongruence_eval (x : E) :
    Continuous (fun A : Q => C.quaternionCongruence A x) := by
  have hc : Continuous (fun A : Q => A * C.matrixCoordinates x * star A) := by fun_prop
  have hT : ∀ A : Q, A * C.matrixCoordinates x * star A ∈ H :=
    fun A => quaternionCongruenceLinear_mem A _ (C.coordinates x).property
  have hs : Continuous (fun A : Q => (⟨A * C.matrixCoordinates x * star A,hT A⟩ : H)) :=
    hc.subtype_mk _
  exact C.coordinates.symm.toLinearMap.continuous_of_finiteDimensional.comp hs

private theorem continuous_quaternionCongruence_op :
    Continuous (fun A : Q => (End.toContinuousLinearMap (𝕜 := ℝ) E) (C.quaternionCongruence A)) := by
  let b := Module.finBasis ℝ E
  let f : (Fin (finrank ℝ E) → E) →ₗ[ℝ] E →L[ℝ] E :=
    (End.toContinuousLinearMap (𝕜 := ℝ) E).toLinearEquiv.toLinearMap.comp (b.constr ℝ).toLinearMap
  have hc : Continuous (fun A : Q => fun i => C.quaternionCongruence A (b i)) :=
    continuous_pi fun i => C.continuous_quaternionCongruence_eval (b i)
  convert f.continuous_of_finiteDimensional.comp hc using 1
  funext A
  apply (End.toContinuousLinearMap (𝕜 := ℝ) E).injective.eq_iff.mpr
  apply b.ext
  intro i
  exact (b.constr_basis ℝ (fun i => C.quaternionCongruence A (b i)) i).symm

private theorem continuous_quaternionUnitaryCongruence :
    Continuous (fun V : unitary Q => Γ (Unitary.toUnits V)) := by
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  refine ⟨C.continuous_quaternionCongruence_op.comp continuous_subtype_val,?_⟩
  change Continuous (fun V : unitary Q =>
    (End.toContinuousLinearMap (𝕜 := ℝ) E) (C.quaternionCongruence (V⁻¹ : unitary Q).val))
  exact C.continuous_quaternionCongruence_op.comp (continuous_subtype_val.comp continuous_inv)

private theorem quaternionUnitaryCongruence_coneGroup (hJ : J.IsSimple) (V : unitary Q) :
    Γ (Unitary.toUnits V) ∈ J.coneGroup := by
  let A := Γ (Unitary.toUnits V)
  let f (W : unitary Q) : J.openConeAutomorphisms :=
    ⟨Γ (Unitary.toUnits W),C.quaternionCongruenceUnits_openCone hJ _⟩
  have hf : Continuous f := C.continuous_quaternionUnitaryCongruence.subtype_mk _
  have hf1 : f 1 = 1 := by apply Subtype.ext; simp [f]
  have hc : f V ∈ connectedComponent (1 : J.openConeAutomorphisms) :=
    (isPreconnected_range hf).subset_connectedComponent ⟨1,hf1⟩ ⟨V,rfl⟩
  have hA : A ∈ J.coneIdentityComponent := ⟨f V,hc,rfl⟩
  have hpos := J.determinant_pos_of_mem_coneIdentityComponent hA
  have he : A.val J.unit = J.unit := by
    apply C.matrixCoordinates_injective
    rw [C.quaternionCongruenceUnits_apply,show C.matrixCoordinates J.unit = 1 from C.unit,mul_one]
    exact Unitary.coe_mul_star_self V
  have hprod := J.preserves_product_of_coneAutomorphism (f V).property he
  have h : A.val * A⁻¹.val = (1 : End ℝ E) := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
  have hd := congrArg (LinearMap.det : End ℝ E →* ℝ) h
  rw [map_mul,map_one,← J.traceAdjoint_of_jordanEquiv hprod,J.det_traceAdjoint] at hd
  change LinearMap.det A.val * LinearMap.det A.val = 1 at hd
  exact J.mem_coneGroup.mpr ⟨by nlinarith, f V,rfl,hc⟩

/-- Reduced-determinant-one quaternionic congruences lie in the group `G` of the cone. -/
theorem quaternionCongruenceSL_range_le_coneGroup (hJ : J.IsSimple) :
    C.quaternionCongruenceSL.range ≤ J.coneGroup := by
  rintro g ⟨V,rfl⟩
  let g := Γ V.val
  obtain ⟨y,k,hk,hke,hg⟩ := J.orderUnit_normalization (C.quaternionCongruenceUnits_openCone hJ V.val)
  obtain ⟨P,hP,hPamp⟩ := C.quaternionic_exp_multiplication y
  let U : Qˣ := P⁻¹ * V.val
  have hU : Γ U = k := by
    rw [show U = P⁻¹ * V.val from rfl,map_mul,map_inv,hP]
    change (expEndUnit (J.product.product y))⁻¹ * g = k
    rw [show g = expEndUnit (J.product.product y) * k from hg,inv_mul_cancel_left]
  have hunit : U.val ∈ unitary Q := by
    apply U.isUnit.mem_unitary_of_mul_star_self
    have h := C.quaternionCongruenceUnits_apply U J.unit
    rw [hU,hke,show C.matrixCoordinates J.unit = 1 from C.unit,mul_one] at h
    exact h.symm
  let W : unitary Q := ⟨U.val,hunit⟩
  have hW : Unitary.toUnits W = U := Units.ext rfl
  have hk' : k ∈ J.coneGroup := by
    rw [← hU,← hW]
    exact C.quaternionUnitaryCongruence_coneGroup hJ W
  have hleft : F V.val.val = F P.val * F U.val := by
    rw [← map_mul]
    congr 1
    show V.val.val = (P*U).val
    rw [show P*U = V.val by simp [U]]
  have hunitary : F U.val * star (F U.val) = 1 := by
    have h : U.val * star U.val = 1 := Unitary.coe_mul_star_self W
    rw [← map_star,← map_mul,h,map_one]
  have hnorm : ‖(F U.val).det‖ = 1 := by
    have hd := congrArg Matrix.det hunitary
    rw [Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,Matrix.det_one] at hd
    have he := congrArg norm hd
    rw [norm_mul,norm_star,norm_one] at he
    have hp := norm_nonneg (F U.val).det
    nlinarith
  have hdet := (mem_quaternionicSL_iff V.val).mp V.property
  rw [hleft,Matrix.det_mul,hPamp,Matrix.det_exp] at hdet
  have htraceNorm := congrArg norm hdet
  rw [norm_mul,hnorm,mul_one,norm_one,← Complex.exp_eq_exp_ℂ,Complex.norm_exp] at htraceNorm
  rw [Real.exp_eq_one_iff] at htraceNorm
  have hzero := htraceNorm
  have ht := EuclideanJordanData.embedding_trace (ι) hJ y
  change ((ι).map y).trace.re = _ at ht
  rw [Matrix.trace_smul] at hzero
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hzero
  have hf : 0 < ((2*n : ℕ) : ℝ) / J.rank :=
    div_pos (Nat.cast_pos.mpr (EuclideanJordanData.embedding_dim_pos (ι) hJ))
      (Nat.cast_pos.mpr (J.rank_pos_of_simple hJ))
  have hyt : J.trace y = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hf.ne'
    linarith
  change g ∈ J.coneGroup
  rw [show g = expEndUnit (J.product.product y) * k from hg]
  exact J.coneGroup.mul_mem (J.exp_multiplication_mem_coneGroup hJ _ hyt) hk'

theorem quaternionCongruenceSL_range_eq_coneGroup (hJ : J.IsSimple) :
    C.quaternionCongruenceSL.range = J.coneGroup :=
  le_antisymm (C.quaternionCongruenceSL_range_le_coneGroup hJ)
    (C.coneGroup_le_quaternionCongruenceSL_range hJ)

/-- The group `G` of the cone is the projective quotient of quaternionic special linear matrices. -/
def quaternionicPSLConeEquiv (hJ : J.IsSimple) :
    (quaternionicSL n ⧸ C.quaternionCongruenceSL.ker) ≃* J.coneGroup :=
  (QuotientGroup.quotientKerEquivRange C.quaternionCongruenceSL).trans
    (MulEquiv.subgroupCongr (C.quaternionCongruenceSL_range_eq_coneGroup hJ))

/-- The intrinsic subgroup generated by the scalar matrix `-I`. -/
def quaternionicScalarSigns (n : ℕ) : Subgroup (quaternionicSL n) :=
  Subgroup.closure {quaternionicMinusOne n}

instance quaternionicScalarSigns_normal (n : ℕ) : (quaternionicScalarSigns n).Normal := by
  apply Subgroup.normal_of_le_center
  apply (Subgroup.closure_le _).mpr
  intro V hV
  have h : V = quaternionicMinusOne n := hV
  subst V
  apply Subgroup.mem_center_iff.mpr
  intro W
  apply Subtype.ext
  apply Units.ext
  change W.val.val * (-1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) =
    (-1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) * W.val.val
  rw [mul_neg,neg_mul,mul_one,one_mul]

theorem quaternionicCongruenceSL_ker_eq_scalarSigns (hn : 2 ≤ n) :
    C.quaternionCongruenceSL.ker = quaternionicScalarSigns n := by
  apply le_antisymm
  · intro V hV
    rcases (C.quaternionCongruenceSL_mem_ker_iff hn V).mp hV with h | h
    · have h1 : V = 1 := Subtype.ext (Units.ext h)
      rw [h1]
      exact (quaternionicScalarSigns n).one_mem
    · have hneg : V = quaternionicMinusOne n := Subtype.ext (Units.ext h)
      rw [hneg]
      exact Subgroup.mem_closure_singleton_self _
  · apply (Subgroup.closure_le _).mpr
    intro V hV
    have h : V = quaternionicMinusOne n := hV
    subst V
    exact (C.quaternionCongruenceSL_mem_ker_iff hn _).mpr (Or.inr rfl)

/-- For quaternionic Hermitian matrices of rank `n ≥ 2`, the group `G` is `SLₙ(ℍ)/{±I}`. -/
def quaternionicSpecialLinearQuotientConeEquiv (hJ : J.IsSimple) (hn : 2 ≤ n) :
    (quaternionicSL n ⧸ quaternionicScalarSigns n) ≃* J.coneGroup :=
  (QuotientGroup.quotientMulEquivOfEq (C.quaternionicCongruenceSL_ker_eq_scalarSigns hn).symm).trans
    (C.quaternionicPSLConeEquiv hJ)

end FiniteMemory.HermitianMatrixCoordinates
