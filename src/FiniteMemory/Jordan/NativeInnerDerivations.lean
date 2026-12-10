module

public import FiniteMemory.Jordan.NativeSlots
public import FiniteMemory.Jordan.SimpleTraceForm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! Inner derivations span the Albert derivations. Orthogonality to
every commutator of multiplications forces a derivation to vanish. -/

@[expose] public section
noncomputable section

open AlbertSequential AlbertSequential.NativeAnalysis Module
open scoped InnerProductSpace BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)
local notation "L" => J.product.product
local notation "Tr" => LinearMap.trace ℝ E

theorem traceAdjoint_eq_adjoint_of_traceForm (hB : ∀ x y, J.traceForm x y = ⟪x, y⟫_ℝ)
    (T : End ℝ E) : J.traceAdjoint T = T.adjoint := by
  apply J.traceAdjoint_eq_of_pairing
  intro x y
  rw [hB, hB, LinearMap.adjoint_inner_left]

theorem eq_zero_of_trace_adjoint_mul_self {T : End ℝ E}
    (h : Tr (T.adjoint * T) = 0) : T = 0 := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner (T.adjoint * T) b] at h
  simp only [mul_apply_eq_comp, LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq] at h
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h
  apply b.toBasis.ext
  intro i
  rw [LinearMap.zero_apply, OrthonormalBasis.coe_toBasis]
  exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hterm i (Finset.mem_univ i)))

private theorem eq_zero_derivation_of_trace_square (hJ : J.IsSimple)
    {D : J.derivations}
    (h : Tr (D.val * D.val) = 0) : D = 0 := by
  apply Subtype.ext
  change D.val = 0
  have hstar := J.traceAdjoint_derivation D.property
  rw [J.traceAdjoint_eq_adjoint_of_simple hJ] at hstar
  apply eq_zero_of_trace_adjoint_mul_self
  rw [hstar, neg_mul, map_neg, h, neg_zero]

theorem derivations_le_of_contains_inner (hJ : J.IsSimple)
    (H : LieSubalgebra ℝ (End ℝ E)) (hH : ∀ x y, ⁅L x, L y⁆ ∈ H) : J.derivations ≤ H := by
  let W := H.toSubmodule.comap J.derivations.toSubmodule.subtype
  let B : LinearMap.BilinForm ℝ J.derivations := LinearMap.mk₂ ℝ
    (fun D A => Tr (D.val * A.val))
    (fun _ _ _ => by change Tr ((_ + _) * _) = _; rw [add_mul, map_add])
    (fun a D A => by change Tr ((a • D.val) * A.val) = a • Tr (D.val * A.val); rw [smul_mul_assoc, map_smul])
    (fun _ _ _ => by change Tr (_ * (_ + _)) = _; rw [mul_add, map_add])
    (fun a D A => by change Tr (D.val * (a • A.val)) = a • Tr (D.val * A.val); rw [mul_smul_comm, map_smul])
  have hsym : B.IsSymm := ⟨fun D A => LinearMap.trace_mul_comm ℝ D.val A.val⟩
  have hnd : (B.restrict W).Nondegenerate := by
    constructor <;> intro D hD <;> apply Subtype.ext <;> exact J.eq_zero_derivation_of_trace_square hJ (hD D)
  have hbot : B.orthogonal W = ⊥ := by
    apply eq_bot_iff.mpr
    intro D hD
    have hDx (x : E) : L (D.val x) = 0 := by
      let C : J.derivations := ⟨⁅L x, L (D.val x)⁆, J.innerCommutator_isDerivation x (D.val x)⟩
      have hC : C ∈ W := hH x (D.val x)
      have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp hD) C hC
      change Tr (⁅L x, L (D.val x)⁆ * D.val) = 0 at h
      rw [LinearMap.trace_mul_comm, ← LinearMap.trace_lie_mul_eq,
        J.derivation_commutator D.property] at h
      apply eq_zero_of_trace_adjoint_mul_self
      rw [← J.traceAdjoint_eq_adjoint_of_simple hJ, J.traceAdjoint_multiplication, h]
    rw [Submodule.mem_bot]
    apply Subtype.ext
    ext x
    have hh := LinearMap.congr_fun (hDx x) J.unit
    change L (D.val x) J.unit = 0 at hh
    rwa [J.product.commutative, J.product.unit_left] at hh
  have htop : W = ⊤ := B.eq_top_of_restrict_nondegenerate_of_orthogonal_eq_bot hsym.isRefl hnd hbot
  intro D hD
  have h : (⟨D, hD⟩ : J.derivations) ∈ W := htop ▸ Submodule.mem_top
  exact h

end FiniteMemory.Jordan.EuclideanJordanData

namespace FiniteMemory.Jordan.Native

local notation "E" => Glennie.Albert
local notation "L" => data.product.product

theorem traceForm_eq_inner (x y : E) : data.traceForm x y = ⟪x, y⟫_ℝ := by
  obtain ⟨x, rfl⟩ := coordinateEquiv.surjective x
  obtain ⟨y, rfl⟩ := coordinateEquiv.surjective y
  rw [map_traceForm]
  exact (recoveredCoordinateEquiv_tracePairing x y).symm

theorem traceAdjoint_eq_adjoint (T : End ℝ E) : data.traceAdjoint T = T.adjoint :=
  data.traceAdjoint_eq_adjoint_of_traceForm traceForm_eq_inner T

theorem derivations_le_of_contains_inner (H : LieSubalgebra ℝ (End ℝ E))
    (hH : ∀ x y, ⁅L x, L y⁆ ∈ H) : data.derivations ≤ H :=
  data.derivations_le_of_contains_inner isSimple H hH

end FiniteMemory.Jordan.Native
