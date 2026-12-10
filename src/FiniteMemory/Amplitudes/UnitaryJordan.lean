module

public import FiniteMemory.Amplitudes.JordanSymmetries
public import TauCeti.RepresentationTheory.Compact.UnitaryModel

@[expose] public section
noncomputable section
open AlbertSequential FiniteMemory.Amplitudes Module Set WithLp
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (J : EuclideanJordanData E) {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "H" => EuclideanSpace ℂ (Fin n)

theorem exists_hermitian_coordinates (hn : 0 < n) (φ : E →ₗ[ℝ] M)
    (hf : Function.Injective φ) (hp : J.PreservesJordanProduct φ) (hu : φ J.unit = 1)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x ∈ J.idempotentImage φ, Set.MapsTo (Matrix.toLin' x) W W) → W = ⊥ ∨ W = ⊤) :
    ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] H, ∀ x v w,
      inner ℂ (e ((φ x) *ᵥ v)) (e w) = inner ℂ (e v) (e ((φ x) *ᵥ w)) := by
  let G := (normalizerMonoid (J.idempotentImage φ)).units
  let : CompactSpace G := isCompact_iff_compactSpace.mp (normalizerUnits_compact hn (J.isCompact_idempotentImage φ) hirr)
  let π : ContRepresentation ℂ G H := .ofMonoidHom
    (Matrix.toEuclideanCLM.toMonoidHom.comp ((Units.coeHom M).comp G.subtype))
  have hc : Continuous π := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp
    (Units.continuous_val.comp continuous_subtype_val)
  obtain ⟨g,hg⟩ := ContRepresentation.exists_isUnitary_congr π hc
  let e : (Fin n → ℂ) ≃ₗ[ℂ] H := (WithLp.linearEquiv 2 ℂ _).symm.trans g.toLinearEquiv
  have hsym (p : E) (hi : J.product.product p p = p) (v w : Fin n → ℂ) :
      inner ℂ (e ((φ p) *ᵥ v)) (e w) = inner ℂ (e v) (e ((φ p) *ᵥ w)) := by
    let T := φ ((2:ℝ) • p - J.unit)
    have ht : T*T = 1 := J.reflection_mul_self φ hp hu p hi
    have hm := J.reflection_mem_normalizer φ hf hp hu p hi
    let u : G := ⟨⟨T,T,ht,ht⟩,hm,hm⟩
    have hin (v w : Fin n → ℂ) : inner ℂ (e (T *ᵥ v)) (e (T *ᵥ w)) = inner ℂ (e v) (e w) := by
      have h := (ContRepresentation.isUnitary_iff_norm_map _).mp hg
      have h := (LinearMap.norm_map_iff_inner_map_map ((g.congr π) u)).mp (h u) (e v) (e w)
      have hm (z : Fin n → ℂ) : π u ((WithLp.linearEquiv 2 ℂ _).symm z) =
          (WithLp.linearEquiv 2 ℂ _).symm (T *ᵥ z) := Matrix.toEuclideanCLM_toLp T z
      simpa only [hm,ContinuousLinearEquiv.congr_apply, e, LinearEquiv.trans_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv,ContinuousLinearEquiv.symm_apply_apply] using h
    have h := hin v (T *ᵥ w)
    rw [Matrix.mulVec_mulVec,ht,Matrix.one_mulVec] at h
    have hv (z) : T *ᵥ z = (φ p) *ᵥ z + (φ p) *ᵥ z - z := by
      change φ ((2:ℝ) • p - J.unit) *ᵥ z = _
      rw [map_sub,map_smul,hu,two_smul,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.one_mulVec]
    simp only [hv,map_sub,map_add,inner_sub_left,inner_add_left,inner_sub_right,inner_add_right] at h
    exact eq_of_sub_eq_zero (by linear_combination (norm := ring_nf) h / 2)
  refine ⟨e,fun x v w => ?_⟩
  obtain ⟨m,F,a,rfl⟩ := J.spectral_resolution x
  simp only [map_sum,Matrix.sum_mulVec,map_smul,Matrix.smul_mulVec,
    sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℂ ((e.restrictScalars ℝ) (a i • ((φ (F.atom i)) *ᵥ v))) (e w) =
    inner ℂ (e v) ((e.restrictScalars ℝ) (a i • ((φ (F.atom i)) *ᵥ w)))
  rw [map_smul,map_smul,inner_smul_left_eq_smul,inner_smul_right_eq_smul]
  exact congrArg (fun z : ℂ => a i • z) (hsym _ (F.isAtom i).1 v w)

end FiniteMemory.Jordan.EuclideanJordanData
