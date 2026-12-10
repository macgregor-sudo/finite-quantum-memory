module

public import FiniteMemory.Discussion.ComplexTraceClass

@[expose] public section

noncomputable section

open scoped lp InnerProductSpace
open AlbertSequential.HilbertTrace

namespace FiniteMemory.Discussion

abbrev SequenceHilbertSpace := ℓ²(ℕ, ℂ)

def sequenceHilbertBasis : HilbertBasis ℕ ℂ SequenceHilbertSpace :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

theorem sequenceHilbertSpace_infinite : ¬ Module.Finite ℂ SequenceHilbertSpace := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) sequenceHilbertBasis
    sequenceHilbertBasis.orthonormal.linearIndependent

private theorem sequenceBasis_norm (i : ℕ) : ‖sequenceHilbertBasis i‖ = 1 :=
  sequenceHilbertBasis.orthonormal.norm_eq_one i

def splitProjection : SequenceHilbertSpace →L[ℂ] SequenceHilbertSpace :=
  InnerProductSpace.rankOne ℂ (sequenceHilbertBasis 0) (sequenceHilbertBasis 0)

theorem splitProjection_isStarProjection : IsStarProjection splitProjection :=
  InnerProductSpace.isStarProjection_rankOne_self (sequenceBasis_norm 0)

private theorem splitProjection_zero :
    splitProjection (sequenceHilbertBasis 0) = sequenceHilbertBasis 0 := by
  rw [splitProjection, InnerProductSpace.rankOne_apply,
    inner_self_eq_norm_sq_to_K, sequenceBasis_norm]
  norm_num

private theorem splitProjection_one :
    splitProjection (sequenceHilbertBasis 1) = 0 := by
  rw [splitProjection, InnerProductSpace.rankOne_apply,
    sequenceHilbertBasis.orthonormal.inner_eq_zero (by decide : (0 : ℕ) ≠ 1), zero_smul]

private theorem sandwich_dyad (V : SequenceHilbertSpace →L[ℂ] SequenceHilbertSpace) (v : SequenceHilbertSpace) :
    complexSandwich sequenceHilbertBasis V (complexVectorDyad sequenceHilbertBasis v) =
      complexVectorDyad sequenceHilbertBasis (V v) := by
  apply Subtype.ext
  change V ∘L InnerProductSpace.rankOne ℂ v v ∘L V.adjoint =
    InnerProductSpace.rankOne ℂ (V v) (V v)
  rw [InnerProductSpace.rankOne_comp,
    ContinuousLinearMap.adjoint_adjoint, InnerProductSpace.comp_rankOne]

def acrossSplitStart : signedFiniteTrace sequenceHilbertBasis :=
  (1/2 : ℝ) • (complexVectorDyad sequenceHilbertBasis (sequenceHilbertBasis 0) +
    complexVectorDyad sequenceHilbertBasis (sequenceHilbertBasis 1))

/-- A measurement with two outcomes on the infinite Hilbert space ℓ²(ℕ,ℂ). -/
def infiniteProjectiveKrausModel : HilbertKrausModel Bool sequenceHilbertBasis where
  start := acrossSplitStart
  start_density := by
    refine ⟨?_, ?_⟩
    · exact ((complexVectorDyad_positive sequenceHilbertBasis _).add
        (complexVectorDyad_positive sequenceHilbertBasis _)).smul_of_nonneg
          (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1/2))
    · unfold acrossSplitStart
      rw [map_smul, map_add, complexVectorDyad_trace, complexVectorDyad_trace,
        sequenceBasis_norm, sequenceBasis_norm]
      norm_num
  kraus o := if o then [splitProjection] else [1 - splitProjection]

theorem infiniteProjectiveKrausModel_normalized : infiniteProjectiveKrausModel.Normalized := by
  apply HilbertKrausModel.normalized_of_kraus_completeness
  rw [Fintype.sum_bool]
  simp only [infiniteProjectiveKrausModel, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  have hp := splitProjection_isStarProjection
  have hq := hp.one_sub
  rw [hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq,
    hq.isIdempotentElem.eq]
  abel

private theorem trueLetter_dyad_zero :
    infiniteProjectiveKrausModel.letter true (complexVectorDyad sequenceHilbertBasis (sequenceHilbertBasis 0)) =
      complexVectorDyad sequenceHilbertBasis (sequenceHilbertBasis 0) := by
  change (complexSandwich sequenceHilbertBasis splitProjection + 0) _ = _
  rw [add_zero, sandwich_dyad, splitProjection_zero]

private theorem trueLetter_dyad_one :
    infiniteProjectiveKrausModel.letter true (complexVectorDyad sequenceHilbertBasis (sequenceHilbertBasis 1)) = 0 := by
  change (complexSandwich sequenceHilbertBasis splitProjection + 0) _ = _
  rw [add_zero, sandwich_dyad, splitProjection_one]
  apply Subtype.ext
  ext v
  simp [complexVectorDyad]

private theorem trace_half_dyad {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis I ℂ H) (v : H) (hv : ‖v‖ = 1) :
    signedTrace b ((1/2 : ℝ) • complexVectorDyad b v) = 1/2 := by
  rw [map_smul, complexVectorDyad_trace, hv]
  norm_num

/-- Both outcomes are genuinely possible on the concrete infinite-dimensional
example. -/
theorem infiniteProjectiveKrausModel_oneLetter (o : Bool) :
    infiniteProjectiveKrausModel.law [o] = 1/2 := by
  have ht : infiniteProjectiveKrausModel.law [true] = 1/2 := by
    rw [HilbertKrausModel.law_apply, HilbertKrausModel.branch]
    change signedTrace sequenceHilbertBasis
      (wordMap infiniteProjectiveKrausModel.letter [true] acrossSplitStart) = _
    rw [wordMap_singleton, acrossSplitStart, map_smul, map_add, trueLetter_dyad_zero,
      trueLetter_dyad_one, add_zero]
    exact trace_half_dyad sequenceHilbertBasis _ (sequenceBasis_norm 0)
  cases o with
  | true => exact ht
  | false =>
    have h := infiniteProjectiveKrausModel.law_normalized infiniteProjectiveKrausModel_normalized []
    have hz : infiniteProjectiveKrausModel.law [] = 1 := infiniteProjectiveKrausModel.law.empty
    rw [Fintype.sum_bool, List.nil_append, List.nil_append, ht, hz] at h
    linarith

end FiniteMemory.Discussion
