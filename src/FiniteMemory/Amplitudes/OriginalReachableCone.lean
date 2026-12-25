module

public import FiniteMemory.Amplitudes.RealizedCone

@[expose] public section

noncomputable section

open FiniteMemory FiniteMemory.Jordan Matrix Module
open scoped ComplexOrder Matrix.Norms.Operator

namespace FiniteMemory

variable {A V : Type*} {p : WordLaw A} {d : ℕ}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {C : CPRealization p d} {L : LinearModel p V}

/-- The compression quotient extends to every reachable state of the original CP realization. -/
theorem CompressedRealization.original_reachable_cone (T : CompressedRealization C L) :
    ∃ q : C.linearModel.reachable →ₗ[ℝ] V,
      (∀ w, ∃ hw : C.wordMap w C.start ∈ C.linearModel.reachable,
        q ⟨C.wordMap w C.start, hw⟩ = L.wordMap w L.start) ∧
      q '' {X : C.linearModel.reachable | (X : ComplexMatrix d).PosSemidef} =
        T.datum.positiveCone := by
  let enc := matrixCongruence T.isometry.conjTranspose
  let dec := matrixCongruence T.isometry
  let encR := enc.toLinearMap.restrictScalars ℝ
  have hword (w : List A) :
      T.realized.wordMap w T.realized.start = enc (C.wordMap w C.start) := by
    induction w using List.reverseRecOn with
    | nil => exact T.start_eq
    | append_singleton w a ih =>
      change wordMap T.realized.letter (w ++ [a]) T.realized.start =
        enc (wordMap C.letter (w ++ [a]) C.start)
      rw [wordMap_append, wordMap_append, wordMap_singleton, wordMap_singleton,
        mul_apply_eq_comp, mul_apply_eq_comp]
      change T.realized.letter a (T.realized.wordMap w T.realized.start) = _
      rw [ih, T.letters_eq]
      change enc (C.letter a (dec (enc (C.wordMap w C.start)))) = _
      have hw : C.wordMap w C.start ∈ C.linearModel.reachable := by
        simpa only [CPRealization.linearModel_wordMap_apply, CPRealization.linearModel_start]
          using C.linearModel.word_state_mem_reachable w
      rw [show dec (enc (C.wordMap w C.start)) = _ from T.roundtrip _ hw]
  have hreach : C.linearModel.reachable.map encR = T.datum.R := by
    rw [T.reachable_eq]
    change Submodule.map encR (Submodule.span ℝ _) = Submodule.span ℝ _
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    ext X
    constructor <;> rintro ⟨w, rfl⟩ <;> refine ⟨w, ?_⟩
    · simpa only [CPRealization.linearModel_wordMap_apply, CPRealization.linearModel_start,
        Function.comp_apply, encR, LinearMap.restrictScalars_apply,
        ContinuousLinearMap.coe_coe] using hword w
    · simpa only [CPRealization.linearModel_wordMap_apply, CPRealization.linearModel_start,
        Function.comp_apply, encR, LinearMap.restrictScalars_apply,
        ContinuousLinearMap.coe_coe] using (hword w).symm
  have henc (X : C.linearModel.reachable) : enc X ∈ T.datum.R :=
    hreach ▸ Submodule.mem_map.mpr ⟨_, X.property, rfl⟩
  let f : C.linearModel.reachable →ₗ[ℝ] T.datum.R :=
    (encR.comp C.linearModel.reachable.subtype).codRestrict _ henc
  refine ⟨T.datum.q.comp f, ?_, ?_⟩
  · intro w
    have hw : C.wordMap w C.start ∈ C.linearModel.reachable := by
      simpa only [CPRealization.linearModel_wordMap_apply, CPRealization.linearModel_start]
        using C.linearModel.word_state_mem_reachable w
    obtain ⟨hw', hqw⟩ := T.state_eq w
    refine ⟨hw, ?_⟩
    change T.datum.q (f ⟨C.wordMap w C.start, hw⟩) = _
    rw [← hqw]
    exact congrArg T.datum.q (Subtype.ext (hword w).symm)
  · ext y
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨f X, ?_, rfl⟩
      exact hX.mul_mul_conjTranspose_same T.isometry.conjTranspose
    · rintro ⟨Y, hY, rfl⟩
      have hYreach : (Y : ComplexMatrix T.dim) ∈ C.linearModel.reachable.map encR :=
        (congrArg (fun W : Submodule ℝ (ComplexMatrix T.dim) => Y.val ∈ W) hreach).mpr Y.property
      obtain ⟨X, hX, hXY⟩ := Submodule.mem_map.mp hYreach
      have hYX : dec Y = X := by rw [← hXY]; exact T.roundtrip _ hX
      refine ⟨⟨X, hX⟩, ?_, ?_⟩
      · change X.PosSemidef
        rw [← hYX]
        exact hY.mul_mul_conjTranspose_same T.isometry
      · exact congrArg T.datum.q (Subtype.ext hXY)

namespace Jordan.EuclideanJordanData

/-- The quotient of the original reachable positive cone has the Jordan sign detected by the
minimal quasi-realization's readout. The same quotient sends every original word state to its
minimal word state. -/
theorem original_reachable_cone_sign {A E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (J : EuclideanJordanData E) (hJ : J.IsSimple) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) {p : WordLaw A} (L : LinearModel p E)
    (minimal : L.Minimal) (dense : L.DenseWordUnitsIn b J.coneGroup) {d : ℕ}
    (C : CPRealization p d) :
    ∃ q : C.linearModel.reachable →ₗ[ℝ] E,
      (∀ w, ∃ hw : C.wordMap w C.start ∈ C.linearModel.reachable,
        q ⟨C.wordMap w C.start, hw⟩ = L.wordMap w L.start) ∧
      ((q '' {X : C.linearModel.reachable | (X : ComplexMatrix d).PosSemidef} = J.cone ∧
        0 < L.readout J.unit) ∨
       (q '' {X : C.linearModel.reachable | (X : ComplexMatrix d).PosSemidef} =
          {x | -x ∈ J.cone} ∧ L.readout J.unit < 0)) := by
  obtain ⟨T⟩ := exists_compressedRealization C L minimal
  obtain ⟨q, hword, hcone⟩ := T.original_reachable_cone
  exact ⟨q, hword, hcone.symm ▸ J.compressed_positiveCone_sign hJ b L dense T⟩

end Jordan.EuclideanJordanData
end FiniteMemory
