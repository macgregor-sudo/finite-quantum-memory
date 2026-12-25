/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.JointSemigroup
public import FiniteMemory.Corner.Reachable
public import FiniteMemory.Corner.Realization
public import FiniteMemory.Corner.Support

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {A : Type*} {p : WordLaw A} {d : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace CPRealization

def linearModel (C : CPRealization p d) : LinearModel p (ComplexMatrix d) where
  letter a := (C.letter a).toLinearMap.restrictScalars ℝ
  start := C.start
  readout := matrixTraceLinear d
  eval w := by
    have heq (w : List A) (X : ComplexMatrix d) :
        FiniteMemory.wordMap (fun a => (C.letter a).toLinearMap.restrictScalars ℝ) w X = C.wordMap w X := by
      induction w generalizing X with
      | nil => rfl
      | cons a w ih => exact ih (C.letter a X)
    exact (congrArg matrixTrace (heq w C.start)).trans (C.realizes w)

@[simp] theorem linearModel_start (C : CPRealization p d) : C.linearModel.start = C.start := rfl

@[simp] theorem linearModel_wordMap_apply (C : CPRealization p d) (w : List A) (X : ComplexMatrix d) :
    C.linearModel.wordMap w X = C.wordMap w X := by
  induction w generalizing X with
  | nil => rfl
  | cons a w ih => exact ih (C.letter a X)

theorem wordMap_cp (C : CPRealization p d) (w : List A) : IsCP (C.wordMap w) := by
  induction w with
  | nil => exact IsCP.one
  | cons a w ih => exact ih.mul (C.letter_cp a)

theorem reachable_span_positive (C : CPRealization p d) :
    Submodule.span ℝ {X : ComplexMatrix d | X ∈ C.linearModel.reachable ∧ X.PosSemidef} =
      C.linearModel.reachable := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ h => h.1
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact Submodule.subset_span ⟨C.linearModel.word_state_mem_reachable w, by
      simpa only [C.linearModel_wordMap_apply, C.linearModel_start] using (C.wordMap_cp w).pos C.start_psd⟩

theorem reachable_hermitian (C : CPRealization p d) {X : ComplexMatrix d}
    (hX : X ∈ C.linearModel.reachable) : X.IsHermitian := by
  rw [← C.reachable_span_positive] at hX
  refine Submodule.span_induction (fun Y hY => hY.2.isHermitian) Matrix.isHermitian_zero
    (fun _ _ _ _ hY hZ => hY.add hZ) (fun c Y _ hY => ?_) hX
  exact hY.smul (by simp : star c = c)

end CPRealization

/-- A CP realization on its reachable support, together with its exact trace quotient and the
closed intertwining semigroup of the compressed and minimal word actions. -/
structure CompressedRealization (C : CPRealization p d) (L : LinearModel p V) where
  dim : ℕ
  dim_le : dim ≤ d
  isometry : Matrix (Fin d) (Fin dim) ℂ
  isometry_eq : isometry.conjTranspose * isometry = 1
  roundtrip : ∀ X ∈ C.linearModel.reachable,
    matrixCongruence isometry (matrixCongruence isometry.conjTranspose X) = X
  positiveDefiniteRepresentative : ∃ X ∈ C.linearModel.reachable,
    (matrixCongruence isometry.conjTranspose X).PosDef
  realized : CPRealization p dim
  start_eq : realized.start = matrixCongruence isometry.conjTranspose C.start
  letters_eq : ∀ a, realized.letter a = compressMap isometry (C.letter a)
  datum : QuotientDatum dim V
  readout_eq : datum.u = L.readout
  reachable_eq : datum.R = realized.linearModel.reachable
  state_eq : ∀ w, ∃ h : realized.wordMap w realized.start ∈ datum.R,
    datum.q ⟨realized.wordMap w realized.start, h⟩ = L.wordMap w L.start
  intertwines : ∀ a, datum.Intertwines (realized.letter a) (continuousEnd (L.letter a))
  semigroup : IntertwiningSemigroup datum
  members_eq : semigroup.members = (rescaledJointWords realized.letter L).topologicalClosure
  projected_eq : semigroup.projected = L.closedWordSemigroup

theorem exists_compressedRealization (C : CPRealization p d) (L : LinearModel p V) (hL : L.Minimal) :
    Nonempty (CompressedRealization C L) := by
  let R := C.linearModel.reachable
  obtain ⟨q, hqSurj, hqState, hqTrace, hqLetter⟩ := C.linearModel.exists_reachable_quotient L hL
  have hStart : C.start ∈ R := C.linearModel.word_state_mem_reachable []
  have hStartNe : C.start ≠ 0 := by
    intro h
    have ht := C.start_trace
    simp [h, matrixTrace] at ht
  obtain ⟨m, J, X₀, μ, hm, hmd, hJ, hμ, hLoewner, hSupport⟩ :=
    exists_faithful_support R C.reachable_span_positive (fun _ h => C.reachable_hermitian h)
      ⟨C.start, hStart, hStartNe⟩
  let enc := matrixCongruence J.conjTranspose
  let dec := matrixCongruence J
  let encℝ := enc.toLinearMap.restrictScalars ℝ
  let decℝ := dec.toLinearMap.restrictScalars ℝ
  let R' := R.map encℝ
  let T (a : A) : MatrixMap m := compressMap J (C.letter a)
  have hEncDec : Function.LeftInverse enc dec := matrixCongruence_left_inverse J hJ
  have hEnc (X : ComplexMatrix d) (h : X ∈ R) : enc X ∈ R' := ⟨X, h, rfl⟩
  have hPD : (enc X₀).PosDef := by
    have hI : ((μ : ℂ) • (1 : ComplexMatrix m)).PosDef := by
      rw [Matrix.smul_one_eq_diagonal]
      exact Matrix.PosDef.diagonal (fun _ => Complex.pos_iff.mpr ⟨hμ, rfl⟩)
    simpa only [add_comm ((μ : ℂ) • (1 : ComplexMatrix m)), sub_add_cancel] using
      hI.add_posSemidef hLoewner
  have hDec (X : R') : dec X ∈ R := by
    obtain ⟨Y, hY, hEq⟩ := Submodule.mem_map.mp X.property
    rwa [← hEq, show dec (encℝ Y) = Y from hSupport Y hY]
  let decode : R' →ₗ[ℝ] R := (decℝ.comp R'.subtype).codRestrict _ hDec
  let q' := q.comp decode
  have hTrans (X : ComplexMatrix d) (hX : X ∈ R) (a : A) : T a (enc X) = enc (C.letter a X) := by
    change enc (C.letter a (dec (enc X))) = enc (C.letter a X)
    rw [hSupport X hX]
  have hWord (w : List A) : wordMap T w (enc C.start) = enc (C.wordMap w C.start) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      rw [wordMap_append, wordMap_singleton, mul_apply_eq_comp, ih]
      have hRword : C.wordMap w C.start ∈ R := by
        simpa only [C.linearModel_wordMap_apply, C.linearModel_start] using C.linearModel.word_state_mem_reachable w
      rw [hTrans _ hRword a]
      change _ = enc (wordMap C.letter (w ++ [a]) C.start)
      rw [wordMap_append, wordMap_singleton, mul_apply_eq_comp]
  have hTraceEnc (X : ComplexMatrix d) (hX : X ∈ R) : matrixTrace (enc X) = matrixTrace X := by
    rw [← matrixCongruence_trace J hJ (enc X)]
    exact congrArg matrixTrace (hSupport X hX)
  let C' : CPRealization p m := {
    start := enc C.start
    start_psd := by
      simpa only [enc, matrixCongruence_apply] using C.start_psd.mul_mul_conjTranspose_same J.conjTranspose
    start_trace := (hTraceEnc C.start hStart).trans C.start_trace
    letter := T
    letter_cp := fun a => (C.letter_cp a).compress J
    realizes := fun w => by
      rw [hWord]
      apply (hTraceEnc _ _).trans (C.realizes w)
      simpa only [C.linearModel_wordMap_apply, C.linearModel_start] using C.linearModel.word_state_mem_reachable w }
  have hReach : R' = C'.linearModel.reachable := by
    change Submodule.map encℝ (Submodule.span ℝ _) = Submodule.span ℝ _
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    have hState (w : List A) : C'.linearModel.wordMap w C'.linearModel.start =
        (encℝ ∘ fun w => C.linearModel.wordMap w C.linearModel.start) w := by
      simp only [CPRealization.linearModel_wordMap_apply, CPRealization.linearModel_start,
        Function.comp_apply]
      exact hWord w
    ext X
    constructor <;> rintro ⟨w, rfl⟩ <;> refine ⟨w, ?_⟩
    · exact hState w
    · exact (hState w).symm
  let D : QuotientDatum m V := {
    dim_pos := hm
    R := R'
    hermitian := fun X => C'.reachable_hermitian (hReach ▸ X.property)
    positive_span := by rw [hReach]; exact C'.reachable_span_positive
    q := q'
    surjective := by
      intro v
      obtain ⟨X, rfl⟩ := hqSurj v
      refine ⟨⟨enc X, hEnc X X.property⟩, ?_⟩
      exact congrArg q (Subtype.ext (hSupport X X.property))
    u := L.readout
    trace_eq := fun X =>
      (matrixCongruence_trace J hJ (X : ComplexMatrix m)).symm.trans (hqTrace (decode X))
    X₀ := ⟨enc X₀, hEnc X₀ X₀.property⟩
    μ₀ := μ
    μ₀_pos := hμ
    lower_bound := hLoewner }
  have hIntertwines (a : A) : D.Intertwines (C'.letter a) (continuousEnd (L.letter a)) := by
    have hR' (X : R') : T a X ∈ R' := by
      have hx : enc (dec X) = X := hEncDec X
      rw [← hx, hTrans _ (hDec X)]
      exact hEnc _ (C.linearModel.letter_mem_reachable a (hDec X))
    refine ⟨hR', fun X => ?_⟩
    have hcomm : decode ⟨T a X, hR' X⟩ =
        ⟨C.linearModel.letter a (decode X), C.linearModel.letter_mem_reachable a (decode X).property⟩ := by
      apply Subtype.ext
      have hx : enc (dec X) = X := hEncDec X
      change dec (T a (X : ComplexMatrix m)) = C.letter a (dec X)
      conv_lhs => rw [← hx, hTrans _ (hDec X)]
      exact hSupport _ (C.linearModel.letter_mem_reachable a (hDec X))
    change q (decode _) = L.letter a (q (decode X))
    rw [hcomm, hqLetter]
  obtain ⟨P, hMembers, hProjected⟩ := exists_intertwiningSemigroup_of_letters D C'.letter L
    C'.letter_cp hIntertwines
  refine ⟨⟨m, hmd, J, hJ, hSupport, ⟨X₀, X₀.property, hPD⟩,
    C', rfl, fun _ => rfl, D, rfl, hReach, ?_,
    hIntertwines, P, hMembers, hProjected⟩⟩
  intro w
  have hwR : C.wordMap w C.start ∈ R := by
    simpa only [C.linearModel_wordMap_apply, C.linearModel_start] using C.linearModel.word_state_mem_reachable w
  have hw : C'.wordMap w C'.start ∈ D.R := by
    change wordMap T w (enc C.start) ∈ R'
    rw [hWord]
    exact hEnc _ hwR
  refine ⟨hw, ?_⟩
  have hd : decode ⟨C'.wordMap w C'.start, hw⟩ =
      ⟨C.linearModel.wordMap w C.linearModel.start, C.linearModel.word_state_mem_reachable w⟩ := by
    apply Subtype.ext
    change dec (wordMap T w (enc C.start)) = C.linearModel.wordMap w C.linearModel.start
    rw [hWord, hSupport _ hwR, C.linearModel_wordMap_apply, C.linearModel_start]
  exact (congrArg q hd).trans (hqState w)

end FiniteMemory
