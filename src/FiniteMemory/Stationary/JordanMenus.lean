/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.JordanGauge

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open AlbertSequential Module Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E) {M : Type*} [Fintype M] {O : M → Type*} [∀ m, Fintype (O m)]

theorem tracial_start_mem_states (hJ : J.IsSimple) : (J.rank : ℝ)⁻¹ • J.unit ∈ J.states := by
  have hr : 0 < (J.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_simple hJ)
  refine ⟨J.product.nonnegative_smul_mem_squareCone _ J.product.unit_mem_squareCone _
    (inv_pos.mpr hr).le, ?_⟩
  rw [map_smul, smul_eq_mul, J.trace_unit, inv_mul_cancel₀ hr.ne']

/-- Each setting has square-summing outcome elements. Each letter records the setting label and
one outcome, with the chosen strictly positive setting probabilities. -/
structure JordanMenu (O : M → Type*) [∀ m, Fintype (O m)] where
  outcome : (m : M) → O m → E
  weight : M → ℝ
  weight_pos : ∀ m, 0 < weight m
  sum_weight : ∑ m, weight m = 1
  complete : ∀ m, (∑ o, J.product.product (outcome m o) (outcome m o)) = J.unit

namespace JordanMenu

variable {J} (F : J.JordanMenu O)

def letter (a : Sigma O) : End ℝ E := F.weight a.1 • J.product.quadraticRepresentation (F.outcome a.1 a.2)

theorem letter_maps_cone (a : Sigma O) {x : E} (h : x ∈ J.cone) : F.letter a x ∈ J.cone :=
  J.product.nonnegative_smul_mem_squareCone _ (J.quadratic_mem_cone _ h) _ (F.weight_pos _).le

theorem word_maps_cone (w : List (Sigma O)) {x : E} (h : x ∈ J.cone) : wordMap F.letter w x ∈ J.cone := by
  induction w generalizing x with
  | nil => exact h
  | cons a w ih => exact ih (F.letter_maps_cone a h)

def law (ω : E) (hω : ω ∈ J.states) : WordLaw (Sigma O) where
  weight w := J.trace (wordMap F.letter w ω)
  nonneg w := J.trace_nonnegative_of_cone (F.word_maps_cone w hω.1)
  empty := hω.2

variable {d : ℕ} (ι : FaithfulHermitianJordanEmbedding J.product d)

def matrixLetter (a : Sigma O) : MatrixMap d :=
  F.weight a.1 • matrixCongruence (ι.map (F.outcome a.1 a.2))

theorem matrixLetter_cp (a : Sigma O) : IsCP (F.matrixLetter ι a) :=
  (show IsCP (matrixCongruence (ι.map (F.outcome a.1 a.2))) from matrixCongruence_amplifiesPositive _).smul
    (F.weight_pos _).le

theorem matrix_squares_sum (m : M) :
    (∑ o, ι.map (F.outcome m o) * ι.map (F.outcome m o)) = (1 : ComplexMatrix d) := by
  simp only [← ι.map_square, ← map_sum, F.complete, ι.unit]

/-- One CP realization works for every normalized positive start. At the maximally mixed
state its start is the normalized identity and remains fixed under the total update. -/
theorem exists_cpRealization_of_menu (hJ : J.IsSimple) (ω : E) (hω : ω ∈ J.states) :
    ∃ C : CPRealization (F.law ω hω) d,
      C.start = ((J.rank : ℝ) / d) • ι.map ω ∧ C.letter = F.matrixLetter ι ∧ C.Normalized ∧
      (ω = (J.rank : ℝ)⁻¹ • J.unit → C.start = (d : ℝ)⁻¹ • 1 ∧ C.Stationary) := by
  let c : ℝ := (J.rank : ℝ) / d
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (embedding_dim_pos ι hJ)
  have hr : (0 : ℝ) < J.rank := Nat.cast_pos.mpr (rank_pos_of_simple hJ)
  have hc : 0 < c := div_pos hr hd
  let lift : E →ₗ[ℝ] ComplexMatrix d := c • ι.map
  have hTrace (x : E) : matrixTrace (lift x) = J.trace x := by
    change matrixTraceLinear d (c • ι.map x) = _
    rw [map_smul, matrixTraceLinear_apply, smul_eq_mul, embedding_trace ι hJ]
    dsimp only [c]
    field_simp
  have hCov (a : Sigma O) (x : E) : F.matrixLetter ι a (lift x) = lift (F.letter a x) := by
    let A := ι.map (F.outcome a.1 a.2)
    change F.weight a.1 • matrixCongruence A (c • ι.map x) =
      c • ι.map (F.weight a.1 • J.product.quadraticRepresentation (F.outcome a.1 a.2) x)
    have h : matrixCongruence A (c • ι.map x) = c • matrixCongruence A (ι.map x) :=
      ((matrixCongruence A).toLinearMap.restrictScalars ℝ).map_smul c _
    rw [h, map_smul, smul_comm (F.weight a.1) c, matrixCongruence_apply]
    rw [show A.conjTranspose = A from ι.hermitian _, ι.map_quadratic]
  have hWord (w : List (Sigma O)) (x : E) :
      wordMap (F.matrixLetter ι) w (lift x) = lift (wordMap F.letter w x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      change wordMap (F.matrixLetter ι) w (F.matrixLetter ι a (lift x)) = lift (wordMap F.letter w (F.letter a x))
      rw [hCov, ih]
  let C : CPRealization (F.law ω hω) d := {
    start := lift ω
    start_psd := (embedding_posSemidef ι hω.1).smul hc.le
    start_trace := (hTrace ω).trans hω.2
    letter := F.matrixLetter ι
    letter_cp := F.matrixLetter_cp ι
    realizes := fun w => (congrArg matrixTrace (hWord w ω)).trans (hTrace _) }
  have hsum : (∑ a : Sigma O, F.weight a.1 • (ι.map (F.outcome a.1 a.2) * ι.map (F.outcome a.1 a.2))) =
      (1 : ComplexMatrix d) := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.smul_sum, F.matrix_squares_sum ι, ← Finset.sum_smul, F.sum_weight, one_smul]
  have hNormal : C.Normalized := by
    intro X _
    have htr (a : Sigma O) : matrixTraceLinear d (F.matrixLetter ι a X) =
        matrixTraceLinear d ((F.weight a.1 • (ι.map (F.outcome a.1 a.2) * ι.map (F.outcome a.1 a.2))) * X) := by
      let A := ι.map (F.outcome a.1 a.2)
      change matrixTraceLinear d (F.weight a.1 • matrixCongruence A X) = matrixTraceLinear d ((F.weight a.1 • (A * A)) * X)
      rw [Matrix.smul_mul, map_smul, map_smul, matrixTraceLinear_apply, matrixTraceLinear_apply]
      congr 1
      rw [matrixCongruence_apply, show A.conjTranspose = A from ι.hermitian _, matrixTrace, matrixTrace,
        Matrix.trace_mul_comm (A * X), ← Matrix.mul_assoc]
    change matrixTraceLinear d ((∑ a, F.matrixLetter ι a) X) = matrixTraceLinear d X
    rw [sum_apply, map_sum]
    simp only [htr, ← map_sum, ← Finset.sum_mul, hsum, Matrix.one_mul]
  refine ⟨C, rfl, rfl, hNormal, ?_⟩
  intro h
  have hCstart : C.start = (d : ℝ)⁻¹ • (1 : ComplexMatrix d) := by
    change c • ι.map ω = (d : ℝ)⁻¹ • (1 : ComplexMatrix d)
    rw [h, map_smul, ι.unit, smul_smul]
    congr 1
    dsimp only [c]
    field_simp
  refine ⟨hCstart, ?_⟩
  change (∑ a, F.matrixLetter ι a C.start) = C.start
  rw [hCstart]
  have happly (a : Sigma O) : F.matrixLetter ι a ((d : ℝ)⁻¹ • (1 : ComplexMatrix d)) =
      (d : ℝ)⁻¹ • (F.weight a.1 • (ι.map (F.outcome a.1 a.2) * ι.map (F.outcome a.1 a.2))) := by
    change F.weight a.1 • matrixCongruence _ ((d : ℝ)⁻¹ • (1 : ComplexMatrix d)) = _
    simp only [matrixCongruence_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      show ∀ x, (ι.map x).conjTranspose = ι.map x from ι.hermitian]
    exact smul_comm _ _ _
  simp only [happly, ← Finset.smul_sum, hsum]

theorem exists_tracial_cpRealization_of_menu (hJ : J.IsSimple) :
    ∃ C : CPRealization (F.law ((J.rank : ℝ)⁻¹ • J.unit) (J.tracial_start_mem_states hJ)) d,
      C.start = (d : ℝ)⁻¹ • 1 ∧ C.letter = F.matrixLetter ι ∧ C.Normalized ∧ C.Stationary := by
  obtain ⟨C, _, he, hn, ht⟩ := F.exists_cpRealization_of_menu ι hJ _ (J.tracial_start_mem_states hJ)
  obtain ⟨hs, hs'⟩ := ht rfl
  exact ⟨C, hs, he, hn, hs'⟩

end JordanMenu
end FiniteMemory.Jordan.EuclideanJordanData
