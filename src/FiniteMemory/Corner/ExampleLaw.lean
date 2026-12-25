/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.LeastRankExample
public import FiniteMemory.Corner.JointSemigroup
public import FiniteMemory.Corner.Realization

@[expose] public section

noncomputable section

namespace FiniteMemory.LeastRankExample

open Matrix Module
open scoped ComplexOrder Matrix.Norms.L2Operator

def start : State := ![1 / 2, 1 / 2]

def readout : Module.Dual ℝ State where
  toFun x := x 0 + x 1
  map_add' x y := by change x 0 + y 0 + (x 1 + y 1) = _; abel
  map_smul' c x := by change c * x 0 + c * x 1 = c * (x 0 + x 1); exact (mul_add _ _ _).symm

private theorem letter_nonnegative (b : Bool) {x : State} (hx : 0 ≤ x) : 0 ≤ letter b x := by
  intro i
  change 0 ≤ coefficients b i * x i
  apply mul_nonneg _ (hx i)
  cases b <;> fin_cases i <;> norm_num [coefficients]

private theorem word_nonnegative (w : List Bool) {x : State} (hx : 0 ≤ x) : 0 ≤ wordMap letter w x := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (letter_nonnegative a hx)

def law : WordLaw Bool where
  weight w := readout (wordMap letter w start)
  nonneg w := by
    have hstart : 0 ≤ start := by intro i; fin_cases i <;> norm_num [start]
    have h := word_nonnegative w hstart
    exact add_nonneg (h 0) (h 1)
  empty := by norm_num [readout, start]

def model : LinearModel law State := ⟨letter, start, readout, fun _ => rfl⟩

private theorem pair_combination (x : State) :
    x = ((8 / 3 : ℝ) * x 0 - (2 / 3 : ℝ) * x 1) • letter true start +
      ((8 / 3 : ℝ) * x 1 - (2 / 3 : ℝ) * x 0) • letter false start := by
  funext i
  fin_cases i <;> norm_num [letter, start, coefficients] <;> ring

private theorem readout_combination (f : Module.Dual ℝ State) :
    f = ((4 / 3 : ℝ) * f (Pi.single 0 1) - (1 / 3 : ℝ) * f (Pi.single 1 1)) • (readout.comp (letter true)) +
      ((4 / 3 : ℝ) * f (Pi.single 1 1) - (1 / 3 : ℝ) * f (Pi.single 0 1)) • (readout.comp (letter false)) := by
  apply LinearMap.ext
  intro x
  have h (i : Fin 2) : (x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 : State) i = x i := by
    fin_cases i <;> simp
  have hf : f x = x 0 * f (Pi.single 0 1) + x 1 * f (Pi.single 1 1) := by
    conv_lhs => rw [← funext h]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hf]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply]
  norm_num [readout, letter, coefficients]
  ring

theorem model_minimal : model.Minimal := by
  have u (b : Bool) : letter b start ∈ model.reachable := by
    apply Submodule.subset_span
    exact ⟨[b], by simp [model]⟩
  have v (b : Bool) : readout.comp (letter b) ∈ model.observable := by
    apply Submodule.subset_span
    exact ⟨[b], by simp [model]⟩
  constructor
  · apply top_unique
    intro x _
    rw [pair_combination x]
    exact model.reachable.add_mem (model.reachable.smul_mem _ (u true)) (model.reachable.smul_mem _ (u false))
  · apply top_unique
    intro f _
    rw [readout_combination f]
    exact model.observable.add_mem (model.observable.smul_mem _ (v true)) (model.observable.smul_mem _ (v false))

theorem law_normalized : law.Normalized := (model.normalized_iff model_minimal.1).mpr (by
  apply LinearMap.ext
  intro x
  simp only [Fintype.sum_bool, model]
  norm_num [letter, readout, coefficients]
  ring)

def physicalStart : Diagonal := Pi.single 2 1

theorem quotient_physicalStart : quotient physicalStart = start := by
  funext i
  fin_cases i <;> norm_num [quotient, physicalStart, start, Pi.single_apply]

theorem quotient_intertwines (b : Bool) (x : Diagonal) :
    quotient (diagonalLetter b x) = letter b (quotient x) := by
  funext i
  fin_cases i <;> simp [quotient, diagonalLetter]

theorem matrixTrace_embed (x : Diagonal) : matrixTrace (embedDiagonal x) = readout (quotient x) := by
  change matrixTrace (Matrix.diagonal (Complex.ofReal ∘ x)) = _
  norm_num [matrixTrace, Matrix.trace_diagonal, Fin.sum_univ_succ, readout, quotient]
  ring

theorem word_matrix_diagonal (w : List Bool) (x : Diagonal) :
    wordMap matrixLetter w (embedDiagonal x) = embedDiagonal (wordMap diagonalLetter w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change wordMap matrixLetter w (matrixLetter a (embedDiagonal x)) = _
    rw [matrixLetter_diagonal, ih]
    rfl

theorem word_quotient (w : List Bool) (x : Diagonal) :
    quotient (wordMap diagonalLetter w x) = wordMap letter w (quotient x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change quotient (wordMap diagonalLetter w (diagonalLetter a x)) = wordMap letter w (letter a (quotient x))
    rw [ih, quotient_intertwines]

def realization : CPRealization law 3 where
  start := embedDiagonal physicalStart
  start_psd := (embedDiagonal_pos_iff _).mpr (by intro i; fin_cases i <;> norm_num [physicalStart, Pi.single_apply])
  start_trace := by rw [matrixTrace_embed, quotient_physicalStart]; norm_num [readout, start]
  letter := matrixLetter
  letter_cp := matrixLetter_cp
  realizes w := by rw [word_matrix_diagonal, matrixTrace_embed, word_quotient, quotient_physicalStart]; rfl

theorem realization_normalized : realization.Normalized := by
  intro X _
  simp only [realization, Fintype.sum_bool, add_apply]
  exact congrArg Complex.re (by simpa only [add_comm] using sum_trace_eq X)

def diagonalSpace : Submodule ℝ (ComplexMatrix 3) := embedDiagonal.range

theorem reachable_eq_diagonalSpace :
    Submodule.span ℝ (Set.range fun w => wordMap realization.letter w realization.start) = diagonalSpace := by
  let R := Submodule.span ℝ (Set.range fun w => wordMap realization.letter w realization.start)
  have h₀ : realization.start ∈ R := Submodule.subset_span ⟨[], rfl⟩
  have h₁ (b : Bool) : embedDiagonal (diagonalLetter b physicalStart) ∈ R := by
    apply Submodule.subset_span
    refine ⟨[b], ?_⟩
    simpa only [realization, wordMap_singleton] using matrixLetter_diagonal b physicalStart
  change R = diagonalSpace
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact ⟨wordMap diagonalLetter w physicalStart, (word_matrix_diagonal w physicalStart).symm⟩
  · rintro _ ⟨x, rfl⟩
    have hd (b : Bool) : diagonalLetter b physicalStart = ![letter b start 0, letter b start 1, 0] := by
      change ![letter b (quotient physicalStart) 0, letter b (quotient physicalStart) 1, 0] = _
      rw [quotient_physicalStart]
    have he : x = x 2 • physicalStart +
        ((8 / 3 : ℝ) * x 0 - (2 / 3 : ℝ) * x 1) • diagonalLetter true physicalStart +
        ((8 / 3 : ℝ) * x 1 - (2 / 3 : ℝ) * x 0) • diagonalLetter false physicalStart := by
      rw [hd, hd]
      funext i
      fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
        norm_num [letter, coefficients, start, physicalStart, Pi.single_apply] <;> ring
    rw [he, map_add, map_add, map_smul, map_smul, map_smul]
    exact R.add_mem (R.add_mem (R.smul_mem _ h₀) (R.smul_mem _ (h₁ true))) (R.smul_mem _ (h₁ false))

theorem diagonalSpace_positive_span :
    Submodule.span ℝ {X : ComplexMatrix 3 | X ∈ diagonalSpace ∧ X.PosSemidef} = diagonalSpace := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    exact fun _ hx => hx.1
  rintro _ ⟨x, rfl⟩
  let y (i : Fin 3) := max (x i) 0
  let z (i : Fin 3) := max (-x i) 0
  have h (i : Fin 3) : (y - z) i = x i := by
    change max (x i) 0 - max (-x i) 0 = x i
    rcases le_or_gt 0 (x i) with hi | hi
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
    · rw [max_eq_right hi.le, max_eq_left (neg_nonneg.mpr hi.le), zero_sub, neg_neg]
  have hy : embedDiagonal y ∈ {X : ComplexMatrix 3 | X ∈ diagonalSpace ∧ X.PosSemidef} :=
    ⟨⟨y, rfl⟩, (embedDiagonal_pos_iff y).mpr (fun i => le_max_right _ _)⟩
  have hz : embedDiagonal z ∈ {X : ComplexMatrix 3 | X ∈ diagonalSpace ∧ X.PosSemidef} :=
    ⟨⟨z, rfl⟩, (embedDiagonal_pos_iff z).mpr (fun i => le_max_right _ _)⟩
  rw [← funext h, map_sub]
  exact Submodule.sub_mem _ (Submodule.subset_span hy) (Submodule.subset_span hz)

def datum : QuotientDatum 3 State where
  dim_pos := by decide
  R := diagonalSpace
  hermitian := by
    rintro ⟨X, x, rfl⟩
    change (Matrix.diagonal (Complex.ofReal ∘ x)).IsHermitian
    exact Matrix.isHermitian_diagonal_of_self_adjoint _ (by funext i; simp)
  positive_span := diagonalSpace_positive_span
  q := quotient.comp (getDiagonal.comp diagonalSpace.subtype)
  surjective := by
    intro x
    let y : Diagonal := ![x 0, x 1, 0]
    refine ⟨⟨embedDiagonal y, ⟨y, rfl⟩⟩, ?_⟩
    change quotient (getDiagonal (embedDiagonal y)) = x
    rw [getDiagonal_embed]
    funext i
    fin_cases i <;> simp [quotient, y]
  u := readout
  trace_eq := by
    rintro ⟨X, x, rfl⟩
    change matrixTrace (embedDiagonal x) = readout (quotient (getDiagonal (embedDiagonal x)))
    rw [getDiagonal_embed, matrixTrace_embed]
  X₀ := ⟨1, ⟨fun _ => 1, by ext i j; by_cases hij : i = j <;> simp [embedDiagonal, Matrix.one_apply, hij]⟩⟩
  μ₀ := 1
  μ₀_pos := by norm_num
  lower_bound := by
    change ((1 : ComplexMatrix 3) - (↑(1 : ℝ) : ℂ) • 1).PosSemidef
    simpa only [Complex.ofReal_one, one_smul, sub_self] using (Matrix.PosSemidef.zero : (0 : ComplexMatrix 3).PosSemidef)

theorem datum_respects_letters (b : Bool) : datum.Intertwines (matrixLetter b) (continuousEnd (model.letter b)) := by
  have hT : datum.Preserves (matrixLetter b) := by
    rintro ⟨X, x, rfl⟩
    exact ⟨diagonalLetter b x, (matrixLetter_diagonal b x).symm⟩
  refine ⟨hT, ?_⟩
  rintro ⟨X, x, rfl⟩
  change quotient (getDiagonal (matrixLetter b (embedDiagonal x))) =
    letter b (quotient (getDiagonal (embedDiagonal x)))
  rw [matrixLetter_diagonal, getDiagonal_embed, getDiagonal_embed, quotient_intertwines]

theorem identity_not_lift :
    ¬ ∃ F : ComplexMatrix 3 ≃ₗ[ℂ] ComplexMatrix 3,
      IsCP F.toLinearMap.toContinuousLinearMap ∧ IsCP F.symm.toLinearMap.toContinuousLinearMap ∧
      datum.Intertwines F.toLinearMap.toContinuousLinearMap (continuousEnd (letter true)) ∧
      datum.Preserves F.symm.toLinearMap.toContinuousLinearMap := by
  rintro ⟨F, hF, hFi, ⟨hR, hq⟩, hRi⟩
  have hRp (x : Diagonal) : ∃ y, F (embedDiagonal x) = embedDiagonal y := by
    obtain ⟨y, hy⟩ := hR ⟨embedDiagonal x, ⟨x, rfl⟩⟩
    exact ⟨y, hy.symm⟩
  have hRip (x : Diagonal) : ∃ y, F.symm (embedDiagonal x) = embedDiagonal y := by
    obtain ⟨y, hy⟩ := hRi ⟨embedDiagonal x, ⟨x, rfl⟩⟩
    exact ⟨y, hy.symm⟩
  apply no_matrix_lift F (fun _ h => hF.pos h) (fun _ h => hFi.pos h) hRp hRip
  intro x
  have h := hq ⟨embedDiagonal x, ⟨x, rfl⟩⟩
  change quotient (getDiagonal (F (embedDiagonal x))) = letter true (quotient (getDiagonal (embedDiagonal x))) at h
  simpa only [getDiagonal_embed] using h

theorem identity_corner_rank : endomorphismRank (1 : MatrixMap 3) = 9 := by
  have h : (1 : MatrixMap 3).toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr fun X => ⟨X, rfl⟩
  rw [endomorphismRank, h, finrank_top]
  change finrank ℂ (Matrix (Fin 3) (Fin 3) ℂ) = 9
  rw [Module.finrank_matrix]
  simp

/-- The intertwining semigroup contains the rank-two idempotent and the rank-nine identity.
The plus letter is a projected unit,
and `identity_not_lift` excludes its reversible lift on
the rank-nine identity. -/
theorem example_intertwiningSemigroup :
    ∃ P : IntertwiningSemigroup datum,
      P.members = (rescaledJointWords realization.letter model).topologicalClosure ∧
      P.projected = model.closedWordSemigroup ∧
      (∃ g ∈ P.units, g.val = letter true) ∧ matrixIdempotent ∈ P.fiber ∧
      (1 : MatrixMap 3) ∈ P.fiber ∧ ∀ T ∈ P.fiber, endomorphismRank matrixIdempotent ≤ endomorphismRank T := by
  obtain ⟨P, hP, hproj⟩ := exists_intertwiningSemigroup_of_letters datum matrixLetter model matrixLetter_cp
    datum_respects_letters
  have hword : model.wordMap [false, true] = (4 / 25 : ℝ) • (1 : End ℝ State) := by
    simpa only [wordMap_cons, wordMap_nil, one_mul, model] using scalar_word
  refine ⟨P, hP, hproj, ?_, ?_, P.fiber.one_mem, ?_⟩
  · obtain ⟨g, hg, h⟩ := model.letter_mem_wordUnits_of_scalar_word (a := true) (r := 1)
      (by simp) (by norm_num) zero_lt_one hword
    refine ⟨g, ?_, ?_⟩
    · change g ∈ P.projected.units
      rw [hproj]
      exact hg
    · simpa only [one_smul, model] using h
  · change (matrixIdempotent, 1) ∈ P.members
    rw [hP]
    apply Submonoid.le_topologicalClosure
    refine ⟨25 / 4, [false, true], by norm_num, ?_⟩
    apply Prod.ext
    · simp only [wordMap_cons, wordMap_nil, one_mul, matrixIdempotent]
    · apply ContinuousLinearMap.ext
      intro x
      change x = (25 / 4 : ℝ) • model.wordMap [false, true] x
      rw [hword, LinearMap.smul_apply, one_apply_eq_self, smul_smul]
      norm_num
  · intro T hT
    rw [matrixIdempotent_rank]
    apply rank_lower_of_quotient T
    obtain ⟨hR, hq⟩ := P.intertwines (g := 1) hT
    intro x
    obtain ⟨y, hy⟩ := hR ⟨embedDiagonal x, ⟨x, rfl⟩⟩
    refine ⟨y, hy.symm, ?_⟩
    have h := hq ⟨embedDiagonal x, ⟨x, rfl⟩⟩
    change quotient (getDiagonal (T (embedDiagonal x))) = quotient (getDiagonal (embedDiagonal x)) at h
    rwa [← hy, getDiagonal_embed, getDiagonal_embed] at h

end FiniteMemory.LeastRankExample
