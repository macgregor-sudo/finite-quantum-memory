module

public import FiniteMemory.Noise.HiddenBinary
public import FiniteMemory.Albert.SubalgebraInstrument

@[expose] public section

open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace FiniteMemory.Noise

open Chains AlbertSequential AlbertSequential.NativeAnalysis

variable {B : NativeJordanSubalgebra} {d : ℕ}

/-- CP maps remain CP under a finite sum, including the empty sum. -/
theorem matrixMap_isCP_sum {I : Type*} (s : Finset I) (T : I → MatrixMap d)
    (hT : ∀ i, IsCP (T i)) : IsCP (∑ i ∈ s, T i) := by
  let R (i : I) : RectCPMap d d := ⟨(T i).toLinearMap,
    (isRectCP_iff_rectAmplifiesPositive _).mpr (hT i)⟩
  have h := (isRectCP_iff_rectAmplifiesPositive _).mp (isRectCP_sum s R)
  change RectAmplifiesPositive (∑ i ∈ s, T i).toLinearMap
  suffices he : (∑ i ∈ s, T i).toLinearMap = ∑ i ∈ s, (R i).map by rw [he]; exact h
  ext X i j
  simp only [ContinuousLinearMap.coe_coe, LinearMap.sum_apply, sum_apply, R]

/-- Fixed-size normalized CP realization of the binary process with unrecorded
settings in a supplied unital Hermitian subalgebra. -/
theorem hidden_with_embedding (ι : SuppliedHermitianEmbedding B d)
    {m : ℕ} (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j)) (hB : ∀ j, p j ∈ B.carrier)
    (r π : Fin m → ℝ) (hr : ∀ j, 1 < r j) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) :
    ∃ U : Bool → MatrixMap d, (∀ o, IsCP (U o)) ∧
      ∀ ρ (hρ : IsDensity ρ), ∃ C : CPRealization (hiddenBinaryLaw p r π (fun j => (hπ j).le) ρ hρ) d,
        C.letter = U ∧ C.start = Albert.subalgebraDensity ι ρ ∧ C.Normalized := by
  let c (j : Fin m) (o : Bool) : B.carrier :=
    ⟨Albert.binaryOutcomeElement (r j) (p j) o,
      Albert.outcome_in_subalgebra B (.binary (p j) (hp j) (r j) (hr j)) o (hB j)⟩
  let T (j : Fin m) (o : Bool) : MatrixMap d := matrixCongruence (ι.map (c j o))
  let U (o : Bool) : MatrixMap d := ∑ j, π j • T j o
  have hT (j : Fin m) (o : Bool) : IsCP (T j o) := matrixCongruence_amplifiesPositive _
  have hU (o : Bool) : IsCP (U o) :=
    matrixMap_isCP_sum Finset.univ (fun j => π j • T j o) (fun j => (hT j o).smul (hπ j).le)
  have hstep (o : Bool) (x : Albert) :
      Albert.subalgebraDensity ι (averagedBinaryLetter p r π o x) =
        U o (Albert.subalgebraDensity ι x) := by
    simp only [averagedBinaryLetter, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, U,
      sum_apply, smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact Albert.subalgebraDensity_quadratic ι (c j o) x
  have hmap (w : List Bool) (x : Albert) :
      Albert.subalgebraDensity ι (wordMap (averagedBinaryLetter p r π) w x) =
        wordMap U w (Albert.subalgebraDensity ι x) := by
    induction w generalizing x with
    | nil => rfl
    | cons o w ih =>
      simp only [wordMap_cons, mul_apply_eq_comp]
      rw [ih, hstep]
  have htrace (j : Fin m) (X : ComplexMatrix d) :
      ∑ o, matrixTrace (T j o X) = matrixTrace X := by
    have hsq : ι.map (c j true) * ι.map (c j true) +
        ι.map (c j false) * ι.map (c j false) = 1 := by
      have hcalc (o : Bool) : ι.map (B.restrictedProduct.product (c j o) (c j o)) =
          ι.map (c j o) * ι.map (c j o) := ι.faithfulEmbedding.map_square _
      rw [← hcalc true, ← hcalc false, ← map_add, ← ι.unit]
      congr 1
      apply Subtype.ext
      exact Albert.binaryOutcome_square_sum (r j) (p j) (hp j)
    have ht (o : Bool) :
        (T j o X).trace = ((ι.map (c j o) * ι.map (c j o)) * X).trace := by
      dsimp only [T]
      rw [matrixCongruence_apply, ι.hermitian,
        Matrix.trace_mul_comm (ι.map (c j o) * X), ← Matrix.mul_assoc]
    simp only [Fintype.sum_bool, matrixTrace, ht, ← Complex.add_re, ← Matrix.trace_add,
      ← add_mul, hsq, one_mul]
  refine ⟨U, hU, ?_⟩
  intro ρ hρ
  obtain ⟨hpos, _⟩ := Albert.subalgebraDensity_isDensity ι ρ hρ
  refine ⟨⟨Albert.subalgebraDensity ι ρ, hpos, (Albert.subalgebraDensity_trace ι ρ).trans hρ.2,
    U, hU, ?_⟩, rfl, rfl, ?_⟩
  · intro w
    change matrixTrace (wordMap U w (Albert.subalgebraDensity ι ρ)) =
      Jordan.Native.nativeTrace (wordMap (averagedBinaryLetter p r π) w ρ)
    rw [← hmap, Albert.subalgebraDensity_trace, Jordan.Native.nativeTrace_apply]
  · intro X _
    change matrixTraceLinear d ((∑ o, U o) X) = _
    simp only [sum_apply, U, smul_apply,
      map_sum, map_smul, matrixTraceLinear_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, htrace, ← Finset.sum_mul, hπsum, one_mul]

/-- The dimension is chosen from the proper subalgebra before the settings and start. -/
theorem hidden_proper_fixed_size (B : NativeJordanSubalgebra) (hproper : B ≠ ⊤) :
    ∃ d : ℕ, 0 < d ∧ ∀ {m : ℕ} (p : Fin m → Albert) (_hp : ∀ j, IsAtom (p j))
      (_hB : ∀ j, p j ∈ B.carrier)
      (r π : Fin m → ℝ) (_hr : ∀ j, 1 < r j) (hπ : ∀ j, 0 < π j) (_hπsum : ∑ j, π j = 1),
      ∃ U : Bool → MatrixMap d, (∀ o, IsCP (U o)) ∧
        ∀ ρ (hρ : IsDensity ρ), ∃ C : CPRealization (hiddenBinaryLaw p r π (fun j => (hπ j).le) ρ hρ) d,
          C.letter = U ∧ C.Normalized := by
  obtain ⟨d, hd, ⟨ι⟩⟩ := (proper_iff_special B).mp hproper
  refine ⟨d, hd, ?_⟩
  intro m p hp hB r π hr hπ hπsum
  obtain ⟨U, hU, h⟩ := hidden_with_embedding ι p hp hB r π hr hπ hπsum
  refine ⟨U, hU, ?_⟩
  intro ρ hρ
  obtain ⟨C, hC, _, hN⟩ := h ρ hρ
  exact ⟨C, hC, hN⟩

end FiniteMemory.Noise
