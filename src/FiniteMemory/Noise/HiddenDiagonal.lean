module

public import FiniteMemory.Noise.HiddenInterior
public import FiniteMemory.Noise.HiddenProper

@[expose] public section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

namespace FiniteMemory.Noise

open Chains AlbertSequential

variable {n : ℕ}

/-- Embed a real classical vector as a diagonal complex matrix. -/
def diagonalState (u : Fin n → ℝ) : ComplexMatrix n :=
  Matrix.diagonal (fun i => (u i : ℂ))

theorem diagonalState_psd (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (diagonalState u).PosSemidef :=
  Matrix.PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr
    ⟨by simpa only [Complex.ofReal_re] using hu i, Complex.ofReal_im (u i)⟩)

theorem diagonalState_trace (u : Fin n → ℝ) : matrixTrace (diagonalState u) = ∑ i, u i := by
  simp [matrixTrace, diagonalState, Matrix.trace, Complex.re_sum]

/-- The standard projective basis state. -/
def basisDensity (i : Fin n) : ComplexMatrix n :=
  Matrix.diagonal (fun j => if j = i then 1 else 0)

theorem basisDensity_psd (i : Fin n) : (basisDensity i).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro j
  change (0 : ℂ) ≤ (if j = i then 1 else 0)
  split <;> simp

private theorem trace_basisDensity_mul (i : Fin n) (X : ComplexMatrix n) :
    Matrix.trace (basisDensity i * X) = X i i := by
  simp [basisDensity, Matrix.trace, Matrix.diagonal_mul, Finset.sum_ite_eq']

/-- The measure-and-prepare CP letter with weights given by a nonnegative matrix. -/
noncomputable def diagonalTransition (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) : RectCPMap n n :=
  mixCP (fun ij : Fin n × Fin n =>
    RectCPMap.measurePrepare (basisDensity ij.1) (basisDensity_psd ij.1)
      (basisDensity ij.2) (basisDensity_psd ij.2))
    (fun ij => M ij.1 ij.2) (fun ij => hM ij.1 ij.2)

theorem diagonalTransition_apply (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (X : ComplexMatrix n) :
    diagonalTransition M hM X =
      Matrix.diagonal (fun i => ∑ j, (M i j : ℂ) * X j j) := by
  change (∑ ij : Fin n × Fin n, (M ij.1 ij.2 : ℂ) •
    (RectCPMap.measurePrepare (basisDensity ij.1) (basisDensity_psd ij.1)
      (basisDensity ij.2) (basisDensity_psd ij.2)).map) X = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  have hStep (ij : Fin n × Fin n) :
      (RectCPMap.measurePrepare (basisDensity ij.1) (basisDensity_psd ij.1)
        (basisDensity ij.2) (basisDensity_psd ij.2)).map X =
        X ij.2 ij.2 • basisDensity ij.1 := by
    rw [show (RectCPMap.measurePrepare (basisDensity ij.1) (basisDensity_psd ij.1)
        (basisDensity ij.2) (basisDensity_psd ij.2)).map X =
          RectCPMap.measurePrepare (basisDensity ij.1) (basisDensity_psd ij.1)
            (basisDensity ij.2) (basisDensity_psd ij.2) X from rfl,
      RectCPMap.measurePrepare_apply, trace_basisDensity_mul]
  simp_rw [hStep, smul_smul]
  rw [Fintype.sum_prod_type]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    simp only [Matrix.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [basisDensity]
    · intro k _ hk
      simp [basisDensity, Ne.symm hk]
    · simp
  · simp [Matrix.sum_apply, basisDensity, Matrix.diagonal_apply_ne _ hij]

theorem diagonalTransition_classical (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (u : Fin n → ℝ) :
    diagonalTransition M hM (diagonalState u) = diagonalState (M.mulVec u) := by
  rw [diagonalTransition_apply]
  unfold diagonalState
  congr 1
  funext i
  simp [Matrix.mulVec, dotProduct]

/-- The same stochastic matrices determine normalized diagonal CP letter maps. -/
theorem classicalFamily_diagonalCP {A V : Type*} [Fintype A] [AddCommGroup V] [Module ℝ V]
    {τ : V →ₗ[ℝ] ℝ} {H : A → Module.End ℝ V} {K : Set V}
    (C : ClassicalFamily τ H K) :
    ∃ U : A → MatrixMap C.size, (∀ a, IsCP (U a)) ∧
      (∀ a X, U a X = Matrix.diagonal (fun i => ∑ j, (C.letter a i j : ℂ) * X j j)) ∧
      ∀ (x : V), x ∈ K → ∀ p : WordLaw A,
        (∀ w, p w = τ (wordMap H w x)) →
          ∃ (P : CPRealization p C.size) (μ : Distribution (Fin C.size)),
            P.letter = U ∧ P.start = diagonalState μ.mass ∧ P.Normalized ∧
              ∀ w, (∑ i, (wordMap (fun a => (C.letter a).mulVecLin) w μ.mass) i) = p w := by
  let U (a : A) : MatrixMap C.size :=
    (diagonalTransition (C.letter a) (C.nonnegative a)).map.toContinuousLinearMap
  have hU (a : A) : IsCP (U a) :=
    (isRectCP_iff_rectAmplifiesPositive _).mp (diagonalTransition (C.letter a) (C.nonnegative a)).isCP
  have hDiag (a : A) (X : ComplexMatrix C.size) :
      U a X = Matrix.diagonal (fun i => ∑ j, (C.letter a i j : ℂ) * X j j) :=
    diagonalTransition_apply _ (C.nonnegative a) X
  have hIntertwine (a : A) (u : Fin C.size → ℝ) :
      U a (diagonalState u) = diagonalState ((C.letter a).mulVecLin u) :=
    diagonalTransition_classical _ (C.nonnegative a) u
  have hWord (w : List A) (u : Fin C.size → ℝ) :
      wordMap U w (diagonalState u) = diagonalState (wordMap (fun a => (C.letter a).mulVecLin) w u) := by
    induction w generalizing u with
    | nil => rfl
    | cons a w ih =>
      simp only [wordMap_cons, mul_apply_eq_comp, hIntertwine, ih]
  refine ⟨U, hU, hDiag, ?_⟩
  intro x hx p hp
  obtain ⟨μ, hμ⟩ := C.realizes x hx
  refine ⟨⟨diagonalState μ.mass, diagonalState_psd _ μ.nonnegative,
    (diagonalState_trace _).trans μ.sum_mass, U, hU, ?_⟩, μ, rfl, rfl, ?_, ?_⟩
  · intro w
    rw [hWord, diagonalState_trace, hμ, hp]
  · intro X _
    change matrixTrace ((∑ a, U a) X) = matrixTrace X
    have hTotal : (∑ a, Matrix.trace (U a X)) = Matrix.trace X := by
      simp only [hDiag, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
      have hSwap : (∑ a, ∑ i, ∑ j, (C.letter a i j : ℂ) * X j j) =
          ∑ j, ∑ a, ∑ i, (C.letter a i j : ℂ) * X j j := by
        calc
          _ = ∑ a, ∑ j, ∑ i, (C.letter a i j : ℂ) * X j j :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
      rw [hSwap]
      simp_rw [← Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      have hs : (∑ a, ∑ i, (C.letter a i j : ℂ)) = 1 := by exact_mod_cast C.normalized j
      rw [hs, one_mul]
    simp only [sum_apply, matrixTrace, Matrix.trace_sum, hTotal]
  · intro w
    rw [hμ, hp]

/-- A generating set of binary settings has one
normalized diagonal CP realization for all starts. -/
theorem hidden_generating_diagonalCP {m : ℕ}
    (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j)) (hgen : GeneratesAlbert p)
    (r π : Fin m → ℝ) (hr : ∀ j, 1 < r j) (hπ : ∀ j, 0 < π j)
    (hπsum : ∑ j, π j = 1) :
    ∃ C : ClassicalFamily Jordan.Native.nativeTrace (averagedBinaryLetter p r π)
        {ρ : Albert | IsDensity ρ},
      ∃ U : Bool → MatrixMap C.size, (∀ a, IsCP (U a)) ∧
        (∀ a X, U a X = Matrix.diagonal (fun i => ∑ j, (C.letter a i j : ℂ) * X j j)) ∧
        ∀ ρ (hρ : IsDensity ρ),
          ∃ (P : CPRealization (hiddenBinaryLaw p r π (fun j => (hπ j).le) ρ hρ) C.size)
            (μ : Distribution (Fin C.size)),
            P.letter = U ∧ P.start = diagonalState μ.mass ∧ P.Normalized ∧
              ∀ w, (∑ i, (wordMap (fun a => (C.letter a).mulVecLin) w μ.mass) i) =
                hiddenBinaryLaw p r π (fun j => (hπ j).le) ρ hρ w := by
  obtain ⟨C⟩ := hidden_generating_classical p hp hgen r π hr hπ hπsum
  obtain ⟨U, hU, hD, hR⟩ := classicalFamily_diagonalCP C
  exact ⟨C, U, hU, hD, fun ρ hρ => hR ρ hρ _ (fun _ => rfl)⟩

end FiniteMemory.Noise
