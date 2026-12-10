/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.MatrixCompression

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator
open Matrix

variable {d : ℕ}

theorem mulVec_eq_zero_of_pos_bound {ι : Type*} [Fintype ι]
    {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef)
    (hXY : (Y - X).PosSemidef) {v : ι → ℂ} (hY : Y *ᵥ v = 0) : X *ᵥ v = 0 := by
  have h := hXY.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, hY, zero_sub, dotProduct_neg, neg_nonneg] at h
  exact hX.dotProduct_mulVec_zero_iff.mp (le_antisymm h (hX.dotProduct_mulVec_nonneg v))

/-- Positive semidefinite matrices spanning `R` admit one positive semidefinite matrix in
`R` whose kernel is the common kernel of all matrices in `R`. -/
theorem exists_positive_commonKernel (R : Submodule ℝ (ComplexMatrix d))
    (hR : Submodule.span ℝ {X : ComplexMatrix d | X ∈ R ∧ X.PosSemidef} = R) :
    ∃ X₀ ∈ R, X₀.PosSemidef ∧ ∀ v, X₀ *ᵥ v = 0 → ∀ X ∈ R, X *ᵥ v = 0 := by
  classical
  obtain ⟨F, hF, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ
    {X : ComplexMatrix d | X ∈ R ∧ X.PosSemidef}
  rw [hR] at hspan
  let X₀ := ∑ X ∈ F, X
  have hX : X₀ ∈ R := R.sum_mem fun X hX => (hF hX).1
  have hPSD : X₀.PosSemidef := Matrix.posSemidef_sum F (fun X hX => (hF hX).2)
  refine ⟨X₀, hX, hPSD, fun v hv => ?_⟩
  let K : Submodule ℝ (ComplexMatrix d) :=
    { carrier := {X | X *ᵥ v = 0}
      zero_mem' := zero_mulVec _
      add_mem' := fun hX hY => by rw [Set.mem_ofPred_eq, add_mulVec, hX, hY, add_zero]
      smul_mem' := fun c X hX => by rw [Set.mem_ofPred_eq, smul_mulVec, hX, smul_zero] }
  have hK : R ≤ K := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    intro X hX
    have h0 : (X₀ - X).PosSemidef := by
      have he : X₀ - X = ∑ Y ∈ F.erase X, Y := by
        exact sub_eq_of_eq_add (Finset.sum_erase_add F id hX).symm
      rw [he]
      exact Matrix.posSemidef_sum _ (fun Y hY => (hF (Finset.mem_of_mem_erase hY)).2)
    exact mulVec_eq_zero_of_pos_bound (hF hX).2 h0 hv
  exact fun X hX => hK hX

def coordinateIsometry {m : ℕ} (f : Fin m ↪ Fin d) : Matrix (Fin d) (Fin m) ℂ :=
  fun i j => if f j = i then 1 else 0

theorem coordinateIsometry_mul {m : ℕ} (f : Fin m ↪ Fin d) :
    (coordinateIsometry f).conjTranspose * coordinateIsometry f = 1 := by
  ext i j
  simp [coordinateIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    apply_ite, f.injective.eq_iff, eq_comm]

private theorem coordinateIsometry_submatrix {m : ℕ} (f : Fin m ↪ Fin d) (X : ComplexMatrix d) :
    matrixCongruence (coordinateIsometry f).conjTranspose X = X.submatrix f f := by
  ext i j
  simp [matrixCongruence_apply, coordinateIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
    apply_ite, ite_mul, eq_comm]

private theorem coordinateIsometry_proj {m : ℕ} (f : Fin m ↪ Fin d) :
    coordinateIsometry f * (coordinateIsometry f).conjTranspose =
      Matrix.diagonal (fun i => if i ∈ Set.range f then 1 else 0) := by
  classical
  ext i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hi
    simp [coordinateIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      apply_ite, f.injective.eq_iff, eq_comm]
    have hsum : (∑ x : Fin m, if j = f x then if k = x then (1 : ℂ) else 0 else 0) =
        if j = f k then 1 else 0 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hx
        simp [Ne.symm hx]
      · intro hx
        exact (hx (Finset.mem_univ _)).elim
    rw [hsum]
    split <;> rfl
  · have h (k : Fin m) : f k ≠ i := fun hk => hi ⟨k, hk⟩
    simp [coordinateIsometry, Matrix.mul_apply, Matrix.diagonal_apply, h]

private theorem reconstruct_on_coordinates {m : ℕ} (f : Fin m ↪ Fin d) (X : ComplexMatrix d)
    (hz : ∀ j ∉ Set.range f, ∀ i, X i j = 0) (h : ∀ i ∉ Set.range f, ∀ j, X i j = 0) :
    matrixCongruence (coordinateIsometry f) (matrixCongruence (coordinateIsometry f).conjTranspose X) = X := by
  classical
  let E := coordinateIsometry f
  calc
    _ = (E * E.conjTranspose) * X * (E * E.conjTranspose) := by
      simp only [E, matrixCongruence_apply, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = X := by
      change (coordinateIsometry f * (coordinateIsometry f).conjTranspose) * X * _ = X
      rw [coordinateIsometry_proj]
      ext i j
      by_cases hi : i ∈ Set.range f <;> by_cases hj : j ∈ Set.range f
      all_goals simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj, ite_true, ite_false,
        one_mul, zero_mul, mul_one, mul_zero]
      · exact (hz j hj i).symm
      · exact (h i hi j).symm
      · exact (h i hi j).symm

/-- Every matrix in an adjoint-closed space with the specified common kernel is supported
on the positive spectral subspace of `X₀`. -/
theorem exists_faithful_support_of_commonKernel (R : Submodule ℝ (ComplexMatrix d))
    {X₀ : ComplexMatrix d} (hX₀ : X₀.PosSemidef) (hXne : X₀ ≠ 0)
    (hStar : ∀ X ∈ R, X.conjTranspose ∈ R)
    (hKernel : ∀ (v : Fin d → ℂ), X₀ *ᵥ v = 0 → ∀ X ∈ R, X *ᵥ v = 0) :
    ∃ (m : ℕ) (J : Matrix (Fin d) (Fin m) ℂ) (μ : ℝ),
      0 < m ∧ m ≤ d ∧ J.conjTranspose * J = 1 ∧ 0 < μ ∧
      ((matrixCongruence J.conjTranspose X₀) - (μ : ℂ) • (1 : ComplexMatrix m)).PosSemidef ∧
      ∀ X ∈ R, matrixCongruence J (matrixCongruence J.conjTranspose X) = X := by
  classical
  let H := hX₀.isHermitian
  let U : ComplexMatrix d := H.eigenvectorUnitary
  have hU₁ : U.conjTranspose * U = 1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
  have hU₂ : U * U.conjTranspose = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  let I := {i : Fin d // 0 < H.eigenvalues i}
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let f : Fin m ↪ Fin d := e.toEmbedding.trans (Function.Embedding.subtype _)
  let E := coordinateIsometry f
  let J := U * E
  have hmem : ∀ i : Fin d, i ∈ Set.range f ↔ 0 < H.eigenvalues i := by
    intro i
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).property
    · intro hi
      exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
  have hSome : ∃ i, 0 < H.eigenvalues i := by
    by_contra! h
    apply hXne
    apply H.eigenvalues_eq_zero_iff.mp
    funext i
    exact le_antisymm (h i) (hX₀.eigenvalues_nonneg i)
  obtain ⟨i, hi⟩ := hSome
  have hM : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  have hMd : m ≤ d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  have hJ : J.conjTranspose * J = 1 := by
    simp only [J, Matrix.conjTranspose_mul]
    calc
      E.conjTranspose * U.conjTranspose * (U * E) =
          E.conjTranspose * (U.conjTranspose * U) * E := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU₁, Matrix.mul_one, coordinateIsometry_mul]
  have hCompress (X : ComplexMatrix d) : matrixCongruence J.conjTranspose X =
      matrixCongruence E.conjTranspose (matrixCongruence U.conjTranspose X) := by
    simp only [J, matrixCongruence_apply, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hEmbed (X : ComplexMatrix m) : matrixCongruence J X =
      matrixCongruence U (matrixCongruence E X) := by
    simp only [J, matrixCongruence_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hDiag : matrixCongruence U.conjTranspose X₀ = Matrix.diagonal (RCLike.ofReal ∘ H.eigenvalues) := by
    have hs : X₀ = matrixCongruence U (Matrix.diagonal (RCLike.ofReal ∘ H.eigenvalues)) := by
      simpa only [Unitary.conjStarAlgAut_apply, U, matrixCongruence_apply, Matrix.star_eq_conjTranspose]
        using H.spectral_theorem
    exact congrArg (matrixCongruence U.conjTranspose) hs |>.trans
      (matrixCongruence_left_inverse U hU₁ _)
  have hEigPos (j : Fin m) : 0 < H.eigenvalues (f j) := (hmem (f j)).mp ⟨j, rfl⟩
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun j : Fin m => H.eigenvalues (f j))
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let μ := H.eigenvalues (f j)
  refine ⟨m, J, μ, hM, hMd, hJ, hEigPos j, ?_, ?_⟩
  · rw [hCompress, hDiag, coordinateIsometry_submatrix, Matrix.submatrix_diagonal _ _ f.injective]
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro k
    change (0 : ℂ) ≤ (H.eigenvalues (f k) : ℂ) - ((μ : ℂ) * 1)
    rw [mul_one, ← Complex.ofReal_sub]
    exact RCLike.nonneg_iff.mpr ⟨sub_nonneg.mpr (hmin k (Finset.mem_univ k)),
      Complex.ofReal_im (H.eigenvalues (f k) - μ)⟩
  · intro X hXR
    let Y := matrixCongruence U.conjTranspose X
    have hZero (X : ComplexMatrix d) (hXR : X ∈ R) (k : Fin d) (hk : k ∉ Set.range f) (l : Fin d) :
        matrixCongruence U.conjTranspose X l k = 0 := by
      have hEigZero : H.eigenvalues k = 0 :=
        le_antisymm (le_of_not_gt fun hp => hk ((hmem k).mpr hp)) (hX₀.eigenvalues_nonneg k)
      have hker : X *ᵥ ⇑(H.eigenvectorBasis k) = 0 :=
        hKernel _ (by rw [H.mulVec_eigenvectorBasis, hEigZero, zero_smul]) X hXR
      have hy : matrixCongruence U.conjTranspose X *ᵥ Pi.single k 1 = 0 := by
        simp only [matrixCongruence_apply, Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec]
        rw [Matrix.mulVec_single_one, show U.col k = ⇑(H.eigenvectorBasis k) from H.eigenvectorUnitary_col_eq k,
          hker, Matrix.mulVec_zero]
      rw [Matrix.mulVec_single_one] at hy
      exact congrFun hy l
    have hYrow (k : Fin d) (hk : k ∉ Set.range f) (l : Fin d) : Y k l = 0 := by
      have hz := hZero X.conjTranspose (hStar X hXR) k hk l
      have he : matrixCongruence U.conjTranspose X.conjTranspose = Y.conjTranspose := by
        simp only [Y, matrixCongruence_apply, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [he, Matrix.conjTranspose_apply] at hz
      exact star_eq_zero.mp hz
    rw [hCompress, hEmbed, reconstruct_on_coordinates f Y (hZero X hXR) hYrow]
    simpa only [Matrix.conjTranspose_conjTranspose, Y] using
      matrixCongruence_left_inverse U.conjTranspose (by
        simpa only [Matrix.conjTranspose_conjTranspose] using hU₂) X

/-- A positive-spanning nonzero Hermitian subspace fits inside an isometric matrix corner.
On that corner one of its positive representatives is uniformly positive definite. -/
theorem exists_faithful_support (R : Submodule ℝ (ComplexMatrix d))
    (hSpan : Submodule.span ℝ {X : ComplexMatrix d | X ∈ R ∧ X.PosSemidef} = R)
    (hHerm : ∀ X ∈ R, X.IsHermitian) (hNonzero : ∃ X ∈ R, X ≠ 0) :
    ∃ (m : ℕ) (J : Matrix (Fin d) (Fin m) ℂ) (X₀ : R) (μ : ℝ),
      0 < m ∧ m ≤ d ∧ J.conjTranspose * J = 1 ∧ 0 < μ ∧
      ((matrixCongruence J.conjTranspose X₀) - (μ : ℂ) • (1 : ComplexMatrix m)).PosSemidef ∧
      ∀ X ∈ R, matrixCongruence J (matrixCongruence J.conjTranspose X) = X := by
  obtain ⟨X₀, hX₀R, hX₀, hKernel⟩ := exists_positive_commonKernel R hSpan
  have hXne : X₀ ≠ 0 := by
    intro hZero
    obtain ⟨Y, hY, hYne⟩ := hNonzero
    apply hYne
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [zero_mulVec]
    exact hKernel _ (by simp [hZero]) Y hY
  have hStar (X : ComplexMatrix d) (hX : X ∈ R) : X.conjTranspose ∈ R := by
    rwa [(hHerm X hX).eq]
  obtain ⟨m, J, μ, h⟩ := exists_faithful_support_of_commonKernel R hX₀ hXne hStar hKernel
  exact ⟨m, J, ⟨X₀, hX₀R⟩, μ, h⟩

end FiniteMemory
