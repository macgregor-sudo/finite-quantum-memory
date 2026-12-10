/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.BlockOrder

@[expose] public section

noncomputable section

namespace FiniteMemory.LeastRankExample

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

abbrev Diagonal := Fin 3 → ℝ
abbrev State := Fin 2 → ℝ

def quotient : Diagonal →ₗ[ℝ] State where
  toFun x := ![x 0 + x 2 / 2, x 1 + x 2 / 2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp <;> ring

def coefficients (b : Bool) : Fin 2 → ℝ := if b then ![4 / 5, 1 / 5] else ![1 / 5, 4 / 5]

def letter (b : Bool) : Module.End ℝ State where
  toFun x i := coefficients b i * x i
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' c x := by funext i; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

def diagonalLetter (b : Bool) : Module.End ℝ Diagonal where
  toFun x := ![letter b (quotient x) 0, letter b (quotient x) 1, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp

theorem scalar_word : letter true * letter false = (4 / 25 : ℝ) • (1 : Module.End ℝ State) := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i <;> norm_num [letter, coefficients] <;> ring

def rankTwoIdempotent : Module.End ℝ Diagonal := (25 / 4 : ℝ) • (diagonalLetter true * diagonalLetter false)

theorem rankTwoIdempotent_apply (x : Diagonal) : rankTwoIdempotent x = ![quotient x 0, quotient x 1, 0] := by
  funext i
  fin_cases i <;> norm_num [rankTwoIdempotent, diagonalLetter, letter, quotient, coefficients] <;> ring

theorem rankTwoIdempotent_idem : rankTwoIdempotent * rankTwoIdempotent = rankTwoIdempotent := by
  apply LinearMap.ext
  intro x
  change rankTwoIdempotent (rankTwoIdempotent x) = rankTwoIdempotent x
  rw [rankTwoIdempotent_apply, rankTwoIdempotent_apply x]
  funext i
  fin_cases i <;> norm_num [quotient]

/-- The plus letter has no reversible positive lift on the uncompressed diagonal. -/
theorem no_positive_inverse_lift (B : Diagonal ≃ₗ[ℝ] Diagonal)
    (hB : ∀ x : Diagonal, 0 ≤ x → 0 ≤ B x)
    (hBi : ∀ x : Diagonal, 0 ≤ x → 0 ≤ B.symm x) :
    ¬ ∀ x : Diagonal, quotient (B x) = letter true (quotient x) := by
  intro hq
  let e : Diagonal := Pi.single 2 1
  have he : 0 ≤ e := by
    intro i
    by_cases hi : i = 2 <;> simp [e, hi]
  let X := B e
  have hX : 0 ≤ X := hB e he
  have hx : X ≠ 0 := by
    intro h
    have h0 : e = 0 := B.injective (h.trans (map_zero B).symm)
    have hh := congrFun h0 2
    norm_num [e] at hh
  obtain ⟨i, hi⟩ : ∃ i, X i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let Z : Diagonal := Pi.single i (X i)
  have hZ : 0 ≤ Z := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [Z] using hX i
    · simp [Z, Pi.single_eq_of_ne hj]
  have hZX : Z ≤ X := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [Z]
    · simpa [Z, Pi.single_eq_of_ne hj] using hX j
  let W := B.symm Z
  have hW : 0 ≤ W := hBi Z hZ
  have hWe : W ≤ e := by
    have h := hBi (X - Z) (sub_nonneg.mpr hZX)
    rw [map_sub, show B.symm X = e from B.symm_apply_apply e] at h
    exact sub_nonneg.mp h
  have hW_eq : W = W 2 • e := by
    funext j
    by_cases hj : j = 2
    · subst j
      simp [e]
    · have hj0 : W j = 0 := le_antisymm (by simpa [e, Pi.single_eq_of_ne hj] using hWe j) (hW j)
      simp [hj0, e, Pi.single_eq_of_ne hj]
  have hZ_eq : Z = W 2 • X := by
    have h := congrArg B hW_eq
    rw [map_smul] at h
    exact (B.apply_symm_apply Z).symm.trans h
  have hW2 : W 2 = 1 := by
    have h := congrFun hZ_eq i
    change (Pi.single i (X i) : Diagonal) i = W 2 * X i at h
    rw [Pi.single_eq_same] at h
    exact mul_right_cancel₀ hi (h.symm.trans (one_mul _).symm)
  have hX_eq : X = Z := by rw [hZ_eq, hW2, one_smul]
  have h := hq e
  change quotient X = letter true (quotient e) at h
  rw [hX_eq] at h
  fin_cases i
  · have h0 := congrFun h 1
    norm_num [Z, e, quotient, letter, coefficients] at h0
  · have h0 := congrFun h 0
    norm_num [Z, e, quotient, letter, coefficients] at h0
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    norm_num [Z, e, quotient, letter, coefficients] at h0 h1
    linarith

def embedDiagonal : Diagonal →ₗ[ℝ] ComplexMatrix 3 where
  toFun x := Matrix.diagonal (Complex.ofReal ∘ x)
  map_add' x y := by
    ext i j
    by_cases h : i = j <;> simp [h, Function.comp_def]
  map_smul' c x := by
    ext i j
    by_cases h : i = j <;>
      simp [h, Function.comp_def, Complex.real_smul]

def getDiagonal : ComplexMatrix 3 →ₗ[ℝ] Diagonal where
  toFun X i := (X i i).re
  map_add' X Y := by funext i; exact Complex.add_re _ _
  map_smul' c X := by funext i; exact Complex.smul_re c (X i i)

theorem getDiagonal_embed (x : Diagonal) : getDiagonal (embedDiagonal x) = x := by
  funext i
  simp [getDiagonal, embedDiagonal]

theorem embedDiagonal_pos_iff (x : Diagonal) : (embedDiagonal x).PosSemidef ↔ 0 ≤ x := by
  change (Matrix.diagonal (Complex.ofReal ∘ x)).PosSemidef ↔ 0 ≤ x
  rw [Matrix.posSemidef_diagonal_iff]
  constructor
  · intro h i
    exact (RCLike.nonneg_iff.mp (h i)).1
  · intro h i
    exact RCLike.nonneg_iff.mpr ⟨h i, Complex.ofReal_im (x i)⟩

def transfer (i j : Fin 3) : MatrixMap 3 := matrixCongruence (Matrix.single i j 1)

private theorem transfer_apply (i j : Fin 3) (X : ComplexMatrix 3) :
    transfer i j X = Matrix.single i i (X j j) := by
  simp [transfer, Matrix.conjTranspose_single]

private theorem transfer_cp (i j : Fin 3) : IsCP (transfer i j) := matrixCongruence_amplifiesPositive _

private theorem cp_add {T S : MatrixMap 3} (hT : IsCP T) (hS : IsCP S) : IsCP (T + S) :=
  fun n Y hY => (hT n Y hY).add (hS n Y hY)

private theorem coeff_nonneg (b : Bool) (i : Fin 2) : 0 ≤ coefficients b i := by
  cases b <;> fin_cases i <;> norm_num [coefficients]

/-- The two letter operators on `M₃(ℂ)` are diagonal measure-and-prepare maps. -/
def matrixLetter (b : Bool) : MatrixMap 3 :=
  coefficients b 0 • transfer 0 0 + coefficients b 1 • transfer 1 1 +
    (coefficients b 0 / 2) • transfer 0 2 + (coefficients b 1 / 2) • transfer 1 2

theorem matrixLetter_cp (b : Bool) : IsCP (matrixLetter b) := by
  exact cp_add (cp_add (cp_add ((transfer_cp 0 0).smul (coeff_nonneg b 0))
    ((transfer_cp 1 1).smul (coeff_nonneg b 1)))
    ((transfer_cp 0 2).smul (div_nonneg (coeff_nonneg b 0) (by norm_num))))
    ((transfer_cp 1 2).smul (div_nonneg (coeff_nonneg b 1) (by norm_num)))

theorem matrixLetter_apply (b : Bool) (X : ComplexMatrix 3) : matrixLetter b X =
    Matrix.diagonal ![(coefficients b 0 : ℂ) * (X 0 0 + X 2 2 / 2),
      (coefficients b 1 : ℂ) * (X 1 1 + X 2 2 / 2), 0] := by
  simp only [matrixLetter, add_apply, smul_apply, transfer_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Complex.real_smul] <;> ring

theorem matrixLetter_diagonal (b : Bool) (x : Diagonal) :
    matrixLetter b (embedDiagonal x) = embedDiagonal (diagonalLetter b x) := by
  rw [matrixLetter_apply]
  change Matrix.diagonal _ = Matrix.diagonal (Complex.ofReal ∘ diagonalLetter b x)
  congr 1
  funext i
  fin_cases i <;> simp [embedDiagonal, diagonalLetter, letter, quotient]

theorem sum_trace_eq (X : ComplexMatrix 3) :
    Matrix.trace (matrixLetter true X + matrixLetter false X) = Matrix.trace X := by
  rw [Matrix.trace_add, matrixLetter_apply, matrixLetter_apply, Matrix.trace_diagonal, Matrix.trace_diagonal]
  norm_num [coefficients, Matrix.trace, Fin.sum_univ_succ]
  ring

/-- The two-letter rescaling is an idempotent that deletes the third basis vector after moving its
diagonal mass to the other two. -/
def matrixIdempotent : MatrixMap 3 := (25 / 4 : ℝ) • (matrixLetter true * matrixLetter false)

theorem matrixIdempotent_apply (X : ComplexMatrix 3) :
    matrixIdempotent X = Matrix.diagonal ![X 0 0 + X 2 2 / 2, X 1 1 + X 2 2 / 2, 0] := by
  simp only [matrixIdempotent, smul_apply, mul_apply_eq_comp, matrixLetter_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal_apply, Matrix.smul_apply, coefficients, Complex.real_smul] <;> ring

theorem matrixIdempotent_cp : IsCP matrixIdempotent :=
  ((matrixLetter_cp true).mul (matrixLetter_cp false)).smul (by norm_num)

theorem matrixIdempotent_idem : matrixIdempotent * matrixIdempotent = matrixIdempotent := by
  ext1 X
  rw [mul_apply_eq_comp, matrixIdempotent_apply, matrixIdempotent_apply]
  congr 1
  funext i
  fin_cases i <;> simp

def keepTwo : (Fin 2 → ℂ) →ₗ[ℂ] ComplexMatrix 3 where
  toFun x := Matrix.diagonal ![x 0, x 1, 0]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

def complexQuotient : ComplexMatrix 3 →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun X := ![X 0 0 + X 2 2 / 2, X 1 1 + X 2 2 / 2]
  map_add' X Y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c X := by
    funext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring

theorem complexQuotient_keepTwo (x : Fin 2 → ℂ) : complexQuotient (keepTwo x) = x := by
  funext i
  fin_cases i <;> simp [complexQuotient, keepTwo]

theorem complexQuotient_embedDiagonal (x : Diagonal) :
    complexQuotient (embedDiagonal x) = Complex.ofReal ∘ quotient x := by
  funext i
  fin_cases i <;> simp [complexQuotient, embedDiagonal, quotient]

theorem matrixIdempotent_rank : endomorphismRank matrixIdempotent = 2 := by
  have hEq (X : ComplexMatrix 3) : matrixIdempotent X = keepTwo (complexQuotient X) :=
    matrixIdempotent_apply X
  have hRange : matrixIdempotent.toLinearMap.range = keepTwo.range := by
    apply le_antisymm
    · rintro _ ⟨X, rfl⟩
      exact ⟨complexQuotient X, (hEq X).symm⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨keepTwo x, (hEq _).trans (congrArg keepTwo (complexQuotient_keepTwo x))⟩
  let e := LinearEquiv.ofInjective keepTwo (Function.LeftInverse.injective complexQuotient_keepTwo)
  unfold endomorphismRank
  rw [hRange, ← e.finrank_eq]
  simp

theorem rank_lower_of_quotient (T : MatrixMap 3)
    (hT : ∀ x : Diagonal, ∃ y : Diagonal, T (embedDiagonal x) = embedDiagonal y ∧ quotient y = quotient x) :
    2 ≤ endomorphismRank T := by
  let L := complexQuotient.comp T.toLinearMap.range.subtype
  have h (i : Fin 2) : ∃ u : T.toLinearMap.range, L u = (Pi.single i 1 : Fin 2 → ℂ) := by
    let x : Diagonal := ![if i = 0 then 1 else 0, if i = 1 then 1 else 0, 0]
    obtain ⟨y, hy, hq⟩ := hT x
    refine ⟨⟨T (embedDiagonal x), ⟨embedDiagonal x, rfl⟩⟩, ?_⟩
    change complexQuotient (T (embedDiagonal x)) = _
    rw [hy, complexQuotient_embedDiagonal, hq]
    funext j
    fin_cases i <;> fin_cases j <;> norm_num [x, quotient, Pi.single_apply]
  obtain ⟨u, hu⟩ := h 0
  obtain ⟨v, hv⟩ := h 1
  have hs : Function.Surjective L := by
    intro x
    refine ⟨x 0 • u + x 1 • v, ?_⟩
    rw [map_add, map_smul, map_smul, hu, hv]
    funext i
    fin_cases i <;> simp
  have hh := LinearMap.finrank_le_finrank_of_surjective hs
  simpa [endomorphismRank] using hh

/-- Any positive equivalence on the full three-level matrix space with positive inverse
restricts to a reversible positive diagonal lift if both directions preserve that diagonal. -/
theorem no_matrix_lift (F : ComplexMatrix 3 ≃ₗ[ℂ] ComplexMatrix 3)
    (hF : ∀ X, X.PosSemidef → (F X).PosSemidef)
    (hFi : ∀ X, X.PosSemidef → (F.symm X).PosSemidef)
    (hr : ∀ x, ∃ y, F (embedDiagonal x) = embedDiagonal y)
    (hri : ∀ x, ∃ y, F.symm (embedDiagonal x) = embedDiagonal y) :
    ¬ ∀ x, quotient (getDiagonal (F (embedDiagonal x))) = letter true (quotient x) := by
  let f := getDiagonal.comp ((F.toLinearMap.restrictScalars ℝ).comp embedDiagonal)
  let fi := getDiagonal.comp ((F.symm.toLinearMap.restrictScalars ℝ).comp embedDiagonal)
  have hf (x : Diagonal) : embedDiagonal (f x) = F (embedDiagonal x) := by
    obtain ⟨y, hy⟩ := hr x
    change embedDiagonal (getDiagonal (F (embedDiagonal x))) = _
    rw [hy, getDiagonal_embed]
  have hfi (x : Diagonal) : embedDiagonal (fi x) = F.symm (embedDiagonal x) := by
    obtain ⟨y, hy⟩ := hri x
    change embedDiagonal (getDiagonal (F.symm (embedDiagonal x))) = _
    rw [hy, getDiagonal_embed]
  let B : Diagonal ≃ₗ[ℝ] Diagonal :=
    { f with
      invFun := fi
      left_inv := fun x => by
        change getDiagonal (F.symm (embedDiagonal (f x))) = x
        rw [hf, F.symm_apply_apply, getDiagonal_embed]
      right_inv := fun x => by
        change getDiagonal (F (embedDiagonal (fi x))) = x
        rw [hfi, F.apply_symm_apply, getDiagonal_embed] }
  apply no_positive_inverse_lift B _ _
  · intro x hx
    apply (embedDiagonal_pos_iff _).mp
    change (embedDiagonal (f x)).PosSemidef
    rw [hf]
    exact hF _ ((embedDiagonal_pos_iff _).mpr hx)
  · intro x hx
    apply (embedDiagonal_pos_iff _).mp
    change (embedDiagonal (fi x)).PosSemidef
    rw [hfi]
    exact hFi _ ((embedDiagonal_pos_iff _).mpr hx)

end FiniteMemory.LeastRankExample
