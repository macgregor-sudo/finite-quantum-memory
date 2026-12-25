module

public import FiniteMemory.Discussion.ComplexConeAmplitudes
public import FiniteMemory.Discussion.ComplexConeGroupEquality

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator BigOperators
open FiniteMemory.Jordan FiniteMemory.Tools Module AlbertSequential

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℂ n)

local notation "M" => ComplexMatrix n
local notation "V" => Fin n → ℂ

/-- The conjugate representation uses the same n-dimensional space with
entrywise conjugation of the Hermitian matrices. -/
def conjugateEmbedding : FaithfulHermitianJordanEmbedding J.product n :=
  C.embeddingOfStarMap (conjugateAmplitudeMatrix n) (by
    intro X Y h
    ext i j
    have e := congrArg (fun A : M => star (A i j)) h
    simpa only [conjugateAmplitudeMatrix_apply, star_star] using e)

private theorem diagonal_mulVec_weight (a : Fin n → ℝ) (i : Fin n) :
    (Matrix.diagonal (fun k => (a k : ℂ))).toLin' ((Pi.basisFun ℂ (Fin n)) i) =
      (a i : ℂ) • (Pi.basisFun ℂ (Fin n)) i := by
  rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.diagonal_mulVec_single, mul_one]
  ext k
  by_cases hk : i = k <;> simp [hk]

/-- Both named representations have all n coordinate weights on the split diagonal. -/
theorem complexAmplitude_coordinateEigenvectors (hJ : J.IsSimple) (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (i : Fin n) :
    let v : V := (Pi.basisFun ℂ (Fin n)) i
    (C.standardAmplitudeAction hJ hn (C.diagonalFrame.diagonalElement a ha)).HasEigenvector (a i : ℂ) v ∧
    (C.conjugateAmplitudeAction hJ hn (C.diagonalFrame.diagonalElement a ha)).HasEigenvector (a i : ℂ) v := by
  obtain ⟨h₁, h₂⟩ := C.amplitude_on_frameDiagonal hJ hn a ha
  rw [h₁, h₂]
  have hne := (Pi.basisFun ℂ (Fin n)).ne_zero i
  have he := diagonal_mulVec_weight a i
  have h : Module.End.HasEigenvector (Matrix.diagonal (fun k => (a k : ℂ))).toLin'
      (a i : ℂ) ((Pi.basisFun ℂ (Fin n)) i) :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he, hne⟩
  exact ⟨h, h⟩

/-- There is no larger eigenvalue of the lifted action in the ordered chamber, for
either the standard or the conjugate module. -/
theorem complexAmplitude_eigenvalue_le_top (hJ : J.IsSimple) (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (haord : Antitone a)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (hs : s = C.standardAmplitudeAction hJ hn ∨ s = C.conjugateAmplitudeAction hJ hn)
    (z : ℂ) (hz : (s (C.diagonalFrame.diagonalElement a ha)).HasEigenvalue z) :
    z.re ≤ a ⟨0, hn⟩ := by
  have he : s (C.diagonalFrame.diagonalElement a ha) = (Matrix.diagonal (fun i => (a i : ℂ))).toLin' := by
    rcases hs with rfl | rfl
    · exact (C.amplitude_on_frameDiagonal hJ hn a ha).1
    · exact (C.amplitude_on_frameDiagonal hJ hn a ha).2
  rw [he] at hz
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hz)
  have hj : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨j, hj⟩ := hj
  rw [Module.End.mem_eigenspace_iff] at hv
  have h := congrFun hv j
  simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
  have hjz := mul_right_cancel₀ hj h
  rw [← hjz, Complex.ofReal_re]
  exact haord (show ⟨0, hn⟩ ≤ j from Nat.zero_le _)

/-- The cone's largest split eigenvalue is twice the first coordinate. -/
theorem complexCone_top_splitEigenvalue (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (haord : Antitone a) :
    let Z := (C.diagonalFrame.diagonalElement a ha).val
    Z.HasEigenvalue (2 * a ⟨0, hn⟩) ∧ ∀ lmb, Z.HasEigenvalue lmb → lmb ≤ 2 * a ⟨0, hn⟩ := by
  let F := C.diagonalFrame
  let i : Fin n := ⟨0, hn⟩
  change ((F.diagonalElement a ha).val).HasEigenvalue (2 * a i) ∧
    ∀ lmb, ((F.diagonalElement a ha).val).HasEigenvalue lmb → lmb ≤ 2 * a i
  constructor
  · apply Module.End.hasEigenvalue_iff.mpr
    apply (Submodule.ne_bot_iff _).mpr
    refine ⟨F.atom i, Module.End.mem_eigenspace_iff.mpr ?_, (F.isAtom i).2.1⟩
    change (2 : ℝ) • (J.product.product (F.diagonal a) (F.atom i)) = _
    rw [F.mul_diagonal_atom, smul_smul]
  · intro lmb hlmb
    obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hlmb)
    rw [Module.End.mem_eigenspace_iff] at hx
    change (2 : ℝ) • J.product.product (F.diagonal a) x = lmb • x at hx
    have hX : C.matrixCoordinates x ≠ 0 :=
      fun h => hne (C.matrixCoordinates_injective (h.trans (map_zero _).symm))
    have hij : ∃ i j, C.matrixCoordinates x i j ≠ 0 := by
      by_contra! he
      exact hX (Matrix.ext he)
    obtain ⟨k,l,hkl⟩ := hij
    have he := congrArg C.matrixCoordinates hx
    rw [map_smul, map_smul] at he
    have hp := C.product (F.diagonal a) x
    change C.matrixCoordinates (J.product.product (F.diagonal a) x) =
      (1 / 2 : ℝ) • (C.matrixCoordinates (F.diagonal a) * C.matrixCoordinates x +
        C.matrixCoordinates x * C.matrixCoordinates (F.diagonal a)) at hp
    rw [C.matrixCoordinates_frameDiagonal] at hp
    rw [hp, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] at he
    have he' := congrArg (fun Y : M => Y k l) he
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, Complex.real_smul] at he'
    rw [mul_comm (C.matrixCoordinates x k l) _, ← add_mul, ← Complex.ofReal_add] at he'
    have hR := Complex.ofReal_injective (mul_right_cancel₀ hkl he')
    linarith [haord (show ⟨0, hn⟩ ≤ k from Nat.zero_le _), haord (show ⟨0, hn⟩ ≤ l from Nat.zero_le _)]

/-- Both coordinate embeddings attain the least representation size for complex Hermitian
matrices. -/
theorem complexAmplitude_minimal_dimension (hJ : J.IsSimple) :
    IsLeast {d : ℕ | Nonempty (FaithfulHermitianJordanEmbedding J.product d)} n ∧
      C.conjugateEmbedding.map J.unit = 1 :=
  ⟨C.isLeast_complex_embedding_dim hJ, C.conjugateEmbedding.unit⟩

end FiniteMemory.HermitianMatrixCoordinates
