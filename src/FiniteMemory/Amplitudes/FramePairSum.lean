module

public import FiniteMemory.Amplitudes.FrameBounds

/-! For the block lift, every eigenvalue of every block `s_k(H_a)` is real and at most
`max_i a_i`, and some block attains `max_i a_i`. -/

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Amplitudes Module Matrix
open scoped ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {r : ℕ} (F : J.Frame r)
  {κ : Type*} [Fintype κ] {n : κ → ℕ}
  (s : (k : κ) → J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ (Fin (n k) → ℂ))

/-- The pair-sum bound with the maximum attained at index `i`. The hypotheses are those of
`frameUpperBound_of_blockLift` together with surjectivity of `q`. -/
theorem pairSum_of_blockLift (hJ : J.IsSimple)
    (R : Submodule ℝ (AmplitudeBlocks n)) (q : R →ₗ[ℝ] E) (onto : Function.Surjective q)
    (lift : ∀ (Z : J.reducedStructureLie) (x : R), ∃ y : R,
      (y : AmplitudeBlocks n) = congruenceGenerator (actionMatrix s Z) x ∧ q y = Z.val (q x))
    (τ : AmplitudeBlocks n →ₗ[ℝ] ℝ) (u : E →ₗ[ℝ] ℝ)
    (faithful : ∀ X : AmplitudeBlocks n, (∀ k, (X k).PosSemidef) → X ≠ 0 → τ X ≠ 0)
    (obs : ∀ x : R, τ x = u (q x)) (Y : R) (hY : ∀ k, (Y.val k).PosDef)
    (a : Fin r → ℝ) (ha : ∑ i, a i = 0) (i : Fin r) (hi : ∀ j, a j ≤ a i) :
    (∀ k (μ : ℂ), (s k (F.diagonalElement a ha)).HasEigenvalue μ → μ.im = 0 ∧ μ.re ≤ a i) ∧
      ∃ k, (s k (F.diagonalElement a ha)).HasEigenvalue (a i : ℂ) := by
  classical
  let Z := F.diagonalElement a ha
  choose b l hl using fun k => F.exists_frameWeightBasis hJ (s k) i (d := n k) (by simp)
  let w (k : κ) (j : Fin (n k)) : ℝ := ∑ t, a t * l k j t
  have basisAct (k : κ) (j : Fin (n k)) : s k Z (b k j) = (w k j : ℂ) • b k j := hl k a ha j
  have hvec (k : κ) (j : Fin (n k)) : (s k Z).HasEigenvalue (w k j : ℂ) :=
    End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr (basisAct k j), (b k).ne_zero j⟩
  have hdiag (k : κ) : s k Z = Matrix.toLin (b k) (b k) (Matrix.diagonal (fun j => (w k j : ℂ))) := by
    apply (b k).ext
    intro j
    exact (basisAct k j).trans
      (hasEigenvector_toLin_diagonal (fun j => (w k j : ℂ)) j (b k)).apply_eq_smul.symm
  have hreal (k : κ) (μ : ℂ) (hμ : (s k Z).HasEigenvalue μ) : ∃ j, (w k j : ℂ) = μ := by
    rw [hdiag, hasEigenvalue_toLin_diagonal_iff] at hμ
    exact hμ
  have hbound (k : κ) (μ : ℂ) (hμ : (s k Z).HasEigenvalue μ) : μ.re ≤ a i :=
    F.frameUpperBound_of_blockLift s hJ i R q lift τ u faithful obs Y hY k a ha (a i) hi μ hμ
  refine ⟨fun k μ hμ => ⟨?_, hbound k μ hμ⟩, ?_⟩
  · obtain ⟨j, rfl⟩ := hreal k μ hμ
    simp
  -- Attainment: `2 a_i` is an eigenvalue of `H_a` on `J`, hence a pair sum of block weights.
  choose U hU using fun k => basis_eigenMatrix (b k)
  let A : AmplitudeBlocks n := actionMatrix s Z
  have hA (k : κ) : A k * (U k).val = (U k).val * Matrix.diagonal (fun j => (w k j : ℂ)) := by
    apply hU
    intro j
    exact (LinearMap.toMatrix'_mulVec _ _).trans (basisAct k j)
  let W : Finset ℝ := Finset.univ.image (fun kj : (k : κ) × Fin (n k) => w kj.1 kj.2)
  let mask (x : ℝ) (k : κ) : Matrix (Fin (n k)) (Fin (n k)) ℂ :=
    Matrix.diagonal (fun j => if w k j = x then 1 else 0)
  let P (x : ℝ) : AmplitudeBlocks n := fun k =>
    (U k).val * mask x k * (((U k)⁻¹).val : Matrix (Fin (n k)) (Fin (n k)) ℂ)
  have mask_sum (k : κ) : ∑ x ∈ W, mask x k = 1 := by
    ext j j'
    by_cases h : j = j'
    · subst j'
      simp only [Matrix.sum_apply, mask, diagonal_apply_eq, one_apply_eq]
      rw [Finset.sum_ite_eq]
      have hmem : w k j ∈ W := Finset.mem_image.mpr ⟨⟨k, j⟩, Finset.mem_univ _, rfl⟩
      simp [hmem]
    · simp [Matrix.sum_apply, mask, diagonal_apply_ne _ h, one_apply_ne h]
  have unitSum (k : κ) : ∑ x ∈ W, P x k = 1 := by
    simp only [P, ← Matrix.sum_mul, ← Matrix.mul_sum, mask_sum, Matrix.mul_one,
      Units.mul_inv]
  have eig (x : ℝ) (_ : x ∈ W) (k : κ) : A k * P x k = x • P x k := by
    have hm : Matrix.diagonal (fun j => (w k j : ℂ)) * mask x k = x • mask x k := by
      ext j j'
      by_cases h : j = j'
      · subst j'
        by_cases hx : w k j = x <;> simp [mask, hx, Complex.real_smul]
      · simp [mask, diagonal_apply_ne _ h]
    simp only [P]
    rw [← Matrix.mul_assoc (A k), ← Matrix.mul_assoc (A k), hA, Matrix.mul_assoc (U k).val, hm,
      Matrix.mul_smul, Matrix.smul_mul]
  have inv (x : AmplitudeBlocks n) (hx : x ∈ R) : congruenceGenerator A x ∈ R := by
    obtain ⟨y, he, _⟩ := lift Z ⟨x, hx⟩
    exact he ▸ y.property
  have inter (x : R) : Z.val (q x) = q ⟨congruenceGenerator A x, inv x x.property⟩ := by
    obtain ⟨y, hy, hq⟩ := lift Z x
    exact hq.symm.trans (congrArg q (Subtype.ext hy))
  have htop : Z.val.HasEigenvalue (2 * a i) := by
    have he : Z.val (F.atom i) = (2 * a i) • F.atom i := by
      change (2 : ℝ) • (J.product.product (F.diagonal a) (F.atom i)) = _
      rw [F.mul_diagonal_atom, smul_smul]
    have hne : F.atom i ≠ 0 := by
      intro h0
      have ht := J.trace_atom (F.isAtom i)
      rw [h0, map_zero] at ht
      exact zero_ne_one ht
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr he, hne⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := quotientEigenvalue_pairSum A W P unitSum eig Z.val R inv q inter
    onto htop
  obtain ⟨⟨k, j⟩, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨k', j'⟩, _, rfl⟩ := Finset.mem_image.mp hy
  have h₁ := hbound k _ (hvec k j)
  have h₂ := hbound k' _ (hvec k' j')
  simp only [Complex.ofReal_re] at h₁ h₂
  have heq : w k j = a i := by linarith
  exact ⟨k, heq ▸ hvec k j⟩

/-- The pair-sum bound and attainment with the maximum written as `Finset.sup'`. -/
theorem pairSum_of_blockLift_sup' (hJ : J.IsSimple)
    (R : Submodule ℝ (AmplitudeBlocks n)) (q : R →ₗ[ℝ] E) (onto : Function.Surjective q)
    (lift : ∀ (Z : J.reducedStructureLie) (x : R), ∃ y : R,
      (y : AmplitudeBlocks n) = congruenceGenerator (actionMatrix s Z) x ∧ q y = Z.val (q x))
    (τ : AmplitudeBlocks n →ₗ[ℝ] ℝ) (u : E →ₗ[ℝ] ℝ)
    (faithful : ∀ X : AmplitudeBlocks n, (∀ k, (X k).PosSemidef) → X ≠ 0 → τ X ≠ 0)
    (obs : ∀ x : R, τ x = u (q x)) (Y : R) (hY : ∀ k, (Y.val k).PosDef)
    (a : Fin r → ℝ) (ha : ∑ i, a i = 0) (hr : (Finset.univ : Finset (Fin r)).Nonempty) :
    (∀ k (μ : ℂ), (s k (F.diagonalElement a ha)).HasEigenvalue μ →
        μ.im = 0 ∧ μ.re ≤ Finset.univ.sup' hr a) ∧
      ∃ k, (s k (F.diagonalElement a ha)).HasEigenvalue ((Finset.univ.sup' hr a : ℝ) : ℂ) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ a hr
  have hmax : Finset.univ.sup' hr a = a i :=
    le_antisymm (Finset.sup'_le _ _ fun j _ => hi j (Finset.mem_univ j))
      (Finset.le_sup' a (Finset.mem_univ i))
  rw [hmax]
  exact F.pairSum_of_blockLift s hJ R q onto lift τ u faithful obs Y hY a ha i
    (fun j => hi j (Finset.mem_univ j))

end FiniteMemory.Jordan.EuclideanJordanData.Frame
