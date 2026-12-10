module

public import FiniteMemory.Amplitudes.FrameBounds
public import FiniteMemory.Jordan.SpectralRepresentation

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Amplitudes Module
open scoped Matrix ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {r : ℕ} (F : J.Frame r)
  {κ : Type*} [Fintype κ] {n : κ → ℕ}

theorem exists_block_eigenvalue_of_ne_zero (hJ : J.IsSimple) (p : Fin r)
    (s : (k : κ) → J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ (Fin (n k) → ℂ))
    (R : Submodule ℝ (AmplitudeBlocks n)) (q : R →ₗ[ℝ] E) (onto : Function.Surjective q)
    (lift : ∀ (Z : J.reducedStructureLie) (x : R), ∃ y : R,
      (y : AmplitudeBlocks n) = congruenceGenerator (actionMatrix s Z) x ∧ q y = Z.val (q x))
    (a : Fin r → ℝ) (ha : ∑ i, a i = 0) (hZ : (F.diagonalElement a ha).val ≠ 0) :
    ∃ k μ, μ ≠ 0 ∧ (s k (F.diagonalElement a ha)).HasEigenvalue μ := by
  classical
  let Z := F.diagonalElement a ha
  by_contra! hn
  have hzero (k : κ) : s k Z = 0 := by
    obtain ⟨b,l,hl⟩ := F.exists_frameWeightBasis hJ (s k) p (d := n k) (by simp)
    apply b.ext
    intro j
    have he := hl a ha j
    let μ : ℂ := (∑ i, a i * l j i : ℝ)
    have hv : (s k Z).HasEigenvalue μ := End.hasEigenvalue_of_hasEigenvector
      ⟨End.mem_eigenspace_iff.mpr he, b.ne_zero j⟩
    have hm : μ = 0 := by
      by_contra hh
      exact hn k μ hh hv
    change s k Z (b j) = μ • b j at he
    simpa [hm] using he
  apply hZ
  ext v
  obtain ⟨x,rfl⟩ := onto v
  obtain ⟨y,hy,hq⟩ := lift Z x
  have hz : y = 0 := by
    apply Subtype.ext
    rw [hy]
    ext k : 1
    change (s k Z).toMatrix' * x.val k + x.val k * ((s k Z).toMatrix')ᴴ = 0
    simp [hzero]
  simpa [hz] using hq.symm

end FiniteMemory.Jordan.EuclideanJordanData.Frame

namespace FiniteMemory.Jordan.Native

/-- The Albert action cannot be a quotient of observable block congruence generators. -/
theorem no_observable_blockLieLift {κ : Type*} [Fintype κ] {n : κ → ℕ}
    (s : (k : κ) → data.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ (Fin (n k) → ℂ))
    (R : Submodule ℝ (AmplitudeBlocks n)) (q : R →ₗ[ℝ] Glennie.Albert)
    (onto : Function.Surjective q)
    (lift : ∀ (Z : data.reducedStructureLie) (x : R), ∃ y : R,
      (y : AmplitudeBlocks n) = congruenceGenerator (EuclideanJordanData.Frame.actionMatrix s Z) x
        ∧ q y = Z.val (q x))
    (τ : AmplitudeBlocks n →ₗ[ℝ] ℝ) (u : Glennie.Albert →ₗ[ℝ] ℝ)
    (faithful : ∀ X : AmplitudeBlocks n, (∀ k, (X k).PosSemidef) → X ≠ 0 → τ X ≠ 0)
    (obs : ∀ x : R, τ x = u (q x)) (Y : R) (hY : ∀ k, (Y.val k).PosDef) : False := by
  let a : Fin 3 → ℝ := ![1,-1,0]
  have ha : ∑ i, a i = 0 := by norm_num [a,Fin.sum_univ_three]
  have hne : (standardFrame.diagonalElement a ha).val ≠ 0 := by
    intro hz
    have h := LinearMap.congr_fun hz (standardFrame.atom 0)
    change (2:ℝ) • data.product.product (standardFrame.diagonal a) (standardFrame.atom 0) = 0 at h
    rw [standardFrame.mul_diagonal_atom] at h
    have ht := congrArg data.trace h
    norm_num [a,map_smul,data.trace_atom (standardFrame.isAtom 0)] at ht
  obtain ⟨k, μ, hμ, he⟩ := standardFrame.exists_block_eigenvalue_of_ne_zero isSimple 0 s
    R q onto lift a ha hne
  exact no_boundedSpectralAction_of_attainment (s k)
    (standardFrame.frameUpperBound_of_blockLift s isSimple 0 R q lift τ u faithful obs Y hY k)
    a ha hμ he

end FiniteMemory.Jordan.Native
