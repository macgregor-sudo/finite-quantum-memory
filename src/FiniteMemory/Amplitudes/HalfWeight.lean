module

public import FiniteMemory.Amplitudes.SplitReality
public import FiniteMemory.Amplitudes.WeightBasis

@[expose] public section
noncomputable section

open LieAlgebra LieModule Module TauCeti Matrix
open scoped ComplexOrder

namespace FiniteMemory.Amplitudes

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
variable {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {κ : Type*} [Fintype κ] {n : κ → ℕ}
variable [∀ k, LieRingModule L (Fin (n k) → ℂ)] [∀ k, LieModule ℂ L (Fin (n k) → ℂ)]

/-- The half-weight theorem for a block Lie action and its order-unit subquotient.
The hypotheses on the source and target Cartan are reality, chamber compatibility, and
the highest eigenvalue of the target. The selected irreducible lies in a block. -/
theorem halfWeight_of_blockLieAction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (base : (IsKilling.rootSystem H).Base) (ι : E →ₗ[ℝ] H) (C : Set E) {x : E}
    (hx : x ∈ interior C) (positive : ∀ j ∈ base.support,
      0 ≤ (((IsKilling.rootSystem H).root j) (ι x)).re)
    (split : ∀ a j, j ∈ base.support → (((IsKilling.rootSystem H).root j) (ι a)).im = 0)
    (A : E → AmplitudeBlocks n) (B : E → End ℝ V)
    (action : ∀ a k (v : Fin (n k) → ℂ), A a k *ᵥ v = ⁅(ι a : L), v⁆)
    (R : Submodule ℝ (AmplitudeBlocks n)) (q : R →ₗ[ℝ] V) (onto : Function.Surjective q)
    (inv : ∀ a (z : AmplitudeBlocks n), z ∈ R → congruenceGenerator (A a) z ∈ R)
    (inter : ∀ a (z : R), B a (q z) = q ⟨congruenceGenerator (A a) z, inv a z z.property⟩)
    (τ : AmplitudeBlocks n →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ)
    (faithful : ∀ X : AmplitudeBlocks n, (∀ k, (X k).PosSemidef) → X ≠ 0 → τ X ≠ 0)
    (obs : ∀ z : R, τ z = u (q z)) (Y : R) (hY : ∀ k, (Y.val k).PosDef)
    (lam : E →ₗ[ℝ] ℝ) (dominates : ∀ a ∈ C, ∀ b, (B a).HasEigenvalue b → b ≤ lam a)
    (topEigen : (B x).HasEigenvalue (lam x)) :
    ∃ (k : κ) (N : LieSubmodule ℂ L (Fin (n k) → ℂ)) (μ : Dual ℂ H) (z : N),
      LieModule.IsIrreducible ℂ L N ∧ IsHighestWeightVector base μ z ∧ IsDominantIntegral base μ ∧
      (∀ a, 2 * μ (ι a) = (lam a : ℂ)) ∧ finrank ℂ N ≤ n k := by
  classical
  have realWeights (k) (χ : Weight ℂ H (Fin (n k) → ℂ)) (a) : (χ (ι a)).im = 0 :=
    weight_real_of_simpleRoots base (ι a) (split a) χ
  choose b χ ontoχ he using fun k => exists_cartanBasis (L := L) (H := H)
    (M := Fin (n k) → ℂ) (d := n k) (by simp)
  choose U hU using fun k => basis_eigenMatrix (b k)
  let w (k : κ) (i : Fin (n k)) := restrictedReal ι ((χ k i : Weight ℂ H _) : Dual ℂ H)
  have hd a k : A a k * (U k).val = (U k).val * diagonal (fun i => (w k i a : ℂ)) := by
    apply hU
    intro i
    rw [action, he]
    congr 1
    apply Complex.ext
    · rfl
    · simpa using realWeights k (χ k i) a
  have hu := all_weights_le_half w U A B hd R q inv inter τ u faithful obs Y hY C lam dominates
  obtain ⟨k, i, hi⟩ := exists_halfWeight_on_block w U A B hd R q onto inv inter τ u faithful obs
    Y hY C lam hx dominates topEigen
  have asWeight (μ : Dual ℂ H) (v : Fin (n k) → ℂ) (hv : v ≠ 0)
      (hh : ∀ t : H, ⁅(t : L), v⁆ = μ t • v) : ∃ ω : Weight ℂ H (Fin (n k) → ℂ), (ω : H → ℂ) = μ := by
    have hm : v ∈ genWeightSpace _ (μ : H → ℂ) := mem_genWeightSpace_iff_forall_lie_eq_smul.mpr hh
    exact ⟨⟨μ, fun e => hv (by simpa [e] using hm)⟩, rfl⟩
  have hhi := DFunLike.congr_fun hi x
  obtain ⟨N, μ, z, hir, hh, hdom, hres, hdim⟩ := exists_irreducible_halfWeight
    (M := Fin (n k) → ℂ) base ι C hx lam positive (fun μ v hv hh a ha => by
      obtain ⟨ω, hω⟩ := asWeight μ v hv hh
      obtain ⟨j, rfl⟩ := ontoχ k ω
      have heval := congrFun hω (ι a)
      rw [← heval]
      exact hu ⟨k,j⟩ a ha) (fun μ v hv hh a => by
      obtain ⟨ω, hω⟩ := asWeight μ v hv hh
      rw [← congrFun hω (ι a)]
      exact realWeights k ω a) (χ k i) (b k i) ((b k).ne_zero i) (he k i) hhi
  exact ⟨k, N, μ, z, hir, hh, hdom, hres, by simpa using hdim⟩

end FiniteMemory.Amplitudes
