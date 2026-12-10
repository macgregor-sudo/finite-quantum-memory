module

public import FiniteMemory.Amplitudes.BlockSpectrum
public import FiniteMemory.Amplitudes.Chamber

@[expose] public section
noncomputable section
open Matrix Module
open scoped ComplexOrder

namespace FiniteMemory.Amplitudes

variable {κ : Type*} [Fintype κ] {n : κ → ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (w : (k : κ) → Fin (n k) → E →ₗ[ℝ] ℝ)
variable (U : (k : κ) → (Matrix (Fin (n k)) (Fin (n k)) ℂ)ˣ)

private def weights (H : E) : Finset ℝ :=
  Finset.univ.image (fun ij : (k : κ) × Fin (n k) => w ij.1 ij.2 H)

private def mask (H : E) (a : ℝ) (k : κ) : Matrix (Fin (n k)) (Fin (n k)) ℂ :=
  diagonal (fun i => if w k i H = a then 1 else 0)

private def projections (H : E) (a : ℝ) : AmplitudeBlocks n :=
  fun k => (U k).val * mask w H a k * (((U k)⁻¹).val : Matrix (Fin (n k)) (Fin (n k)) ℂ)

private theorem mask_sum (H : E) (k : κ) : ∑ a ∈ weights w H, mask w H a k = 1 := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.sum_apply, mask, diagonal_apply_eq, one_apply_eq]
    rw [Finset.sum_ite_eq]
    have hmem : w k i H ∈ weights w H := Finset.mem_image.mpr ⟨⟨k,i⟩, Finset.mem_univ _, rfl⟩
    simp [hmem]
  · simp [Matrix.sum_apply, mask, diagonal_apply_ne _ h, one_apply_ne h]

private theorem projections_sum (H : E) (k : κ) :
    ∑ a ∈ weights w H, projections w U H a k = 1 := by
  simp only [projections, ← Matrix.sum_mul, ← Matrix.mul_sum, mask_sum, Matrix.mul_one,
    Units.mul_inv]

omit [Fintype κ] in
private theorem projections_eigen (A : AmplitudeBlocks n) (H : E)
    (diag : ∀ k, A k * (U k).val = (U k).val * diagonal (fun i => (w k i H : ℂ)))
    (a : ℝ) (k : κ) : A k * projections w U H a k = a • projections w U H a k := by
  have hm : diagonal (fun i => (w k i H : ℂ)) * mask w H a k = a • mask w H a k := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases ha : w k i H = a <;> simp [mask, ha, Complex.real_smul]
    · simp [mask, diagonal_apply_ne _ h]
  simp only [projections]
  rw [← Matrix.mul_assoc (A k), ← Matrix.mul_assoc (A k), diag, Matrix.mul_assoc (U k).val, hm,
    Matrix.mul_smul, Matrix.smul_mul]

private theorem exists_nonzero_projection (H : E) {a : ℝ} (ha : a ∈ weights w H) :
    ∃ k, projections w U H a k ≠ 0 := by
  obtain ⟨⟨k,i⟩, _, hi⟩ := Finset.mem_image.mp ha
  refine ⟨k, fun he => ?_⟩
  have hz := congrArg (fun X : Matrix (Fin (n k)) (Fin (n k)) ℂ =>
    (((U k)⁻¹).val : Matrix (Fin (n k)) (Fin (n k)) ℂ) * X * (U k).val) he
  change w k i H = a at hi
  simp only [projections, ← Matrix.mul_assoc, Units.inv_mul, one_mul, mul_zero, zero_mul] at hz
  simp only [Matrix.mul_assoc, Units.inv_mul, mul_one] at hz
  have hd := congrArg (fun X : Matrix (Fin (n k)) (Fin (n k)) ℂ => X i i) hz
  simp [mask, hi] at hd

/-- Pointwise comparison for any Cartan element, without a choice of chamber. -/
theorem weight_le_visible_double {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : E → AmplitudeBlocks n) (B : E → End ℝ V)
    (diagonalize : ∀ H k, A H k * (U k).val = (U k).val * diagonal (fun i => (w k i H : ℂ)))
    (R : Submodule ℝ (AmplitudeBlocks n)) (q : R →ₗ[ℝ] V)
    (inv : ∀ H (x : AmplitudeBlocks n), x ∈ R → congruenceGenerator (A H) x ∈ R)
    (inter : ∀ H (x : R), B H (q x) = q ⟨congruenceGenerator (A H) x, inv H x x.property⟩)
    (τ : AmplitudeBlocks n →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ)
    (faithful : ∀ X : AmplitudeBlocks n, (∀ k, (X k).PosSemidef) → X ≠ 0 → τ X ≠ 0)
    (obs : ∀ x : R, τ x = u (q x)) (Y : R) (hY : ∀ k, (Y.val k).PosDef)
    (H : E) (k : κ) (i : Fin (n k)) :
    ∃ m : ℝ, w k i H ≤ m ∧ (B H).HasEigenvalue (2*m) := by
  classical
  have hi : w k i H ∈ weights w H := Finset.mem_image.mpr ⟨⟨k,i⟩, Finset.mem_univ _, rfl⟩
  let m := (weights w H).max' ⟨_, hi⟩
  have hm : m ∈ weights w H := Finset.max'_mem _ _
  have ht : ∀ z ∈ weights w H, z ≤ m := fun z hz => Finset.le_max' _ z hz
  exact ⟨m, ht _ hi, doubleTop_visible (A H) (weights w H) (projections w U H)
    (projections_sum w U H) (fun a _ j => projections_eigen w U _ H (diagonalize H) a j)
    (B H) R (inv H) q (inter H) τ u faithful obs Y hY m hm ht (exists_nonzero_projection w U H hm)⟩

/-- Each block weight satisfies the upper bound on the entire chamber. -/
theorem all_weights_le_half {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : E → AmplitudeBlocks n) (B : E → End ℝ V)
    (diagonalize : ∀ H k, A H k * (U k).val = (U k).val * diagonal (fun i => (w k i H : ℂ)))
    (R : Submodule ℝ (AmplitudeBlocks n)) (q : R →ₗ[ℝ] V)
    (inv : ∀ H (x : AmplitudeBlocks n), x ∈ R → congruenceGenerator (A H) x ∈ R)
    (inter : ∀ H (x : R), B H (q x) = q ⟨congruenceGenerator (A H) x, inv H x x.property⟩)
    (τ : AmplitudeBlocks n →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ)
    (faithful : ∀ X : AmplitudeBlocks n, (∀ k, (X k).PosSemidef) → X ≠ 0 → τ X ≠ 0)
    (obs : ∀ x : R, τ x = u (q x)) (Y : R) (hY : ∀ k, (Y.val k).PosDef)
    (C : Set E) (topWeight : E →ₗ[ℝ] ℝ)
    (dominates : ∀ H ∈ C, ∀ a, (B H).HasEigenvalue a → a ≤ topWeight H) :
    ∀ (ij : (k : κ) × Fin (n k)) H, H ∈ C → 2 * w ij.1 ij.2 H ≤ topWeight H := by
  intro ij H hc
  obtain ⟨m,hm,he⟩ := weight_le_visible_double w U A B diagonalize R q inv inter τ u faithful obs Y hY H ij.1 ij.2
  linarith [dominates H hc _ he]

/-- A faithful observable on the invariant matrix-block subquotient selects a
joint weight of the lifted action equal to half the highest quotient weight. -/
theorem exists_halfWeight_on_block {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : E → AmplitudeBlocks n) (B : E → End ℝ V)
    (diagonalize : ∀ H k, A H k * (U k).val = (U k).val * diagonal (fun i => (w k i H : ℂ)))
    (R : Submodule ℝ (AmplitudeBlocks n)) (q : R →ₗ[ℝ] V) (onto : Function.Surjective q)
    (inv : ∀ H (x : AmplitudeBlocks n), x ∈ R → congruenceGenerator (A H) x ∈ R)
    (inter : ∀ H (x : R), B H (q x) = q ⟨congruenceGenerator (A H) x, inv H x x.property⟩)
    (τ : AmplitudeBlocks n →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ)
    (faithful : ∀ X : AmplitudeBlocks n, (∀ k, (X k).PosSemidef) → X ≠ 0 → τ X ≠ 0)
    (obs : ∀ x : R, τ x = u (q x)) (Y : R) (hY : ∀ k, (Y.val k).PosDef)
    (C : Set E) (topWeight : E →ₗ[ℝ] ℝ) {H₀ : E} (h₀ : H₀ ∈ interior C)
    (dominates : ∀ H ∈ C, ∀ a, (B H).HasEigenvalue a → a ≤ topWeight H)
    (topEigen : (B H₀).HasEigenvalue (topWeight H₀)) :
    ∃ k i, (2 : ℝ) • w k i = topWeight := by
  classical
  have upper := all_weights_le_half w U A B diagonalize R q inv inter τ u faithful obs Y hY C topWeight dominates
  obtain ⟨a, ha, b, hb, hp⟩ := quotientEigenvalue_pairSum (A H₀) (weights w H₀)
    (projections w U H₀) (projections_sum w U H₀)
    (fun a _ k => projections_eigen w U _ H₀ (diagonalize H₀) a k)
    (B H₀) R (inv H₀) q (inter H₀) onto topEigen
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨⟨k,i⟩, hi⟩ := halfWeight_of_pairSum h₀ (fun ij : (k : κ) × Fin (n k) => w ij.1 ij.2) topWeight upper ⟨i,j,hp⟩
  exact ⟨k,i,hi⟩

end FiniteMemory.Amplitudes
