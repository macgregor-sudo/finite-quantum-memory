module

public import FiniteMemory.Amplitudes.CongruenceSpectrum
public import FiniteMemory.Amplitudes.SpectralVisibility

@[expose] public section
noncomputable section

open Matrix Module
open scoped ComplexOrder

set_option autoImplicit false
namespace FiniteMemory.Amplitudes

variable {κ : Type*} {n : κ → ℕ}
abbrev AmplitudeBlocks (sizes : κ → ℕ) := (k : κ) → Matrix (Fin (sizes k)) (Fin (sizes k)) ℂ


/-- Infinitesimal congruence on the given matrix blocks. -/
def congruenceGenerator (A : AmplitudeBlocks n) : End ℝ (AmplitudeBlocks n) where
  toFun x k := A k * x k + x k * (A k)ᴴ
  map_add' x y := by ext k : 1; simp [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' r x := by ext k : 1; simp [smul_add]

variable (A : AmplitudeBlocks n) (s : Finset ℝ) (P : ℝ → AmplitudeBlocks n)
variable (unitSum : ∀ k : κ, ∑ a ∈ s, P a k = 1)
variable (eig : ∀ a ∈ s, ∀ k : κ, A k * P a k = a • P a k)

private def pairs (s : Finset ℝ) : Finset (ℝ × ℝ) := s ×ˢ s

private def pairWeights (s : Finset ℝ) : Finset ℝ := (pairs s).image (fun ij => ij.1 + ij.2)

private def component (s : Finset ℝ) (P : ℝ → AmplitudeBlocks n) (Y : AmplitudeBlocks n) (w : ℝ) : AmplitudeBlocks n := fun k =>
  ∑ ij ∈ (pairs s).filter (fun ij => ij.1 + ij.2 = w), P ij.1 k * Y k * (P ij.2 k)ᴴ

include unitSum in
private theorem sum_components (Y : AmplitudeBlocks n) : ∑ w ∈ pairWeights s, component s P Y w = Y := by
  ext k : 1
  simp only [Finset.sum_apply, component]
  rw [Finset.sum_fiberwise_of_maps_to (s := pairs s) (t := pairWeights s)
    (g := fun ij => ij.1 + ij.2) (fun _ hi => Finset.mem_image_of_mem _ hi)]
  unfold pairs
  rw [Finset.sum_product]
  simp_rw [← Matrix.mul_sum, ← Matrix.conjTranspose_sum, unitSum]
  simp only [Matrix.conjTranspose_one, Matrix.mul_one]
  rw [← Matrix.sum_mul, unitSum, Matrix.one_mul]

include eig in
private theorem eigen_component (Y : AmplitudeBlocks n) (w : ℝ) :
    congruenceGenerator A (component s P Y w) = w • component s P Y w := by
  ext k : 1
  change A k * _ + _ * (A k)ᴴ = w • _
  simp only [component, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  obtain ⟨hp, he⟩ := Finset.mem_filter.mp hij
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
  rw [← he]
  exact congruence_spectral_term _ _ _ _ _ _ (eig _ hi k) (eig _ hj k)

private theorem component_top (Y : AmplitudeBlocks n) (m : ℝ) (hm : m ∈ s) (ht : ∀ a ∈ s, a ≤ m) (k : κ) :
    component s P Y (2*m) k = P m k * Y k * (P m k)ᴴ := by
  unfold component
  apply Finset.sum_eq_single (m,m)
  · intro ij hij hne
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    have h₁ := ht _ hi
    have h₂ := ht _ hj
    exact (hne (Prod.ext (by change ij.1 = m; linarith) (by change ij.2 = m; linarith))).elim
  · intro hn
    exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hm⟩, by dsimp; ring⟩)).elim

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (B : End ℝ V) (R : Submodule ℝ (AmplitudeBlocks n))
variable (inv : ∀ (x : AmplitudeBlocks n), x ∈ R → congruenceGenerator A x ∈ R) (q : R →ₗ[ℝ] V)
variable (inter : ∀ x : R, B (q x) = q ⟨congruenceGenerator A x, inv x x.property⟩)

include unitSum eig inter

/-- Across the blocks, a strictly positive reachable order unit forces double
the top eigenvalue of the lifted action to survive the observable quotient. -/
theorem doubleTop_visible (τ : AmplitudeBlocks n →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] ℝ)
    (faithful : ∀ X : AmplitudeBlocks n, (∀ k, (X k).PosSemidef) → X ≠ 0 → τ X ≠ 0)
    (obs : ∀ x : R, τ x = u (q x)) (Y : R) (hY : ∀ k, (Y.val k).PosDef)
    (m : ℝ) (hm : m ∈ s) (ht : ∀ a ∈ s, a ≤ m) (attained : ∃ k, P m k ≠ 0) :
    B.HasEigenvalue (2*m) := by
  have hw : 2*m ∈ pairWeights s := Finset.mem_image.mpr
    ⟨(m,m), Finset.mem_product.mpr ⟨hm, hm⟩, by dsimp; ring⟩
  apply hasEigenvalue_of_visibleComponent (congruenceGenerator A) B R inv q inter τ u obs
    (pairWeights s) (component s P Y.val) (fun a _ => eigen_component A s P eig Y.val a) _ hw
  · apply faithful
    · intro k
      rw [component_top s P Y.val m hm ht]
      exact (hY k).posSemidef.mul_mul_conjTranspose_same _
    · obtain ⟨k, hk⟩ := attained
      intro he
      apply (congruence_pos_ne_zero (hY k) hk).2
      rw [← component_top s P Y.val m hm ht]
      exact congrFun he k
  · rw [sum_components s P unitSum]
    exact Y.property

/-- Conversely, every quotient eigenvalue is a pair sum of eigenvalues of the lifted action. -/
theorem quotientEigenvalue_pairSum (onto : Function.Surjective q) {b : ℝ} (hb : B.HasEigenvalue b) :
    ∃ i ∈ s, ∃ j ∈ s, i+j=b := by
  have h := quotientEigenvalue_mem (congruenceGenerator A) B R inv q onto (fun x => (inter x).symm)
    (pairWeights s) (fun x => ⟨component s P x.val, fun a _ => eigen_component A s P eig x.val a,
      sum_components s P unitSum x.val⟩) hb
  obtain ⟨ij, hp, he⟩ := Finset.mem_image.mp h
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
  exact ⟨_, hi, _, hj, he⟩

end FiniteMemory.Amplitudes
