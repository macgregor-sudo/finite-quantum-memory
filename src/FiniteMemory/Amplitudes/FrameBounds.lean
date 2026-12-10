module

public import FiniteMemory.Amplitudes.FrameSpectrum
public import FiniteMemory.Amplitudes.WeightBasis
public import FiniteMemory.Amplitudes.CartanBasis
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Amplitudes Module Polynomial
open scoped ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {r : ℕ} (F : J.Frame r)

theorem targetDiagonal_eigenvalue_le (a : Fin r → ℝ) (ha : ∑ i, a i = 0) (m : ℝ)
    (hm : ∀ i, a i ≤ m) {v : ℝ} (hv : (F.diagonalElement a ha).val.HasEigenvalue v) :
    v ≤ 2*m := by
  classical
  by_contra! h
  let S := Finset.univ.image (fun ij : Fin r × Fin r => a ij.1 + a ij.2)
  have hne (i j) : v ≠ a i + a j := by linarith [hm i,hm j]
  let p := Lagrange.basis (insert v S) id v
  have h₁ : p.eval v = 1 := Lagrange.eval_basis_self (v := id) (Set.injOn_id _) (by simp)
  have h₀ (i j) : p.eval (a i+a j) = 0 := Lagrange.eval_basis_of_ne (v := id) (hne i j)
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))
  let T := (F.diagonalElement a ha).val
  have hz : aeval T p = 0 := by
    apply F.linear_ext
    · intro i
      have he : T (F.atom i) = (a i+a i) • F.atom i := by
        change (2:ℝ) • (J.product.product (F.diagonal a) (F.atom i)) = _
        rw [F.mul_diagonal_atom, smul_smul, two_mul]
      rw [End.aeval_apply_of_mem_apply_eq_smul he,h₀,zero_smul,LinearMap.zero_apply]
    · intro i j hij z hz
      have he : T z = (a i + a j) • z := by
        change (2:ℝ) • (J.product.product (F.diagonal a) z) = _
        rw [F.mul_diagonal_slot a hij.ne hz, smul_smul]
        congr 1
        ring
      rw [End.aeval_apply_of_mem_apply_eq_smul he,h₀,zero_smul,LinearMap.zero_apply]
  obtain ⟨x,hx⟩ := hv.exists_hasEigenvector
  have he := End.aeval_apply_of_hasEigenvector (p := p) (f := T) hx
  rw [hz,LinearMap.zero_apply,h₁,one_smul] at he
  exact hx.2 he.symm

variable {κ : Type*} [Fintype κ] {n : κ → ℕ}
variable (s : (k : κ) → J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ (Fin (n k) → ℂ))

def actionMatrix (Z : J.reducedStructureLie) : AmplitudeBlocks n :=
  fun k => (s k Z).toMatrix'

/-- The diagonal upper bound on every block follows just from the real
Lie algebra intertwiner, the strictly positive reachable element, and the faithful readout. -/
theorem frameUpperBound_of_blockLift (hJ : J.IsSimple) (p : Fin r)
    (R : Submodule ℝ (AmplitudeBlocks n)) (q : R →ₗ[ℝ] E)
    (lift : ∀ (Z : J.reducedStructureLie) (x : R), ∃ y : R,
      (y : AmplitudeBlocks n) = congruenceGenerator (actionMatrix s Z) x ∧ q y = Z.val (q x))
    (τ : AmplitudeBlocks n →ₗ[ℝ] ℝ) (u : E →ₗ[ℝ] ℝ)
    (faithful : ∀ X : AmplitudeBlocks n, (∀ k, (X k).PosSemidef) → X ≠ 0 → τ X ≠ 0)
    (obs : ∀ x : R, τ x = u (q x)) (Y : R) (hY : ∀ k, (Y.val k).PosDef) :
    ∀ k, F.SpectralUpperBound (s k) := by
  classical
  let H : Submodule ℝ (Fin r → ℝ) := (∑ i : Fin r, LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ).ker
  have htr (h : H) : ∑ i, h.val i = 0 := by
    have hm := h.property
    change (∑ i : Fin r, LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ) h.val = 0 at hm
    simpa only [LinearMap.sum_apply, LinearMap.proj_apply] using hm
  let Z (h : H) := F.diagonalElement h.val (htr h)
  choose b l hl using fun k => F.exists_frameWeightBasis hJ (s k) p (d := n k) (by simp)
  let w (k) (j : Fin (n k)) : H →ₗ[ℝ] ℝ :=
    ((∑ i : Fin r, (l k j i) • LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ)).comp H.subtype
  have hw k j (h : H) : w k j h = ∑ i, h.val i * l k j i := by
    simp [w, mul_comm]
  choose U hU using fun k => basis_eigenMatrix (b k)
  have basisAct k (h : H) j : s k (Z h) (b k j) = (w k j h : ℂ) • b k j := by
    rw [hw]
    exact hl k h.val (htr h) j
  have hd (h : H) k : actionMatrix s (Z h) k * (U k).val =
      (U k).val * Matrix.diagonal (fun i => (w k i h : ℂ)) := by
    apply hU
    intro i
    exact (LinearMap.toMatrix'_mulVec _ _).trans (basisAct k h i)
  have hi (h : H) (x : AmplitudeBlocks n) (hx : x ∈ R) :
      congruenceGenerator (actionMatrix s (Z h)) x ∈ R := by
    obtain ⟨y,he,_⟩ := lift (Z h) ⟨x,hx⟩
    exact he ▸ y.property
  have he (h : H) (x : R) : (Z h).val (q x) =
      q ⟨congruenceGenerator (actionMatrix s (Z h)) x,hi h x x.property⟩ := by
    obtain ⟨y,hy,hq⟩ := lift (Z h) x
    exact hq.symm.trans (congrArg q (Subtype.ext hy))
  intro k a ha m hm μ hμ
  let h : H := ⟨a,by simpa [H, LinearMap.mem_ker] using ha⟩
  have hdiag : s k (Z h) = Matrix.toLin (b k) (b k) (Matrix.diagonal (fun i => (w k i h : ℂ))) := by
    apply (b k).ext
    intro i
    exact (basisAct k h i).trans (hasEigenvector_toLin_diagonal (fun j => (w k j h : ℂ)) i (b k)).apply_eq_smul.symm
  change (s k (Z h)).HasEigenvalue μ at hμ
  rw [hdiag,hasEigenvalue_toLin_diagonal_iff] at hμ
  obtain ⟨j,rfl⟩ := hμ
  obtain ⟨m',h₁,h₂⟩ := weight_le_visible_double w U (fun h => actionMatrix s (Z h))
    (fun h => (Z h).val) hd R q hi he τ u faithful obs Y hY h k j
  have h₃ := F.targetDiagonal_eigenvalue_le a ha m hm h₂
  change w k j h ≤ m
  linarith

end FiniteMemory.Jordan.EuclideanJordanData.Frame
