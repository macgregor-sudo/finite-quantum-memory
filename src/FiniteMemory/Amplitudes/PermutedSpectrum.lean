module

public import FiniteMemory.Jordan.FramePermutation
public import FiniteMemory.Jordan.RepresentationExponential
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Geometry.Lie.Exponential.Units.Basic

@[expose] public section
noncomputable section
namespace FiniteMemory.Jordan.EuclideanJordanData
open FiniteMemory.Tools Module NormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (J : EuclideanJordanData E) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

theorem candidate_exp_derivation_conjugate (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (Z : J.reducedStructureLie) (hZ : J.IsDerivation Z.val) :
    ∃ U : (End ℂ V)ˣ, ∀ x, J.representationCandidate hJ s (expEnd Z.val x) =
      U.val * J.representationCandidate hJ s x * U⁻¹.val := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let : NormedAlgebra ℝ (V →L[ℂ] V) := .restrictScalars ℝ ℂ _
  let : NormedAlgebra ℚ (V →L[ℂ] V) := .restrictScalars ℚ ℝ _
  let e := End.toContinuousLinearMap (𝕜 := ℂ) V
  let A := e (s Z)
  let u := TauCeti.expUnit A
  let U := (Units.mapEquiv e.toMulEquiv).symm u
  refine ⟨U,fun x => e.injective ?_⟩
  have hcov (y : E) : J.representationCandidate hJ s (Z.val y) =
      s Z * J.representationCandidate hJ s y + J.representationCandidate hJ s y * (-s Z) := by
    rw [← J.representationCandidate_derivation_covariant hJ s hZ,Ring.lie_def,mul_neg,sub_eq_add_neg]
  have h := J.continuousRepresentationCandidate_exp_of_covariance hJ s Z (-s Z) hcov x
  rw [map_mul,map_mul]
  have hu : e U.val = exp A := (e.apply_symm_apply u.val).trans (TauCeti.expUnit_coe A)
  have hi : e U⁻¹.val = exp (-A) := by
    change e (e.symm u⁻¹.val) = _
    rw [e.apply_symm_apply, show u⁻¹ = TauCeti.expUnit (-A) from (TauCeti.expUnit_neg A).symm]
    exact TauCeti.expUnit_coe _
  rw [hu,hi]
  simpa [continuousRepresentationCandidate,A,e] using h

theorem candidate_exp_derivation_products (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (zs : List J.reducedStructureLie)
    (hd : ∀ Z ∈ zs, J.IsDerivation Z.val) :
    ∃ U : (End ℂ V)ˣ, ∀ x, J.representationCandidate hJ s ((zs.map fun Z => expEnd Z.val).prod x) =
      U.val * J.representationCandidate hJ s x * U⁻¹.val := by
  induction zs with
  | nil => exact ⟨1,fun x => by simp⟩
  | cons Z zs ih =>
    obtain ⟨A,hA⟩ := J.candidate_exp_derivation_conjugate hJ s Z (hd Z (by simp))
    obtain ⟨B,hB⟩ := ih (fun Y hY => hd Y (by simp [hY]))
    refine ⟨A*B,fun x => ?_⟩
    simp only [List.map_cons,List.prod_cons,mul_apply_eq_comp,hA,hB,mul_inv_rev,Units.val_mul,mul_assoc]

namespace Frame
variable {J} {n : ℕ} (F : J.Frame n)

theorem diagonalElement_conjugate_permutation (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (σ : Equiv.Perm (Fin n))
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (ha' : ∑ i, (a ∘ σ) i = 0) :
    ∃ U : (End ℂ V)ˣ, s (F.diagonalElement (a ∘ σ) ha') =
      U.val * s (F.diagonalElement a ha) * U⁻¹.val := by
  obtain ⟨zs,hd,hz⟩ := F.exists_expProduct_permutation hJ σ.symm
  obtain ⟨U,hU⟩ := J.candidate_exp_derivation_products hJ s zs hd
  refine ⟨U,?_⟩
  rw [F.representationCandidate_diagonalElement hJ s,F.representationCandidate_diagonalElement hJ s,
    Finset.mul_sum,Finset.sum_mul]
  have hstep (i : Fin n) : U.val * (a i • J.representationCandidate hJ s (F.atom i)) * U⁻¹.val =
      a i • J.representationCandidate hJ s (F.atom (σ.symm i)) := by
    rw [mul_smul_comm,smul_mul_assoc,← hU,hz]
  simp only [hstep]
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using Equiv.sum_comp σ (fun i => a i • J.representationCandidate hJ s (F.atom (σ.symm i)))

theorem spectralUpperBound_of_ordered (hJ : J.IsSimple) (hn : 0<n)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (h : ∀ (a : Fin n → ℝ) (ha : ∑ i, a i = 0), Antitone a → ∀ μ,
      (s (F.diagonalElement a ha)).HasEigenvalue μ → μ.re ≤ a ⟨0,hn⟩) : F.SpectralUpperBound s := by
  intro a ha m hm μ hμ
  let σ := Tuple.sortDesc a
  have hc : ∑ i, (a ∘ σ) i = 0 := (Equiv.sum_comp σ a).trans ha
  obtain ⟨U,hU⟩ := F.diagonalElement_conjugate_permutation hJ s σ a ha hc
  apply le_trans (h (a ∘ σ) hc (Tuple.antitone_sortDesc a) μ ?_) (hm _)
  obtain ⟨v,hv,hv0⟩ := ((s (F.diagonalElement a ha)).eigenspace μ).ne_bot_iff.mp hμ
  apply End.hasEigenvalue_of_hasEigenvector (x := U.val v)
  refine ⟨End.mem_eigenspace_iff.mpr ?_,?_⟩
  · rw [hU]
    change U.val ((s (F.diagonalElement a ha)) (U⁻¹.val (U.val v))) = _
    rw [show U⁻¹.val (U.val v) = v from DFunLike.congr_fun U.inv_val v,End.mem_eigenspace_iff.mp hv,map_smul]
  · intro hz
    apply hv0
    simpa only [← mul_apply_eq_comp,Units.inv_mul,map_zero,one_apply_eq_self] using congrArg U⁻¹.val hz

end Frame
end FiniteMemory.Jordan.EuclideanJordanData
