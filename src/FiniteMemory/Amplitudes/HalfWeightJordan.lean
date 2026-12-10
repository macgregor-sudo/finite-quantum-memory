module

public import FiniteMemory.Amplitudes.HalfWeightModule
public import FiniteMemory.Amplitudes.PermutedSpectrum
public import FiniteMemory.Amplitudes.JordanWeightSpectrum

@[expose] public section
noncomputable section
namespace FiniteMemory.Jordan.EuclideanJordanData.Frame
open FiniteMemory.Tools LieAlgebra LieModule Module NormedSpace
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n) (hn : 2≤n) (hJ : J.IsSimple)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hc : J.CompatibleHermitian s)
    [IsKilling ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)]
    {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)} [H.IsCartanSubalgebra]
    (base : (IsKilling.rootSystem H).Base)
    (iota : ∀ a : Fin n → ℝ, (∑ i, a i = 0) → H)
    (hiota : ∀ a ha, (iota a ha : ℂ ⊗[ℝ] J.reducedStructureLie) = 1 ⊗ₜ[ℝ] F.diagonalElement a ha)
    (hchamber : ∀ a ha, Antitone a → ∀ j ∈ base.support, 0 ≤ (((IsKilling.rootSystem H).root j) (iota a ha)).re)
    (hhalf : HalfWeightConstituents s base (by omega : 0<n) iota)
include hc hiota hchamber hhalf

/-- The representation on the given whole module, from the compatible Cartan and the
highest-weight hypothesis on its genuine complex irreducible constituents. -/
theorem halfWeightModule_isJordan :
    let φ := J.representationCandidate hJ s
    Function.Injective φ ∧ φ J.unit = 1 ∧ J.PreservesJordanProduct φ ∧
    (∀ x, (φ x).IsSymmetric) ∧ (∀ x ∈ J.cone, (φ x).IsPositive) ∧
    (∀ x, ∀ hx : J.trace x = 0, φ x = (2:ℝ) • s ⟨J.product.product x,J.multiplication_mem_reducedStructureLie hx⟩) ∧
    (∀ Z : J.reducedStructureLie, ∀ x, φ (Z.val x) = s Z * φ x + φ x * (s Z).adjoint) ∧
    (∀ i, (φ (F.atom i)).IsSymmetricProjection ∧ (φ (F.atom i)).range = F.diagonalWeightSpace s i) ∧
    (∀ (χ : {a : Fin n → ℝ // ∑ i, a i = 0} → ℂ) (v : V), v ≠ 0 →
      (∀ a, s (F.diagonalElement a.val a.property) v = χ a • v) → ∃ i, ∀ a, χ a = (a.val i : ℂ)) ∧
    (∀ (zs : List J.reducedStructureLie) (x : E),
      let g := (zs.map fun Z => expEnd Z.val).prod
      let U := (zs.map fun Z => exp (End.toContinuousLinearMap (𝕜 := ℂ) V (s Z))).prod
      let P := J.continuousRepresentationCandidate hJ s
      P (g x) = U * P x * star U ∧ P (J.traceAdjoint g x) = star U * P x * U) := by
  have hn' : 0<n := by omega
  have ordered := F.orderedBound_of_halfWeightConstituents s base iota hiota hn' hchamber hhalf
  have upper := F.spectralUpperBound_of_ordered hJ hn' s ordered
  have attained := F.attainment_of_halfWeightConstituents s base iota hiota hn hhalf
  have prod := F.representationCandidate_preserves_of_irreducible_attainment hn' hJ s upper hc attained
  have unit := J.representationCandidate_unit hJ s
  have inj := J.injective_of_preservesJordanProduct hJ prod unit
  exact ⟨inj,unit,prod,J.representationCandidate_symmetric hJ s hc,
    fun _ => J.representationCandidate_positive_of_mem_cone hJ s hc prod,
    fun _ h => J.representationCandidate_traceless hJ s h,
    J.representationCandidate_covariance hJ s hc prod,
    F.representationCandidate_frameProjection_of_jordan hn' hJ s hc prod,
    fun χ v hv he => F.jointWeight_eq_coordinate hn' hJ s hc prod v hv χ he,
    J.continuousRepresentationCandidate_exp_products hJ s hc prod⟩

end FiniteMemory.Jordan.EuclideanJordanData.Frame
