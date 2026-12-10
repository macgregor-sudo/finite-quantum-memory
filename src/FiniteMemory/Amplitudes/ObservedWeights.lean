module

public import FiniteMemory.Amplitudes.HermitianJordanCorner
public import FiniteMemory.Jordan.RepresentationExponential
public import FiniteMemory.Amplitudes.JordanWeightSpectrum

@[expose] public section
noncomputable section
namespace FiniteMemory.BlockCorner.HermitianJordanConstituent
open FiniteMemory.Tools FiniteMemory.Amplitudes Module NormedSpace
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U*U=U}
    {C : BlockCorner U hU hUU} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : Jordan.EuclideanJordanData E} {hJ : J.IsSimple}
    {D : QuotientDatum d E} {S : IntertwiningSemigroup D} {hF : U ∈ S.fiber}
    (B : C.HermitianJordanConstituent hJ S hF)

abbrev action := transportAction B.basis (restrictAction (C.blockRepresentation B.r B.k) B.W B.invariant)

theorem restrictedWeights {n : ℕ} (F : J.Frame n) (hn : 0 < n) :
    (⨆ i, F.diagonalWeightSpace B.action i) = ⊤ ∧ ∀ i,
      F.diagonalWeightSpace B.action i ≠ ⊥ ∧
      (J.representationCandidate hJ B.action (F.atom i)).IsSymmetricProjection ∧
      (J.representationCandidate hJ B.action (F.atom i)).range = F.diagonalWeightSpace B.action i :=
  F.faithfulRestrictedWeights hn hJ B.action B.compatible B.jordan.2.2 B.jordan.1

theorem diagonalEigenvalues {n : ℕ} (F : J.Frame n) (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (μ : ℂ) :
    (B.action (F.diagonalElement a ha)).HasEigenvalue μ ↔ ∃ i, (a i : ℂ) = μ :=
  F.faithfulDiagonalEigenvalues hn hJ B.action B.compatible B.jordan.2.2 B.jordan.1 a ha μ

theorem orderedDiagonalHighest {n : ℕ} (F : J.Frame n) (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (horder : Antitone a) :
    let T := B.action (F.diagonalElement a ha)
    let first : Fin n := ⟨0,hn⟩
    T.HasEigenvalue (a first : ℂ) ∧ ∀ μ : ℂ, T.HasEigenvalue μ → μ.re ≤ a first :=
  F.faithfulOrderedDiagonalHighest hn hJ B.action B.compatible B.jordan.2.2 B.jordan.1 a ha horder

theorem exponentialCovariance (zs : List J.reducedStructureLie) (x : E) :
    let g := (zs.map fun Z => expEnd Z.val).prod
    let V := (zs.map fun Z => exp (End.toContinuousLinearMap (𝕜 := ℂ) _ (B.action Z))).prod
    let φ := J.continuousRepresentationCandidate hJ B.action
    φ (g x) = V * φ x * star V ∧ φ (J.traceAdjoint g x) = star V * φ x * V :=
  J.continuousRepresentationCandidate_exp_products hJ B.action B.compatible B.jordan.2.2 zs x

end FiniteMemory.BlockCorner.HermitianJordanConstituent
