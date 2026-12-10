module

public import FiniteMemory.Amplitudes.ObservedHighest

@[expose] public section
noncomputable section
namespace FiniteMemory.Amplitudes
open FiniteMemory.Jordan Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (J : EuclideanJordanData E) {V H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]

theorem candidate_transport (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (e : V ≃ₗ[ℂ] H) (x : E) : J.representationCandidate hJ (transportAction e s) x =
      (e.conjAlgEquiv ℂ) (J.representationCandidate hJ s x) := by
  let α := (e.conjAlgEquiv ℂ).restrictScalars ℝ
  change _ = α _
  rw [J.representationCandidate_apply,J.representationCandidate_apply,map_add,map_smul,map_smul,map_one]
  rfl

end FiniteMemory.Amplitudes

namespace FiniteMemory.BlockCorner.HermitianJordanConstituent
open FiniteMemory.Amplitudes FiniteMemory.Jordan Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U*U=U}
    {C : BlockCorner U hU hUU} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {hJ : J.IsSimple}
    {D : QuotientDatum d E} {S : IntertwiningSemigroup D} {hF : U ∈ S.fiber}
    (B : C.HermitianJordanConstituent hJ S hF)

/-- Every compatible Hilbert coordinate choice on the same physical subspace yields
the full constituent with precisely the original block action and quotient. -/
def withCompatibleCoordinates (e : B.W ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ B.W)))
    (he : J.CompatibleHermitian (transportAction e (restrictAction (C.blockRepresentation B.r B.k) B.W B.invariant))) :
    C.HermitianJordanConstituent hJ S hF := by
  let s := restrictAction (C.blockRepresentation B.r B.k) B.W B.invariant
  let φ := J.representationCandidate hJ s
  let β := (B.basis.conjAlgEquiv ℂ).restrictScalars ℝ
  let α := (e.conjAlgEquiv ℂ).restrictScalars ℝ
  have hb (x : E) : J.representationCandidate hJ B.action x = β (φ x) := candidate_transport J hJ s B.basis x
  have ha (x : E) : J.representationCandidate hJ (transportAction e s) x = α (φ x) := candidate_transport J hJ s e x
  refine {B with basis := e, compatible := he, jordan := ?_}
  refine ⟨?_,J.representationCandidate_unit hJ _,?_⟩
  · intro x y h
    rw [ha,ha] at h
    exact B.jordan.1 ((hb x).trans ((congrArg β (α.injective h)).trans (hb y).symm))
  · intro x y
    have hp := B.jordan.2.2 x y
    change J.representationCandidate hJ B.action _ = (1/2:ℝ) • (_* _+_*_) at hp
    rw [hb,hb,hb] at hp
    have raw : φ (J.product.product x y) = (1/2:ℝ) • (φ x * φ y + φ y * φ x) := by
      apply β.injective
      simpa only [map_smul,map_add,map_mul] using hp
    change J.representationCandidate hJ (transportAction e s) _ = (1/2:ℝ) • (_* _+_*_)
    rw [ha,ha,ha,raw,map_smul,map_add,map_mul,map_mul]

@[simp] theorem withCompatibleCoordinates_r (e) (he) : (B.withCompatibleCoordinates e he).r = B.r := rfl
@[simp] theorem withCompatibleCoordinates_k (e) (he) : (B.withCompatibleCoordinates e he).k = B.k := rfl
@[simp] theorem withCompatibleCoordinates_basis (e) (he) : (B.withCompatibleCoordinates e he).basis = e := rfl

end FiniteMemory.BlockCorner.HermitianJordanConstituent
