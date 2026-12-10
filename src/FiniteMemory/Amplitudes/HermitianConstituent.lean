module

public import FiniteMemory.Amplitudes.UnitaryJordan
public import FiniteMemory.Amplitudes.JordanInvariant
public import FiniteMemory.Amplitudes.RealizedJordan

@[expose] public section
noncomputable section
open AlbertSequential FiniteMemory.Amplitudes Module Set
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (J : EuclideanJordanData E) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem compatibleCoordinates_of_irreducibleJordan (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (W : Submodule ℂ V)
    (hi : ∀ Z, Set.MapsTo (s Z) W W) (hir : IrreducibleIn s W)
    (hf : Function.Injective (J.representationCandidate hJ (restrictAction s W hi)))
    (hp : J.PreservesJordanProduct (J.representationCandidate hJ (restrictAction s W hi))) :
    ∃ e : W ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ W)), ∀ x v w,
      inner ℂ (e (J.representationCandidate hJ (restrictAction s W hi) x v)) (e w) =
      inner ℂ (e v) (e (J.representationCandidate hJ (restrictAction s W hi) x w)) := by
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hir.1
  let n := finrank ℂ W
  let b := (Module.finBasis ℂ W).equivFun
  let α := ((b.conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv').restrictScalars ℝ
  let sW := restrictAction s W hi
  let φ := J.representationCandidate hJ sW
  let ψ := α.toLinearMap.comp φ
  have act (x z) : (ψ x) *ᵥ (b z) = b (φ x z) := by
    change ((b.conjAlgEquiv ℂ) (φ x)).toMatrix' *ᵥ b z = _
    have hh := LinearMap.toMatrix'_mulVec ((b.conjAlgEquiv ℂ) (φ x)) (b z)
    simpa only [LinearEquiv.conjAlgEquiv_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using hh
  have hp' : J.PreservesJordanProduct ψ := by
    intro x y
    change α (φ _) = _
    rw [hp,map_smul,map_add,map_mul,map_mul]
    rfl
  have hu : ψ J.unit = 1 := by
    change α (φ J.unit) = 1
    rw [J.representationCandidate_unit, map_one]
  have hI (P : Submodule ℂ (Fin n → ℂ))
      (hiP : ∀ x ∈ J.idempotentImage ψ, Set.MapsTo (Matrix.toLin' x) P P) :
      P = ⊥ ∨ P = ⊤ := by
    let Q := P.comap b.toLinearMap
    have hin := J.mapsTo_of_idempotents hJ sW Q (fun x hx v hv => by
      have h := hiP (ψ x) ⟨x,hx,rfl⟩ hv
      change (ψ x) *ᵥ b v ∈ P at h
      rwa [act] at h)
    have he : Q.map b.toLinearMap = P := Submodule.map_comap_eq_of_surjective b.surjective P
    rcases irreducibleIn_restriction s W hi hir Q hin with hb|ht
    · exact Or.inl (by simpa [hb] using he.symm)
    · exact Or.inr (by simpa [ht,Submodule.map_top,b.range] using he.symm)
  obtain ⟨e,he⟩ := J.exists_hermitian_coordinates (by exact Module.finrank_pos) ψ
    (α.injective.comp hf) hp' hu hI
  refine ⟨b.trans e,fun x v w => ?_⟩
  change inner ℂ (e (b (φ x v))) (e (b w)) = inner ℂ (e (b v)) (e (b (φ x w)))
  simpa only [act] using he x (b v) (b w)

end FiniteMemory.Jordan.EuclideanJordanData
