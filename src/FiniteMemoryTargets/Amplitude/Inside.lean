module

public import FiniteMemoryTargets.Amplitude.LieCoordinates

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory FiniteMemory.Tools FiniteMemory.Amplitudes FiniteMemory.Jordan Matrix Module
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N m : ℕ} (Q : JordanSpace N) {D : QuotientDatum m (PublicHilbert N)} {U : Op m}
    {hU : IsCP U} {hUU : U*U=U} (C : BlockCorner U hU hUU) (S : IntertwiningSemigroup D)
    (hF : U ∈ S.fiber)
local notation "hs" => publicData_simple Q
local notation "α" => LinearMap.toMatrixAlgEquiv (publicBasis N)

def observedBlockAction (r : (publicData Q).reducedStructureLie →ₗ⁅ℝ⁆ C.algebra)
    (k : Fin C.blockCount) : EndR N →ₗ[ℝ] Mat (C.blockSize k) :=
  (LinearMap.proj k).comp (r.toLinearMap.comp (reducedProjection Q))

theorem observedBlockAction_apply (r : (publicData Q).reducedStructureLie →ₗ⁅ℝ⁆ C.algebra)
    (k) (Z : (publicData Q).reducedStructureLie) :
    observedBlockAction Q C r k (α Z.val) = r Z k := by
  change r (reducedProjection Q (α Z.val)) k = _
  rw [reducedProjection_apply]

private theorem matrix_star_covariance {R S : Type*} [Ring R] [Ring S] [Algebra ℂ R] [Algebra ℂ S] [Star R] [Star S] (b : R ≃⋆ₐ[ℂ] S) (a x : R) : b (a*x+x*star a) = b a*b x+b x*star (b a) := by simp only [map_add,map_mul,map_star]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem physicalInsideBlock (B : C.HermitianJordanConstituent hs S hF) :
    ∃ (u : ℕ) (t : EndR N →ₗ[ℝ] Mat u) (φ : Space N →ₗ[ℝ] Mat u),
      insideBlock Q (observedBlockAction Q C B.r B.k) t φ := by
  let J := publicData Q
  let u := finrank ℂ B.W
  let H := EuclideanSpace ℂ (Fin u)
  let b := publicBasis N
  let c := (EuclideanSpace.basisFun (Fin u) ℂ).toBasis.equivFun
  let e := B.basis.trans c
  let s := C.blockRepresentation B.r B.k
  let ρ := transportAction B.basis (restrictAction s B.W B.invariant)
  let f := J.representationCandidate hs ρ
  let β := LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin u) ℂ)
  let βr := β.toAlgEquiv.restrictScalars ℝ
  let t := βr.toLinearMap.comp (ρ.toLinearMap.comp (reducedProjection Q))
  let φ := βr.toLinearMap.comp (f.comp b.equivFun.symm.toLinearMap)
  have ht (Z : J.reducedStructureLie) : t (α Z.val) = β (ρ Z) := by
    change β (ρ (reducedProjection Q (α Z.val))) = _
    rw [reducedProjection_apply]
  have hφ (x : PublicHilbert N) : φ (b.equivFun x) = β (f x) := by
    change β (f (b.equivFun.symm (b.equivFun x))) = _
    rw [b.equivFun.symm_apply_apply]
  have hact (Z : J.reducedStructureLie) (v : B.W) :
      t (α Z.val) *ᵥ (e v) = e ((restrictAction s B.W B.invariant Z) v) := by
    rw [ht]
    have h := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin u) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin u) ℂ).toBasis (ρ Z) (B.basis v)
    refine h.trans (congrArg c ?_)
    change B.basis ((restrictAction s B.W B.invariant Z) (B.basis.symm (B.basis v))) = _
    rw [B.basis.symm_apply_apply]
    rfl
  let I := B.W.subtype.comp e.symm.toLinearMap
  have hI (v : Fin u → ℂ) : I.toMatrix' *ᵥ v = I v := LinearMap.toMatrix'_mulVec I v
  have hrho := B.jordan
  change Function.Injective f ∧ f J.unit=1 ∧ J.PreservesJordanProduct f at hrho
  let : Nontrivial B.W := Submodule.nontrivial_iff_ne_bot.mpr B.irreducible.1
  refine ⟨u,t,φ,Module.finrank_pos,B.dimension.1,⟨βr.injective.comp (hrho.1.comp b.equivFun.symm.injective),?_,?_,?_⟩,?_,?_,I.toMatrix',?_,?_,?_⟩
  · rw [← publicData_unit Q,hφ,hrho.2.1,map_one]
  · intro x
    obtain ⟨x,rfl⟩ := b.equivFun.surjective x
    rw [hφ]
    have hh := J.representationCandidate_symmetric hs ρ B.compatible x
    exact (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp hh |>.map β
  · intro x y
    obtain ⟨x,rfl⟩ := b.equivFun.surjective x
    obtain ⟨y,rfl⟩ := b.equivFun.surjective y
    rw [← publicData_product Q,hφ,hφ,hφ]
    change 2 • βr (f _) = _
    rw [hrho.2.2,map_smul,map_add,map_mul,map_mul]
    change (2:ℕ) • ((1/2:ℝ) • _) = _
    rw [two_smul,← add_smul]
    norm_num
    rfl
  · intro x hx
    obtain ⟨x,rfl⟩ := b.equivFun.surjective x
    have hz := trace_zero_of_leftMul Q x hx
    let Z : J.reducedStructureLie := ⟨J.product.product x,J.multiplication_mem_reducedStructureLie hz⟩
    rw [← coordinate_leftMul Q,hφ,show α (J.product.product x) = α Z.val from rfl,ht]
    change βr (J.representationCandidate hs ρ x) = _
    rw [J.representationCandidate_traceless hs ρ hz,map_smul,two_smul ℝ,two_smul ℕ]
    rfl
  · intro Z hZ x
    obtain ⟨Z,rfl⟩ := (LinearMap.toMatrixAlgEquiv (publicBasis N)).surjective Z
    obtain ⟨x,rfl⟩ := b.equivFun.surjective x
    let z : J.reducedStructureLie := ⟨Z,(coordinate_lieCone Q Z).mp hZ⟩
    have hcoord : (α Z) *ᵥ b.equivFun x = b.equivFun (Z x) := LinearMap.toMatrix_mulVec_repr b b Z x
    rw [hcoord,hφ,hφ,show α Z = α z.val from rfl,ht]
    refine (congrArg β (J.representationCandidate_covariance hs ρ B.compatible hrho.2.2 z x)).trans ?_
    exact matrix_star_covariance β (ρ z) (f x)
  · intro v w hv
    rw [hI,hI] at hv
    exact e.symm.injective (B.W.subtype_injective hv)
  · intro Z hZ
    obtain ⟨Z,rfl⟩ := (LinearMap.toMatrixAlgEquiv (publicBasis N)).surjective Z
    let z : J.reducedStructureLie := ⟨Z,(coordinate_lieCone Q Z).mp hZ⟩
    rw [show α Z = α z.val from rfl,observedBlockAction_apply]
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    change (B.r z B.k * I.toMatrix') *ᵥ (e w) = (I.toMatrix' * t (α z.val)) *ᵥ (e w)
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hI,hact,hI]
    change B.r z B.k *ᵥ (e.symm (e w)).val = (e.symm (e ((restrictAction s B.W B.invariant z) w))).val
    rw [e.symm_apply_apply,e.symm_apply_apply]
    rfl
  · intro W hW
    let W' := W.comap e.toLinearMap
    have hi (Z) : Set.MapsTo (restrictAction s B.W B.invariant Z) W' W' := by
      intro v hv
      change e ((restrictAction s B.W B.invariant Z) v) ∈ W
      rw [← hact]
      exact hW _ ((coordinate_lieCone Q _).mpr Z.property) _ hv
    have hmap : W'.map e.toLinearMap = W := Submodule.map_comap_eq_of_surjective e.surjective _
    rcases irreducibleIn_restriction s B.W B.invariant B.irreducible W' hi with hb|ht
    · exact Or.inl (by simpa [hb] using hmap.symm)
    · exact Or.inr (by simpa [ht,Submodule.map_top,e.range] using hmap.symm)

end FiniteMemoryTargets
