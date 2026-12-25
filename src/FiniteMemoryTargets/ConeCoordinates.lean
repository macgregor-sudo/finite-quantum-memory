module

public import FiniteMemoryTargets.ModelCoordinates
public import Mathlib.Topology.Homeomorph.Lemmas

/-! The matrix statement uses the same identity component and determinant as the group `G` of
determinant-one cone automorphisms.
The polynomial conditions defining Zariski density are on these matrices. -/

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory FiniteMemory.Tools FiniteMemory.Jordan Matrix Module Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} (b : Basis (Fin N) ℝ E)
local instance : TopologicalSpace (End ℝ E)ˣ := endUnitTopology

def continuousEndCoordinates : (E →L[ℝ] E) ≃ₐ[ℝ] EndR N :=
  (Module.End.toContinuousLinearMap (𝕜 := ℝ) E).symm.trans (LinearMap.toMatrixAlgEquiv b)

theorem coordinateUnit_embedding : IsEmbedding (fun g : (End ℝ E)ˣ => (matrixUnit b g : EndR N)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let c := endUnitToContinuous (V := E)
  let e := (continuousEndCoordinates b).toLinearEquiv.toContinuousLinearEquiv.toHomeomorph
  have h : (fun g : (End ℝ E)ˣ => (matrixUnit b g : EndR N)) =
      e ∘ Units.val ∘ c := by
    funext g
    change _ = (LinearMap.toMatrixAlgEquiv b)
      ((Module.End.toContinuousLinearMap (𝕜 := ℝ) E).symm
        ((Module.End.toContinuousLinearMap (𝕜 := ℝ) E) (g : End ℝ E)))
    rw [AlgEquiv.symm_apply_apply]
    rfl
  rw [h]
  exact e.isEmbedding.comp (Units.isOpenEmbedding_val.isEmbedding.comp c.injective.isEmbedding_induced)

def squareAutomorphisms (Q : JordanSpace N) : Set (EndR N) :=
  {T | IsUnit T ∧ (fun x => T *ᵥ x) '' squares Q = squares Q}

theorem coordinate_openGroup {J : EuclideanJordanData E} {Q : JordanSpace N}
    (hsq : ∀ x, b.equivFun x ∈ squares Q ↔ x ∈ J.cone) (g : (End ℝ E)ˣ) :
    g ∈ J.openConeAutomorphisms ↔ (matrixUnit b g : EndR N) ∈ squareAutomorphisms Q := by
  let e := b.equivFun
  let u := LinearMap.GeneralLinearGroup.toLinearEquiv g
  have act (x : E) : (matrixUnit b g : EndR N) *ᵥ e x = e (u x) :=
    LinearMap.toMatrix_mulVec_repr b b _ _
  rw [J.mem_openConeAutomorphisms_iff_cone]
  constructor
  · intro hg
    refine ⟨(matrixUnit b g).isUnit,Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,rfl⟩ := e.surjective x
      change (matrixUnit b g : EndR N) *ᵥ e y ∈ squares Q
      rw [act]
      exact (hsq _).mpr ((hg y).mpr ((hsq y).mp hx))
    · intro x hx
      obtain ⟨y,rfl⟩ := e.surjective x
      refine ⟨e (u.symm y), (hsq _).mpr ?_, (act _).trans (congrArg e (u.apply_symm_apply y))⟩
      apply (hg _).mp
      change u (u.symm y) ∈ J.cone
      rw [u.apply_symm_apply]
      exact (hsq y).mp hx
  · rintro ⟨_,him⟩ x
    change u x ∈ J.cone ↔ x ∈ J.cone
    rw [← hsq,← hsq,← act]
    constructor
    · intro h
      obtain ⟨z,hz,he⟩ := him.symm ▸ h
      obtain ⟨y,rfl⟩ := e.surjective z
      change (matrixUnit b g : EndR N) *ᵥ e y = (matrixUnit b g : EndR N) *ᵥ e x at he
      rw [act,act] at he
      exact u.injective (e.injective he) ▸ hz
    · intro h
      exact him ▸ Set.mem_image_of_mem _ h

theorem coordinate_coneGroup {J : EuclideanJordanData E} {Q : JordanSpace N}
    (hsq : ∀ x, b.equivFun x ∈ squares Q ↔ x ∈ J.cone) (g : (End ℝ E)ˣ) :
    g ∈ J.coneGroup ↔ (matrixUnit b g : EndR N) ∈ coneGroup Q := by
  let f (h : (End ℝ E)ˣ) := (matrixUnit b h : EndR N)
  let O := J.openConeAutomorphisms
  let S := squareAutomorphisms Q
  have hi : f '' (O : Set (End ℝ E)ˣ) = S := by
    ext T
    constructor
    · rintro ⟨h,hh,rfl⟩
      exact (coordinate_openGroup b hsq h).mp hh
    · intro hT
      obtain ⟨v,hv⟩ := hT.1
      let h := (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).symm v
      have hh : f h = T := by
        change ((Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv h : (EndR N)ˣ) : EndR N) = T
        rw [MulEquiv.apply_symm_apply, hv]
      refine ⟨h,(coordinate_openGroup b hsq h).mpr ?_,hh⟩
      change f h ∈ S
      rwa [hh]
  let H : O ≃ₜ S := ((coordinateUnit_embedding b).homeomorphImage O).trans (.setCongr hi)
  have hco (h : O) : ((H h : S) : EndR N) = f h := rfl
  have oneS : (1 : EndR N) ∈ S := by
    change IsUnit (1 : EndR N) ∧ _
    exact ⟨isUnit_one,by simp⟩
  have hone : H (1 : O) = ⟨1,oneS⟩ := Subtype.ext (map_one (LinearMap.toMatrixAlgEquiv b))
  have hd : (f g).det = LinearMap.det (g : End ℝ E) := LinearMap.det_toMatrix b _
  rw [J.mem_coneGroup]
  change (_ = 1 ∧ _) ↔ ( (f g).det = 1 ∧ f g ∈ connectedComponentIn S 1 )
  rw [hd, connectedComponentIn_eq_image oneS]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h,rfl,hc⟩
    exact ⟨H h, hone ▸ H.continuous.mapsTo_connectedComponent 1 hc,hco h⟩
  · rintro ⟨y,hy,he⟩
    refine ⟨H.symm y,?_,?_⟩
    · apply (coordinateUnit_embedding b).injective
      change f (H.symm y) = f g
      rw [← hco,H.apply_symm_apply]
      exact he
    · rw [← hone] at hy
      simpa only [H.symm_apply_apply] using H.symm.continuous.mapsTo_connectedComponent _ hy

end FiniteMemoryTargets
