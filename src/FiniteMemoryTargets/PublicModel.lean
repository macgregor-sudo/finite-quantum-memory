module

public import FiniteMemoryTargets.PublicJordan
public import FiniteMemoryTargets.ReadModel
public import FiniteMemoryTargets.WordCoordinates

/-! Translation of the function on words of the statement interface, used by
`amplitudes_of_realization`, `stationary_memory_classification` and `albert_record_separation`. -/

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory FiniteMemory.Tools Matrix Module
variable {A : Type*} {N : ℕ} {Q : JordanSpace N} {M : Model A N} {p : List A → ℝ}
    (hp : models M p Q)

def lawOfModels : WordLaw A := ⟨p,fun w => (hp.2.1 w).1,hp.1⟩
def nativeModelOf : LinearModel (lawOfModels hp) (PublicHilbert N) :=
  readModel (publicBasis N) M (lawOfModels hp) (fun w => (hp.2.1 w).2)

theorem nativeModelOf_coordinates : modelCoordinates (nativeModelOf hp) (publicBasis N) = M :=
  coordinates_readModel _ _ _ _

theorem nativeModelOf_minimal : (nativeModelOf hp).Minimal := by
  apply (modelCoordinates_minimal_iff (publicBasis N) (lawOfModels hp) (nativeModelOf hp)).mpr
  rw [nativeModelOf_coordinates]
  exact ⟨hp.2.2.1,hp.2.2.2.1⟩

theorem nativeModelOf_dense : (nativeModelOf hp).DenseWordUnitsIn (publicBasis N) (publicData Q).coneGroup := by
  apply (coordinate_density (nativeModelOf hp) (publicBasis N) (publicData_square Q)).mpr
  rw [nativeModelOf_coordinates]
  exact hp.2.2.2.2

theorem nativeModelOf_letters
    (hl : ∀ a, ∃ c : ℝ, 0 < c ∧ ∃ g ∈ coneGroup Q, M.letter a = c • g) :
    ∀ a, ∃ (c : ℝ) (g : (End ℝ (PublicHilbert N))ˣ),
      0 < c ∧ g ∈ (publicData Q).coneGroup ∧ (nativeModelOf hp).letter a = c • g.val := by
  intro a
  obtain ⟨c,hc,T,hT,he⟩ := hl a
  let b := publicBasis N
  let F := LinearMap.toMatrixAlgEquiv b
  have hd : T.det = 1 := hT.1
  have hu : IsUnit T := T.isUnit_iff_isUnit_det.mpr (by rw [hd];exact isUnit_one)
  let g := (Units.mapEquiv F.toMulEquiv).symm hu.unit
  have hTg : (matrixUnit b g : EndR N) = T := by
    change ((Units.mapEquiv F.toMulEquiv g : (EndR N)ˣ) : EndR N) = _
    rw [MulEquiv.apply_symm_apply,hu.unit_spec]
  refine ⟨c,g,hc,(coordinate_coneGroup b (publicData_square Q) g).mpr (hTg.symm ▸ hT),?_⟩
  apply F.injective
  change F (F.symm (M.letter a)) = F (c • (g : End ℝ (PublicHilbert N)))
  rw [F.apply_symm_apply,map_smul]
  exact he.trans (congrArg (c • ·) hTg.symm)

theorem nativeModelOf_stationarity [Fintype A]
    (hs : ∀ w, (∑ a, p (a :: w)) = p w ∧ (∑ a, p (w ++ [a])) = p w) :
    (lawOfModels hp).Normalized ∧ (lawOfModels hp).Stationary :=
  ⟨fun w => (hs w).2,fun w => (hs w).1⟩

end FiniteMemoryTargets
