module

public import FiniteMemoryTargets.ConeCoordinates

/-! Finite word closures, both directions of invertible updates, and polynomial density
commute with passing to the coefficient matrices. -/

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory FiniteMemory.Tools FiniteMemory.Jordan Matrix Module Topology
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : WordLaw A} {N : ℕ} (L : LinearModel p E) (b : Basis (Fin N) ℝ E)

theorem coordinate_closedWords (T : End ℝ E) : T ∈ L.closedWordSemigroup ↔
    (LinearMap.toMatrixAlgEquiv b) T ∈ closedWords (modelCoordinates L b) := by
  let l := Module.End.toContinuousLinearMap (𝕜 := ℝ) E
  let h := (continuousEndCoordinates b).toLinearEquiv.toContinuousLinearEquiv.toHomeomorph
  let S := (L.rescaledWords.map l.toMonoidHom : Set (E →L[ℝ] E))
  have hh (U : End ℝ E) : h (l U) = (LinearMap.toMatrixAlgEquiv b) U := by
    change (LinearMap.toMatrixAlgEquiv b) (l.symm (l U)) = _
    rw [l.symm_apply_apply]
  have him : h '' S = {U | ∃ (c : ℝ) (w : List A), 0 < c ∧
      U = c • wordMatrix (modelCoordinates L b) w} := by
    ext M
    constructor
    · rintro ⟨_,⟨_,⟨c,w,hc,rfl⟩,rfl⟩,rfl⟩
      refine ⟨c,w,hc,?_⟩
      change h (l (c • L.wordMap w)) = _
      rw [hh,map_smul,modelCoordinates_word]
    · rintro ⟨c,w,hc,rfl⟩
      refine ⟨l (c • L.wordMap w),⟨c • L.wordMap w,⟨c,w,hc,rfl⟩,rfl⟩,?_⟩
      rw [hh,map_smul,modelCoordinates_word]
  change l T ∈ closure S ↔ _ ∈ closure _
  rw [← him,← h.image_closure,← hh]
  exact (h.injective.mem_set_image).symm

theorem coordinate_unitWord (g : (End ℝ E)ˣ) : g ∈ L.wordUnits ↔
    unitWord (modelCoordinates L b) (matrixUnit b g : EndR N) := by
  change (_ ∈ L.closedWordSemigroup ∧ _ ∈ L.closedWordSemigroup) ↔ _
  rw [coordinate_closedWords, coordinate_closedWords]
  constructor
  · rintro ⟨hg,hi⟩
    exact ⟨hg,(matrixUnit b g⁻¹ : EndR N),hi,by simp,by simp⟩
  · rintro ⟨hg,T,hT,hr,_⟩
    refine ⟨hg,?_⟩
    have he : (matrixUnit b g⁻¹ : EndR N) = T := by
      calc
        _ = (matrixUnit b g⁻¹ : EndR N) * 1 := (mul_one _).symm
        _ = ((matrixUnit b g⁻¹ : EndR N) * (matrixUnit b g : EndR N)) * T := by rw [← hr,mul_assoc]
        _ = T := by simp
    change (matrixUnit b g⁻¹ : EndR N) ∈ closedWords (modelCoordinates L b)
    rwa [he]

theorem coordinate_density {J : EuclideanJordanData E} {Q : JordanSpace N}
    (hsq : ∀ x, b.equivFun x ∈ squares Q ↔ x ∈ J.cone) :
    L.DenseWordUnitsIn b J.coneGroup ↔
    ∀ f : MvPolynomial (Fin N × Fin N) ℝ, let ev (g : EndR N) := MvPolynomial.eval (fun ij => g ij.1 ij.2) f
      (∀ g ∈ coneGroup Q, unitWord (modelCoordinates L b) g → ev g = 0) →
        ∀ g ∈ coneGroup Q, ev g = 0 := by
  constructor
  · intro hd f
    dsimp only
    intro hf T hT
    have hdet : T.det = 1 := hT.1
    have hunit : IsUnit T := T.isUnit_iff_isUnit_det.mpr (by rw [hdet]; exact isUnit_one)
    let g := (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).symm hunit.unit
    have hg : (matrixUnit b g : EndR N) = T := by
      change ((Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv g : (EndR N)ˣ) : EndR N) = _
      rw [MulEquiv.apply_symm_apply,hunit.unit_spec]
    rw [← hg] at hT ⊢
    apply hd ((coordinate_coneGroup b hsq g).mpr hT) f
    rintro _ ⟨u,hu,rfl⟩
    exact hf _ ((coordinate_coneGroup b hsq u).mp hu.2) ((coordinate_unitWord L b u).mp hu.1)
  · intro hd g hg f hf
    apply hd f _ _ ((coordinate_coneGroup b hsq g).mp hg)
    intro T hT hw
    have hdet : T.det = 1 := hT.1
    have hunit : IsUnit T := T.isUnit_iff_isUnit_det.mpr (by rw [hdet]; exact isUnit_one)
    let u := (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).symm hunit.unit
    have hu : (matrixUnit b u : EndR N) = T := by
      change ((Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv u : (EndR N)ˣ) : EndR N) = _
      rw [MulEquiv.apply_symm_apply,hunit.unit_spec]
    rw [← hu] at hT hw ⊢
    exact hf _ ⟨u,⟨(coordinate_unitWord L b u).mpr hw,(coordinate_coneGroup b hsq u).mpr hT⟩,rfl⟩

end FiniteMemoryTargets
