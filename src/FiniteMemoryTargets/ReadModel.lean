module

public import FiniteMemoryTargets.ModelCoordinates

/-! Read an arbitrary quasi-realization of the statement interface in any chosen real basis. -/

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory Matrix Module
variable {A E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (b : Basis (Fin N) ℝ E) (M : Model A N) (p : WordLaw A)

def readModel
    (heval : ∀ w, M.readout ⬝ᵥ (wordMatrix M w *ᵥ M.start) = p w) : LinearModel p E where
  letter := (LinearMap.toMatrixAlgEquiv b).symm.toMonoidHom ∘ M.letter
  start := b.equivFun.symm M.start
  readout := b.dualBasis.equivFun.symm M.readout
  eval w := by
    rw [← map_wordMap (LinearMap.toMatrixAlgEquiv b).symm.toMonoidHom M.letter w]
    let F := LinearMap.toMatrixAlgEquiv b
    let T := wordMatrix M w
    have hV := LinearMap.toMatrix_mulVec_repr b b (F.symm T) (b.equivFun.symm M.start)
    change F (F.symm T) *ᵥ b.equivFun (b.equivFun.symm M.start) =
      b.equivFun ((F.symm T) (b.equivFun.symm M.start)) at hV
    rw [F.apply_symm_apply,b.equivFun.apply_symm_apply] at hV
    rw [← wordMatrix_eq]
    change (b.dualBasis.equivFun.symm M.readout) ((F.symm T) (b.equivFun.symm M.start)) = p w
    rw [← dualCoordinates_dot b, b.dualBasis.equivFun.apply_symm_apply, ← hV]
    exact heval w

theorem coordinates_readModel
    (heval : ∀ w, M.readout ⬝ᵥ (wordMatrix M w *ᵥ M.start) = p w) :
    modelCoordinates (readModel b M p heval) b = M := by
  cases M with
  | mk letter start readout =>
    let F := LinearMap.toMatrixAlgEquiv b
    change Model.mk (fun a => F (F.symm (letter a))) (b.equivFun (b.equivFun.symm start))
      (b.dualBasis.equivFun (b.dualBasis.equivFun.symm readout)) = _
    simp only [F.apply_symm_apply,b.equivFun.apply_symm_apply,b.dualBasis.equivFun.apply_symm_apply]

private theorem span_top_of_equiv {X Y T : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (c : X ≃ₗ[ℝ] Y) (f : T → X)
    (h : Submodule.span ℝ (Set.range (fun w => c (f w))) = ⊤) :
    Submodule.span ℝ (Set.range f) = ⊤ := by
  apply top_unique
  intro x _
  have hm : (Submodule.span ℝ (Set.range f)).map c.toLinearMap = ⊤ := by
    rw [Submodule.map_span]
    exact (Set.range_comp c f) ▸ h
  obtain ⟨z,hz,he⟩ := (show c x ∈ (Submodule.span ℝ (Set.range f)).map c.toLinearMap by rw [hm]; trivial)
  exact c.injective he ▸ hz

theorem modelCoordinates_minimal_iff (L : LinearModel p E) : L.Minimal ↔
    Submodule.span ℝ (Set.range fun w => wordMatrix (modelCoordinates L b) w *ᵥ
      (modelCoordinates L b).start) = ⊤ ∧
    Submodule.span ℝ (Set.range fun w => vecMul (modelCoordinates L b).readout
      (wordMatrix (modelCoordinates L b) w)) = ⊤ := by
  refine ⟨modelCoordinates_minimal L b,?_⟩
  rintro ⟨hr,ho⟩
  simp_rw [modelCoordinates_reached] at hr
  simp_rw [modelCoordinates_future] at ho
  exact ⟨span_top_of_equiv b.equivFun _ hr,span_top_of_equiv b.dualBasis.equivFun _ ho⟩

end FiniteMemoryTargets
