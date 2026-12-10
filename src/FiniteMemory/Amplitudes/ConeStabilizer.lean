module

public import FiniteMemory.Amplitudes.AlgebraicCone
public import FiniteMemory.Tools.SemialgebraicGroup

@[expose] public section
noncomputable section
open Matrix Set MvPolynomial TauCeti FiniteMemory.Tools
namespace FiniteMemory.Amplitudes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Invertible real matrices preserving membership in the given set. -/
def matrixSetStabilizer (S : Set (ι → ℝ)) : Subgroup (Matrix ι ι ℝ)ˣ where
  carrier := {g | ∀ x, (g.val *ᵥ x ∈ S ↔ x ∈ S)}
  one_mem' := by simp
  mul_mem' {g h} hg hh x := by
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hg, hh]
  inv_mem' {g} hg x := by
    have h := hg ((g⁻¹).val *ᵥ x)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at h
    exact h.symm

theorem isSemialgebraic_matrixSetStabilizer {S : Set (ι → ℝ)} (hs : IsSemialgebraic S) :
    IsSemialgebraicMatrixSubgroup (matrixSetStabilizer S) := by
  classical
  let action (z : (ι × ι) ⊕ ι → ℝ) (i : ι) := ∑ j, z (.inl (i,j)) * z (.inr j)
  let p (i : ι) : MvPolynomial ((ι × ι) ⊕ ι) ℝ := ∑ j, X (.inl (i,j)) * X (.inr j)
  have hAct : IsSemialgebraic (action ⁻¹' S) := by simpa [action,p] using hs.preimage_eval p
  let val (z : (ι × ι) ⊕ ι → ℝ) := z ∘ Sum.inr
  have hVal : IsSemialgebraic (val ⁻¹' S) := hs.preimage_comp Sum.inr
  let bad := ((action ⁻¹' S) \ (val ⁻¹' S)) ∪ ((val ⁻¹' S) \ (action ⁻¹' S))
  have hbad : IsSemialgebraic bad := (hAct.sdiff hVal).union (hVal.sdiff hAct)
  let poly : Matrix ι ι (MvPolynomial (ι × ι) ℝ) := of fun i j => X (i,j)
  have hdet (y : ι × ι → ℝ) : eval y poly.det = (of fun i j => y (i,j)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [poly]
  change IsSemialgebraic _
  convert (isSemialgebraic_eval_ne_zero poly.det).inter hbad.image_comp_inl.compl using 1
  ext y
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨?_, ?_⟩
    · change eval _ poly.det ≠ 0
      rw [hdet]
      exact (g.val.isUnit_iff_isUnit_det.mp g.isUnit).ne_zero
    · rintro ⟨z,hz,he⟩
      have h := hg (val z)
      have hact : action z = g.val *ᵥ val z := by
        funext i
        change (∑ j, z (.inl (i,j)) * _) = _
        simp only [Matrix.mulVec, dotProduct, val, Function.comp_apply]
        exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (congrFun he (i,j))
      change (action z ∈ S ∧ val z ∉ S) ∨ (val z ∈ S ∧ action z ∉ S) at hz
      rw [hact] at hz
      tauto
  · rintro ⟨hd,hb⟩
    change eval y poly.det ≠ 0 at hd
    rw [hdet] at hd
    let M : Matrix ι ι ℝ := of fun i j => y (i,j)
    have hM : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
    refine ⟨hM.unit, ?_, by change matrixEntries hM.unit.val = y; rw [hM.unit_spec]; rfl⟩
    intro x
    rw [hM.unit_spec]
    have hn : Sum.elim y x ∉ bad := fun hm => hb ⟨Sum.elim y x,hm,rfl⟩
    change ¬ ((M *ᵥ x ∈ S ∧ x ∉ S) ∨ (x ∈ S ∧ M *ᵥ x ∉ S)) at hn
    tauto

end FiniteMemory.Amplitudes
