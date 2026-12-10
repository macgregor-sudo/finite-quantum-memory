module

public import FiniteMemory.Tools.ZariskiLie
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

@[expose] public section
noncomputable section
namespace FiniteMemory.Amplitudes
open FiniteMemory.Tools Module Set MvPolynomial Matrix NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
local notation "GL" => (End ℝ V)ˣ

private theorem conj_polynomial (X : End ℝ V) (f : Dual ℝ (End ℝ V)) :
    ∃ q : MvPolynomial (ι × ι) ℝ, ∀ g : GL, LinearMap.det g.val = 1 →
      eval (matrixEntries (matrixUnit b g).val) q = f (g.val * X * g⁻¹.val) := by
  let e := LinearMap.toMatrixAlgEquiv b
  let Y := Matrix.mvPolynomialX ι ι ℝ
  let P := Y * (MvPolynomial.C.mapMatrix (e X)) * Y.adjugate
  obtain ⟨p,hp⟩ := exists_eval_linearFunctional (f.comp e.symm.toLinearMap)
  refine ⟨aeval ((fun ij : ι × ι => P ij.1 ij.2)) p, fun g hg => ?_⟩
  let T := (matrixUnit b g).val
  let v := eval (matrixEntries T)
  have hY : v.mapMatrix Y = T := Matrix.mvPolynomialX_mapMatrix_eval T
  have hC : v.mapMatrix (MvPolynomial.C.mapMatrix (e X)) = e X := by ext i j; simp [v]
  have hdet : T.det = 1 := (LinearMap.det_toMatrix b _).trans hg
  have hi : T.adjugate = (matrixUnit b g)⁻¹.val := by
    rw [Matrix.coe_units_inv,Matrix.inv_def,Ring.inverse_eq_inv,hdet,inv_one,one_smul]
  have hP : v.mapMatrix P = e (g.val * X * g⁻¹.val) := by
    dsimp only [P]
    rw [map_mul,map_mul,v.map_adjugate,hY,hC,hi,map_mul,map_mul]
    rfl
  change aeval (matrixEntries T) (aeval ((fun ij : ι × ι => P ij.1 ij.2)) p) = _
  rw [comp_aeval_apply]
  have he : (fun ij => aeval (matrixEntries T) ((fun ij : ι × ι => P ij.1 ij.2) ij)) = matrixEntries (e (g.val * X * g⁻¹.val)) :=
    funext fun ij => congrArg (fun A : Matrix ι ι ℝ => A ij.1 ij.2) hP
  rw [he]
  exact (hp _).trans (congrArg f (e.symm_apply_apply _))

theorem conjugates_submodule_of_zariski (R : Subgroup GL) (W : Submodule ℝ (End ℝ V))
    (hr : ∀ r ∈ R, LinearMap.det r.val = 1)
    (hi : ∀ r ∈ R, ∀ X ∈ W, r.val * X * r⁻¹.val ∈ W)
    (g : GL) (hg : g ∈ relativeZariskiClosure b R) (hd : LinearMap.det g.val = 1)
    (X : End ℝ V) (hX : X ∈ W) : g.val * X * g⁻¹.val ∈ W := by
  apply (Submodule.Quotient.mk_eq_zero W).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro f
  obtain ⟨p,hp⟩ := conj_polynomial b X (f.comp W.mkQ)
  change (f.comp W.mkQ) _ = 0
  rw [← hp g hd]
  apply hg p
  rintro _ ⟨r,hr',rfl⟩
  rw [hp r (hr r hr'),LinearMap.comp_apply,Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero W).mpr (hi r hr' X hX),map_zero]

end FiniteMemory.Amplitudes
