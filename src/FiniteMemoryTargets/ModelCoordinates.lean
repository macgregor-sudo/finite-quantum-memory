module

public import FiniteMemoryTargets.JordanCoordinates
public import FiniteMemory.Amplitudes.DenseAlbertFixed
public import Mathlib.LinearAlgebra.Dual.Basis

/-! Basis coordinates for a minimal quasi-realization, including the statement that the
covectors of future words span the dual. -/

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory Matrix Module

variable {A E : Type*} [AddCommGroup E] [Module ℝ E] {p : WordLaw A} {N : ℕ}
    (L : LinearModel p E) (b : Basis (Fin N) ℝ E)

def modelCoordinates : Model A N where
  letter a := (LinearMap.toMatrixAlgEquiv b) (L.letter a)
  start := b.equivFun L.start
  readout := b.dualBasis.equivFun L.readout

private theorem fold_letter {M : Type*} [Monoid M] (f : A → M) (w : List A) (y : M) :
    w.foldl (fun t a => f a * t) y = FiniteMemory.wordMap f w * y := by
  induction w generalizing y with
  | nil => simp
  | cons a w ih => simp only [List.foldl_cons, ih, FiniteMemory.wordMap_cons, mul_assoc]

theorem wordMatrix_eq (M : Model A N) (w : List A) :
    wordMatrix M w = FiniteMemory.wordMap M.letter w := by rw [wordMatrix,fold_letter,mul_one]

theorem modelCoordinates_word (w : List A) :
    wordMatrix (modelCoordinates L b) w = (LinearMap.toMatrixAlgEquiv b) (L.wordMap w) := by
  rw [wordMatrix, fold_letter, mul_one]
  exact (map_wordMap (LinearMap.toMatrixAlgEquiv b).toMonoidHom L.letter w).symm

theorem dualCoordinates_dot (f : Dual ℝ E) (x : E) :
    b.dualBasis.equivFun f ⬝ᵥ b.equivFun x = f x := by
  rw [← b.sum_repr x]
  conv_rhs => rw [map_sum]
  rw [b.sum_repr x]
  simp only [dotProduct,b.dualBasis_equivFun,b.equivFun_apply,map_smul,smul_eq_mul,mul_comm]

theorem modelCoordinates_reached (w : List A) :
    wordMatrix (modelCoordinates L b) w *ᵥ (modelCoordinates L b).start =
      b.equivFun (L.wordMap w L.start) := by
  rw [modelCoordinates_word]
  exact LinearMap.toMatrix_mulVec_repr b b _ _

theorem modelCoordinates_future (w : List A) :
    vecMul (modelCoordinates L b).readout (wordMatrix (modelCoordinates L b) w) =
      b.dualBasis.equivFun (L.readout.comp (L.wordMap w)) := by
  rw [modelCoordinates_word]
  funext j
  change b.dualBasis.equivFun L.readout ⬝ᵥ (fun i => _) = _
  rw [b.dualBasis_equivFun]
  simpa only [LinearMap.toMatrixAlgEquiv_apply,Basis.equivFun_apply,LinearMap.comp_apply]
    using dualCoordinates_dot b L.readout (L.wordMap w (b j))

theorem modelCoordinates_probability (w : List A) :
    (modelCoordinates L b).readout ⬝ᵥ (wordMatrix (modelCoordinates L b) w *ᵥ
      (modelCoordinates L b).start) = p w := by
  rw [modelCoordinates_reached]
  exact (dualCoordinates_dot b L.readout _).trans (L.eval w)

theorem modelCoordinates_minimal (hL : L.Minimal) :
    Submodule.span ℝ (Set.range fun w => wordMatrix (modelCoordinates L b) w *ᵥ
      (modelCoordinates L b).start) = ⊤ ∧
    Submodule.span ℝ (Set.range fun w => vecMul (modelCoordinates L b).readout
      (wordMatrix (modelCoordinates L b) w)) = ⊤ := by
  constructor
  · simp_rw [modelCoordinates_reached]
    rw [show (Set.range fun w => b.equivFun (L.wordMap w L.start)) =
      b.equivFun '' (Set.range fun w => L.wordMap w L.start) from Set.range_comp _ _]
    exact (Submodule.map_span b.equivFun.toLinearMap _).symm.trans
      (by change L.reachable.map b.equivFun.toLinearMap = ⊤
          rw [hL.1,Submodule.map_top,b.equivFun.range])
  · simp_rw [modelCoordinates_future]
    rw [show (Set.range fun w => b.dualBasis.equivFun (L.readout.comp (L.wordMap w))) =
      b.dualBasis.equivFun '' (Set.range fun w => L.readout.comp (L.wordMap w)) from Set.range_comp _ _]
    exact (Submodule.map_span b.dualBasis.equivFun.toLinearMap _).symm.trans
      (by change L.observable.map b.dualBasis.equivFun.toLinearMap = ⊤
          rw [hL.2,Submodule.map_top,b.dualBasis.equivFun.range])

end FiniteMemoryTargets
