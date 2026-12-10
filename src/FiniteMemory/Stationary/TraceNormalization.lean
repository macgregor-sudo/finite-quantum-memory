module

public import FiniteMemory.Corner.Realization
public import FiniteMemory.Corner.Schwarz
public import FiniteMemory.Core.PairingRank

/-! Joint trace normalization on Hermitian inputs implies complex trace preservation on every matrix. -/
@[expose] public section
noncomputable section
namespace FiniteMemory
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator ComplexStarModule

private theorem hermitian_real_trace {d} {X : ComplexMatrix d} (hX : X.IsHermitian) :
    ((X.trace.re : ℝ) : ℂ) = X.trace := by
  simpa only [mul_one] using hermitian_pairing_trace_real hX (Matrix.isHermitian_one (n := Fin d) (α := ℂ))

theorem CPRealization.complex_trace_normalized {A : Type*} [Fintype A] {p : WordLaw A} {d}
    (C : CPRealization p d) (h : C.Normalized) (Y : ComplexMatrix d) :
    ((∑ a, C.letter a) Y).trace = Y.trace := by
  let F := ∑ a, C.letter a
  have herm {X : ComplexMatrix d} (hX : X.IsHermitian) : (F X).IsHermitian := by
    change (F X).conjTranspose = F X
    simp only [F,_root_.sum_apply,Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ => ((C.letter_cp a).map_conjTranspose X).symm.trans
      (congrArg (C.letter a) hX.eq)
  have he (x : selfAdjoint (ComplexMatrix d)) : (F x).trace = (x : ComplexMatrix d).trace :=
    (hermitian_real_trace (herm x.property)).symm.trans
      ((congrArg (fun t : ℝ => (t : ℂ)) (h x x.property)).trans (hermitian_real_trace x.property))
  let x := ℜ Y
  let y := ℑ Y
  have hY : (x : ComplexMatrix d) + Complex.I • (y : ComplexMatrix d) = Y := realPart_add_I_smul_imaginaryPart Y
  change (F Y).trace = Y.trace
  rw [← hY,map_add,map_smul,trace_add,trace_add,trace_smul,trace_smul,he x,he y]

end FiniteMemory
