module

public import FiniteMemory.Discussion.TraceClass
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

noncomputable section

open scoped ComplexStarModule
open AlbertSequential.HilbertTrace

namespace FiniteMemory

variable {A H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H)

/-- The full complex trace-class carrier represented by its unique two
self-adjoint trace-class parts. -/
abbrev ComplexTraceClass := signedFiniteTrace b × signedFiniteTrace b

def complexTraceOperator (X : ComplexTraceClass b) : H →L[ℂ] H :=
  X.1.val + Complex.I • X.2.val

theorem complexTraceOperator_injective : Function.Injective (complexTraceOperator b) := by
  have hre (X : ComplexTraceClass b) :
      ((ℜ (complexTraceOperator b X)) : H →L[ℂ] H) = X.1.val := by
    unfold complexTraceOperator
    rw [map_add, realPart_I_smul, (signedFiniteTrace_isSelfAdjoint b X.2).imaginaryPart, neg_zero, add_zero]
    exact (signedFiniteTrace_isSelfAdjoint b X.1).coe_realPart
  have him (X : ComplexTraceClass b) :
      ((ℑ (complexTraceOperator b X)) : H →L[ℂ] H) = X.2.val := by
    unfold complexTraceOperator
    rw [map_add, imaginaryPart_I_smul, (signedFiniteTrace_isSelfAdjoint b X.1).imaginaryPart, zero_add]
    exact (signedFiniteTrace_isSelfAdjoint b X.2).coe_realPart
  intro X Y he
  exact Prod.ext (Subtype.ext ((hre X).symm.trans ((congrArg (fun Z => (ℜ Z : H →L[ℂ] H)) he).trans (hre Y))))
    (Subtype.ext ((him X).symm.trans ((congrArg (fun Z => (ℑ Z : H →L[ℂ] H)) he).trans (him Y))))

/-- Membership of a bounded operator in the complex trace class. -/
def IsComplexTraceClass (T : H →L[ℂ] H) : Prop :=
  (ℜ T : H →L[ℂ] H) ∈ signedFiniteTrace b ∧ (ℑ T : H →L[ℂ] H) ∈ signedFiniteTrace b

theorem complexTraceOperator_range :
    Set.range (complexTraceOperator b) = {T | IsComplexTraceClass b T} := by
  ext T
  constructor
  · rintro ⟨X, rfl⟩
    change (ℜ (complexTraceOperator b X) : H →L[ℂ] H) ∈ signedFiniteTrace b ∧
      (ℑ (complexTraceOperator b X) : H →L[ℂ] H) ∈ signedFiniteTrace b
    refine ⟨?_, ?_⟩
    · unfold complexTraceOperator
      rw [map_add, realPart_I_smul, (signedFiniteTrace_isSelfAdjoint b X.2).imaginaryPart,
        neg_zero, add_zero, (signedFiniteTrace_isSelfAdjoint b X.1).coe_realPart]
      exact X.1.property
    · unfold complexTraceOperator
      rw [map_add, imaginaryPart_I_smul, (signedFiniteTrace_isSelfAdjoint b X.1).imaginaryPart,
        zero_add, (signedFiniteTrace_isSelfAdjoint b X.2).coe_realPart]
      exact X.2.property
  · intro h
    exact ⟨(⟨_, h.1⟩, ⟨_, h.2⟩), realPart_add_I_smul_imaginaryPart T⟩

/-- The complex trace agrees with the diagonal trace on each part. -/
def complexTrace (X : ComplexTraceClass b) : ℂ :=
  (signedTrace b X.1 : ℂ) + Complex.I * (signedTrace b X.2 : ℂ)

def complexHilbertKrausMap (K : List (H →L[ℂ] H)) :
    Module.End ℝ (ComplexTraceClass b) :=
  (hilbertKrausMap b K).prodMap (hilbertKrausMap b K)

theorem complexHilbertKrausMap_apply (K : List (H →L[ℂ] H)) (X : ComplexTraceClass b) :
    complexTraceOperator b (complexHilbertKrausMap b K X) =
      (K.map (fun V => V * complexTraceOperator b X * star V)).sum := by
  change (hilbertKrausMap b K X.1).val + Complex.I • (hilbertKrausMap b K X.2).val = _
  simp only [hilbertKrausMap_apply, complexTraceOperator]
  induction K with
  | nil => simp
  | cons V K ih =>
    simp only [List.map_cons, List.sum_cons, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at ih
    rw [← ih]
    abel

namespace HilbertKrausModel

variable {b} (M : HilbertKrausModel A b)

def complexBranch (w : List A) : ComplexTraceClass b :=
  wordMap (fun a => complexHilbertKrausMap b (M.kraus a)) w (M.start, 0)

theorem complexBranch_eq (w : List A) : M.complexBranch w = (M.branch w, 0) := by
  have h (v : List A) (X Y : signedFiniteTrace b) :
      wordMap (fun a => complexHilbertKrausMap b (M.kraus a)) v (X,Y) =
        (wordMap M.letter v X, wordMap M.letter v Y) := by
    induction v generalizing X Y with
    | nil => rfl
    | cons a v ih => exact ih (M.letter a X) (M.letter a Y)
  rw [complexBranch, h, map_zero]
  rfl

theorem complexBranch_readout (w : List A) : complexTrace b (M.complexBranch w) = (M.law w : ℂ) := by
  rw [complexBranch_eq]
  simp only [complexTrace, map_zero, Complex.ofReal_zero, mul_zero, add_zero, law_apply]

theorem complex_trace_normalized [Fintype A] (h : M.Normalized) (X : ComplexTraceClass b) :
    complexTrace b ((∑ a, complexHilbertKrausMap b (M.kraus a)) X) = complexTrace b X := by
  have he (j : Finset A) :
      (∑ a ∈ j, complexHilbertKrausMap b (M.kraus a) X) =
        ((∑ a ∈ j, M.letter a X.1), (∑ a ∈ j, M.letter a X.2)) := by
    classical
    induction j using Finset.induction_on with
    | empty => rfl
    | insert a j ha ih => simp only [Finset.sum_insert ha, ih]; rfl
  rw [LinearMap.sum_apply, he]
  unfold complexTrace
  simp only [← LinearMap.sum_apply, h X.1, h X.2]

end HilbertKrausModel

end FiniteMemory
