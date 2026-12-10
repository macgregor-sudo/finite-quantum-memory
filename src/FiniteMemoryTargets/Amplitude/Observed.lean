module

public import FiniteMemoryTargets.Amplitude.LieCoordinates
public import FiniteMemoryTargets.Amplitude.Block

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory FiniteMemory.Tools FiniteMemory.Amplitudes FiniteMemory.Jordan Matrix Module
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

theorem observedTangent {N m : ℕ} (Q : JordanSpace N) {D : QuotientDatum m (PublicHilbert N)}
    {U : Op m} {hU : IsCP U} {hUU : U*U=U} (C : BlockCorner U hU hUU)
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (B : C.HermitianJordanConstituent (publicData_simple Q) S hF)
    (z : (publicData Q).reducedStructureLie) (y : D.R) :
    ∃ w : D.R, D.q w = z.val (D.q y) ∧ ∀ i,
      blockTheta C w i = B.r z i * blockTheta C y i + blockTheta C y i * (B.r z i)ᴴ := by
  let R := IntertwiningSemigroup.cornerReachable D U
  let E := C.reachableEquiv D
  let v : R := ⟨U y,⟨y,y.property,rfl⟩⟩
  have hv : C.quotient S hF (E v) = D.q y := by
    change S.cornerQuotient hF (E.symm (E v)) = _
    rw [E.symm_apply_apply]
    exact S.cornerQuotient_apply_image hF y _
  obtain ⟨w, hw, hq⟩ := B.intertwines z (E v)
  let a := E.symm w
  refine ⟨⟨a.val,S.cornerReachable_le hF a.property⟩, hq.trans (congrArg z.val hv), ?_⟩
  have ha : U a.val = a.val := by
    obtain ⟨x,hx,he⟩ := a.property
    change U x = a.val at he
    rw [← he]
    exact DFunLike.congr_fun hUU x
  have heg : blockTheta C a.val = (E a).val := by
    apply congrArg C.theta
    exact Subtype.ext ha
  rw [heg,show E a = w from E.apply_symm_apply w]
  exact hw

end FiniteMemoryTargets
