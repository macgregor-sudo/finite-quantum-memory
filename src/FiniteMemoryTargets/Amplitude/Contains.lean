module

public import FiniteMemoryTargets.Amplitude.Observed
public import FiniteMemoryTargets.Amplitude.Inside

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory FiniteMemory.Tools FiniteMemory.Amplitudes FiniteMemory.Jordan Matrix Module
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing

theorem containsOfCorner {A : Type*} {N m : ℕ} (Q : JordanSpace N) (M : Model A N)
    (K : A → List (Mat m)) (x : Mat m) {D : QuotientDatum m (PublicHilbert N)}
    {U : Op m} {hU : IsCP U} {hUU : U*U=U} (C : BlockCorner U hU hUU)
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (B : C.HermitianJordanConstituent (publicData_simple Q) S hF)
    (he : reach K x = D.R)
    (hw : ∀ w, ∃ y : D.R, y.val = reached K x w ∧
      (publicBasis N).equivFun (D.q y) = wordMatrix M w *ᵥ M.start)
    (hc : D.positiveCone = (publicData Q).cone ∨
      D.positiveCone = {v | -v ∈ (publicData Q).cone}) :
    containsAmplitudes Q M K x U := by
  let b := publicBasis N
  let E := LinearEquiv.ofEq (reach K x) D.R he
  let q := b.equivFun.toLinearMap.comp (D.q.comp E.toLinearMap)
  let s := observedBlockAction Q C B.r
  let α := LinearMap.toMatrixAlgEquiv b
  obtain ⟨hR,hq⟩ := S.intertwines (g := 1) hF
  refine ⟨q,?_,?_,?_,C.blockCount,C.blockSize,blockTheta C,s,?_,C.blockSize_sum,physicalBlockAlgebra C,?_,?_,B.k,physicalInsideBlock Q C S hF B⟩
  · intro w
    obtain ⟨y,hy,hw⟩ := hw w
    refine ⟨E.symm y,hy,?_⟩
    change b.equivFun (D.q (E (E.symm y))) = _
    rwa [E.apply_symm_apply]
  · intro y
    let z : D.R := ⟨U (E y), hR (E y)⟩
    refine ⟨E.symm z,rfl,?_⟩
    change b.equivFun (D.q (E (E.symm z))) = b.equivFun (D.q (E y))
    rw [E.apply_symm_apply]
    exact congrArg b.equivFun (hq (E y))
  · have him : q '' {y | (y : Mat m).PosSemidef} = b.equivFun '' D.positiveCone := by
      ext a
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨_,⟨E y,hy,rfl⟩,rfl⟩
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
        refine ⟨E.symm y,hy,?_⟩
        change b.equivFun (D.q (E (E.symm y))) = _
        rw [E.apply_symm_apply]
    rw [him]
    rcases hc with h|h
    · left
      rw [h]
      ext a
      obtain ⟨v,rfl⟩ := b.equivFun.surjective a
      rw [b.equivFun.injective.mem_set_image]
      exact (publicData_square Q v).symm
    · right
      rw [h]
      ext a
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨b.equivFun (-v),(publicData_square Q _).mpr hv,by simp⟩
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨v,rfl⟩ := b.equivFun.surjective a
        exact ⟨-v,by simpa using (publicData_square Q v).mp ha, map_neg _ _⟩
  · intro k
    exact Nat.pos_of_ne_zero ((C.coordinates.size_ne_zero k).out)
  · intro k Z hZ Y hY
    obtain ⟨Z,rfl⟩ := α.surjective Z
    obtain ⟨Y,rfl⟩ := α.surjective Y
    let z := (⟨Z,(coordinate_lieCone Q _).mp hZ⟩ : (publicData Q).reducedStructureLie)
    let y := (⟨Y,(coordinate_lieCone Q _).mp hY⟩ : (publicData Q).reducedStructureLie)
    have hb : α (⁅z,y⁆.val) = α Z * α Y - α Y * α Z := by
      change α (Z*Y-Y*Z) = _
      rw [map_sub,map_mul,map_mul]
    rw [← hb]
    change observedBlockAction Q C B.r k _ = observedBlockAction Q C B.r k (α z.val) * observedBlockAction Q C B.r k (α y.val) - observedBlockAction Q C B.r k (α y.val) * observedBlockAction Q C B.r k (α z.val)
    rw [observedBlockAction_apply,observedBlockAction_apply,observedBlockAction_apply,B.r.map_lie]
    rfl
  · intro Z hZ y
    obtain ⟨Z,rfl⟩ := α.surjective Z
    let z := (⟨Z,(coordinate_lieCone Q _).mp hZ⟩ : (publicData Q).reducedStructureLie)
    obtain ⟨w,hw,ht⟩ := observedTangent Q C S hF B z (E y)
    refine ⟨E.symm w,?_,?_⟩
    · change b.equivFun (D.q (E (E.symm w))) = α Z *ᵥ b.equivFun (D.q (E y))
      rw [E.apply_symm_apply,hw]
      exact (LinearMap.toMatrix_mulVec_repr b b Z _).symm
    · intro k
      change blockTheta C w k = observedBlockAction Q C B.r k (α z.val) * _ + _ * (observedBlockAction Q C B.r k (α z.val))ᴴ
      rw [observedBlockAction_apply]
      exact ht k

end FiniteMemoryTargets
