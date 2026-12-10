module

public import FiniteMemory.Discussion.QuaternionicAmplitudeUniqueness

/-! The quaternionic defining representation supplies the required highest weight for each
compatible Cartan. -/

@[expose] public section
noncomputable section

open scoped Quaternion FiniteMemory BigOperators Matrix TensorProduct
open Module LieAlgebra LieAlgebra.SpecialLinear LieModule TauCeti FiniteMemory.Jordan FiniteMemory.Tools
open FiniteMemory.Amplitudes
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {r : ℕ} (C : HermitianMatrixCoordinates J.product ℍ[ℝ] (r+1))

local notation "N" => Fin (r+1)
local notation "D" => Fin (2*r+2)
local notation "SL" => sl D ℂ
set_option hygiene false in
local notation "L" => (ℂ ⊗[ℝ] J.reducedStructureLie)

/-- The defining complex Lie action in the same ordered coordinates as the complexification. -/
def quaternionicDefiningComplexAction (hJ : J.IsSimple) (hn : 2 ≤ r+1) :
    L →ₗ⁅ℂ⁆ End ℂ (D → ℂ) :=
  (standardGeneralLinearAction.comp (SL).incl).comp
    (C.quaternionicOrderedConeComplexification hJ hn).toLieHom

theorem quaternionicDefiningComplexAction_apply (hJ : J.IsSimple) (hn : 2 ≤ r+1) (Z : L)
    (x : D → ℂ) : C.quaternionicDefiningComplexAction hJ hn Z x =
      (C.quaternionicOrderedConeComplexification hJ hn Z).val.mulVec x := rfl

/-- The infinitesimal quaternionic defining representation before extension of scalars. -/
def quaternionicDefiningRealAction (hJ : J.IsSimple) (hn : 2 ≤ r+1) :
    J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ (D → ℂ) where
  toFun Z := C.quaternionicDefiningComplexAction hJ hn (1 ⊗ₜ[ℝ] Z)
  map_add' Z W := by rw [TensorProduct.tmul_add,map_add]
  map_smul' t Z := by
    change C.quaternionicDefiningComplexAction hJ hn (1 ⊗ₜ[ℝ] (t • Z)) =
      t • C.quaternionicDefiningComplexAction hJ hn (1 ⊗ₜ[ℝ] Z)
    have h : ((1 : ℂ) ⊗ₜ[ℝ] (t • Z) : L) = (t : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Z) := by
      calc
        _ = (t • (1 : ℂ)) ⊗ₜ[ℝ] Z := by
          rw [TensorProduct.tmul_smul]
          exact TensorProduct.smul_tmul' (R := ℝ) t (1 : ℂ) Z
        _ = (t : ℂ) ⊗ₜ[ℝ] Z := by rw [Complex.real_smul,mul_one]
        _ = _ := by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [h,map_smul]
    rfl
  map_lie' {X Y} := by
    rw [← LieHom.map_lie,LieAlgebra.ExtendScalars.bracket_tmul,one_mul]

theorem quaternionicDefiningRealAction_complexifies (hJ : J.IsSimple) (hn : 2 ≤ r+1) :
    complexifyLieHom (C.quaternionicDefiningRealAction hJ hn) = C.quaternionicDefiningComplexAction hJ hn := by
  apply LieHom.ext
  intro X
  induction X using TensorProduct.inductionOn with
  | tmul z Z =>
    rw [complexifyLieHom_tmul]
    change z • C.quaternionicDefiningComplexAction hJ hn (1 ⊗ₜ[ℝ] Z) = _
    rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  | add U V hU hV => rw [map_add,map_add,hU,hV]

variable [IsKilling ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- Every compatible choice of Cartan and chamber gives a highest vector of the defining
quaternionic action, and its restricted weight is exactly the first frame coordinate. -/
theorem quaternionicDefining_hasFirstHighest (hJ : J.IsSimple) (hn : 2 ≤ r+1)
    (base : (IsKilling.rootSystem H).Base)
    (iota : ∀ a : N → ℝ, (∑ i, a i = 0) → H)
    (hiota : ∀ a ha, (iota a ha : L) = 1 ⊗ₜ[ℝ] C.diagonalFrame.diagonalElement a ha)
    (hchamber : ∀ a ha, Antitone a → ∀ j ∈ base.support,
      0 ≤ (((IsKilling.rootSystem H).root j) (iota a ha)).re) :
    let f := C.quaternionicDefiningComplexAction hJ hn
    let _ : LieRingModule L (D → ℂ) := LieRingModule.compLieHom _ f
    let _ : LieModule ℂ L (D → ℂ) := LieModule.compLieHom _ f
    LieModule.IsIrreducible ℂ L (D → ℂ) ∧
      ∃ (μ : Dual ℂ H) (v : D → ℂ), IsHighestWeightVector base μ v ∧ IsDominantIntegral base μ ∧
        ∀ a ha, μ (iota a ha) = (a 0 : ℂ) := by
  let f := C.quaternionicDefiningComplexAction hJ hn
  let G := C.quaternionicOrderedConeComplexification hJ hn
  let : LieRingModule L (D → ℂ) := LieRingModule.compLieHom _ f
  let : LieModule ℂ L (D → ℂ) := LieModule.compLieHom _ f
  have hf (X : L) (v : D → ℂ) : f X v = (G X).val.mulVec v := rfl
  have irr : LieModule.IsIrreducible ℂ L (D → ℂ) := by
    apply LieModule.IsIrreducible.mk
    intro W hW
    have h := stable_under_elementary_eq_bot_or_top (by omega : 2 ≤ 2*r+2) W.toSubmodule (fun i j hij v hv => by
      let X : SL := single i j hij 1
      have hm := W.lie_mem (x := G.symm X) hv
      change f (G.symm X) v ∈ W at hm
      rw [hf,LieEquiv.apply_symm_apply] at hm
      exact hm)
    rcases h with h | h
    · exact False.elim (hW (LieSubmodule.toSubmodule_injective h))
    · exact LieSubmodule.toSubmodule_injective h
  let : LieModule.IsIrreducible ℂ L (D → ℂ) := irr
  obtain ⟨μ,v,hv,hgen⟩ := exists_isHighestWeightVector_and_lieSpan_eq_top (M := (D → ℂ)) base
  obtain ⟨k,hk⟩ : ∃ k : D, v k ≠ 0 := Function.ne_iff.mp hv.ne_zero
  have hdiag (a : N → ℝ) (ha : ∑ i, a i = 0) (x : D → ℂ) :
      f (iota a ha : L) x = (Matrix.diagonal fun j : D => (a (quaternionicPair (r+1) j) : ℂ)).mulVec x := by
    rw [hf,hiota,C.quaternionicOrderedConeComplexification_frameDiagonal]
    rfl
  have hcoord (a : N → ℝ) (ha : ∑ i, a i = 0) : μ (iota a ha) = (a (quaternionicPair (r+1) k) : ℂ) := by
    have he := hv.lie_eq_smul (iota a ha)
    change f (iota a ha : L) v = _ at he
    rw [hdiag] at he
    have hh := congrFun he k
    rw [Matrix.mulVec_diagonal] at hh
    change (a (quaternionicPair (r+1) k) : ℂ) * v k = μ (iota a ha) * v k at hh
    exact (mul_right_cancel₀ hk hh).symm
  let a (i : N) : ℝ := (if i = 0 then (r+1 : ℝ) else 0) - 1
  have ha : ∑ i, a i = 0 := by simp [a,Finset.sum_sub_distrib]
  have hord : Antitone a := by
    intro i j hij
    by_cases hj : j = 0
    · subst j
      have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hij)
      rw [hi]
    · have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      by_cases hi : i = 0 <;> simp [a,hj,hi] <;> linarith
  let w : D → ℂ := Pi.single 0 1
  have hw : w ≠ 0 := by intro h; have hh := congrFun h (0 : D); simp [w] at hh
  have hx₀ : quaternionicPair (r+1) (0 : D) = 0 := by apply Fin.ext; simp
  have hev : (f (iota a ha : L)).HasEigenvalue (a 0 : ℂ) := by
    apply End.hasEigenvalue_of_hasEigenvector
    refine ⟨End.mem_eigenspace_iff.mpr ?_,hw⟩
    rw [hdiag]
    change (Matrix.diagonal fun j : D => (a (quaternionicPair (r+1) j) : ℂ)).mulVec
      (Pi.single 0 1) = (a 0 : ℂ) • Pi.single 0 1
    rw [Matrix.diagonal_mulVec_single,hx₀,mul_one]
    funext j
    by_cases hj : j = 0 <;> simp [Pi.single_apply,hj]
  have hbound := eigenvalue_le_highest_at_chamber base (iota a ha)
    (hchamber a ha hord) hv hgen (a 0 : ℂ) hev
  rw [hcoord a ha,Complex.ofReal_re,Complex.ofReal_re] at hbound
  have hpair : quaternionicPair (r+1) k = 0 := by
    by_contra h
    simp [a,h] at hbound
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
    linarith
  exact ⟨irr,μ,v,hv,hv.isDominantIntegral,fun b hb => (hcoord b hb).trans (by rw [hpair])⟩

end FiniteMemory.HermitianMatrixCoordinates
