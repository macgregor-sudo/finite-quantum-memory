/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Jordan.RestrictedRootSpaces
public import FiniteMemory.Jordan.StructureSemisimple
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import TauCeti.Algebra.Lie.Killing.BaseChange
public import TauCeti.LinearAlgebra.Eigenspace.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.IntegralCoweight

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.Native

open LieAlgebra LieModule Module
open scoped TensorProduct

local notation "𝔤" => data.reducedStructureLie
local notation "𝔤C" => (ℂ ⊗[ℝ] 𝔤)

/-- Complexification of the adjoint action of `H_a`, here `standardFrame.diagonalLieMap a`. The
`H_a` form the real split plane. -/
def splitAdjointComplex (a : SplitDiagonal 3) : End ℂ 𝔤C :=
  LieAlgebra.ad ℂ 𝔤C (1 ⊗ₜ[ℝ] standardFrame.diagonalLieMap a)

theorem splitAdjointComplex_eq_baseChange (a : SplitDiagonal 3) :
    splitAdjointComplex a = (LieAlgebra.ad ℝ 𝔤 (standardFrame.diagonalLieMap a)).baseChange ℂ := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z Z
  change ⁅(1 ⊗ₜ[ℝ] standardFrame.diagonalLieMap a : 𝔤C), z ⊗ₜ[ℝ] Z⁆ =
    (LieAlgebra.ad ℝ 𝔤 (standardFrame.diagonalLieMap a)).baseChange ℂ (z ⊗ₜ[ℝ] Z)
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, LinearMap.baseChange_tmul, LieAlgebra.ad_apply]

private theorem splitAdjointComplex_eigenspace_eq (a : SplitDiagonal 3) (t : ℝ) :
    (splitAdjointComplex a).eigenspace (t : ℂ) =
      ((LieAlgebra.ad ℝ 𝔤 (standardFrame.diagonalLieMap a)).eigenspace t).baseChange ℂ := by
  rw [splitAdjointComplex_eq_baseChange]
  exact End.eigenspace_baseChange_of_flat _ t

theorem separatingComplexEigenspace (i : Option RootIndex) :
    (splitAdjointComplex separatingDiagonal).eigenspace
      (restrictedRootFamilyWeight i separatingDiagonal : ℂ) =
    (restrictedRootFamily i).baseChange ℂ := by
  rw [splitAdjointComplex_eigenspace_eq]
  exact congrArg (Submodule.baseChange ℂ) (separatingAdjoint_complete.1 i)

private theorem complexSeparatingEigenvalue_mem (z : ℂ)
    (hz : (splitAdjointComplex separatingDiagonal).HasEigenvalue z) :
    z ∈ Set.range (fun i : Option RootIndex => (restrictedRootFamilyWeight i separatingDiagonal : ℂ)) := by
  let A := splitAdjointComplex separatingDiagonal
  let w (i : Option RootIndex) := (restrictedRootFamilyWeight i separatingDiagonal : ℂ)
  have hspan : (⨆ i, (restrictedRootFamily i).baseChange ℂ) = ⊤ := by
    rw [← Submodule.baseChange_iSup, restrictedRootFamily_iSup_eq_top, Submodule.baseChange_top]
  have htop : (⨆ t ∈ Set.range w, A.eigenspace t) = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply iSup_le
    intro i
    rw [← separatingComplexEigenspace]
    exact le_iSup_of_le (w i) (le_iSup_of_le ⟨i, rfl⟩ le_rfl)
  by_contra h
  have hd := A.eigenspaces_iSupIndep.disjoint_biSup h
  rw [htop, disjoint_top] at hd
  exact hz hd

local instance nativeCompatibleBaseKilling : IsKilling ℂ 𝔤C := by
  let : HasTrivialRadical ℝ 𝔤 := hasTrivialRadical_reducedStructureLie
  exact (TauCeti.isKilling_baseChange_iff ℝ ℂ 𝔤).mpr inferInstance

variable {H : LieSubalgebra ℂ 𝔤C} [H.IsCartanSubalgebra]
  (ι : SplitDiagonal 3 → H)
  (hι : ∀ a, (ι a : 𝔤C) = 1 ⊗ₜ[ℝ] standardFrame.diagonalLieMap a)

include hι in
set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each absolute root restricts on the split plane to one of the seven
restricted weights, including the zero weight. -/
theorem complexAbsoluteRoot_restricts (α : H.root) :
    ∃ i : Option RootIndex, ∀ a, (α : H → ℂ) (ι a) = (restrictedRootFamilyWeight i a : ℂ) := by
  have hne : (rootSpace H (α : H → ℂ)).toSubmodule ≠ ⊥ := fun h =>
    α.val.genWeightSpace_ne_bot' (LieSubmodule.toSubmodule_injective h)
  obtain ⟨Z, hZ, hZ₀⟩ := (Submodule.ne_bot_iff _).mp hne
  have hEq (a : SplitDiagonal 3) :
      splitAdjointComplex a Z = (α : H → ℂ) (ι a) • Z := by
    have h := IsKilling.lie_eq_smul_of_mem_rootSpace
      (show Z ∈ rootSpace H (α : H → ℂ) from hZ) (ι a)
    change ⁅(ι a : 𝔤C), Z⁆ = _ at h
    rw [hι a] at h
    exact h
  have hz : (splitAdjointComplex separatingDiagonal).HasEigenvalue ((α : H → ℂ) (ι separatingDiagonal)) :=
    End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr (hEq separatingDiagonal), hZ₀⟩
  obtain ⟨i, hi⟩ := complexSeparatingEigenvalue_mem _ hz
  change (restrictedRootFamilyWeight i separatingDiagonal : ℂ) = _ at hi
  have hZi : Z ∈ (restrictedRootFamily i).baseChange ℂ := by
    rw [← separatingComplexEigenspace, hi]
    exact End.mem_eigenspace_iff.mpr (hEq separatingDiagonal)
  refine ⟨i, fun a => ?_⟩
  have hw : restrictedRootFamily i ≤
      (LieAlgebra.ad ℝ 𝔤 (standardFrame.diagonalLieMap a)).eigenspace (restrictedRootFamilyWeight i a) :=
    (restrictedRootFamily_le_weightSpace i).trans (iInf_le _ a)
  have hW := Submodule.baseChange_mono ℂ hw hZi
  rw [← splitAdjointComplex_eigenspace_eq] at hW
  exact smul_left_injective ℂ hZ₀ ((hEq a).symm.trans (End.mem_eigenspace_iff.mp hW))

include hι in
/-- An absolute root vanishes on `separatingDiagonal` exactly when it vanishes on the entire
real split plane. On this element the seven restricted weights take distinct values. -/
theorem complexAbsoluteRoot_separating_eq_zero_iff (α : H.root) :
    (α : H → ℂ) (ι separatingDiagonal) = 0 ↔ ∀ a, (α : H → ℂ) (ι a) = 0 := by
  obtain ⟨i, hi⟩ := complexAbsoluteRoot_restricts ι hι α
  refine ⟨fun h a => ?_, fun h => h separatingDiagonal⟩
  have he : i = none := separatingWeight_injective (by
    apply Complex.ofReal_injective
    rw [← hi separatingDiagonal, h]
    simp [restrictedRootFamilyWeight])
  rw [hi a, he]
  simp [restrictedRootFamilyWeight]

theorem separatingDiagonal_strictAnti : StrictAnti (separatingDiagonal.val) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals norm_num [separatingDiagonal, separatingValues]

private theorem restrictedRootFamilyWeight_nonneg_of_separating
    (i : Option RootIndex) (hs : 0 ≤ restrictedRootFamilyWeight i separatingDiagonal)
    (a : SplitDiagonal 3) (ha : Antitone a.val) : 0 ≤ restrictedRootFamilyWeight i a := by
  cases i with
  | none => simp [restrictedRootFamilyWeight]
  | some ij =>
    change 0 ≤ separatingDiagonal.val ij.val.1 - separatingDiagonal.val ij.val.2 at hs
    change 0 ≤ a.val ij.val.1 - a.val ij.val.2
    apply sub_nonneg.mpr
    apply ha
    by_contra! h
    have hh := separatingDiagonal_strictAnti h
    linarith

include hι in
/-- The integral coweight `separatingDiagonal` supplies a positive absolute base compatible with
the chamber of decreasing coordinates in the split plane. A root vanishes on the split plane exactly
when it vanishes on that coweight. -/
theorem exists_compatibleAbsoluteBase :
    ∃ b : (IsKilling.rootSystem H).Base,
      (∀ j ∈ b.support, ∃ m : ℕ, (j : H → ℂ) (ι separatingDiagonal) = (m : ℂ)) ∧
      (∀ a : SplitDiagonal 3, Antitone a.val → ∀ j ∈ b.support,
        0 ≤ ((j : H → ℂ) (ι a)).re ∧ ((j : H → ℂ) (ι a)).im = 0) ∧
      ∀ α : H.root, (α : H → ℂ) (ι separatingDiagonal) = 0 ↔ ∀ a, (α : H → ℂ) (ι a) = 0 := by
  let P := IsKilling.rootSystem H
  have hInt (α : H.root) : ∃ z : ℤ, P.root' α (ι separatingDiagonal) = (z : ℂ) := by
    obtain ⟨i, hi⟩ := complexAbsoluteRoot_restricts ι hι α
    refine ⟨separatingWeightInt i, ?_⟩
    change (α : H → ℂ) (ι separatingDiagonal) = _
    rw [hi separatingDiagonal, separatingWeight_eq_intCast, Complex.ofReal_intCast]
  obtain ⟨b, hb⟩ := P.exists_base_forall_exists_nat_root'_apply (ι separatingDiagonal) hInt
  refine ⟨b, hb, ?_, complexAbsoluteRoot_separating_eq_zero_iff ι hι⟩
  intro a ha j hj
  obtain ⟨i, hi⟩ := complexAbsoluteRoot_restricts ι hι j
  obtain ⟨m, hm⟩ := hb j hj
  have hre := congrArg Complex.re hm
  change ((j : H → ℂ) (ι separatingDiagonal)).re = (m : ℂ).re at hre
  rw [hi separatingDiagonal, Complex.ofReal_re, Complex.natCast_re] at hre
  rw [hi a, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨restrictedRootFamilyWeight_nonneg_of_separating i (by rw [hre]; positivity) a ha, rfl⟩

end FiniteMemory.Jordan.Native
