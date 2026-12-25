module

public import FiniteMemory.Jordan.RestrictedRootSpaces
public import FiniteMemory.Jordan.TraceAdjoint

/-! The subalgebra spanned by the elements `H_a` and its maximality in the self-adjoint part. -/

@[expose] public section
noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)

local notation "L" => J.product.product

theorem diagonalLieMap_injective : Function.Injective F.diagonalLieMap := by
  intro a b h
  apply Subtype.ext
  apply F.diagonal_injective
  have he := congrArg (fun Z : J.reducedStructureLie => Z.val J.unit) h
  change (2 : ℝ) • L (F.diagonal a.val) J.unit = (2 : ℝ) • L (F.diagonal b.val) J.unit at he
  have hu (x : E) : L x J.unit = x := (J.product.commutative x J.unit).trans (J.product.unit_left x)
  rw [hu, hu] at he
  exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) he

theorem diagonalLieMap_lie_eq_zero (a b : SplitDiagonal n) : ⁅F.diagonalLieMap a, F.diagonalLieMap b⁆ = 0 := by
  apply Subtype.ext
  change ⁅(2 : ℝ) • L (F.diagonal a.val), (2 : ℝ) • L (F.diagonal b.val)⁆ = 0
  rw [smul_lie, lie_smul, Ring.lie_def, (F.commute_diagonal_multiplications a.val b.val).eq,
    sub_self, smul_zero, smul_zero]

def splitCartan : LieSubalgebra ℝ J.reducedStructureLie where
  toSubmodule := F.diagonalLieMap.range
  lie_mem' {X Y} hX hY := by
    obtain ⟨a, rfl⟩ := hX
    obtain ⟨b, rfl⟩ := hY
    rw [F.diagonalLieMap_lie_eq_zero]
    exact F.diagonalLieMap.range.zero_mem

theorem finrank_splitCartan_eq : finrank ℝ F.splitCartan = finrank ℝ (SplitDiagonal n) :=
  (LinearEquiv.ofInjective F.diagonalLieMap F.diagonalLieMap_injective).finrank_eq.symm

theorem traceAdjoint_eq_self_of_mem_splitCartan {Z : J.reducedStructureLie} (hZ : Z ∈ F.splitCartan) :
    J.traceAdjoint Z.val = Z.val := by
  obtain ⟨a, rfl⟩ := hZ
  change J.traceAdjoint ((2 : ℝ) • L (F.diagonal a.val)) = (2 : ℝ) • L (F.diagonal a.val)
  rw [J.traceAdjoint_smul, J.traceAdjoint_multiplication]

/-- The self-adjoint part of the centralizer of the elements `H_a` consists of the `H_a`
themselves. -/
theorem mem_splitCartan_of_selfAdjoint_of_commutes {Z : J.reducedStructureLie}
    (hZ : J.traceAdjoint Z.val = Z.val) (hC : ∀ a : SplitDiagonal n, ⁅F.diagonalLieMap a, Z⁆ = 0) :
    Z ∈ F.splitCartan := by
  have hC' : Z ∈ F.restrictedWeightSpace 0 := by
    rw [F.mem_restrictedWeightSpace]
    simpa only [LinearMap.zero_apply, zero_smul] using hC
  obtain ⟨D, a, hD, _, ha, h⟩ := (F.centralizesFrameDiagonal_iff Z.property).mp
    (F.mem_zeroWeightSpace_iff_centralizes.mp hC')
  have he : -D + L (F.diagonal a) = D + L (F.diagonal a) := by
    rw [h, J.traceAdjoint_add, J.traceAdjoint_derivation hD, J.traceAdjoint_multiplication] at hZ
    exact hZ
  have hD0 : D = 0 := by
    have hh := add_right_cancel he
    linear_combination (norm := module) (-1 / 2 : ℝ) • hh
  refine ⟨(1 / 2 : ℝ) • (⟨a, ha⟩ : SplitDiagonal n), Subtype.ext ?_⟩
  change (2 : ℝ) • L (F.diagonalLinear ((1 / 2 : ℝ) • a)) = Z.val
  rw [map_smul, map_smul, h, hD0, zero_add, smul_smul]
  norm_num
  rfl

/-- Every commuting self-adjoint Lie subalgebra containing the elements `H_a` is that split
subalgebra. -/
theorem eq_splitCartan_of_abelian_selfAdjoint (H : LieSubalgebra ℝ J.reducedStructureLie)
    (hH : F.splitCartan ≤ H) (hAdj : ∀ Z ∈ H, J.traceAdjoint Z.val = Z.val)
    (hcomm : ∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0) : H = F.splitCartan := by
  apply le_antisymm _ hH
  intro Z hZ
  exact F.mem_splitCartan_of_selfAdjoint_of_commutes (hAdj Z hZ) fun a =>
    hcomm _ (hH ⟨a, rfl⟩) _ hZ

end FiniteMemory.Jordan.EuclideanJordanData.Frame
