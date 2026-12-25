module

public import FiniteMemory.Jordan.FrameSplitCartan
public import FiniteMemory.Jordan.NativeCompactCentralizer
public import Mathlib.Algebra.Lie.Prod

/-! The split centralizer is the Lie direct product of its two parts. -/

public section
noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)

@[expose] def frameDiagonalCentralizer : LieSubalgebra ℝ J.reducedStructureLie where
  toSubmodule := F.restrictedWeightSpace 0
  lie_mem' {X Y} hX hY := by
    change X ∈ F.restrictedWeightSpace 0 at hX
    change Y ∈ F.restrictedWeightSpace 0 at hY
    change ⁅X, Y⁆ ∈ F.restrictedWeightSpace 0
    rw [F.mem_restrictedWeightSpace] at hX hY ⊢
    intro a
    simp only [LinearMap.zero_apply, zero_smul] at hX hY ⊢
    rw [leibniz_lie, hX, hY, zero_lie, lie_zero, add_zero]

theorem mem_frameDiagonalCentralizer (X : J.reducedStructureLie) :
    X ∈ F.frameDiagonalCentralizer ↔ ∀ a : SplitDiagonal n, ⁅F.diagonalLieMap a, X⁆ = 0 := by
  change X ∈ F.restrictedWeightSpace 0 ↔ _
  simp only [F.mem_restrictedWeightSpace, LinearMap.zero_apply, zero_smul]

theorem diagonalLieMap_val (a : SplitDiagonal n) : (F.diagonalLieMap a).val =
    (2 : ℝ) • J.product.product (F.diagonal a.val) := rfl

theorem derivation_commutes_frame_diagonal {D : End ℝ E} (hD : J.IsDerivation D)
    (hfix : ∀ i, D (F.atom i) = 0) (a : Fin n → ℝ) :
    ⁅(2 : ℝ) • J.product.product (F.diagonal a), D⁆ = 0 := by
  have hd : D (F.diagonal a) = 0 := by
    simp only [diagonal, map_sum, map_smul, hfix, smul_zero, Finset.sum_const_zero]
  rw [smul_lie, ← lie_skew, J.derivation_commutator hD, hd, map_zero, neg_zero, smul_zero]

end FiniteMemory.Jordan.EuclideanJordanData.Frame

namespace FiniteMemory.Jordan.Native

local notation "𝔤" => data.reducedStructureLie
local notation "𝔞" => standardFrame.splitCartan
local notation "𝔪" => frameFixedLie

@[expose] def frameFixedInReducedLie : 𝔪 →ₗ⁅ℝ⁆ 𝔤 where
  toLinearMap := (data.derivations.incl.toLinearMap.comp frameFixedLie.incl.toLinearMap).codRestrict _
    fun D => data.derivation_mem_reducedStructureLie D.val.property
  map_lie' := by intros; rfl

theorem frameFixedInReducedLie_val (D : 𝔪) : (frameFixedInReducedLie D).val = D.val.val := rfl

theorem frameFixedInReducedLie_commutes (D : 𝔪) (a : SplitDiagonal 3) :
    ⁅standardFrame.diagonalLieMap a, frameFixedInReducedLie D⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, standardFrame.diagonalLieMap_val, frameFixedInReducedLie_val]
  exact standardFrame.derivation_commutes_frame_diagonal (D := D.val.val) D.val.property D.property a.val

private theorem frameFixedInReducedLie_commutes_split (D : 𝔪) (A : 𝔞) :
    ⁅A.val, frameFixedInReducedLie D⁆ = 0 := by
  obtain ⟨a, ha⟩ := A.property
  rw [← ha, frameFixedInReducedLie_commutes]

set_option maxHeartbeats 1200000 in
private def centralizerLieSum : (𝔪 × 𝔞) →ₗ⁅ℝ⁆ standardFrame.frameDiagonalCentralizer where
  toLinearMap := (frameFixedInReducedLie.toLinearMap.comp (LinearMap.fst ℝ 𝔪 𝔞) +
    standardFrame.splitCartan.incl.toLinearMap.comp (LinearMap.snd ℝ 𝔪 𝔞)).codRestrict _ (by
    rintro ⟨D, A⟩
    apply (standardFrame.mem_frameDiagonalCentralizer _).mpr
    obtain ⟨b, hb⟩ := A.property
    intro a
    change ⁅standardFrame.diagonalLieMap a, frameFixedInReducedLie D + A.val⁆ = 0
    rw [lie_add, frameFixedInReducedLie_commutes, ← hb, standardFrame.diagonalLieMap_lie_eq_zero, add_zero])
  map_lie' := by
    rintro ⟨D, A⟩ ⟨D', A'⟩
    apply Subtype.ext
    change frameFixedInReducedLie ⁅D, D'⁆ + (⁅A, A'⁆ : 𝔞).val =
      ⁅frameFixedInReducedLie D + A.val, frameFixedInReducedLie D' + A'.val⁆
    have h : ⁅frameFixedInReducedLie D, A'.val⁆ = 0 := by
      rw [← lie_skew, frameFixedInReducedLie_commutes_split, neg_zero]
    rw [LieHom.map_lie, add_lie, lie_add, lie_add, h, frameFixedInReducedLie_commutes_split, add_zero, zero_add]
    rfl

theorem diagonalLieMap_half_coefficients (a : SplitDiagonal 3) :
    (standardFrame.diagonalLieMap ((1 / 2 : ℝ) • a)).val = data.product.product (standardFrame.diagonal a.val) := by
  change (2 : ℝ) • data.product.product (standardFrame.diagonalLinear ((1 / 2 : ℝ) • a.val)) = _
  rw [map_smul, map_smul, smul_smul]
  norm_num
  rfl

/-- The centralizer of the split plane (the span of the `H_a`) in the Albert algebra has its compact
and split factors. -/
def frameDiagonalCentralizerEquiv : (𝔪 × 𝔞) ≃ₗ⁅ℝ⁆ standardFrame.frameDiagonalCentralizer := by
  refine LieEquiv.ofBijective centralizerLieSum ⟨?_, ?_⟩
  · rintro ⟨D, A⟩ ⟨D', A'⟩ h
    obtain ⟨a, ha⟩ := A.property
    obtain ⟨b, hb⟩ := A'.property
    have he := congrArg (fun Z : standardFrame.frameDiagonalCentralizer => Z.val.val) h
    change D.val.val + A.val.val = D'.val.val + A'.val.val at he
    have hA (c : SplitDiagonal 3) : (standardFrame.diagonalLieMap c).val =
        data.product.product (standardFrame.diagonal ((2 : ℝ) • c.val)) := by
      change (2 : ℝ) • data.product.product (standardFrame.diagonalLinear c.val) =
        data.product.product (standardFrame.diagonalLinear ((2 : ℝ) • c.val))
      rw [map_smul, map_smul]
    rw [← ha, ← hb, hA, hA] at he
    obtain ⟨hD, hA⟩ := data.reducedStructure_decomposition_unique D.val.property D'.val.property he
    refine Prod.ext (Subtype.ext (Subtype.ext hD)) (Subtype.ext ?_)
    have ht := smul_right_injective Glennie.Albert (by norm_num : (2 : ℝ) ≠ 0) (by
      change (2 : ℝ) • standardFrame.diagonalLinear a.val = (2 : ℝ) • standardFrame.diagonalLinear b.val
      rw [← map_smul, ← map_smul]
      exact hA)
    exact ha.symm.trans ((congrArg standardFrame.diagonalLieMap (Subtype.ext (standardFrame.diagonal_injective ht))).trans hb)
  · intro Z
    have hZ : Z.val ∈ standardFrame.restrictedWeightSpace 0 := Z.property
    obtain ⟨D, a, hD, ha, he⟩ := (restricted_root_centralizer Z.val.property).mp
      (standardFrame.mem_zeroWeightSpace_iff_centralizes.mp hZ)
    let b : SplitDiagonal 3 := ⟨a, ha⟩
    refine ⟨(⟨D, hD⟩, ⟨standardFrame.diagonalLieMap ((1 / 2 : ℝ) • b), ⟨_, rfl⟩⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change D.val + (standardFrame.diagonalLieMap ((1 / 2 : ℝ) • b)).val = Z.val.val
    rw [diagonalLieMap_half_coefficients, he]

theorem frameDiagonalCentralizerEquiv_apply (D : 𝔪) (A : 𝔞) :
    (frameDiagonalCentralizerEquiv (D, A)).val = frameFixedInReducedLie D + A.val := by
  unfold frameDiagonalCentralizerEquiv centralizerLieSum
  rfl

end FiniteMemory.Jordan.Native
