module

public import FiniteMemory.Amplitudes.ConeSign
public import FiniteMemory.Amplitudes.DenseConeGroup
public import FiniteMemory.Corner.BlockOrder
public import FiniteMemory.Corner.Compression

@[expose] public section
noncomputable section
open Matrix AlbertSequential FiniteMemory.Tools FiniteMemory.Amplitudes Module
open scoped NNReal ComplexOrder Matrix.Norms.L2Operator
namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] (J : EuclideanJordanData E)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Type*} {p : WordLaw A} {d : ℕ}

/-- The cone image of each reachable compression has the sign detected by the
quasi-realization's readout on the Jordan unit. -/
theorem compressed_positiveCone_sign (hJ : J.IsSimple) (b : Basis ι ℝ E)
    (L : LinearModel p E) (dense : L.DenseWordUnitsIn b J.coneGroup)
    {C : CPRealization p d} (T : CompressedRealization C L) :
    (T.datum.positiveCone = J.cone ∧ 0 < L.readout J.unit) ∨
    (T.datum.positiveCone = {x | -x ∈ J.cone} ∧ L.readout J.unit < 0) := by
  let D := T.datum
  let S := b.equivFun '' D.positiveCone
  let Γ := matrixSetStabilizer S
  have hcoord (g : (End ℝ E)ˣ) (x : E) :
      (matrixUnit b g).val *ᵥ b.equivFun x = b.equivFun (g.val x) :=
    LinearMap.toMatrix_mulVec_repr b b g.val x
  have unitΓ (g : (End ℝ E)ˣ) (hg : g ∈ L.wordUnits ⊓ J.coneGroup) : matrixUnit b g ∈ Γ := by
    have hgP : g ∈ T.semigroup.units := by
      change g ∈ T.semigroup.projected.units
      rw [T.projected_eq]
      exact hg.1
    have he := T.semigroup.positiveCone_image_eq_of_unit hgP
    intro y
    obtain ⟨x,rfl⟩ := b.equivFun.surjective y
    rw [hcoord]
    change b.equivFun (g.val x) ∈ b.equivFun '' D.positiveCone ↔ b.equivFun x ∈ b.equivFun '' D.positiveCone
    rw [b.equivFun.injective.mem_set_image, b.equivFun.injective.mem_set_image]
    conv_lhs => rw [← show g.val '' D.positiveCone = D.positiveCone from he]
    exact (LinearMap.GeneralLinearGroup.toLinearEquiv g).injective.mem_set_image
  have hΓ := J.coneGroup_le_semialgebraic_of_dense hJ b Γ
    (isSemialgebraic_matrixSetStabilizer (isSemialgebraic_quotientCone D b))
    (L.wordUnits ⊓ J.coneGroup) inf_le_right unitΓ dense
  let K : Submodule ℝ≥0 E := {
    carrier := D.positiveCone
    zero_mem' := D.positiveCone_zero
    add_mem' := D.positiveCone_add
    smul_mem' := fun a _ hx => D.positiveCone_smul a.property hx }
  have hinv (g) (hg : g ∈ J.coneGroup) (x : E) (hx : x ∈ K) : g.val x ∈ K := by
    have hh := (hΓ g hg (b.equivFun x)).mpr ⟨x,hx,rfl⟩
    rw [hcoord] at hh
    exact b.equivFun.injective.mem_set_image.mp hh
  have hu : J.unit ∈ J.cone := interior_subset J.unit_mem_interiorCone
  rcases J.invariantCone_eq_cone_or_neg hJ K D.positiveCone_isClosed hinv
    (fun _ hx hn => D.positiveCone_pointed hx hn) D.positiveCone_span with h | h
  · left
    refine ⟨h, ?_⟩
    rw [← T.readout_eq]
    change D.positiveCone = J.cone at h
    exact D.positiveCone_readout_pos (h.symm ▸ hu) hJ.1
  · right
    refine ⟨h, ?_⟩
    change D.positiveCone = _ at h
    have hn : -J.unit ∈ D.positiveCone := by rw [h]; simpa using hu
    have hh := D.positiveCone_readout_pos hn (neg_ne_zero.mpr hJ.1)
    rw [map_neg] at hh
    rw [← T.readout_eq]
    exact neg_pos.mp hh

/-- The image of the reachable psd cone of a CP realization is the cone of squares or its negative,
and agrees with the image in every block
presentation of its compressed intertwining semigroup. -/
theorem realization_corner_cone_image (hJ : J.IsSimple) (b : Basis ι ℝ E) (L : LinearModel p E)
    (minimal : L.Minimal) (dense : L.DenseWordUnitsIn b J.coneGroup) (C : CPRealization p d) :
    ∃ T : CompressedRealization C L, T.dim ≤ d ∧
      ((T.datum.positiveCone = J.cone ∧ 0 < L.readout J.unit) ∨
       (T.datum.positiveCone = {x | -x ∈ J.cone} ∧ L.readout J.unit < 0)) ∧
      ∀ (U : MatrixMap T.dim) (hU : IsCP U) (hUU : U * U = U)
        (F : BlockCorner U hU hUU) (hF : U ∈ T.semigroup.fiber),
        F.quotient T.semigroup hF '' {X : F.reachable T.datum | ∀ i, ((X : F.algebra) i).PosSemidef}
          = T.datum.positiveCone := by
  obtain ⟨T⟩ := exists_compressedRealization C L minimal
  exact ⟨T,T.dim_le,J.compressed_positiveCone_sign hJ b L dense T, fun _ _ _ F hF =>
    F.quotient_cone_eq T.semigroup hF⟩

end FiniteMemory.Jordan.EuclideanJordanData
