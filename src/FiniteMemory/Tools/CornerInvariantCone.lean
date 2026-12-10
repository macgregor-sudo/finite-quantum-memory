/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Amplitudes.ConeStabilizer
public import FiniteMemory.Corner.Compression
public import FiniteMemory.Tools.InvariantCone

@[expose] public section

namespace FiniteMemory

open Amplitudes Manifold Matrix Module Set Tools
open scoped ComplexOrder ContDiff Manifold Matrix.Norms.Operator

variable {V ι E H G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G] [PreconnectedSpace G]

attribute [local instance] matrixUnitsChartedSpace

set_option backward.isDefEq.respectTransparency false in
/-- Zariski-dense projected units in an intrinsically connected immersed matrix group
force the whole group to preserve the image of the reachable positive semidefinite matrices. -/
theorem IntertwiningSemigroup.positiveCone_mem_iff_of_dense_units
    {d : ℕ} {D : QuotientDatum d V} (P : IntertwiningSemigroup D)
    (b : Basis ι ℝ V)
    (ρ : ContMDiffMonoidMorphism I 𝓘(ℝ, Matrix ι ι ℝ) ∞ G (Matrix ι ι ℝ)ˣ)
    (hd : (ρ.toMonoidHom.range : Set (Matrix ι ι ℝ)ˣ) ⊆ matrixZariskiClosure
      (P.units.map (matrixUnit b) ⊓ ρ.toMonoidHom.range : Subgroup _))
    (g : (End ℝ V)ˣ) (hg : matrixUnit b g ∈ ρ.toMonoidHom.range) (x : V) :
    g.val x ∈ D.positiveCone ↔ x ∈ D.positiveCone := by
  let C := b.equivFun '' D.positiveCone
  let Γ := matrixSetStabilizer C
  have hcoord (a : (End ℝ V)ˣ) (y : V) :
      (matrixUnit b a).val *ᵥ b.equivFun y = b.equivFun (a.val y) :=
    LinearMap.toMatrix_mulVec_repr b b a.val y
  have hΓ : P.units.map (matrixUnit b) ⊓ ρ.toMonoidHom.range ≤ Γ := by
    rintro _ ⟨⟨a, ha, rfl⟩, _⟩ y
    obtain ⟨z, rfl⟩ := b.equivFun.surjective y
    rw [hcoord]
    change b.equivFun (a.val z) ∈ C ↔ b.equivFun z ∈ C
    unfold C
    rw [b.equivFun.injective.mem_set_image, b.equivFun.injective.mem_set_image]
    conv_lhs => rw [← P.positiveCone_image_eq_of_unit ha]
    exact (LinearMap.GeneralLinearGroup.toLinearEquiv a).injective.mem_set_image
  have hfull := le_semialgebraicSubgroup_of_dense_immersedLieGroup ρ Γ
    (P.units.map (matrixUnit b) ⊓ ρ.toMonoidHom.range)
    (isSemialgebraic_matrixSetStabilizer (isSemialgebraic_quotientCone D b)) hΓ inf_le_right hd
  have h := hfull hg (b.equivFun x)
  rw [hcoord] at h
  simpa only [C, b.equivFun.injective.mem_set_image] using h

variable [FiniteDimensional ℝ V]

theorem CompressedRealization.word_state_mem_positiveCone
    {A : Type*} {p : WordLaw A} {d : ℕ} {C : CPRealization p d} {L : LinearModel p V}
    (T : CompressedRealization C L) (w : List A) : L.wordMap w L.start ∈ T.datum.positiveCone := by
  have hpos (v : List A) (X : ComplexMatrix T.dim) (hX : X.PosSemidef) :
      (T.realized.wordMap v X).PosSemidef := by
    induction v generalizing X with
    | nil => exact hX
    | cons a v ih =>
      change (FiniteMemory.wordMap T.realized.letter (a :: v) X).PosSemidef
      rw [FiniteMemory.wordMap_cons]
      exact ih _ ((T.realized.letter_cp a).pos hX)
  obtain ⟨hw, hq⟩ := T.state_eq w
  exact ⟨⟨T.realized.wordMap w T.realized.start, hw⟩, hpos w _ T.realized.start_psd, hq⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a finite CP realization of a function whose units are Zariski dense in a connected
group, each compact subgroup of that group has a nonzero common fixed vector in the image of the
reachable positive cone. -/
theorem CompressedRealization.exists_compact_fixed_of_dense_units
    {A : Type*} {p : WordLaw A} {d : ℕ} {C : CPRealization p d} {L : LinearModel p V}
    (T : CompressedRealization C L) (b : Basis ι ℝ V)
    (ρ : ContMDiffMonoidMorphism I 𝓘(ℝ, Matrix ι ι ℝ) ∞ G (Matrix ι ι ℝ)ˣ)
    (hd : (ρ.toMonoidHom.range : Set (Matrix ι ι ℝ)ˣ) ⊆ matrixZariskiClosure
      (L.wordUnits.map (matrixUnit b) ⊓ ρ.toMonoidHom.range : Subgroup _))
    {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    (κ : K →* (End ℝ V)ˣ) (hκ : @Continuous K _ _ (endUnitTopology (V := V)) κ)
    (hK : ∀ k, matrixUnit b (κ k) ∈ ρ.toMonoidHom.range) :
    ∃ y ∈ T.datum.positiveCone, y ≠ 0 ∧ ∀ k : K, (κ k).val y = y := by
  have hU : T.semigroup.units = L.wordUnits := by
    change T.semigroup.projected.units = L.closedWordSemigroup.units
    rw [T.projected_eq]
  have hpos : L.start ∈ T.datum.positiveCone := T.word_state_mem_positiveCone []
  have hne : L.start ≠ 0 := by
    intro h
    simpa [h] using L.readout_start
  exact exists_fixed_mem_of_compact_group κ hκ T.datum.positiveCone_convex
    T.datum.positiveCone_isClosed (fun k _ hz =>
      (T.semigroup.positiveCone_mem_iff_of_dense_units b ρ (by rw [hU]; exact hd)
        (κ k) (hK k) _).mpr hz)
    T.datum.u (fun _ => T.datum.positiveCone_readout_pos) hpos hne

set_option backward.isDefEq.respectTransparency false in
/-- If a compact subgroup has zero fixed space, Zariski-dense units rule out
every finite completely positive realization. -/
theorem memory_eq_top_of_dense_units_of_no_compact_fixed
    {A : Type*} {p : WordLaw A}
    (L : LinearModel p V) (hL : L.Minimal) (b : Basis ι ℝ V)
    (ρ : ContMDiffMonoidMorphism I 𝓘(ℝ, Matrix ι ι ℝ) ∞ G (Matrix ι ι ℝ)ˣ)
    (hd : (ρ.toMonoidHom.range : Set (Matrix ι ι ℝ)ˣ) ⊆ matrixZariskiClosure
      (L.wordUnits.map (matrixUnit b) ⊓ ρ.toMonoidHom.range : Subgroup _))
    {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    (κ : K →* (End ℝ V)ˣ) (hκ : @Continuous K _ _ (endUnitTopology (V := V)) κ)
    (hK : ∀ k, matrixUnit b (κ k) ∈ ρ.toMonoidHom.range)
    (hfix : ∀ y : V, (∀ k : K, (κ k).val y = y) → y = 0) : memory p = ⊤ := by
  rw [memory_eq_top_iff]
  rintro d ⟨C⟩
  obtain ⟨T⟩ := exists_compressedRealization C L hL
  obtain ⟨y, _, hne, hf⟩ := T.exists_compact_fixed_of_dense_units b ρ hd κ hκ hK
  exact hne (hfix y hf)

end FiniteMemory
