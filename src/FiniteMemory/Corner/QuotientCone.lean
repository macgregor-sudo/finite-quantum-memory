/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.JointSemigroup
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

noncomputable section

namespace FiniteMemory

open Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace QuotientDatum

def positiveCone (D : QuotientDatum d V) : Set V :=
  D.q '' {X : D.R | (X : ComplexMatrix d).PosSemidef}

theorem positiveCone_zero (D : QuotientDatum d V) : 0 ∈ D.positiveCone :=
  ⟨0, Matrix.PosSemidef.zero, map_zero D.q⟩

theorem positiveCone_add (D : QuotientDatum d V) {x y : V}
    (hx : x ∈ D.positiveCone) (hy : y ∈ D.positiveCone) : x + y ∈ D.positiveCone := by
  obtain ⟨X, hX, rfl⟩ := hx
  obtain ⟨Y, hY, rfl⟩ := hy
  exact ⟨X + Y, Matrix.PosSemidef.add hX hY, map_add D.q X Y⟩

theorem positiveCone_smul (D : QuotientDatum d V) {a : ℝ} (ha : 0 ≤ a) {x : V}
    (hx : x ∈ D.positiveCone) : a • x ∈ D.positiveCone := by
  obtain ⟨X, hX, rfl⟩ := hx
  exact ⟨a • X, hX.smul ha, map_smul D.q a X⟩

theorem positiveCone_convex (D : QuotientDatum d V) : Convex ℝ D.positiveCone :=
  fun _ hx _ hy _ _ ha hb _ => D.positiveCone_add (D.positiveCone_smul ha hx) (D.positiveCone_smul hb hy)

theorem positiveCone_readout_pos (D : QuotientDatum d V) {x : V} (hx : x ∈ D.positiveCone)
    (hn : x ≠ 0) : 0 < D.u x := by
  obtain ⟨X, hX, rfl⟩ := hx
  rw [← D.trace_eq]
  apply (matrixTrace_pos_iff hX).mpr
  intro h
  exact hn ((congrArg D.q (Subtype.ext h : X = 0)).trans (map_zero D.q))

theorem positiveCone_pointed (D : QuotientDatum d V) {x : V} (hx : x ∈ D.positiveCone)
    (hnx : -x ∈ D.positiveCone) : x = 0 := by
  by_contra hn
  have h := D.positiveCone_readout_pos hx hn
  have h' := D.positiveCone_readout_pos hnx (neg_ne_zero.mpr hn)
  rw [map_neg] at h'
  exact (not_lt_of_ge h.le) (neg_pos.mp h')

theorem span_positive_subtype (D : QuotientDatum d V) :
    Submodule.span ℝ {X : D.R | (X : ComplexMatrix d).PosSemidef} = ⊤ := by
  apply Submodule.map_injective_of_injective (f := D.R.subtype) Subtype.val_injective
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  apply Eq.trans _ D.positive_span
  congr 1
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y.property, hY⟩
  · rintro ⟨hX, hP⟩
    exact ⟨⟨X, hX⟩, hP, rfl⟩

theorem positiveCone_span (D : QuotientDatum d V) : Submodule.span ℝ D.positiveCone = ⊤ := by
  unfold positiveCone
  rw [← Submodule.map_span, D.span_positive_subtype, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr D.surjective

theorem positiveCone_isClosed (D : QuotientDatum d V) : IsClosed D.positiveCone := by
  let _ := FiniteDimensional.proper ℝ D.R
  apply isClosed_of_closure_subset
  intro v hv
  obtain ⟨vₙ, hvₙ, hvlim⟩ := mem_closure_iff_seq_limit.mp hv
  choose X hX hq using hvₙ
  have hu : Tendsto (fun n => D.u (vₙ n)) atTop (𝓝 (D.u v)) := by
    have hFD : FiniteDimensional ℝ V := Module.Finite.of_surjective D.q D.surjective
    exact D.u.continuous_of_finiteDimensional.continuousAt.tendsto.comp hvlim
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (Metric.isBounded_range_of_tendsto _ hu)
  have hbound (n : ℕ) : X n ∈ Metric.closedBall 0 B := by
    have hn := hB ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hn ⊢
    have h0 : ‖X n‖ ≤ D.u (vₙ n) := by
      change ‖(X n : ComplexMatrix d)‖ ≤ _
      rw [← hq n, ← D.trace_eq]
      exact norm_le_matrixTrace (hX n)
    exact h0.trans ((le_abs_self _).trans hn)
  obtain ⟨Y, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : D.R) B).tendsto_subseq hbound
  have hYP : (Y : ComplexMatrix d).PosSemidef :=
    (isClosed_setOfPred_posSemidef.preimage continuous_subtype_val).mem_of_tendsto hlim
      (Eventually.of_forall fun n => hX (φ n))
  refine ⟨Y, hYP, tendsto_nhds_unique ?_ (hvlim.comp hφ.tendsto_atTop)⟩
  have ht := D.q.continuous_of_finiteDimensional.continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def, hq] using ht

end QuotientDatum

namespace IntertwiningSemigroup

variable {D : QuotientDatum d V}

theorem positiveCone_mem_of_projected (P : IntertwiningSemigroup D) {g : Module.End ℝ V}
    (hg : g ∈ P.projected) {v : V} (hv : v ∈ D.positiveCone) : g v ∈ D.positiveCone := by
  obtain ⟨⟨T, G⟩, hTG, rfl⟩ := hg
  obtain ⟨X, hX, rfl⟩ := hv
  obtain ⟨hR, hq⟩ := P.intertwines hTG
  exact ⟨⟨T X, hR X⟩, (P.cp hTG).pos hX, hq X⟩

theorem positiveCone_image_eq_of_unit (P : IntertwiningSemigroup D) {g : (Module.End ℝ V)ˣ}
    (hg : g ∈ P.units) : (g : Module.End ℝ V) '' D.positiveCone = D.positiveCone := by
  obtain ⟨h₁, h₂⟩ := (Submonoid.mem_units_iff P.projected g).mp hg
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact P.positiveCone_mem_of_projected h₁ hx
  · intro x hx
    refine ⟨(g⁻¹ : (Module.End ℝ V)ˣ).val x, P.positiveCone_mem_of_projected h₂ hx, ?_⟩
    exact congrArg (fun g : Module.End ℝ V => g x) g.val_inv

end IntertwiningSemigroup

end FiniteMemory
