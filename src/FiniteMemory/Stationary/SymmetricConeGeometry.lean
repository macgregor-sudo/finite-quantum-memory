/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.ConeClassification
public import FiniteMemory.Stationary.SymmetricConeProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

@[expose] public section

noncomputable section

namespace FiniteMemory

open Module Tools Jordan
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance : TopologicalSpace ((End ℝ E)ˣ) := endUnitTopology
local instance : IsTopologicalGroup ((End ℝ E)ˣ) :=
  isTopologicalGroup_induced (endUnitToContinuous (V := E))

/-- A self-dual cone with nonempty interior and transitive full linear automorphism group. -/
structure GeometricSymmetricCone (C : Set E) : Prop where
  selfDual : ∀ x, x ∈ C ↔ ∀ y ∈ C, 0 ≤ inner ℝ x y
  solid : (interior C).Nonempty
  homogeneous : ∀ x ∈ interior C, ∀ y ∈ interior C,
    ∃ g ∈ linearSetAutomorphisms (interior C), (g : End ℝ E) x = y

namespace GeometricSymmetricCone

variable {C : Set E} (S : GeometricSymmetricCone C)

include S

omit [FiniteDimensional ℝ E] in
theorem isClosed : IsClosed C := by
  have he : C = ⋂ y : C, {x | 0 ≤ inner ℝ x y.val} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, S.selfDual x]
  rw [he]
  exact isClosed_iInter fun y => isClosed_le continuous_const (continuous_id.inner continuous_const)

omit [FiniteDimensional ℝ E] in
theorem convex : Convex ℝ C := by
  intro x hx y hy a b ha hb _
  apply (S.selfDual _).mpr
  intro z hz
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg ha ((S.selfDual x).mp hx z hz))
    (mul_nonneg hb ((S.selfDual y).mp hy z hz))

omit [FiniteDimensional ℝ E] in
theorem smul_mem {x : E} (hx : x ∈ C) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ C := by
  apply (S.selfDual _).mpr
  intro y hy
  rw [real_inner_smul_left]
  exact mul_nonneg ht ((S.selfDual x).mp hx y hy)

omit [FiniteDimensional ℝ E] in
theorem closure_interior : closure (interior C) = C := by
  rw [S.convex.closure_interior_eq_closure_of_nonempty_interior S.solid, S.isClosed.closure_eq]

theorem automorphisms_eq : linearSetAutomorphisms (interior C) = linearSetAutomorphisms C := by
  ext g
  let f := (LinearMap.GeneralLinearGroup.toLinearEquiv g).toContinuousLinearEquiv.toHomeomorph
  constructor
  · intro hg
    have hi : f ⁻¹' interior C = interior C := Set.ext hg
    have hC : f ⁻¹' C = C := by rw [← S.closure_interior, f.preimage_closure, hi]
    exact fun x => Set.ext_iff.mp hC x
  · intro hg
    have hc : f ⁻¹' C = C := Set.ext hg
    have hi : f ⁻¹' interior C = interior C := by rw [f.preimage_interior, hc]
    exact fun x => Set.ext_iff.mp hi x

theorem automorphisms_closed : IsClosed (linearSetAutomorphisms C : Set ((End ℝ E)ˣ)) := by
  have he : (linearSetAutomorphisms C : Set ((End ℝ E)ˣ)) =
      ⋂ x : C, {g | g.val x.val ∈ C ∧ (g⁻¹).val x.val ∈ C} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · intro h x
      exact ⟨(h x.val).mpr x.property,
        ((linearSetAutomorphisms C).inv_mem h x.val).mpr x.property⟩
    · intro h x
      refine ⟨fun hx => ?_, fun hx => (h ⟨x, hx⟩).1⟩
      have hx' := (h ⟨g.val x, hx⟩).2
      change (g⁻¹).val (g.val x) ∈ C at hx'
      rwa [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self] at hx'
  rw [he]
  exact isClosed_iInter fun x => (S.isClosed.preimage (continuous_apply_endUnit x.val)).inter
    (S.isClosed.preimage ((continuous_apply_endUnit x.val).comp continuous_inv))

theorem automorphisms_star {g : (End ℝ E)ˣ} (hg : g ∈ linearSetAutomorphisms C) :
    star g ∈ linearSetAutomorphisms C := by
  have hPos (g' : (End ℝ E)ˣ) (hg' : g' ∈ linearSetAutomorphisms C) {x : E} (hx : x ∈ C) :
      (star g'.val) x ∈ C := by
    apply (S.selfDual _).mpr
    intro y hy
    rw [LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_left]
    exact (S.selfDual x).mp hx _ ((hg' y).mpr hy)
  intro x
  change (star g.val) x ∈ C ↔ x ∈ C
  refine ⟨fun hx => ?_, fun hx => hPos g hg hx⟩
  have h := hPos g⁻¹ ((linearSetAutomorphisms C).inv_mem hg) hx
  have he : star (g⁻¹).val * star g.val = 1 := by
    rw [← star_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, star_one]
  rwa [← mul_apply_eq_comp, he, one_apply_eq_self] at h

omit S in
def strongDualSection (C : Set E) : Set E := {e | ∀ x ∈ C, ‖x‖ ≤ inner ℝ e x}

omit [FiniteDimensional ℝ E] in
theorem strongDualSection_nonempty : (strongDualSection C).Nonempty := by
  obtain ⟨e, he⟩ := S.solid
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  refine ⟨(2 / r : ℝ) • e, ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let t := r / (2 * ‖x‖)
  have ht : 0 < t := div_pos hr (by positivity)
  have htx : t * ‖x‖ = r / 2 := by dsimp only [t]; field_simp
  have hz : e - t • x ∈ C := hball (by
    have hdist : dist (e - t • x) e = t * ‖x‖ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    rw [Metric.mem_ball, hdist, htx]
    exact half_lt_self hr)
  have hh := (S.selfDual _).mp hz x hx
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonneg] at hh
  have hb : (r / 2) * ‖x‖ ≤ inner ℝ e x := by rwa [pow_two, ← mul_assoc, htx] at hh
  rw [real_inner_smul_left]
  calc
    ‖x‖ = (2 / r) * ((r / 2) * ‖x‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

omit [FiniteDimensional ℝ E] in
theorem strongDualSection_subset_interior : strongDualSection C ⊆ interior C := by
  intro e he
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨1, zero_lt_one, fun z hz => ?_⟩
  apply (S.selfDual _).mpr
  intro x hx
  have hLower := neg_le_of_abs_le (abs_real_inner_le_norm (z - e) x)
  rw [inner_sub_left] at hLower
  have hd : ‖z - e‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hprod := mul_le_mul_of_nonneg_right hd.le (norm_nonneg x)
  linarith [he x hx]

omit S [FiniteDimensional ℝ E] in
theorem strongDualSection_closed : IsClosed (strongDualSection C) := by
  have he : strongDualSection C = ⋂ x : C, {e | ‖x.val‖ ≤ inner ℝ e x.val} := by
    ext e
    simp only [strongDualSection, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
  rw [he]
  exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_id.inner continuous_const)

omit S in
theorem norm_apply_of_star_eq_inv (g : (End ℝ E)ˣ) (hg : star g.val = (g⁻¹).val) (x : E) :
    ‖g.val x‖ = ‖x‖ := by
  have h := LinearMap.adjoint_inner_right g.val x (g.val x)
  change inner ℝ x ((star g.val) (g.val x)) = inner ℝ (g.val x) (g.val x) at h
  rw [hg, ← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm

/-- Some interior point is fixed by every orthogonal cone automorphism. The proof takes the
least-norm point dominating the norm on the dual cone. -/
theorem exists_interior_fixed_by_orthogonal :
    ∃ e ∈ interior C, ∀ g ∈ linearSetAutomorphisms C, star g.val = (g⁻¹).val → g.val e = e := by
  obtain ⟨u, hu⟩ := S.strongDualSection_nonempty
  let K : Set E := strongDualSection C ∩ Metric.closedBall 0 ‖u‖
  have hK : IsCompact K := (isCompact_closedBall (0 : E) ‖u‖).inter_left
    (strongDualSection_closed (C := C))
  obtain ⟨e, he, hmin⟩ := hK.exists_isMinOn ⟨u, hu, by simp [Metric.mem_closedBall]⟩
    continuous_norm.continuousOn
  have hemin (x : E) (hx : x ∈ strongDualSection C) : ‖e‖ ≤ ‖x‖ := by
    by_cases h : ‖x‖ ≤ ‖u‖
    · exact hmin ⟨hx, by simpa only [Metric.mem_closedBall, dist_zero_right] using h⟩
    · have he' : ‖e‖ ≤ ‖u‖ := by simpa only [Metric.mem_closedBall, dist_zero_right] using he.2
      exact he'.trans (le_of_not_ge h)
  refine ⟨e, S.strongDualSection_subset_interior he.1, fun g hg hstar => ?_⟩
  have hse (x : E) (hx : x ∈ C) : ‖x‖ ≤ inner ℝ (g.val e) x := by
    have hInv : star (g⁻¹).val = g.val := by rw [← hstar, star_star]
    have h := he.1 ((g⁻¹).val x) (((linearSetAutomorphisms C).inv_mem hg x).mpr hx)
    rw [norm_apply_of_star_eq_inv g⁻¹ (by simpa only [inv_inv] using hInv), ← hstar,
      LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right] at h
    exact h
  have hmid : (1 / 2 : ℝ) • (g.val e + e) ∈ strongDualSection C := by
    intro x hx
    rw [real_inner_smul_left, inner_add_left]
    linarith [hse x hx, he.1 x hx]
  have hmidNorm := hemin _ hmid
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] at hmidNorm
  have hnormEq := norm_apply_of_star_eq_inv g hstar e
  have hp := parallelogram_law_with_norm ℝ (g.val e) e
  rw [hnormEq] at hp
  have hsq : (2 * ‖e‖) ^ 2 ≤ ‖g.val e + e‖ ^ 2 :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (by linarith)
  have hzero : ‖g.val e - e‖ = 0 := by nlinarith [norm_nonneg (g.val e - e)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end GeometricSymmetricCone
end FiniteMemory
