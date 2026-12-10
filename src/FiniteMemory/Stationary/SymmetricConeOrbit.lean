/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.SymmetricConeCartan
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Algebra.Group.OpenMapping

@[expose] public section

noncomputable section

open Module Filter NormedSpace FiniteMemory.Tools
open scoped Topology InnerProductSpace

namespace FiniteMemory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace GeometricSymmetricCone

variable {C : Set E} (S : GeometricSymmetricCone C)

local instance : TopologicalSpace ((End ℝ E)ˣ) := endUnitTopology
local instance : IsTopologicalGroup ((End ℝ E)ˣ) :=
  isTopologicalGroup_induced (endUnitToContinuous (V := E))

include S

/-- A neighborhood of the identity moves an interior point over a neighborhood of that point. -/
theorem orbit_image_mem_nhds {e : E} (he : e ∈ interior C)
    {U : Set (linearSetAutomorphisms C)} (hU : U ∈ 𝓝 1) :
    (fun g : linearSetAutomorphisms C => g.val.val e) '' U ∈ 𝓝 e := by
  let K := linearSetAutomorphisms C
  let I := ↥(interior C)
  let u := endUnitToContinuous (V := E)
  have hEmb : Topology.IsClosedEmbedding u := by
    refine ⟨⟨⟨rfl⟩, u.injective⟩, ?_⟩
    rw [Set.range_eq_univ.mpr u.surjective]
    exact isClosed_univ
  let : T2Space ((End ℝ E)ˣ) := hEmb.isEmbedding.t2Space
  let : SigmaCompactSpace (E →L[ℝ] E)ˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  let : SigmaCompactSpace ((End ℝ E)ˣ) := hEmb.sigmaCompactSpace
  let : SigmaCompactSpace K := S.automorphisms_closed.sigmaCompactSpace
  let : BaireSpace I := isOpen_interior.baireSpace
  let act (g : K) (x : I) : I := by
    have hg : g.val ∈ linearSetAutomorphisms (interior C) := by
      rw [S.automorphisms_eq]
      exact g.property
    exact ⟨g.val.val x.val, (hg x.val).mpr x.property⟩
  let : MulAction K I := {
    smul := act
    one_smul := fun x => Subtype.ext (one_apply_eq_self x.val)
    mul_smul := fun _ _ _ => rfl }
  let : MulAction.IsPretransitive K I := ⟨by
    intro x y
    obtain ⟨g, hg, hxy⟩ := S.homogeneous x.val x.property y.val y.property
    have hg' : g ∈ linearSetAutomorphisms C := by rwa [← S.automorphisms_eq]
    exact ⟨⟨g, hg'⟩, Subtype.ext hxy⟩⟩
  let : ContinuousSMul K I := ⟨by
    apply Continuous.subtype_mk
    let f (g : K) := (endUnitToContinuous g.val : E →L[ℝ] E)
    have hf : Continuous f := Units.continuous_val.comp (continuous_induced_dom.comp continuous_subtype_val)
    exact (hf.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)⟩
  have hh : (fun g : K => g • (⟨e, he⟩ : I)) '' U ∈ 𝓝 (⟨e, he⟩ : I) := by
    simpa only [one_smul] using (isOpenMap_smul_of_sigmaCompact (⟨e, he⟩ : I)).image_mem_nhds hU
  have hImage := isOpen_interior.isOpenMap_subtype_val.image_mem_nhds hh
  rw [Set.image_image] at hImage
  exact hImage

end GeometricSymmetricCone

/-- An invertible strict derivative gives injectivity on a neighborhood of the base point. -/
theorem exists_injOn_nhds_of_strictFDerivAt_equiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] (F : V → W)
    (L : V ≃L[ℝ] W) (x : V) (hD : HasStrictFDerivAt F L.toContinuousLinearMap x) :
    ∃ U ∈ 𝓝 x, Set.InjOn F U := by
  let chart := HasStrictFDerivAt.toOpenPartialHomeomorph (f' := L) (a := x) F hD
  have hChart : (chart : V → W) = F := HasStrictFDerivAt.toOpenPartialHomeomorph_coe (f' := L) hD
  have hx : x ∈ chart.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source (f' := L) hD
  exact ⟨chart.source, chart.open_source.mem_nhds hx, hChart ▸ chart.injOn⟩

/-- A locally full orbit of symmetric exponentials forces their evaluation to be onto.
After orthogonal projection to the evaluation range, the orbit chart is locally injective by
the inverse function theorem. A transverse vector would violate this local injectivity. -/
theorem evaluation_surjective_of_local_exp_orbit (P : Submodule ℝ (E →L[ℝ] E)) (e : E)
    (hinj : Function.Injective (fun X : P => (X.val : E →L[ℝ] E) e))
    (hlocal : ∀ U ∈ 𝓝 (0 : P), (fun X : P => exp X.val e) '' U ∈ 𝓝 e) :
    Function.Surjective (fun X : P => (X.val : E →L[ℝ] E) e) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let ev := (ContinuousLinearMap.apply ℝ E e).comp P.subtypeL
  let W := LinearMap.range ev.toLinearMap
  let L : P ≃L[ℝ] W := (LinearEquiv.ofInjective ev.toLinearMap hinj).toContinuousLinearEquiv
  let F (X : P) := W.orthogonalProjectionOnto (exp X.val e)
  have hD : HasStrictFDerivAt F (L : P →L[ℝ] W) 0 := by
    let A := E →L[ℝ] E
    have hzero : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℝ] A) (P.subtypeL 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
    have hd := hzero.comp (0 : P) P.subtypeL.hasStrictFDerivAt
    let R := W.orthogonalProjectionOnto.comp (ContinuousLinearMap.apply ℝ E e)
    have hs : HasStrictFDerivAt F (R.comp ((1 : A →L[ℝ] A).comp P.subtypeL)) 0 :=
      R.hasStrictFDerivAt.comp (0 : P) hd
    have hLin : (L : P →L[ℝ] W) = R.comp ((1 : A →L[ℝ] A).comp P.subtypeL) := by
      ext X
      show (ev X : E) = (W.orthogonalProjectionOnto (ev X) : E)
      exact congrArg Subtype.val
        (W.orthogonalProjectionOnto_mem_subspace_eq_self (⟨ev X, ⟨X, rfl⟩⟩ : W)).symm
    rwa [hLin]
  let : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  obtain ⟨U, hU, hInj⟩ := exists_injOn_nhds_of_strictFDerivAt_equiv F L 0 hD
  have h0 : (0 : P) ∈ U := mem_of_mem_nhds hU
  have hIm := hlocal U hU
  have hu (x : E) (hx : x ∈ (fun X : P => exp X.val e) '' U)
      (hW : W.orthogonalProjectionOnto x = W.orthogonalProjectionOnto e) : x = e := by
    obtain ⟨X, hX, rfl⟩ := hx
    have hEq : F X = F 0 := by
      simpa only [F, Submodule.coe_zero, exp_zero, one_apply_eq_self] using hW
    have heq := hInj hX h0 hEq
    change (exp X.val) e = e
    rw [heq, Submodule.coe_zero, exp_zero, one_apply_eq_self]
  by_contra hn
  have hW : W ≠ ⊤ := fun htop => hn (LinearMap.range_eq_top.mp htop)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt (Submodule.orthogonal_eq_bot_iff (K := W)).mp hW)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hIm
  let t := r / (2 * (‖v‖ + 1))
  have ht : 0 < t := div_pos hr (by positivity)
  have hdist : t * ‖v‖ < r := by
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
    nlinarith [norm_nonneg v]
  have hProj : W.orthogonalProjectionOnto (e + t • v) = W.orthogonalProjectionOnto e := by
    rw [map_add, map_smul, W.orthogonalProjectionOnto_eq_zero_iff.mpr hv, smul_zero, add_zero]
  have hx : e + t • v ∈ Metric.ball e r := by
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hz := hu _ (hball hx) hProj
  exact hv0 ((smul_eq_zero.mp (add_left_cancel (hz.trans (add_zero e).symm))).resolve_left ht.ne')

end FiniteMemory
