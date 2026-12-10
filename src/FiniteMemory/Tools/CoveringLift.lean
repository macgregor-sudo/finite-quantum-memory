/- SPDX-License-Identifier: Apache-2.0 -/

module

public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Covering
public import TauCeti.Geometry.Lie.UniversalCover.Existence

@[expose] public section

namespace FiniteMemory

open scoped ContDiff Manifold

/-- The based lift of a continuous group homomorphism from a simply connected group through
a covering homomorphism is itself a group homomorphism. -/
theorem exists_continuousMonoidHom_lift_through_cover
    {S H G : Type*} [Group S] [Group H] [Group G]
    [TopologicalSpace S] [TopologicalSpace H] [TopologicalSpace G]
    [ContinuousMul S] [ContinuousMul H] [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
    (p : H →ₜ* G) (hp : IsCoveringMap p) (q : S →ₜ* G) :
    ∃ r : S →ₜ* H, p.comp r = q := by
  obtain ⟨F, ⟨h1, hF⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    (⟨q, q.continuous⟩ : C(S, G)) 1 1 (by simp)
  have hproj (x : S) : p (F x) = q x := congrFun hF x
  let f : S × S → H := fun xy => F (xy.1 * xy.2)
  let g : S × S → H := fun xy => F xy.1 * F xy.2
  have hfg : f = g := hp.eq_of_comp_eq (g₁ := f) (g₂ := g)
    (F.continuous.comp (continuous_fst.mul continuous_snd))
    ((F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd))
    (by funext xy; simp [f, g, hproj, map_mul]) (1, 1) (by simp [f, g, h1])
  let r : S →ₜ* H :=
    { toFun := F
      map_one' := h1
      map_mul' := fun x y => congrFun hfg (x, y)
      continuous_toFun := F.continuous }
  refine ⟨r, ?_⟩
  ext x
  exact hproj x

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The lift through a smooth covering homomorphism of finite-dimensional real Lie groups
is smooth. In particular a representation of the covering group pulls back to a smooth
representation on the simply connected cover. -/
theorem exists_smoothMonoidHom_lift_through_cover
    {E F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {I : ModelWithCorners ℝ E X} {J : ModelWithCorners ℝ F Y} {K : ModelWithCorners ℝ D Z}
    {S H G : Type*} [Group S] [Group H] [Group G]
    [TopologicalSpace S] [TopologicalSpace H] [TopologicalSpace G]
    [ChartedSpace X S] [ChartedSpace Y H] [ChartedSpace Z G]
    [LieGroup I ∞ S] [LieGroup J ∞ H] [LieGroup K ∞ G]
    [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
    (p : ContMDiffMonoidMorphism J K ∞ H G) (hp : IsCoveringMap p)
    (q : ContMDiffMonoidMorphism I K ∞ S G) :
    ∃ r : ContMDiffMonoidMorphism I J ∞ S H, p.comp r = q := by
  let := topologicalGroup_of_lieGroup I ∞ (G := S)
  let := topologicalGroup_of_lieGroup J ∞ (G := H)
  let pc : H →ₜ* G := ⟨p.toMonoidHom, p.contMDiff_toFun.continuous⟩
  let qc : S →ₜ* G := ⟨q.toMonoidHom, q.contMDiff_toFun.continuous⟩
  obtain ⟨r, hr⟩ := exists_continuousMonoidHom_lift_through_cover pc hp qc
  refine ⟨r.toContMDiffMonoidMorphism I J, DFunLike.ext _ _ fun x => ?_⟩
  rw [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
    ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
  exact congrFun (congrArg DFunLike.coe hr) x

universe u

/-- A smooth representation on a covering group pulls back to the simply connected
cover. Its Lie map is the original Lie map under the two covering Lie-algebra identifications. -/
theorem exists_universalCover_representation
    {E F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {I : ModelWithCorners ℝ E X} {J : ModelWithCorners ℝ F Y} {K : ModelWithCorners ℝ D Z}
    {G : Type u} {H L : Type*} [Group H] [Group G] [Group L]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace L]
    [ChartedSpace X G] [ChartedSpace Y H] [ChartedSpace Z L]
    [LieGroup I ∞ G] [LieGroup J ∞ H] [LieGroup K ∞ L] [ConnectedSpace G]
    (p : ContMDiffMonoidMorphism J I ∞ H G) (hdp : Function.Bijective (lieMap p))
    (ρ : ContMDiffMonoidMorphism J K ∞ H L) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : ChartedSpace X S)
        (_ : Group S) (_ : LieGroup I ∞ S)
        (q : ContMDiffMonoidMorphism I I ∞ S G) (rep : ContMDiffMonoidMorphism I K ∞ S L),
      SimplyConnectedSpace S ∧ IsCoveringMap q ∧ Function.Bijective (lieMap q) ∧
        ∀ A, lieMap rep A = lieMap ρ ((LieEquiv.ofBijective (lieMap p) hdp).symm (lieMap q A)) := by
  obtain ⟨S, tsp, chart, _, grp, lie, q, hqSmooth, hSC, hCover, hLie⟩ :=
    TauCeti.UniversalCover.exists_universalCover (I := I) (G := G)
  let : TopologicalSpace S := tsp
  let : ChartedSpace X S := chart
  let : Group S := grp
  let : LieGroup I ∞ S := lie
  let : SimplyConnectedSpace S := hSC
  let : LocallyPathConnectedSpace X := I.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace X S
  let qc : ContMDiffMonoidMorphism I I ∞ S G := ⟨q, hqSmooth⟩
  obtain ⟨r, hpr⟩ := exists_smoothMonoidHom_lift_through_cover p
    (p.isCoveringMap_of_lieMap_bijective hdp) qc
  refine ⟨S, tsp, chart, grp, lie, qc, ρ.comp r, hSC, hCover, hLie, fun A => ?_⟩
  rw [lieMap_comp]
  change lieMap ρ (lieMap r A) = _
  apply congrArg (lieMap ρ)
  apply (LieEquiv.ofBijective (lieMap p) hdp).injective
  simp only [LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
  change lieMap p (lieMap r A) = lieMap qc A
  rw [← LieHom.comp_apply, ← lieMap_comp, hpr]

end FiniteMemory
