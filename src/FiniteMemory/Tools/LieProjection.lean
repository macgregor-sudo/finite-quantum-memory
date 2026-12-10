/- SPDX-License-Identifier: Apache-2.0 -/

module

public import Mathlib.Topology.Algebra.Group.OpenMapping
public import TauCeti.Geometry.Lie.Exponential.Generation
public import TauCeti.Geometry.Lie.Functor

@[expose] public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace FiniteMemory

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {I : ModelWithCorners ℝ E M} {J : ModelWithCorners ℝ F N}
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  [ChartedSpace M H] [ChartedSpace N G] [Group H] [Group G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [LieGroup I ∞ H] [LieGroup J ∞ G] [T2Space H] [T2Space G]
  [BoundarylessManifold I H] [BoundarylessManifold J G]

/-- The derivative of an open smooth homomorphism of finite-dimensional real Lie groups is
surjective. In exponential coordinates, its image contains a neighborhood of zero. -/
theorem lieMap_surjective_of_isOpenMap (π : ContMDiffMonoidMorphism I J ∞ H G)
    (hopen : IsOpenMap π) : Function.Surjective (lieMap π) := by
  let logH := lieLog (I := I) (G := H)
  let logG := lieLog (I := J) (G := G)
  have hzeroH : Tendsto logH (𝓝 (1 : H)) (𝓝 0) := by
    have h : ContinuousAt logH (1 : H) := contMDiffAt_lieLog_one.continuousAt
    change Tendsto logH (𝓝 (1 : H)) (𝓝 (logH 1)) at h
    simpa only [logH, lieLog_one] using h
  have hzeroπ : Tendsto (lieMap π) (𝓝 (0 : LeftInvariantDerivation I H)) (𝓝 0) := by
    have h : ContinuousAt (lieMap π) (0 : LeftInvariantDerivation I H) :=
      (continuous_lieMap π).continuousAt
    change Tendsto (lieMap π) (𝓝 (0 : LeftInvariantDerivation I H)) (𝓝 (lieMap π 0)) at h
    simpa only [map_zero] using h
  have hlocal : ∀ᶠ x : H in 𝓝 1,
      lieExp (logH x) = x ∧ logG (lieExp (lieMap π (logH x))) = lieMap π (logH x) :=
    (eventually_lieExp_lieLog (I := I) (G := H)).and
      ((hzeroπ.comp hzeroH)
        |>.eventually (eventually_lieLog_lieExp (I := J) (G := G)))
  let U : Set H := {x | lieExp (logH x) = x ∧
    logG (lieExp (lieMap π (logH x))) = lieMap π (logH x)}
  have himage : (π : H → G) '' U ∈ 𝓝 (1 : G) := by
    simpa only [map_one] using hopen.image_mem_nhds (show U ∈ 𝓝 (1 : H) from hlocal)
  have hexp : Tendsto (lieExp (I := J) (G := G))
      (𝓝 (0 : LeftInvariantDerivation J G)) (𝓝 (1 : G)) := by
    have h : ContinuousAt (lieExp (I := J) (G := G)) (0 : LeftInvariantDerivation J G) :=
      contMDiff_lieExp.continuous.continuousAt
    change Tendsto lieExp (𝓝 (0 : LeftInvariantDerivation J G)) (𝓝 (lieExp (0 :
      LeftInvariantDerivation J G))) at h
    simpa only [lieExp_zero] using h
  have hrange : (LinearMap.range (lieMap π).toLinearMap : Set (LeftInvariantDerivation J G)) ∈
      𝓝 (0 : LeftInvariantDerivation J G) := by
    filter_upwards [hexp.eventually himage, eventually_lieLog_lieExp (I := J) (G := G)]
      with Y hY hlog
    obtain ⟨x, hx, hxy⟩ := hY
    have hread : lieExp (lieMap π (logH x)) = lieExp Y := by
      rw [← map_lieExp, hx.1, hxy]
    exact ⟨logH x, hx.2.symm.trans ((congrArg logG hread).trans hlog)⟩
  apply LinearMap.range_eq_top.mp
  exact Submodule.eq_top_of_nonempty_interior' _ ⟨0, mem_interior_iff_mem_nhds.mpr hrange⟩

/-- A surjective smooth homomorphism from a sigma-compact finite-dimensional real Lie group
induces a surjective Lie map. -/
theorem lieMap_surjective_of_surjective [WeaklyLocallyCompactSpace H] [SigmaCompactSpace H]
    [BaireSpace G] (π : ContMDiffMonoidMorphism I J ∞ H G) (hπ : Function.Surjective π) :
    Function.Surjective (lieMap π) := by
  let := topologicalGroup_of_lieGroup I ∞ (G := H)
  let := topologicalGroup_of_lieGroup J ∞ (G := G)
  exact lieMap_surjective_of_isOpenMap π
    (π.toMonoidHom.isOpenMap_of_sigmaCompact hπ π.contMDiff_toFun.continuous)

/-- A smooth homomorphism with surjective Lie map onto a preconnected target is already
surjective on the source identity component. -/
theorem surjective_connectedComponent_of_lieMap_surjective [PreconnectedSpace G]
    (π : ContMDiffMonoidMorphism I J ∞ H G) (hπ : Function.Surjective (lieMap π)) :
    ∀ g : G, ∃ h ∈ connectedComponent (1 : H), π h = g := by
  let := topologicalGroup_of_lieGroup I ∞ (G := H)
  let K := Subgroup.connectedComponentOfOne H
  have htop : K.map π.toMonoidHom = ⊤ := by
    refine top_unique ?_
    rw [← TauCeti.closure_range_lieExp_eq_top (I := J) (G := G), Subgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    obtain ⟨Z, rfl⟩ := hπ X
    exact ⟨lieExp Z, TauCeti.lieExp_mem_connectedComponent_one Z, map_lieExp π Z⟩
  intro g
  have hg : g ∈ K.map π.toMonoidHom := by rw [htop]; exact Subgroup.mem_top _
  exact hg

end FiniteMemory
