/- SPDX-License-Identifier: Apache-2.0 -/

module

public import FiniteMemory.Tools.CongruenceGraph
public import FiniteMemory.Tools.LieProjection
public import FiniteMemory.Tools.LieSection
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Geometry.Lie.ContinuousFunctor

@[expose] public section

namespace FiniteMemory.Tools

open scoped ContDiff Manifold
open NormedSpace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A V : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A]
  [ContinuousStar A] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]

local instance : CompleteSpace A := FiniteDimensional.completeSpace ℝ _
local instance : CompleteSpace (V →L[ℝ] V) := FiniteDimensional.completeSpace ℝ _
local notation "Op" => (V →L[ℝ] V)
noncomputable local instance : NormedSpace ℝ (A × Op) := NormedAlgebra.toNormedSpace _

/-- The Lie algebra of the group `G` of operators on `V`, in the Lie algebra of all invertible
operators. -/
noncomputable abbrev operatorSubgroupLie (G : Subgroup (V →L[ℝ] V)ˣ) :=
  lieSubalgebraOfSubgroup (I := 𝓘(ℝ, V →L[ℝ] V)) G

/-- An element of the Lie algebra of `G` viewed as a continuous linear endomorphism. -/
noncomputable def operatorSubgroupLieIncl (G : Subgroup (V →L[ℝ] V)ˣ) :
    operatorSubgroupLie G →ₗ⁅ℝ⁆ (V →L[ℝ] V) :=
  (unitsLieAlgebraLieEquiv (R := V →L[ℝ] V)).toLieHom.comp (operatorSubgroupLie G).incl

theorem finiteDimensional_operatorSubgroupLie (G : Subgroup (V →L[ℝ] V)ˣ) :
    FiniteDimensional ℝ (operatorSubgroupLie G) := by
  let : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, Op) Opˣ) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- When the closed congruence graph projects onto a semisimple real group `G`,
the infinitesimal action of `G` on `V` lifts to congruence generators with the exact quotient
intertwiner. -/
theorem exists_congruenceLieLift (R : Submodule ℝ A) (Q : A →ₗ[ℝ] V)
    (G : Subgroup (V →L[ℝ] V)ˣ) (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ))
    [LieAlgebra.HasTrivialRadical ℝ (operatorSubgroupLie G)]
    (honto : ∀ g : G, ∃ z ∈ congruenceGraph R Q G, congruenceGraphProjection z = g.val) :
    ∃ r : operatorSubgroupLie G →ₗ⁅ℝ⁆ A, ∀ Z x, x ∈ R →
      congruenceTangent (r Z) x ∈ R ∧
      Q (congruenceTangent (r Z) x) = operatorSubgroupLieIncl G Z (Q x) := by
  let H := congruenceGraph R Q G
  have hH : IsClosed (H : Set (A × Op)ˣ) := isClosed_congruenceGraph R Q G hG
  let HLie := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, A × Op)) H).toSubmodule
  let GLie := (operatorSubgroupLie G).toSubmodule
  let : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, A × Op) (A × Op)ˣ) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, Op) Opˣ) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let dH : EmbeddedLieSubgroupData 𝓘(ℝ, A × Op) H HLie := .ofIsClosed hH
  let dG : EmbeddedLieSubgroupData 𝓘(ℝ, Op) G GLie := .ofIsClosed hG
  let : ChartedSpace HLie H := dH.chartedSpace
  let : LieGroup 𝓘(ℝ, HLie) ∞ H := dH.lieGroup
  let : ChartedSpace GLie G := dG.chartedSpace
  let : LieGroup 𝓘(ℝ, GLie) ∞ G := dG.lieGroup
  let : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, HLie) H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : LocallyCompactSpace G := hG.locallyCompactSpace
  let : SigmaCompactSpace (A × Op)ˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  let : SigmaCompactSpace H := hH.sigmaCompactSpace
  let P : H →ₜ* G :=
    { toMonoidHom := (congruenceGraphProjection.comp H.subtype).codRestrict G
        fun z => (mem_congruenceGraph R Q G z.val).mp z.property |>.1
      continuous_toFun := (continuous_congruenceGraphProjection.comp continuous_subtype_val).subtype_mk _ }
  let p := P.toContMDiffMonoidMorphism 𝓘(ℝ, HLie) 𝓘(ℝ, GLie)
  have hp_apply (z : H) : (p z : Opˣ) = congruenceGraphProjection z.val := by
    change ((P.toContMDiffMonoidMorphism 𝓘(ℝ, HLie) 𝓘(ℝ, GLie) z : G) : Opˣ) = _
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    rfl
  have hp : Function.Surjective p := by
    intro g
    obtain ⟨z, hz, heq⟩ := honto g
    exact ⟨⟨z, hz⟩, Subtype.ext ((hp_apply ⟨z, hz⟩).trans heq)⟩
  let eG := dG.lieEquivLieSubalgebraOfSubgroup
  obtain ⟨s, hs⟩ := exists_lieSection_of_surjective_semisimple
    (eG.toLieHom.comp (lieMap p)) (eG.surjective.comp (lieMap_surjective_of_surjective p hp))
  let iH := (unitsLieAlgebraLieEquiv (R := A × Op)).toLieHom.comp dH.lieMapSubtypeVal
  let r := (AlgHom.fst ℝ A Op).toLieHom.comp (iH.comp s)
  refine ⟨r, fun Z => congruenceTangent_intertwines R Q _ _ ?_⟩
  intro t
  let Y : LeftInvariantDerivation 𝓘(ℝ, GLie) G := lieMap p (s Z)
  have hsec : eG Y = Z := congrFun (congrArg DFunLike.coe hs) Z
  let z : H := lieExp (t • s Z)
  let w : G := lieExp (t • Y)
  have hAmp : ((z.val : (A × Op)ˣ) : A × Op).1 = exp (t • r Z) := by
    have h := congrArg Prod.fst (dH.coe_lieExp_smul (s Z) t)
    change ((dH.subtypeVal (lieExp (t • s Z)) : (A × Op)ˣ) : A × Op).1 = _ at h
    rw [dH.subtypeVal_apply, Prod.fst_exp] at h
    have hr : r Z = (unitsLieAlgebraEquiv (dH.lieMapSubtypeVal (s Z))).1 := by
      simpa only [r, iH, LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.fst_apply,
        LieEquiv.coe_toLieHom] using congrArg Prod.fst
          (unitsLieAlgebraLieEquiv_apply (R := A × Op) (dH.lieMapSubtypeVal (s Z)))
    rw [hr]
    simpa only [z] using! h
  have hModel : ((z.val : (A × Op)ˣ) : A × Op).2 = exp (t • operatorSubgroupLieIncl G Z) := by
    have h := dG.coe_lieExp_smul Y t
    rw [dG.subtypeVal_apply] at h
    have hpz : p z = w := by
      have he := map_lieExp p (t • s Z)
      rw [map_smul] at he
      exact he
    have hread : ((z.val : (A × Op)ˣ) : A × Op).2 = (p z : Opˣ).val := by
      rw [hp_apply]
      rfl
    rw [hread, hpz]
    calc
      _ = exp (t • unitsLieAlgebraEquiv (dG.lieMapSubtypeVal Y)) := h
      _ = _ := by
        rw [← dG.lieEquivLieSubalgebraOfSubgroup_apply]
        change exp (t • unitsLieAlgebraEquiv (R := Op) (↑(eG Y))) = _
        rw [hsec]
        exact congrArg (fun X : Op => exp (t • X))
          (unitsLieAlgebraLieEquiv_apply (R := Op) (Z : LeftInvariantDerivation _ _)).symm
  have h := (mem_congruenceGraph R Q G z.val).mp z.property |>.2.1
  rw [← hAmp, ← hModel]
  exact h

end FiniteMemory.Tools
