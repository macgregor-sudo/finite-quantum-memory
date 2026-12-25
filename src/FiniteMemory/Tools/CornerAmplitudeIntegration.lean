/- SPDX-License-Identifier: Apache-2.0 -/

module

public import FiniteMemory.Tools.CornerAmplitude
public import FiniteMemory.Tools.SemisimpleIntegration
public import Mathlib.Algebra.Algebra.Pi

@[expose] public section

namespace FiniteMemory

open Tools TauCeti.Lie LieAlgebra
open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

noncomputable local instance (n : ℕ) : NormedAlgebra ℝ (ComplexMatrix n) := .restrictScalars ℝ ℂ _
noncomputable local instance (n : ℕ) : NormedSpace ℝ (ComplexMatrix n) := NormedAlgebra.toNormedSpace _
local instance (n : ℕ) : CompleteSpace (ComplexMatrix n) := FiniteDimensional.completeSpace ℂ _

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Op" => (V →L[ℝ] V)
local instance : CompleteSpace Op := FiniteDimensional.completeSpace ℝ _

/-- The embedded Lie group structure on the closed group `G` of operators on `V`, with its ambient
Lie algebra as the model space. -/
noncomputable def Tools.operatorSubgroupEmbeddedData (G : Subgroup Opˣ) (hG : IsClosed (G : Set Opˣ)) :
    EmbeddedLieSubgroupData 𝓘(ℝ, Op) G (operatorSubgroupLie G).toSubmodule := by
  let : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, Op) Opˣ) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  exact .ofIsClosed hG

namespace BlockCorner

variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U * U = U}
  {σ : Type*} [Fintype σ] [DecidableEq σ] {D : QuotientDatum d V}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Zariski-dense projected units give the traceless Lie action on the reachable
quotient and smooth representations of its single simply connected covering group.
The derivatives of those group representations are exactly the block actions in the quotient. -/
theorem exists_tracelessLieAction_with_integrations (C : BlockCorner U hU hUU)
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (hRank : ∀ T ∈ S.fiber, endomorphismRank U ≤ endomorphismRank T)
    (b : Module.Basis σ ℝ V) (G : Subgroup (Module.End ℝ V)ˣ)
    (hG : @IsClosed _ (endUnitTopology (V := V)) (G : Set (Module.End ℝ V)ˣ))
    [PreconnectedSpace (operatorGroup G)]
    [HasTrivialRadical ℝ (operatorSubgroupLie (operatorGroup G))]
    (hDense : (G : Set (Module.End ℝ V)ˣ) ⊆ relativeZariskiClosure b (S.units ⊓ G : Subgroup _)) :
    ∃ r : operatorSubgroupLie (operatorGroup G) →ₗ⁅ℝ⁆ C.algebra,
      (∀ Z k, Matrix.trace (r Z k) = 0) ∧
      (∀ Z (x : C.reachable D), ∃ y : C.reachable D,
        (∀ k, (y : C.algebra) k = r Z k * (x : C.algebra) k +
          (x : C.algebra) k * (r Z k).conjTranspose) ∧
        C.quotient S hF y = operatorSubgroupLieIncl (operatorGroup G) Z (C.quotient S hF x)) ∧
      let H := operatorGroup G
      let L := (operatorSubgroupLie H).toSubmodule
      let native := operatorSubgroupEmbeddedData H (isClosed_operatorGroup G hG)
      let _ : ChartedSpace L H := native.chartedSpace
      let _ : LieGroup 𝓘(ℝ, L) ∞ H := native.lieGroup
      ∃ (Cover : Type u) (_ : TopologicalSpace Cover) (_ : ChartedSpace L Cover)
          (_ : Group Cover) (_ : LieGroup 𝓘(ℝ, L) ∞ Cover)
          (q : ContMDiffMonoidMorphism 𝓘(ℝ, L) 𝓘(ℝ, L) ∞ Cover H),
        SimplyConnectedSpace Cover ∧ IsCoveringMap q ∧ Function.Bijective (lieMap q) ∧
        ∀ k, ∃ ρ : ContMDiffMonoidMorphism 𝓘(ℝ, L) 𝓘(ℝ, ComplexMatrix (C.blockSize k)) ∞
            Cover (ComplexMatrix (C.blockSize k))ˣ,
          ∀ X, unitsLieAlgebraLieEquiv (lieMap ρ X) =
            r (native.lieEquivLieSubalgebraOfSubgroup (lieMap q X)) k := by
  obtain ⟨r, htrace, hr⟩ := C.exists_tracelessLieAction S hF hRank b G hG hDense
  refine ⟨r, htrace, hr, ?_⟩
  dsimp only
  let H := operatorGroup G
  let L := (operatorSubgroupLie H).toSubmodule
  let native := operatorSubgroupEmbeddedData H (isClosed_operatorGroup G hG)
  let : ChartedSpace L H := native.chartedSpace
  let : LieGroup 𝓘(ℝ, L) ∞ H := native.lieGroup
  let : FiniteDimensional ℝ L := finiteDimensional_operatorSubgroupLie H
  let : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, L) H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let : SecondCountableTopology (Opˣ) := Units.isEmbedding_embedProduct.secondCountableTopology
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : ConnectedSpace H :=
    { toPreconnectedSpace := inferInstanceAs (PreconnectedSpace (operatorGroup G))
      toNonempty := ⟨(1 : H)⟩ }
  let e := native.lieEquivLieSubalgebraOfSubgroup
  let : IsKilling ℝ (LeftInvariantDerivation 𝓘(ℝ, L) H) := isKilling_of_equiv e.symm
  let : HasTrivialRadical ℝ (LeftInvariantDerivation 𝓘(ℝ, L) H) := inferInstance
  obtain ⟨Cover, ts, chart, _, group, lg, p, hp, hsc, hcover, hlie⟩ :=
    TauCeti.UniversalCover.exists_universalCover (I := 𝓘(ℝ, L)) (G := H)
  let : TopologicalSpace Cover := ts
  let : ChartedSpace L Cover := chart
  let : Group Cover := group
  let : LieGroup 𝓘(ℝ, L) ∞ Cover := lg
  let : SimplyConnectedSpace Cover := hsc
  let q : ContMDiffMonoidMorphism 𝓘(ℝ, L) 𝓘(ℝ, L) ∞ Cover H := ⟨p, hp⟩
  refine ⟨Cover, ts, chart, group, lg, q, hsc, hcover, hlie, fun k => ?_⟩
  let rₖ := (Pi.evalAlgHom ℝ (fun i => ComplexMatrix (C.blockSize i)) k).toLieHom.comp
    (r.comp e.toLieHom)
  exact exists_matrixRepresentation_of_semisimple q rₖ

end BlockCorner

end FiniteMemory
