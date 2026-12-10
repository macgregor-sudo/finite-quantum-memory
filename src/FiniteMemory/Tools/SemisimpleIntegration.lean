/- SPDX-License-Identifier: Apache-2.0 -/

module

public import FiniteMemory.Tools.ProjectiveIntegration
public import FiniteMemory.Tools.MatrixLieDecomposition
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace FiniteMemory.Tools

open scoped ContDiff Manifold Matrix.Norms.L2Operator
open NormedSpace TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] TauCeti.normedAlgebraRatOfReal

noncomputable local instance {κ : Type*} [Fintype κ] [DecidableEq κ] :
    NormedAlgebra ℝ (Matrix κ κ ℂ) := .restrictScalars ℝ ℂ _
noncomputable local instance {κ : Type*} [Fintype κ] [DecidableEq κ] :
    NormedSpace ℝ (Matrix κ κ ℂ) := NormedAlgebra.toNormedSpace _
local instance {κ : Type*} [Fintype κ] [DecidableEq κ] :
    CompleteSpace (Matrix κ κ ℂ) := FiniteDimensional.completeSpace ℂ _

universe u

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
  [SecondCountableTopology G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝔤" => LeftInvariantDerivation I G
local notation "Mat" => Matrix ι ι ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A finite-dimensional complex matrix representation of a real semisimple Lie algebra
integrates along a simply connected Lie group. All irreducible summands are lifted on the
same group, and the resulting Lie derivative is the original action. -/
theorem exists_matrixRepresentation_of_semisimple
    {E₀ M₀ S : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [TopologicalSpace M₀] {I₀ : ModelWithCorners ℝ E₀ M₀}
    [Group S] [TopologicalSpace S] [ChartedSpace M₀ S] [LieGroup I₀ ∞ S] [SimplyConnectedSpace S]
    [PreconnectedSpace G] [LieAlgebra.HasTrivialRadical ℝ 𝔤]
    (q : ContMDiffMonoidMorphism I₀ I ∞ S G)
    (r : 𝔤 →ₗ⁅ℝ⁆ Mat) :
    ∃ rep : ContMDiffMonoidMorphism I₀ 𝓘(ℝ, Mat) ∞ S Matˣ,
      ∀ X, unitsLieAlgebraLieEquiv (lieMap rep X) = r (lieMap q X) := by
  let : T2Space G := I.t2Space_of_lieGroup ∞
  let : T2Space S := I₀.t2Space_of_lieGroup ∞
  let : FiniteDimensional ℝ 𝔤 := finiteDimensional_leftInvariantDerivation
    BoundarylessManifold.isInteriorPoint
  obtain ⟨k, n, b, s, hn, htr, hsc, hb⟩ := exists_matrixLieBlockDecomposition r
  let B (i : Fin k) := Matrix (Fin (n i)) (Fin (n i)) ℂ
  have hExist (i : Fin k) := by
    let : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
    exact exists_matrixRepresentation_of_scalar_commutant q (s i) (htr i) (hsc i)
  choose rep hRep using hExist
  let D := ∀ i : Fin k, B i
  let wr : S →* (∀ i : Fin k, (B i)ˣ) :=
    { toFun := fun x i => rep i x
      map_one' := funext fun i => map_one (rep i)
      map_mul' := fun x y => funext fun i => map_mul (rep i) x y }
  let raw : S →* Dˣ := MulEquiv.piUnits.symm.toMonoidHom.comp wr
  have hraw : Continuous raw := by
    apply Units.continuous_iff.mpr
    constructor
    · exact continuous_pi fun i => Units.continuous_val.comp (rep i).contMDiff_toFun.continuous
    · exact continuous_pi fun i => (Units.continuous_val.comp continuous_inv).comp
        (rep i).contMDiff_toFun.continuous
  let c := (Matrix.toLinAlgEquiv' (R := ℂ) (n := ι)).trans (LinearMap.toMatrixAlgEquiv b)
  let read : D →+* Mat := c.symm.toRingHom.comp
    (Matrix.blockDiagonal'RingHom (fun i => Fin (n i)) ℂ)
  have hread : Continuous read := c.symm.toLinearMap.continuous_of_finiteDimensional.comp
    continuous_id.matrix_blockDiagonal'
  let mul : S →ₜ* Matˣ :=
    ⟨(Units.map read.toMonoidHom).comp raw, (hread.units_map read.toMonoidHom).comp hraw⟩
  let F := mul.toContMDiffMonoidMorphism I₀ 𝓘(ℝ, Mat)
  have hF (x : S) : (F x).val = read (raw x).val := by
    change ((mul.toContMDiffMonoidMorphism _ _ x : Matˣ) : Mat) = _
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    rfl
  refine ⟨F, matrixMonoidMorphism_lieMap_eq_of_lieExp F (r.comp (lieMap q)).toLinearMap ?_⟩
  intro X
  apply Units.ext
  rw [hF, TauCeti.expUnit_coe]
  let Y := lieMap q X
  have hval : (raw (lieExp X)).val = exp (fun i : Fin k => s i Y) := by
    funext i
    rw [Pi.coe_exp]
    change (rep i (lieExp X)).val = _
    rw [matrixMonoidMorphism_lieExp, hRep i X, TauCeti.expUnit_coe]
  have hdiag : read (fun i : Fin k => s i Y) = r Y := by
    change c.symm (Matrix.blockDiagonal' (fun i => s i Y)) = r Y
    rw [← hb Y]
    exact c.symm_apply_apply _
  rw [hval, NormedSpace.map_exp read hread, hdiag]
  rfl

/-- Every finite-dimensional complex matrix action of the Lie algebra of a connected
semisimple Lie group integrates to a representation on its universal cover. -/
theorem exists_universalCover_matrixRepresentation_of_semisimple
    [ConnectedSpace G] [LieAlgebra.HasTrivialRadical ℝ 𝔤] (r : 𝔤 →ₗ⁅ℝ⁆ Mat) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : ChartedSpace M S)
        (_ : Group S) (_ : LieGroup I ∞ S)
        (q : ContMDiffMonoidMorphism I I ∞ S G)
        (rep : ContMDiffMonoidMorphism I 𝓘(ℝ, Mat) ∞ S Matˣ),
      SimplyConnectedSpace S ∧ IsCoveringMap q ∧ Function.Bijective (lieMap q) ∧
        ∀ X, unitsLieAlgebraLieEquiv (lieMap rep X) = r (lieMap q X) := by
  obtain ⟨S, ts, chart, _, group, lg, p, hp, hs, hcover, hlie⟩ :=
    TauCeti.UniversalCover.exists_universalCover (I := I) (G := G)
  let : TopologicalSpace S := ts
  let : ChartedSpace M S := chart
  let : Group S := group
  let : LieGroup I ∞ S := lg
  let : SimplyConnectedSpace S := hs
  let q : ContMDiffMonoidMorphism I I ∞ S G := ⟨p, hp⟩
  obtain ⟨rep, hrep⟩ := exists_matrixRepresentation_of_semisimple q r
  exact ⟨S, ts, chart, group, lg, q, rep, hs, hcover, hlie, hrep⟩

end FiniteMemory.Tools
