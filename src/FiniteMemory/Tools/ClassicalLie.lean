/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Tools.ClassicalObstruction
public import FiniteMemory.Tools.ZariskiLie
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import TauCeti.Geometry.Lie.Subgroup.Commutative

@[expose] public section

namespace FiniteMemory.Tools

open scoped ContDiff Manifold

section EndomorphismGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local instance classicalOperatorComplete : CompleteSpace (V →L[ℝ] V) :=
  FiniteDimensional.completeSpace ℝ _

/-- A simultaneous real diagonalization of an operator group forces its Lie algebra
to be abelian. -/
theorem isLieAbelian_endLieAlgebra_of_simultaneouslyDiagonalizable
    (K : Subgroup (Module.End ℝ V)ˣ)
    (h : SimultaneouslyDiagonalizable (K : Set (Module.End ℝ V)ˣ)) :
    IsLieAbelian (endLieAlgebra K) := by
  let : IsMulCommutative (operatorGroup K) := IsMulCommutative.of_comm fun g k => by
    apply Subtype.ext
    apply endUnitToContinuous.symm.injective
    change endUnitToContinuous.symm (g.val * k.val) = endUnitToContinuous.symm (k.val * g.val)
    rw [map_mul, map_mul]
    exact commute_of_simultaneouslyDiagonalizable h g.property k.property
  let e := ((Module.End.toContinuousLinearMap (𝕜 := ℝ) V).toLieEquiv).trans
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := V →L[ℝ] V)).symm
  constructor
  intro x y
  apply Subtype.ext
  apply e.injective
  change e ⁅(x : Module.End ℝ V), (y : Module.End ℝ V)⁆ = e 0
  rw [LieEquiv.map_lie, map_zero]
  exact TauCeti.Lie.lie_eq_zero_of_mem_lieSubalgebraOfSubgroup
    (K := operatorGroup K) x.property y.property

end EndomorphismGroup

variable {V E H G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]

/-- A faithful representation of a Lie group with nonabelian Lie algebra has
no common real diagonalizing basis. -/
theorem not_simultaneouslyDiagonalizable_of_nonabelian_lieAlgebra
    (ρ : G →* (Module.End ℝ V)ˣ) (hFaithful : Function.Injective ρ)
    (hLie : ¬ IsLieAbelian (LeftInvariantDerivation I G)) :
    ¬ SimultaneouslyDiagonalizable (ρ.range : Set (Module.End ℝ V)ˣ) := by
  intro hDiag
  let : IsMulCommutative G := IsMulCommutative.of_comm fun g k => by
    apply hFaithful
    rw [map_mul, map_mul]
    exact commute_of_simultaneouslyDiagonalizable hDiag ⟨g, rfl⟩ ⟨k, rfl⟩
  exact hLie (TauCeti.Lie.isLieAbelian_of_isMulCommutative (I := I))

/-- A positive-dimensional semisimple Lie algebra supplies the group-theoretic
hypothesis of the classical obstruction. -/
theorem not_simultaneouslyDiagonalizable_of_positiveDimensional_semisimple_lieAlgebra
    [LieAlgebra.HasTrivialRadical ℝ (LeftInvariantDerivation I G)]
    (ρ : G →* (Module.End ℝ V)ˣ) (hFaithful : Function.Injective ρ)
    (hDim : 0 < Module.finrank ℝ (LeftInvariantDerivation I G)) :
    ¬ SimultaneouslyDiagonalizable (ρ.range : Set (Module.End ℝ V)ˣ) := by
  apply not_simultaneouslyDiagonalizable_of_nonabelian_lieAlgebra (I := I) ρ hFaithful
  intro hAbelian
  let : IsLieAbelian (LeftInvariantDerivation I G) := hAbelian
  have hSub := LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian ℝ
    (LeftInvariantDerivation I G)
  exact (not_nontrivial_iff_subsingleton.mpr hSub) (Module.nontrivial_of_finrank_pos hDim)

end FiniteMemory.Tools
