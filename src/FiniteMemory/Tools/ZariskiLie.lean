/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Tools.ZariskiGroup
public import TauCeti.Geometry.Lie.Subgroup.CartanChart
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.Units

@[expose] public section

namespace FiniteMemory.Tools

open scoped ContDiff Manifold Topology

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

local instance : CompleteSpace (V →L[ℝ] V) := FiniteDimensional.completeSpace ℝ _

/-- An endomorphism subgroup expressed inside the normed operator algebra's units. -/
noncomputable def operatorGroup (K : Subgroup (Module.End ℝ V)ˣ) : Subgroup (V →L[ℝ] V)ˣ :=
  K.comap endUnitToContinuous.symm.toMonoidHom

/-- Closedness transfers to the same subgroup in normed-operator coordinates. -/
theorem isClosed_operatorGroup (K : Subgroup (Module.End ℝ V)ˣ)
    (hK : @IsClosed _ (endUnitTopology (V := V)) (K : Set (Module.End ℝ V)ˣ)) :
    IsClosed (operatorGroup K : Set (V →L[ℝ] V)ˣ) := by
  let : TopologicalSpace (Module.End ℝ V)ˣ := endUnitTopology
  have hcont : Continuous (endUnitToContinuous (V := V)).symm := by
    apply continuous_induced_rng.mpr
    simpa only [Function.comp_def, MulEquiv.apply_symm_apply] using! (continuous_id :
      Continuous (id : (V →L[ℝ] V)ˣ → (V →L[ℝ] V)ˣ))
  exact hK.preimage hcont

/-- The subgroup Lie algebra in linear endomorphisms with the commutator bracket. -/
noncomputable def endLieAlgebra (K : Subgroup (Module.End ℝ V)ˣ) :
    LieSubalgebra ℝ (Module.End ℝ V) :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, V →L[ℝ] V)) (operatorGroup K)).comap
    (((Module.End.toContinuousLinearMap (𝕜 := ℝ) V).toLieEquiv).trans
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := V →L[ℝ] V)).symm).toLieHom

theorem mem_endLieAlgebra (K : Subgroup (Module.End ℝ V)ˣ)
    (hK : @IsClosed _ (endUnitTopology (V := V)) (K : Set (Module.End ℝ V)ˣ))
    (X : Module.End ℝ V) : X ∈ endLieAlgebra K ↔ ∀ t : ℝ, expEndUnit (t • X) ∈ K := by
  let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
  change (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := V →L[ℝ] V)).symm (e X) ∈
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, V →L[ℝ] V)) (operatorGroup K) ↔ _
  rw [TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
    (isClosed_operatorGroup K hK)]
  have hExp (t : ℝ) : endUnitToContinuous (expEndUnit (t • X)) = TauCeti.expUnit (t • e X) := by
    apply Units.ext
    simp [expEndUnit, map_smul, e]
  simp only [← hExp, operatorGroup, Subgroup.mem_comap]
  rfl

/-- Two complete exponential lines in a closed subgroup give the exponential line of their sum. -/
theorem expEndUnit_add_mem_of_lines (K : Subgroup (Module.End ℝ V)ˣ)
    (hK : @IsClosed _ (endUnitTopology (V := V)) (K : Set (Module.End ℝ V)ˣ))
    {X Y : Module.End ℝ V} (hX : ∀ t : ℝ, expEndUnit (t • X) ∈ K)
    (hY : ∀ t : ℝ, expEndUnit (t • Y) ∈ K) : ∀ t : ℝ, expEndUnit (t • (X + Y)) ∈ K :=
  (mem_endLieAlgebra K hK _).mp
    ((endLieAlgebra K).add_mem ((mem_endLieAlgebra K hK X).mpr hX)
      ((mem_endLieAlgebra K hK Y).mpr hY))

/-- Near the identity in a closed subgroup, each unit is the exponential of an
element of its Lie algebra. -/
theorem eventually_exists_expEndUnit_in_subgroup (K : Subgroup (Module.End ℝ V)ˣ)
    (hK : @IsClosed _ (endUnitTopology (V := V)) (K : Set (Module.End ℝ V)ˣ)) :
    let _ : TopologicalSpace (Module.End ℝ V)ˣ := endUnitTopology
    ∀ᶠ g : K in 𝓝 (1 : K), ∃ X ∈ endLieAlgebra K, expEndUnit X = g.val := by
  let : TopologicalSpace (Module.End ℝ V)ˣ := endUnitTopology
  let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
  let u := endUnitToContinuous (V := V)
  let f (g : K) := u g.val
  obtain ⟨U, hU, hcrit⟩ :=
    TauCeti.Lie.exists_mem_nhds_one_iff_exists_mem_lieSubalgebraOfSubgroup_and_lieExp_eq_of_isClosed
      (I := 𝓘(ℝ, V →L[ℝ] V)) (isClosed_operatorGroup K hK)
  have hf : Continuous f := (show Continuous u from continuous_induced_dom).comp continuous_subtype_val
  have hf1 : f 1 = 1 := map_one u
  have ht : Filter.Tendsto f (𝓝 (1 : K)) (𝓝 1) := hf.tendsto' _ _ hf1
  filter_upwards [ht.eventually hU] with g hg
  have hG : f g ∈ operatorGroup K := by
    change u.symm (u g.val) ∈ K
    rw [MulEquiv.symm_apply_apply]
    exact g.property
  obtain ⟨Y, hY, hy⟩ := (hcrit (f g) hg).mp hG
  let X := e.symm (TauCeti.Lie.unitsLieAlgebraLieEquiv Y)
  have hX : X ∈ endLieAlgebra K := by
    change (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := V →L[ℝ] V)).symm (e X) ∈
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, V →L[ℝ] V)) (operatorGroup K)
    simpa only [X, AlgEquiv.apply_symm_apply, LieEquiv.symm_apply_apply] using hY
  refine ⟨X, hX, u.injective ?_⟩
  have hExpo : u (expEndUnit X) = TauCeti.expUnit (e X) := by
    apply Units.ext
    simp [u, expEndUnit, e]
  calc
    u (expEndUnit X) = TauCeti.expUnit (e X) := hExpo
    _ = TauCeti.expUnit (unitsLieAlgebraEquiv Y) := by
      rw [show e X = TauCeti.Lie.unitsLieAlgebraLieEquiv Y from AlgEquiv.apply_symm_apply e _,
        TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]
    _ = lieExp Y := (lieExp_eq_expUnit Y).symm
    _ = u g.val := hy

/-- The same relative Zariski subgroup expressed as units of the normed operator algebra. -/
noncomputable def relativeZariskiOperatorGroup (b : Module.Basis ι ℝ V)
    (R : Subgroup (Module.End ℝ V)ˣ) : Subgroup (V →L[ℝ] V)ˣ :=
  operatorGroup (relativeZariskiSubgroup b R)

theorem isClosed_relativeZariskiOperatorGroup (b : Module.Basis ι ℝ V)
    (R : Subgroup (Module.End ℝ V)ˣ) :
    IsClosed (relativeZariskiOperatorGroup b R : Set (V →L[ℝ] V)ˣ) :=
  isClosed_operatorGroup (relativeZariskiSubgroup b R) (isClosed_relativeZariskiClosure b R)

/-- The relative real Zariski closure is an embedded Lie subgroup in the
finite-dimensional operator coordinates, by Cartan's closed-subgroup theorem. -/
theorem isEmbeddedLieSubgroup_relativeZariskiOperatorGroup (b : Module.Basis ι ℝ V)
    (R : Subgroup (Module.End ℝ V)ˣ) :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := 𝓘(ℝ, V →L[ℝ] V))
      (relativeZariskiOperatorGroup b R) :=
  TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed (isClosed_relativeZariskiOperatorGroup b R)

/-- The Lie algebra of the relative closure transported to real linear operators
with the commutator bracket. -/
noncomputable def relativeZariskiLieAlgebra (b : Module.Basis ι ℝ V)
    (R : Subgroup (Module.End ℝ V)ˣ) : LieSubalgebra ℝ (Module.End ℝ V) :=
  endLieAlgebra (relativeZariskiSubgroup b R)

theorem mem_relativeZariskiLieAlgebra (b : Module.Basis ι ℝ V)
    (R : Subgroup (Module.End ℝ V)ˣ) (X : Module.End ℝ V) :
    X ∈ relativeZariskiLieAlgebra b R ↔ ∀ t : ℝ,
      expEndUnit (t • X) ∈ relativeZariskiClosure b (R : Set (Module.End ℝ V)ˣ) :=
  mem_endLieAlgebra (relativeZariskiSubgroup b R) (isClosed_relativeZariskiClosure b R) X

end FiniteMemory.Tools
