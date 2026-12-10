module

public import FiniteMemory.Jordan.StructureLie
public import FiniteMemory.Jordan.QuadraticExponential
public import FiniteMemory.Jordan.RegularTrace
public import FiniteMemory.Jordan.TraceCone
public import FiniteMemory.Tools.DeterminantExponential
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Topology.Algebra.Group.Subgroup

/-! The determinant-one identity component of the cone automorphism group,
and the algebraically generated group of reduced structure exponentials. -/

@[expose] public section
noncomputable section

open Module FiniteMemory.Tools

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

local instance endUnitsTopology : TopologicalSpace ((End ℝ E)ˣ) := endUnitTopology

local instance endUnitsTopologicalGroup : IsTopologicalGroup ((End ℝ E)ˣ) :=
  isTopologicalGroup_induced (endUnitToContinuous (V := E))

/-- The full linear automorphism group of the open Jordan cone. -/
def openConeAutomorphisms : Subgroup ((End ℝ E)ˣ) where
  carrier := {g | ∀ x, (g : End ℝ E) x ∈ J.interiorCone ↔ x ∈ J.interiorCone}
  one_mem' := by intro x; rfl
  mul_mem' {g h} hg hh := by
    intro x
    change (g : End ℝ E) ((h : End ℝ E) x) ∈ J.interiorCone ↔ x ∈ J.interiorCone
    exact (hg ((h : End ℝ E) x)).trans (hh x)
  inv_mem' {g} hg := by
    intro x
    have h := hg ((↑g⁻¹ : End ℝ E) x)
    change ((↑g * ↑g⁻¹ : End ℝ E) x) ∈ J.interiorCone ↔ _ at h
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at h
    exact h.symm

/-- The determinant-one subgroup of `GL(E)`. -/
def determinantOne (E : Type*) [AddCommGroup E] [Module ℝ E] : Subgroup ((End ℝ E)ˣ) :=
  (Units.map (LinearMap.det : End ℝ E →* ℝ)).ker

omit [FiniteDimensional ℝ E] in
theorem mem_determinantOne {g : (End ℝ E)ˣ} :
    g ∈ determinantOne E ↔ LinearMap.det (g : End ℝ E) = 1 := by
  change Units.map (LinearMap.det : End ℝ E →* ℝ) g = 1 ↔ _
  constructor
  · intro h
    exact congrArg (fun u : ℝˣ => (u : ℝ)) h
  · intro h
    exact Units.ext h

/-- The group `G`: the identity component, taken in the topology of the full group of
cone automorphisms.
The determinant-one equation is then imposed on that component. -/
def coneGroup : Subgroup ((End ℝ E)ˣ) :=
  (Subgroup.connectedComponentOfOne J.openConeAutomorphisms).map
    J.openConeAutomorphisms.subtype ⊓ determinantOne E

theorem mem_coneGroup {g : (End ℝ E)ˣ} :
    g ∈ J.coneGroup ↔ LinearMap.det (g : End ℝ E) = 1 ∧
      ∃ h : J.openConeAutomorphisms, (h : (End ℝ E)ˣ) = g ∧
        h ∈ connectedComponent (1 : J.openConeAutomorphisms) := by
  simp only [coneGroup, Subgroup.mem_inf, mem_determinantOne, Subgroup.mem_map]
  change ((∃ h : J.openConeAutomorphisms, h ∈ connectedComponent (1 : J.openConeAutomorphisms) ∧
    (h : (End ℝ E)ˣ) = g) ∧ LinearMap.det (g : End ℝ E) = 1) ↔ _
  constructor
  · rintro ⟨⟨h, hc, rfl⟩, hd⟩
    exact ⟨hd, h, rfl, hc⟩
  · rintro ⟨hd, h, rfl, hc⟩
    exact ⟨⟨h, hc, rfl⟩, hd⟩

/-- Algebraic generation by the matrix exponentials of the reduced
structure Lie algebra. -/
def expGeneratedGroup : Subgroup ((End ℝ E)ˣ) :=
  Subgroup.closure {g | ∃ Z ∈ J.reducedStructureLie, expEndUnit Z = g}

theorem exp_mem_expGeneratedGroup {Z : End ℝ E} (hZ : Z ∈ J.reducedStructureLie) :
    expEndUnit Z ∈ J.expGeneratedGroup :=
  Subgroup.subset_closure ⟨Z, hZ, rfl⟩

theorem mem_openConeAutomorphisms_of_cone_iff {g : (End ℝ E)ˣ}
    (h : ∀ x, (g : End ℝ E) x ∈ J.cone ↔ x ∈ J.cone) :
    g ∈ J.openConeAutomorphisms := by
  let f := (LinearMap.GeneralLinearGroup.toLinearEquiv g).toContinuousLinearEquiv.toHomeomorph
  have hpre : f ⁻¹' J.cone = J.cone := Set.ext h
  have hi : f ⁻¹' interior J.cone = interior J.cone := by
    rw [f.preimage_interior, hpre]
  intro x
  exact Set.ext_iff.mp hi x

theorem mem_openConeAutomorphisms_iff_cone {g : (End ℝ E)ˣ} :
    g ∈ J.openConeAutomorphisms ↔ ∀ x, (g : End ℝ E) x ∈ J.cone ↔ x ∈ J.cone := by
  refine ⟨fun hg => ?_, J.mem_openConeAutomorphisms_of_cone_iff⟩
  let f := (LinearMap.GeneralLinearGroup.toLinearEquiv g).toContinuousLinearEquiv.toHomeomorph
  have hi : f ⁻¹' J.interiorCone = J.interiorCone := Set.ext hg
  have he : f ⁻¹' J.cone = J.cone := by
    rw [← J.closure_interiorCone, f.preimage_closure, hi]
  intro x
  exact Set.ext_iff.mp he x

theorem continuous_eval_endUnit (x : E) :
    Continuous (fun g : (End ℝ E)ˣ => (g : End ℝ E) x) :=
  continuous_apply_endUnit x

theorem openConeAutomorphisms_closed :
    IsClosed (J.openConeAutomorphisms : Set (End ℝ E)ˣ) := by
  have he : (J.openConeAutomorphisms : Set (End ℝ E)ˣ) =
      ⋂ x : J.cone, {g : (End ℝ E)ˣ | g.val x ∈ J.cone ∧ g⁻¹.val x ∈ J.cone} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · intro hg x
      exact ⟨(J.mem_openConeAutomorphisms_iff_cone.mp hg x).mpr x.property,
        (J.mem_openConeAutomorphisms_iff_cone.mp (J.openConeAutomorphisms.inv_mem hg) x).mpr
          x.property⟩
    · intro hg
      apply J.mem_openConeAutomorphisms_of_cone_iff
      intro x
      refine ⟨fun hx => ?_, fun hx => (hg ⟨x, hx⟩).1⟩
      have h := (hg ⟨(g : End ℝ E) x, hx⟩).2
      change (↑g⁻¹ : End ℝ E) ((g : End ℝ E) x) ∈ J.cone at h
      rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self] at h
      exact h
  rw [he]
  apply isClosed_iInter
  intro x
  exact (J.cone_closed.preimage (continuous_eval_endUnit (x : E))).inter
    (J.cone_closed.preimage ((continuous_eval_endUnit (x : E)).comp continuous_inv))

theorem exp_multiplication_openConeAutomorphism (x : E) :
    expEndUnit (J.product.product x) ∈ J.openConeAutomorphisms :=
  J.mem_openConeAutomorphisms_of_cone_iff
    (fun y => by simpa only [coe_expEndUnit] using J.exp_multiplication_mem_cone_iff x y)

theorem exp_in_cone_identityComponent (Z : End ℝ E)
    (h : ∀ t : ℝ, expEndUnit (t • Z) ∈ J.openConeAutomorphisms) :
    ∃ g : J.openConeAutomorphisms, (g : (End ℝ E)ˣ) = expEndUnit Z ∧
      g ∈ connectedComponent (1 : J.openConeAutomorphisms) := by
  let f (t : ℝ) : J.openConeAutomorphisms := ⟨expEndUnit (t • Z), h t⟩
  have hf : Continuous f := (continuous_expEndUnit_smul Z).subtype_mk _
  have hf0 : f 0 = 1 := by
    apply Subtype.ext
    change expEndUnit ((0 : ℝ) • Z) = 1
    rw [zero_smul, expEndUnit_zero]
  have hf1 : (f 1 : (End ℝ E)ˣ) = expEndUnit Z := by
    change expEndUnit ((1 : ℝ) • Z) = _
    rw [one_smul]
  refine ⟨f 1, hf1, (isPreconnected_range hf).subset_connectedComponent ?_ ⟨1, rfl⟩⟩
  exact ⟨0, hf0⟩

theorem exp_multiplication_in_cone_identityComponent (x : E) :
    ∃ g : J.openConeAutomorphisms, (g : (End ℝ E)ˣ) = expEndUnit (J.product.product x) ∧
      g ∈ connectedComponent (1 : J.openConeAutomorphisms) :=
  J.exp_in_cone_identityComponent _ fun t => by
    simpa only [map_smul] using J.exp_multiplication_openConeAutomorphism (t • x)

theorem operatorTrace_reducedStructureLie (hJ : J.IsSimple) {Z : End ℝ E}
    (hZ : Z ∈ J.reducedStructureLie) : LinearMap.trace ℝ E Z = 0 := by
  obtain ⟨D, x, hD, hx, rfl⟩ := J.mem_reducedStructureLie.mp hZ
  rw [map_add, J.operatorTrace_derivation hD, zero_add]
  change J.product.regularTrace x = 0
  rw [J.regularTrace_eq_rank_scaled_trace hJ, hx, mul_zero]

theorem exp_multiplication_mem_coneGroup (hJ : J.IsSimple) (x : E) (hx : J.trace x = 0) :
    expEndUnit (J.product.product x) ∈ J.coneGroup := by
  apply J.mem_coneGroup.mpr
  refine ⟨?_, J.exp_multiplication_in_cone_identityComponent x⟩
  rw [coe_expEndUnit, det_expEnd_eq_one_iff]
  exact J.operatorTrace_reducedStructureLie hJ (J.multiplication_mem_reducedStructureLie hx)

end FiniteMemory.Jordan.EuclideanJordanData
