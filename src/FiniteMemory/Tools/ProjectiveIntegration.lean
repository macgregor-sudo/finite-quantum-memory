/- SPDX-License-Identifier: Apache-2.0 -/

module

public import FiniteMemory.Tools.CoveringLift
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
public import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
public import TauCeti.Geometry.Lie.Exponential.Generation
public import TauCeti.Geometry.Lie.Subgroup.Units

@[expose] public section

namespace FiniteMemory.Tools

open scoped ContDiff Manifold Matrix.Norms.L2Operator Topology
open NormedSpace TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] TauCeti.normedAlgebraRatOfReal

private theorem apply_exp_of_semiconj {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : E →L[ℝ] F) (A : E →L[ℝ] E) (B : F →L[ℝ] F)
    (h : ∀ x, u (A x) = B (u x)) (x : E) : u (exp A x) = exp B (u x) := by
  have hp (n : ℕ) : u ((A ^ n) x) = (B ^ n) (u x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]
  have hu := ((exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL (ContinuousLinearMap.apply ℝ E x)).mapL u
  have hv := (exp_series_hasSum_exp' (𝕂 := ℝ) B).mapL (ContinuousLinearMap.apply ℝ F (u x))
  simp only [ContinuousLinearMap.apply_apply, map_smul, hp] at hu hv
  exact hu.unique hv

private theorem continuous_lieExp_smul_line {E M G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
    [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [T2Space G]
    (X : LeftInvariantDerivation I G) : Continuous (fun t : ℝ => lieExp (t • X)) := by
  simpa only [oneParameterSubgroup_apply] using (contMDiff_oneParameterSubgroup X).continuous

variable {E M G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
  [Fintype ι] [DecidableEq ι]

local notation "𝔤" => LeftInvariantDerivation I G
local notation "Mat" => Matrix ι ι ℂ

noncomputable local instance : NormedAlgebra ℝ Mat := .restrictScalars ℝ ℂ _
noncomputable local instance : NormedSpace ℝ Mat := NormedAlgebra.toNormedSpace _
local instance : CompleteSpace Mat := FiniteDimensional.completeSpace ℂ _

set_option backward.isDefEq.respectTransparency false in
/-- Exponentials of the exact Lie derivative give the one-parameter matrix action of a
smooth representation. -/
theorem matrixMonoidMorphism_lieExp [T2Space G]
    (ρ : ContMDiffMonoidMorphism I 𝓘(ℝ, Mat) ∞ G Matˣ) (X : 𝔤) :
    ρ (lieExp X) = TauCeti.expUnit (unitsLieAlgebraLieEquiv (lieMap ρ X)) := by
  rw [map_lieExp, lieExp_eq_expUnit, unitsLieAlgebraLieEquiv_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The one-parameter matrix action identifies the Lie derivative of a representation. -/
theorem matrixMonoidMorphism_lieMap_eq_of_lieExp [T2Space G]
    (ρ : ContMDiffMonoidMorphism I 𝓘(ℝ, Mat) ∞ G Matˣ) (a : 𝔤 →ₗ[ℝ] Mat)
    (h : ∀ X, ρ (lieExp X) = TauCeti.expUnit (a X)) (X : 𝔤) :
    unitsLieAlgebraLieEquiv (lieMap ρ X) = a X := by
  let U := unitsLieAlgebraLieEquiv (lieMap ρ X)
  let V := a X
  have he (t : ℝ) : exp (t • U) = exp (t • V) := by
    have hcmp := (matrixMonoidMorphism_lieExp ρ (t • X)).symm.trans (h (t • X))
    simpa only [U, V, map_smul, TauCeti.expUnit_coe] using congrArg Units.val hcmp
  have hU : HasDerivAt (fun t : ℝ => exp (t • U)) U 0 := by
    simpa using hasDerivAt_exp_smul_const U (0 : ℝ)
  have hV : HasDerivAt (fun t : ℝ => exp (t • V)) V 0 := by
    simpa using hasDerivAt_exp_smul_const V (0 : ℝ)
  exact hU.unique ((funext he).symm ▸ hV)

/-- The determinant-one matrices implementing the group adjoint on the given Lie
representation, paired with their corresponding group elements. -/
noncomputable def adjointCongruenceGraph (r : 𝔤 →ₗ⁅ℝ⁆ Mat) : Subgroup (G × Matˣ) where
  carrier := {z | z.2.val.det = 1 ∧ ∀ X, z.2.val * r X = r (Ad z.1 X) * z.2.val}
  one_mem' := ⟨by simp, fun X => by simp⟩
  mul_mem' {z w} hz hw := by
    refine ⟨by change (z.2.val * w.2.val).det = 1; rw [Matrix.det_mul, hz.1, hw.1, mul_one], ?_⟩
    intro X
    change (z.2.val * w.2.val) * r X = r (Ad (z.1 * w.1) X) * (z.2.val * w.2.val)
    rw [mul_assoc, hw.2 X, ← mul_assoc, hz.2 (Ad w.1 X), mul_assoc, Ad_mul, LieEquiv.trans_apply]
  inv_mem' {z} hz := by
    change z.2.inv.det = 1 ∧ ∀ X, z.2.inv * r X = r (Ad z.1⁻¹ X) * z.2.inv
    constructor
    · have hd := congrArg Matrix.det z.2.inv_val
      rwa [Matrix.det_mul, hz.1, mul_one, Matrix.det_one] at hd
    · intro X
      have hh := hz.2 (Ad z.1⁻¹ X)
      rw [Ad_inv, LieEquiv.apply_symm_apply] at hh
      calc
        _ = (z.2.inv * (r X * z.2.val)) * z.2.inv := by
          rw [← mul_assoc z.2.inv (r X), mul_assoc (z.2.inv * r X), z.2.val_inv, mul_one]
        _ = _ := by rw [← hh, ← mul_assoc z.2.inv, z.2.inv_val, one_mul, Ad_inv]

@[simp] theorem mem_adjointCongruenceGraph (r : 𝔤 →ₗ⁅ℝ⁆ Mat) (z : G × Matˣ) :
    z ∈ adjointCongruenceGraph r ↔
      z.2.val.det = 1 ∧ ∀ X, z.2.val * r X = r (Ad z.1 X) * z.2.val := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
theorem isClosed_adjointCongruenceGraph (r : 𝔤 →ₗ⁅ℝ⁆ Mat) :
    IsClosed (adjointCongruenceGraph r : Set (G × Matˣ)) := by
  let : T2Space G := I.t2Space_of_lieGroup ∞
  let : FiniteDimensional ℝ 𝔤 := finiteDimensional_leftInvariantDerivation
    BoundarylessManifold.isInteriorPoint
  have hset : (adjointCongruenceGraph r : Set (G × Matˣ)) =
      {z | z.2.val.det = 1} ∩ ⋂ X : 𝔤, {z | z.2.val * r X = r (Ad z.1 X) * z.2.val} := by
    ext z
    simp only [SetLike.mem_coe, mem_adjointCongruenceGraph,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hset]
  have hmat : Continuous (fun z : G × Matˣ => z.2.val) := Units.continuous_val.comp continuous_snd
  have hdet : Continuous (fun z : G × Matˣ => z.2.val.det) := by fun_prop
  refine (isClosed_eq hdet continuous_const).inter (isClosed_iInter ?_)
  intro X
  have hAd : Continuous (fun g : G => Ad g X) :=
    (contMDiff_Ad_apply (I := I) (G := G)).continuous.comp (continuous_id.prodMk continuous_const)
  exact isClosed_eq (hmat.mul continuous_const)
    ((r.toLinearMap.continuous_of_finiteDimensional.comp (hAd.comp continuous_fst)).mul hmat)

set_option backward.isDefEq.respectTransparency false in
private theorem map_Ad_lieExp (r : 𝔤 →ₗ⁅ℝ⁆ Mat) (X Y : 𝔤) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    r (Ad (lieExp X) Y) = exp (r X) * r Y * exp (-r X) := by
  let : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  let : FiniteDimensional ℝ 𝔤 := finiteDimensional_leftInvariantDerivation
    BoundarylessManifold.isInteriorPoint
  let : CompleteSpace 𝔤 := FiniteDimensional.completeSpace ℝ _
  let u := r.toLinearMap.toContinuousLinearMap
  let A := (Module.End.toContinuousLinearMap (𝕜 := ℝ) 𝔤) (LieAlgebra.ad ℝ 𝔤 X)
  let B := continuousCommutator ℝ (r X)
  have h (Z : 𝔤) : u (A Z) = B (u Z) := by
    have hB : B (u Z) = ⁅r X, r Z⁆ := by
      change (continuousCommutator ℝ (r X)).toLinearMap (r Z) = _
      rw [continuousCommutator_toLinearMap, LieAlgebra.ad_apply]
    rw [hB]
    exact r.map_lie X Z
  rw [LeftInvariantDerivation.Ad_lieExp_apply, ← exp_continuousCommutator_apply]
  exact apply_exp_of_semiconj u A B h Y

set_option backward.isDefEq.respectTransparency false in
theorem lieExp_mem_adjointCongruenceGraph (r : 𝔤 →ₗ⁅ℝ⁆ Mat)
    (htrace : ∀ X, Matrix.trace (r X) = 0) (X : 𝔤) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    (lieExp X, TauCeti.expUnit (r X)) ∈ adjointCongruenceGraph r := by
  let : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  rw [mem_adjointCongruenceGraph]
  simp only [TauCeti.expUnit_coe]
  refine ⟨by rw [Matrix.det_exp, htrace, exp_zero], ?_⟩
  intro Y
  rw [map_Ad_lieExp r X Y]
  change exp (r X) * r Y = exp (r X) * r Y * exp (-r X) * exp (r X)
  rw [mul_assoc (exp (r X) * r Y), ← exp_add_of_commute (Commute.refl (r X)).neg_left,
    neg_add_cancel, exp_zero, mul_one]

private noncomputable def graphProjection (r : 𝔤 →ₗ⁅ℝ⁆ Mat) : adjointCongruenceGraph r →ₜ* G :=
  ⟨(MonoidHom.fst G Matˣ).comp (adjointCongruenceGraph r).subtype,
    continuous_fst.comp continuous_subtype_val⟩

private theorem finite_graphProjection_ker [Nonempty ι] (r : 𝔤 →ₗ⁅ℝ⁆ Mat)
    (hscalar : ∀ C : Mat, (∀ X, C * r X = r X * C) → ∃ c : ℂ, C = c • 1) :
    Set.Finite ((graphProjection r).ker : Set (adjointCongruenceGraph r)) := by
  classical
  let p := graphProjection r
  let poly : Polynomial ℂ := Polynomial.X ^ Fintype.card ι - Polynomial.C 1
  have hpoly : poly ≠ 0 := Polynomial.X_pow_sub_C_ne_zero Fintype.card_pos _
  have hfirst (x : p.ker) : x.val.val.1 = 1 := x.property
  have hroot (x : p.ker) : ∃ c : ℂ, x.val.val.2.val = c • 1 ∧ poly.IsRoot c := by
    have h := (mem_adjointCongruenceGraph r x.val.val).mp x.val.property
    obtain ⟨c, hc⟩ := hscalar x.val.val.2.val (by
      intro X
      simpa only [hfirst x, Ad_one, LieEquiv.refl_apply] using h.2 X)
    have hd := h.1
    rw [hc, Matrix.det_smul, Matrix.det_one, mul_one] at hd
    exact ⟨c, hc, by simp [poly, Polynomial.IsRoot, hd]⟩
  let f (x : p.ker) : {c : ℂ // poly.IsRoot c} :=
    ⟨(hroot x).choose, (hroot x).choose_spec.2⟩
  let : Finite {c : ℂ // poly.IsRoot c} := (Polynomial.finite_setOfPred_isRoot hpoly).to_subtype
  let : Finite p.ker := Finite.of_injective f (by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ((hfirst x).trans (hfirst y).symm) (Units.ext ?_)
    rw [(hroot x).choose_spec.1, (hroot y).choose_spec.1,
      show (hroot x).choose = (hroot y).choose from congrArg Subtype.val h])
  exact Set.finite_coe_iff.mp (inferInstanceAs (Finite p.ker))

set_option backward.isDefEq.respectTransparency false in
/-- The genuine graph of the group adjoint action on a traceless Lie representation with
scalar commutant covers the connected group. Its fibres are finite. -/
theorem isCoveringMap_adjointCongruenceGraph_projection
    [SecondCountableTopology G] [PreconnectedSpace G] [Nonempty ι]
    (r : 𝔤 →ₗ⁅ℝ⁆ Mat) (htrace : ∀ X, Matrix.trace (r X) = 0)
    (hscalar : ∀ C : Mat, (∀ X, C * r X = r X * C) → ∃ c : ℂ, C = c • 1) :
    IsCoveringMap (fun z : adjointCongruenceGraph r => z.val.1) := by
  let : T2Space G := I.t2Space_of_lieGroup ∞
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace M := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace M G
  let : ProperSpace Mat := FiniteDimensional.proper ℂ _
  let : LocallyCompactSpace Mat := inferInstance
  let : SecondCountableTopology Mat := inferInstance
  let : SecondCountableTopology Matˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  let P := adjointCongruenceGraph r
  let : LocallyCompactSpace P := (isClosed_adjointCongruenceGraph r).locallyCompactSpace
  let : SigmaCompactSpace P := (isClosed_adjointCongruenceGraph r).sigmaCompactSpace
  let p := graphProjection r
  have hrange : p.toMonoidHom.range = ⊤ := top_unique (by
    rw [← TauCeti.closure_range_lieExp_eq_top (I := I) (G := G)]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨X, rfl⟩
    exact ⟨⟨(lieExp X, TauCeti.expUnit (r X)), lieExp_mem_adjointCongruenceGraph r htrace X⟩, rfl⟩)
  have hsurj : Function.Surjective p := MonoidHom.range_eq_top.mp hrange
  have hopen : IsOpenQuotientMap (p : P → G) :=
    ⟨hsurj, p.continuous, p.toMonoidHom.isOpenMap_of_sigmaCompact hsurj p.continuous⟩
  exact (hopen.isQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (finite_graphProjection_ker r hscalar).isDiscrete).isCoveringMap

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A traceless Lie representation with scalar commutant integrates along any smooth
homomorphism from a simply connected Lie group. Applying this to the universal cover
integrates the original Lie representation. -/
theorem exists_matrixRepresentation_of_scalar_commutant
    {E₀ M₀ S : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [TopologicalSpace M₀] {I₀ : ModelWithCorners ℝ E₀ M₀}
    [Group S] [TopologicalSpace S] [ChartedSpace M₀ S] [LieGroup I₀ ∞ S]
    [SimplyConnectedSpace S] [SecondCountableTopology G] [PreconnectedSpace G] [Nonempty ι]
    (q : ContMDiffMonoidMorphism I₀ I ∞ S G)
    (r : 𝔤 →ₗ⁅ℝ⁆ Mat) (htrace : ∀ X, Matrix.trace (r X) = 0)
    (hscalar : ∀ C : Mat, (∀ X, C * r X = r X * C) → ∃ c : ℂ, C = c • 1) :
    ∃ rep : ContMDiffMonoidMorphism I₀ 𝓘(ℝ, Mat) ∞ S Matˣ,
      ∀ X, unitsLieAlgebraLieEquiv (lieMap rep X) = r (lieMap q X) := by
  let : T2Space G := I.t2Space_of_lieGroup ∞
  let : T2Space S := I₀.t2Space_of_lieGroup ∞
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : IsTopologicalGroup S := topologicalGroup_of_lieGroup I₀ ∞
  let : LocallyPathConnectedSpace M₀ := I₀.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace M₀ S
  let : FiniteDimensional ℝ 𝔤 := finiteDimensional_leftInvariantDerivation
    BoundarylessManifold.isInteriorPoint
  let P := adjointCongruenceGraph r
  let p := graphProjection r
  let qc : S →ₜ* G := ⟨q.toMonoidHom, q.contMDiff_toFun.continuous⟩
  have hp : IsCoveringMap p := isCoveringMap_adjointCongruenceGraph_projection r htrace hscalar
  obtain ⟨lift, hLift⟩ := exists_continuousMonoidHom_lift_through_cover p hp qc
  let out : P →ₜ* Matˣ := ⟨(MonoidHom.snd G Matˣ).comp P.subtype,
    continuous_snd.comp continuous_subtype_val⟩
  let rep := (out.comp lift).toContMDiffMonoidMorphism I₀ 𝓘(ℝ, Mat)
  have hRep (x : S) : rep x = (lift x).val.2 := by
    change (out.comp lift).toContMDiffMonoidMorphism _ _ x = _
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    rfl
  refine ⟨rep, fun X => ?_⟩
  let Y := lieMap q X
  let a (t : ℝ) : P := lift (lieExp (t • X))
  let b (t : ℝ) : P := ⟨(lieExp (t • Y), TauCeti.expUnit (r (t • Y))),
    lieExp_mem_adjointCongruenceGraph r htrace (t • Y)⟩
  have ha : Continuous a := lift.continuous.comp (continuous_lieExp_smul_line X)
  have hb : Continuous b := (continuous_induced_rng.mpr (show Continuous (fun t : ℝ =>
    (lieExp (t • Y), TauCeti.expUnit (r (t • Y)))) from
      (continuous_lieExp_smul_line Y).prodMk (TauCeti.continuous_expUnit.comp
        (r.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.smul continuous_const)))))
  have hab : a = b := by
    refine hp.eq_of_comp_eq ha hb ?_ 0 ?_
    · funext t
      have hproj (x : S) : p (lift x) = q x := congrFun (congrArg DFunLike.coe hLift) x
      change p (lift (lieExp (t • X))) = lieExp (t • Y)
      rw [hproj, map_lieExp, map_smul]
    · apply Subtype.ext
      simp only [a, b, zero_smul, lieExp_zero, map_zero, map_one, TauCeti.expUnit_zero]
      rfl
  let U := unitsLieAlgebraEquiv (R := Mat) (lieMap rep X)
  let V := r Y
  have hExp (t : ℝ) : exp (t • U) = exp (t • V) := by
    have hread := congrArg (fun z : P => z.val.2.val) (congrFun hab t)
    change (lift (lieExp (t • X))).val.2.val = (TauCeti.expUnit (r (t • Y))).val at hread
    rw [← hRep, TauCeti.expUnit_coe, map_smul] at hread
    have he := congrArg Units.val (map_lieExp rep (t • X))
    rw [lieExp_eq_expUnit, TauCeti.expUnit_coe, map_smul, map_smul] at he
    exact he.symm.trans hread
  have hU : HasDerivAt (fun t : ℝ => exp (t • U)) U 0 := by
    simpa using (hasDerivAt_exp_smul_const U (0 : ℝ))
  have hV : HasDerivAt (fun t : ℝ => exp (t • V)) V 0 := by
    simpa using (hasDerivAt_exp_smul_const V (0 : ℝ))
  rw [unitsLieAlgebraLieEquiv_apply]
  exact hU.unique ((funext hExp).symm ▸ hV)

omit [FiniteDimensional ℝ E] in
/-- An irreducible complex matrix action has scalar commutant. The eigenspace of a commuting
matrix for any complex eigenvalue is a nonzero invariant complex subspace. -/
theorem scalar_commutant_of_irreducible_matrixAction [Nonempty ι] (r : 𝔤 →ₗ⁅ℝ⁆ Mat)
    (hirred : ∀ W : Submodule ℂ (ι → ℂ),
      (∀ Z, Set.MapsTo (Matrix.toLinAlgEquiv' (r Z)) W W) → W = ⊥ ∨ W = ⊤)
    (C : Mat) (hC : ∀ Z, C * r Z = r Z * C) : ∃ c : ℂ, C = c • 1 := by
  let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := ι)
  let A := e C
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A
  let W := Module.End.eigenspace A c
  have hinv (Z : 𝔤) : Set.MapsTo (Matrix.toLinAlgEquiv' (r Z)) W W := by
    intro v hv
    have hv' : A v = c • v := Module.End.mem_eigenspace_iff.mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    change A ((e (r Z)) v) = c • ((e (r Z)) v)
    calc
      A ((e (r Z)) v) = (e (C * r Z)) v := by rw [map_mul, mul_apply_eq_comp]
      _ = (e (r Z * C)) v := by rw [hC Z]
      _ = c • ((e (r Z)) v) := by
        rw [map_mul, mul_apply_eq_comp]
        change (e (r Z)) (A v) = _
        rw [hv', map_smul]
  have hW : W = ⊤ := (hirred W hinv).resolve_left hc
  refine ⟨c, e.injective ?_⟩
  rw [map_smul, map_one]
  apply LinearMap.ext
  intro v
  have hv : v ∈ W := by rw [hW]; exact Submodule.mem_top
  exact Module.End.mem_eigenspace_iff.mp hv

universe u

/-- A traceless irreducible complex Lie representation integrates on the simply
connected covering group, with the original action as the Lie derivative. -/
theorem exists_universalCover_matrixRepresentation_of_irreducible
    {E₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace M₁] {I₁ : ModelWithCorners ℝ E₁ M₁}
    {G₁ : Type u} [Group G₁] [TopologicalSpace G₁] [ChartedSpace M₁ G₁] [LieGroup I₁ ∞ G₁]
    [SecondCountableTopology G₁] [ConnectedSpace G₁] [Nonempty ι]
    (r : LeftInvariantDerivation I₁ G₁ →ₗ⁅ℝ⁆ Mat)
    (htrace : ∀ X, Matrix.trace (r X) = 0)
    (hirred : ∀ W : Submodule ℂ (ι → ℂ),
      (∀ Z, Set.MapsTo (Matrix.toLinAlgEquiv' (r Z)) W W) → W = ⊥ ∨ W = ⊤) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : ChartedSpace M₁ S)
        (_ : Group S) (_ : LieGroup I₁ ∞ S)
        (q : ContMDiffMonoidMorphism I₁ I₁ ∞ S G₁)
        (rep : ContMDiffMonoidMorphism I₁ 𝓘(ℝ, Mat) ∞ S Matˣ),
      SimplyConnectedSpace S ∧ IsCoveringMap q ∧ Function.Bijective (lieMap q) ∧
        ∀ X, unitsLieAlgebraLieEquiv (lieMap rep X) = r (lieMap q X) := by
  obtain ⟨S, ts, chart, _, group, lg, p, hp, hs, hcover, hlie⟩ :=
    TauCeti.UniversalCover.exists_universalCover (I := I₁) (G := G₁)
  let : TopologicalSpace S := ts
  let : ChartedSpace M₁ S := chart
  let : Group S := group
  let : LieGroup I₁ ∞ S := lg
  let : SimplyConnectedSpace S := hs
  let q : ContMDiffMonoidMorphism I₁ I₁ ∞ S G₁ := ⟨p, hp⟩
  obtain ⟨rep, hrep⟩ := exists_matrixRepresentation_of_scalar_commutant q r htrace
    (scalar_commutant_of_irreducible_matrixAction r hirred)
  exact ⟨S, ts, chart, group, lg, q, rep, hs, hcover, hlie, hrep⟩

end FiniteMemory.Tools
