/- SPDX-License-Identifier: Apache-2.0 -/

module

public import FiniteMemory.Amplitudes.AlgebraicCone
public import FiniteMemory.Tools.CongruenceLieLift
public import FiniteMemory.Tools.SemialgebraicGroup

@[expose] public section

namespace FiniteMemory.Tools

open Module MvPolynomial Set TauCeti FiniteMemory.Amplitudes

private theorem isSemialgebraic_quadratic_eq_linear_add_const
    {σ τ E F : Type*} [Fintype σ] [Fintype τ]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (b : Basis σ ℝ E) (c : Basis τ ℝ F)
    (f : E →ₗ[ℝ] E →ₗ[ℝ] F) (g : E →ₗ[ℝ] F) (z : F) :
    IsSemialgebraic {v | f (b.equivFun.symm v) (b.equivFun.symm v) = g (b.equivFun.symm v) + z} := by
  obtain ⟨p, hp⟩ := coordinate_quadratic_polynomial b c f
  obtain ⟨q, hq⟩ := coordinate_linear_polynomial b c g
  convert IsSemialgebraic.iInter (fun j => isSemialgebraic_eval_eq (p j) (q j + C (c.equivFun z j))) using 1
  ext v
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, map_add, eval_C, hp, hq]
  constructor
  · intro h j
    simpa only [map_add, Pi.add_apply] using congrArg (fun x => c.equivFun x j) h
  · intro h
    apply c.equivFun.injective
    rw [map_add]
    exact funext h

private def mappedMulBilinear {E A F : Type*} [AddCommGroup E] [Module ℝ E]
    [Ring A] [Algebra ℝ A] [AddCommGroup F] [Module ℝ F]
    (l r : E →ₗ[ℝ] A) (p : A →ₗ[ℝ] F) : E →ₗ[ℝ] E →ₗ[ℝ] F :=
  LinearMap.mk₂ ℝ (fun x y => p (l x * r y))
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp)

variable {ι A V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A] [ContinuousStar A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]

local notation "Op" => (V →L[ℝ] V)
local notation "Pair" => (A × Op)
local notation "Witness" => (Pair × Pair)

/-- Transfer from continuous operator units to invertible matrices in a real basis. -/
noncomputable def operatorMatrixUnit (b : Basis ι ℝ V) : Opˣ →* (Matrix ι ι ℝ)ˣ :=
  (matrixUnit b).comp endUnitToContinuous.symm.toMonoidHom

theorem operatorMatrixUnit_injective (b : Basis ι ℝ V) : Function.Injective (operatorMatrixUnit b) :=
  (Units.map_injective (LinearMap.toMatrixAlgEquiv b).injective).comp
    endUnitToContinuous.symm.injective

theorem operatorGroup_map_operatorMatrixUnit (b : Basis ι ℝ V)
    (G : Subgroup (Module.End ℝ V)ˣ) :
    (operatorGroup G).map (operatorMatrixUnit b) = G.map (matrixUnit b) := by
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨endUnitToContinuous.symm g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨endUnitToContinuous g, ?_, ?_⟩
    · change endUnitToContinuous.symm (endUnitToContinuous g) ∈ G
      rwa [MulEquiv.symm_apply_apply]
    · change matrixUnit b (endUnitToContinuous.symm (endUnitToContinuous g)) = _
      rw [MulEquiv.symm_apply_apply]

open scoped Matrix.Norms.Operator in
theorem continuous_operatorMatrixUnit (b : Basis ι ℝ V) : Continuous (operatorMatrixUnit b) := by
  let L := (LinearMap.toMatrixAlgEquiv b).toLinearMap.comp
    (Module.End.toContinuousLinearMap (𝕜 := ℝ) V).symm.toLinearMap
  have h := L.continuous_of_finiteDimensional.comp (Units.continuous_val (M := Op))
  apply Units.continuous_iff.mpr
  exact ⟨h, h.comp continuous_inv⟩

/-- The operators on `V`, the space of the quasi-realization, that have blockwise congruence lifts,
in matrix coordinates. -/
noncomputable def congruenceMatrixImage (R : Submodule ℝ A) (Q : A →ₗ[ℝ] V)
    (b : Basis ι ℝ V) : Subgroup (Matrix ι ι ℝ)ˣ :=
  (congruenceGraph R Q ⊤).map ((operatorMatrixUnit b).comp congruenceGraphProjection)

/-- The image of the congruence graph in the general linear group of `V` is
semialgebraic. The polynomial witnesses record a congruence matrix and its inverse, the operator on
`V` and its inverse, and the exact intertwining relations on a basis of the reachable subspace. -/
theorem isSemialgebraic_congruenceMatrixImage (R : Submodule ℝ A) (Q : A →ₗ[ℝ] V)
    (b : Basis ι ℝ V) : IsSemialgebraicMatrixSubgroup (congruenceMatrixImage R Q b) := by
  classical
  let e := Module.finBasis ℝ Witness
  let a := Module.finBasis ℝ Pair
  let f := LinearMap.fst ℝ Pair Pair
  let g := LinearMap.snd ℝ Pair Pair
  let amp := (LinearMap.fst ℝ A Op).comp f
  let op := (LinearMap.snd ℝ A Op).comp f
  let u := Module.finBasis ℝ R
  let U := Module.finBasis ℝ (A ⧸ R)
  let read := (LinearMap.toMatrixAlgEquiv b).toLinearMap.comp
    ((Module.End.toContinuousLinearMap (𝕜 := ℝ) V).symm.toLinearMap.comp op)
  let firstInv := mappedMulBilinear f g (LinearMap.id : Pair →ₗ[ℝ] Pair)
  let secondInv := mappedMulBilinear g f (LinearMap.id : Pair →ₗ[ℝ] Pair)
  let test (x : A) := (LinearMap.mulRight ℝ x).comp amp
  let adj := (starL' ℝ (A := A)).toContinuousLinearMap.toLinearMap.comp amp
  let verifyR (x : A) := mappedMulBilinear (test x) adj R.mkQ
  let verifyQ (x : A) := mappedMulBilinear (test x) adj Q
  let expected (x : A) := (ContinuousLinearMap.apply ℝ V (Q x)).toLinearMap.comp op
  let S : Set (Fin (Module.finrank ℝ Witness) → ℝ) := {v |
    let z := e.equivFun.symm v
    z.1 * z.2 = 1 ∧ z.2 * z.1 = 1 ∧ congruencePair R Q z.1}
  have htest (z : Witness) : congruencePair R Q z.1 ↔
      ∀ j, verifyR (u j) z z = 0 ∧ verifyQ (u j) z z = expected (u j) z := by
    constructor
    · intro h j
      rcases h (u j) (u j).property with ⟨hr, hq⟩
      exact ⟨(Submodule.Quotient.mk_eq_zero R).mpr hr, hq⟩
    · intro h x hx
      let C := congruenceLinear z.1.1
      have hR : (R.mkQ.comp C).comp R.subtype = 0 := u.ext (fun j => (h j).1)
      have hQ : (Q.comp C).comp R.subtype = (z.1.2.toLinearMap.comp Q).comp R.subtype :=
        u.ext fun j => (h j).2
      exact ⟨(Submodule.Quotient.mk_eq_zero R).mp
        (congrArg (fun p : R →ₗ[ℝ] A ⧸ R => p ⟨x, hx⟩) hR),
          congrArg (fun p : R →ₗ[ℝ] V => p ⟨x, hx⟩) hQ⟩
  have hS : IsSemialgebraic S := by
    have h₁ := isSemialgebraic_quadratic_eq_linear_add_const e a firstInv 0 1
    have h₂ := isSemialgebraic_quadratic_eq_linear_add_const e a secondInv 0 1
    have h₃ := IsSemialgebraic.iInter fun j =>
      (isSemialgebraic_quadratic_eq_linear_add_const e U (verifyR (u j)) 0 0).inter
        (isSemialgebraic_quadratic_eq_linear_add_const e b (verifyQ (u j)) (expected (u j)) 0)
    convert h₁.inter (h₂.inter h₃) using 1
    ext v
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, zero_add, add_zero, LinearMap.zero_apply,
      Set.mem_iInter, htest]
    rfl
  let code : Matrix ι ι ℝ →ₗ[ℝ] ((ι × ι) → ℝ) :=
    { toFun := matrixEntries
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨p, hp⟩ := coordinate_linear_polynomial e (Pi.basisFun ℝ (ι × ι)) (code.comp read)
  have hEval (v : Fin (Module.finrank ℝ Witness) → ℝ) :
      (fun j => eval v (p j)) = matrixEntries (read (e.equivFun.symm v)) := by
    funext j
    rw [hp, Pi.basisFun_equivFun]
    rfl
  change IsSemialgebraic _
  convert hS.image_eval p using 1
  ext y
  constructor
  · rintro ⟨m, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨e.equivFun (z.val, z.inv), ?_, ?_⟩
    · change _ ∧ _ ∧ _
      rw [e.equivFun.symm_apply_apply]
      exact ⟨z.val_inv, z.inv_val, ((mem_congruenceGraph R Q ⊤ z).mp hz).2.1⟩
    · change (fun j => eval (e.equivFun (z.val, z.inv)) (p j)) = _
      rw [hEval, e.equivFun.symm_apply_apply]
      rfl
  · rintro ⟨v, hv, rfl⟩
    let w := e.equivFun.symm v
    let z : Pairˣ := ⟨w.1, w.2, hv.1, hv.2.1⟩
    have hz : z ∈ congruenceGraph R Q ⊤ := (mem_congruenceGraph R Q ⊤ z).2
      ⟨Subgroup.mem_top _, hv.2.2, congruencePair_inv (z := z) hv.2.2⟩
    refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
    change _ = (fun j => eval v (p j))
    rw [hEval]
    rfl

section ConnectedModel

open scoped ContDiff Manifold Matrix.Norms.Operator
open TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

local instance : CompleteSpace Op := FiniteDimensional.completeSpace ℝ _
local instance : CompleteSpace (Matrix ι ι ℝ) := FiniteDimensional.completeSpace ℝ _

attribute [local instance] matrixUnitsChartedSpace

set_option backward.isDefEq.respectTransparency false in
/-- Uniform powers of Zariski-dense invertible operators with congruence lifts force the
diagonal congruence graph to project onto the whole connected group `G`. -/
theorem congruenceGraph_projects_onto_of_dense_powers (R : Submodule ℝ A) (Q : A →ₗ[ℝ] V)
    (b : Basis ι ℝ V) (G D : Subgroup Opˣ) (hG : IsClosed (G : Set Opˣ)) [PreconnectedSpace G]
    (hDG : D ≤ G)
    (hdense : ((G.map (operatorMatrixUnit b)) : Set (Matrix ι ι ℝ)ˣ) ⊆
      matrixZariskiClosure (D.map (operatorMatrixUnit b)))
    {m : ℕ} (hm : m ≠ 0)
    (hp : ∀ d ∈ D, ∃ z ∈ congruenceGraph R Q ⊤, congruenceGraphProjection z = d ^ m) :
    ∀ g : G, ∃ z ∈ congruenceGraph R Q G, congruenceGraphProjection z = g.val := by
  let L := (operatorSubgroupLie G).toSubmodule
  let : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, Op) Opˣ) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let data : EmbeddedLieSubgroupData 𝓘(ℝ, Op) G L := .ofIsClosed hG
  let : ChartedSpace L G := data.chartedSpace
  let : LieGroup 𝓘(ℝ, L) ∞ G := data.lieGroup
  let e := operatorMatrixUnit b
  let ρc : G →ₜ* (Matrix ι ι ℝ)ˣ :=
    ⟨e.comp G.subtype, (continuous_operatorMatrixUnit b).comp continuous_subtype_val⟩
  let ρ := ρc.toContMDiffMonoidMorphism 𝓘(ℝ, L) 𝓘(ℝ, Matrix ι ι ℝ)
  have hρ (x : G) : ρ x = e x.val := by
    change ρc.toContMDiffMonoidMorphism _ _ x = _
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    rfl
  have hRange : ρ.toMonoidHom.range = G.map e := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, (hρ x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, hρ ⟨x, hx⟩⟩
  let Γ := congruenceMatrixImage R Q b
  have hΓ := isSemialgebraic_congruenceMatrixImage R Q b
  have hpow : ∀ a ∈ D.map e, a ^ m ∈ Γ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, he⟩ := hp x hx
    exact ⟨z, hz, by change e (congruenceGraphProjection z) = _; rw [he, map_pow]⟩
  have hglobal := le_semialgebraicSubgroup_of_dense_powers ρ Γ (D.map e) hΓ
    (hRange ▸ Subgroup.map_mono hDG) (hRange ▸ hdense) hm hpow
  intro g
  have hg : e g.val ∈ ρ.toMonoidHom.range := ⟨g, hρ g⟩
  obtain ⟨z, hz, he⟩ := hglobal hg
  have hpz : congruenceGraphProjection z = g.val := operatorMatrixUnit_injective b he
  have hz' := (mem_congruenceGraph R Q ⊤ z).mp hz
  exact ⟨z, (mem_congruenceGraph R Q G z).mpr ⟨hpz.symm ▸ g.property, hz'.2⟩, hpz⟩

end ConnectedModel

end FiniteMemory.Tools
