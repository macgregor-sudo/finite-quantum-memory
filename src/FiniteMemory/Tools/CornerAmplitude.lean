/- SPDX-License-Identifier: Apache-2.0 -/

module

public import FiniteMemory.Corner.BlockOrder
public import FiniteMemory.CStar.BlockPermutation
public import FiniteMemory.Tools.BlockCongruenceLie

@[expose] public section

namespace FiniteMemory

open Tools
open scoped ComplexOrder Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem linearEquiv_power_intertwines
    {W V : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W]
    [AddCommGroup V] [Module ℝ V] (R : Submodule ℝ W) (q : R →ₗ[ℝ] V)
    (F : W ≃ₗ[ℂ] W) (g : (Module.End ℝ V)ˣ)
    (hF : ∀ x : R, F x ∈ R)
    (hq : ∀ x : R, q ⟨F x, hF x⟩ = g.val (q x)) (m : ℕ) (x : R) :
    ∃ y : R, (y : W) = (F ^ m) x ∧ q y = (g ^ m).val (q x) := by
  induction m with
  | zero => exact ⟨x, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨y, hy, hqy⟩ := ih
    refine ⟨⟨F y, hF y⟩, ?_, ?_⟩
    · rw [pow_succ']
      exact congrArg F hy
    · rw [hq, hqy, pow_succ']
      rfl

private noncomputable def blockCongruenceEquiv {r : ℕ} {n : Fin r → ℕ} (a : (BlockMatrices n)ˣ) :
    BlockMatrices n ≃ₗ[ℂ] BlockMatrices n where
  toFun := congruenceLinear a.val
  map_add' := map_add (congruenceLinear a.val)
  map_smul' t X := by
    change a.val * (t • X) * star a.val = t • (a.val * X * star a.val)
    rw [mul_smul_comm, smul_mul_assoc]
  invFun := congruenceLinear a.inv
  left_inv X := by
    rw [← mul_apply_eq_comp, ← congruenceLinear_mul, a.inv_val, congruenceLinear_one]
    rfl
  right_inv X := by
    rw [← mul_apply_eq_comp, ← congruenceLinear_mul, a.val_inv, congruenceLinear_one]
    rfl

private theorem blockCongruenceEquiv_cp {r : ℕ} {n : Fin r → ℕ} (a : (BlockMatrices n)ˣ) :
    IsBlockCP (blockCongruenceEquiv a) := by
  intro k X hX i
  exact matrixCongruence_amplifiesPositive (a.val i) k (blockMatrix X i) (hX i)

namespace BlockCorner

variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U * U = U}
  {V σ : Type*} [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {D : QuotientDatum d V}

set_option backward.isDefEq.respectTransparency false in
/-- Every element of the connected group in which the projected units are Zariski dense
lifts to an invertible blockwise congruence on the range of the minimal-rank idempotent. -/
theorem exists_blockwiseLift_of_dense_units (C : BlockCorner U hU hUU)
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (hRank : ∀ T ∈ S.fiber, endomorphismRank U ≤ endomorphismRank T)
    (b : Module.Basis σ ℝ V) (G : Subgroup (Module.End ℝ V)ˣ)
    (hG : @IsClosed _ (endUnitTopology (V := V)) (G : Set (Module.End ℝ V)ˣ))
    [PreconnectedSpace (operatorGroup G)]
    (hDense : (G : Set (Module.End ℝ V)ˣ) ⊆ relativeZariskiClosure b (S.units ⊓ G : Subgroup _)) :
    ∀ g : operatorGroup G, ∃ a : C.algebraˣ, ∀ x : C.reachable D, ∃ y : C.reachable D,
      (∀ k, (y : C.algebra) k = (a : C.algebra) k * (x : C.algebra) k *
        ((a : C.algebra) k).conjTranspose) ∧ C.quotient S hF y = g.val.val (C.quotient S hF x) := by
  let H := S.units ⊓ G
  let m := C.blockCount.factorial
  let : ∀ k, NeZero (C.blockSize k) := C.coordinates.size_ne_zero
  have hsub : operatorGroup H ≤ operatorGroup G := fun _ h => h.2
  have hZ : ((operatorGroup G).map (operatorMatrixUnit b) : Set (Matrix σ σ ℝ)ˣ) ⊆
      matrixZariskiClosure ((operatorGroup H).map (operatorMatrixUnit b)) := by
    rw [operatorGroup_map_operatorMatrixUnit, operatorGroup_map_operatorMatrixUnit]
    rintro _ ⟨g, hg, rfl⟩
    exact hDense hg
  apply exists_blockCongruenceLift_of_dense_powers C.blockSize (C.reachable D)
    (C.quotient S hF) b (operatorGroup G) (operatorGroup H) (isClosed_operatorGroup G hG)
    hsub hZ (Nat.factorial_ne_zero _ : m ≠ 0)
  intro g hg
  let g₀ := endUnitToContinuous.symm g
  have hg₀ : g₀ ∈ S.units := (show g₀ ∈ H from hg).1
  obtain ⟨F, hc, hi, hp, _, hq⟩ := C.block_unit_lift S hF hRank _ hg₀
  obtain ⟨a, ha⟩ := block_congruence_pow_factorial F hc hi
  refine ⟨a, fun x => ?_⟩
  obtain ⟨y, hy, hqy⟩ := linearEquiv_power_intertwines (C.reachable D) (C.quotient S hF)
    F g₀ hp hq m x
  refine ⟨y, fun k => (congrFun hy k).trans (ha x k), ?_⟩
  have he : endUnitToContinuous (g₀ ^ m) = g ^ m := by rw [map_pow, MulEquiv.apply_symm_apply]
  have heq := congrArg (fun z : (V →L[ℝ] V)ˣ => z.val (C.quotient S hF x)) he
  exact hqy.trans heq

set_option backward.isDefEq.respectTransparency false in
/-- The image of the group of complete order automorphisms preserving the reachable
subspace and the quotient kernel contains the connected group in which the projected semigroup
units are Zariski dense. -/
theorem exists_blockOrderLift_of_dense_units (C : BlockCorner U hU hUU)
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (hRank : ∀ T ∈ S.fiber, endomorphismRank U ≤ endomorphismRank T)
    (b : Module.Basis σ ℝ V) (G : Subgroup (Module.End ℝ V)ˣ)
    (hG : @IsClosed _ (endUnitTopology (V := V)) (G : Set (Module.End ℝ V)ˣ))
    [PreconnectedSpace (operatorGroup G)]
    (hDense : (G : Set (Module.End ℝ V)ˣ) ⊆ relativeZariskiClosure b (S.units ⊓ G : Subgroup _))
    (g : operatorGroup G) :
    ∃ F : C.algebra ≃ₗ[ℂ] C.algebra, IsBlockCP F ∧ IsBlockCP F.symm ∧
      ∃ h : ∀ X : C.reachable D, F X ∈ C.reachable D,
        Set.MapsTo F.symm (C.reachable D : Set C.algebra) (C.reachable D : Set C.algebra) ∧
        ∀ X : C.reachable D, C.quotient S hF ⟨F X, h X⟩ = g.val.val (C.quotient S hF X) := by
  obtain ⟨a, ha⟩ := C.exists_blockwiseLift_of_dense_units S hF hRank b G hG hDense g
  let F := blockCongruenceEquiv a
  have hY (X : C.reachable D) : ∃ Y : C.reachable D, (Y : C.algebra) = F X ∧
      C.quotient S hF Y = g.val.val (C.quotient S hF X) := by
    obtain ⟨Y, hY, hq⟩ := ha X
    exact ⟨Y, funext hY, hq⟩
  have h (X : C.reachable D) : F X ∈ C.reachable D := by
    obtain ⟨Y, hY, _⟩ := hY X
    exact hY ▸ Y.property
  let FR : C.reachable D →ₗ[ℝ] C.reachable D := (F.toLinearMap.restrictScalars ℝ).restrict
    (fun X hX => h ⟨X, hX⟩)
  have hInj : Function.Injective FR := fun X Y hXY =>
    Subtype.ext (F.injective (congrArg Subtype.val hXY))
  have hSurj := LinearMap.surjective_of_injective (f := FR) hInj
  refine ⟨F, blockCongruenceEquiv_cp a, blockCongruenceEquiv_cp a⁻¹, h, ?_, ?_⟩
  · intro X hX
    obtain ⟨Y, hY⟩ := hSurj ⟨X, hX⟩
    have hXY : F Y = X := congrArg Subtype.val hY
    rw [← hXY, F.symm_apply_apply]
    exact Y.property
  · intro X
    obtain ⟨Y, he, hq⟩ := hY X
    exact (congrArg (C.quotient S hF) (Subtype.ext he.symm)).trans hq

set_option backward.isDefEq.respectTransparency false in
/-- Zariski-dense projected units give the trace-zero block Lie action on the
reachable quotient. The common factorial power removes the finite block permutations. -/
theorem exists_tracelessLieAction (C : BlockCorner U hU hUU)
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (hRank : ∀ T ∈ S.fiber, endomorphismRank U ≤ endomorphismRank T)
    (b : Module.Basis σ ℝ V) (G : Subgroup (Module.End ℝ V)ˣ)
    (hG : @IsClosed _ (endUnitTopology (V := V)) (G : Set (Module.End ℝ V)ˣ))
    [PreconnectedSpace (operatorGroup G)]
    [LieAlgebra.HasTrivialRadical ℝ (operatorSubgroupLie (operatorGroup G))]
    (hDense : (G : Set (Module.End ℝ V)ˣ) ⊆ relativeZariskiClosure b (S.units ⊓ G : Subgroup _)) :
    ∃ r : operatorSubgroupLie (operatorGroup G) →ₗ⁅ℝ⁆ C.algebra,
      (∀ Z k, Matrix.trace (r Z k) = 0) ∧
      ∀ Z (x : C.reachable D), ∃ y : C.reachable D,
        (∀ k, (y : C.algebra) k = r Z k * (x : C.algebra) k +
          (x : C.algebra) k * (r Z k).conjTranspose) ∧
        C.quotient S hF y = operatorSubgroupLieIncl (operatorGroup G) Z (C.quotient S hF x) := by
  exact exists_traceZero_blockCongruenceLieLift C.blockSize (C.reachable D) (C.quotient S hF)
    (operatorGroup G) (isClosed_operatorGroup G hG)
    (C.exists_blockwiseLift_of_dense_units S hF hRank b G hG hDense)

end BlockCorner

end FiniteMemory
