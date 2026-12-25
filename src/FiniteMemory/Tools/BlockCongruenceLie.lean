/- SPDX-License-Identifier: Apache-2.0 -/

module

public import FiniteMemory.Tools.CongruenceImage
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

namespace FiniteMemory.Tools

open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (n : ι → ℕ)

/-- The matrix algebra of a finite family of complex blocks. -/
abbrev BlockMatrices := ∀ k : ι, Matrix (Fin (n k)) (Fin (n k)) ℂ

local notation "A" => BlockMatrices n

private noncomputable def blockTrace (k : ι) : A →ₗ⁅ℝ⁆ ℂ where
  toLinearMap := (Matrix.traceLinearMap (Fin (n k)) ℝ ℂ).comp (LinearMap.proj k)
  map_lie' {X Y} := by
    change Matrix.trace ((X k) * (Y k) - (Y k) * (X k)) =
      Matrix.trace (X k) * Matrix.trace (Y k) - Matrix.trace (Y k) * Matrix.trace (X k)
    rw [Matrix.trace_sub, Matrix.trace_mul_comm (X k), sub_self, mul_comm, sub_self]

omit [FiniteDimensional ℝ V] in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_congruenceGraph_of_blockwise
    (R : Submodule ℝ A) (q : R →ₗ[ℝ] V) (Q : A →ₗ[ℝ] V)
    (hQ : Q.comp R.subtype = q) (G : Subgroup (V →L[ℝ] V)ˣ)
    (g : (V →L[ℝ] V)ˣ) (hg : g ∈ G)
    (a : Aˣ) (ha : ∀ x : R, ∃ y : R,
      (∀ k, (y : A) k = (a : A) k * (x : A) k * ((a : A) k).conjTranspose) ∧
        q y = (g : V →L[ℝ] V) (q x)) :
    ∃ z ∈ congruenceGraph R Q G, congruenceGraphProjection z = g := by
  have hQx (x : R) : Q x = q x := congrArg (fun f : R →ₗ[ℝ] V => f x) hQ
  let z : (A × (V →L[ℝ] V))ˣ := MulEquiv.prodUnits.symm (a, g)
  have hz : congruenceGraphProjection z = g := by apply Units.ext; rfl
  have hc : congruencePair R Q z.val := by
    intro x hx
    obtain ⟨y, hy, hq⟩ := ha ⟨x, hx⟩
    have he : congruenceLinear z.val.1 x = (y : A) := funext fun k => (hy k).symm
    rw [he, hQx y, hQx ⟨x, hx⟩]
    exact ⟨y.property, hq⟩
  exact ⟨z, (mem_congruenceGraph R Q G z).mpr
    ⟨hz.symm ▸ hg, hc, congruencePair_inv hc⟩, hz⟩

set_option backward.isDefEq.respectTransparency false in
/-- Blockwise congruence lifts of a group `G` of operators on `V` yield a semisimple Lie action by
traceless matrices, preserving the real reachable subspace and inducing the given action on `V`. -/
theorem exists_traceZero_blockCongruenceLieLift (R : Submodule ℝ A) (q : R →ₗ[ℝ] V)
    (G : Subgroup (V →L[ℝ] V)ˣ) (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ))
    [LieAlgebra.HasTrivialRadical ℝ (operatorSubgroupLie G)]
    (honto : ∀ g : G, ∃ a : Aˣ, ∀ x : R, ∃ y : R,
      (∀ k, (y : A) k = (a : A) k * (x : A) k * ((a : A) k).conjTranspose) ∧
        q y = (g.val : V →L[ℝ] V) (q x)) :
    ∃ r : operatorSubgroupLie G →ₗ⁅ℝ⁆ A,
      (∀ Z k, Matrix.trace (r Z k) = 0) ∧
      ∀ Z (x : R), ∃ y : R,
        (∀ k, (y : A) k = r Z k * (x : A) k + (x : A) k * (r Z k).conjTranspose) ∧
        q y = operatorSubgroupLieIncl G Z (q x) := by
  obtain ⟨Q, hQ⟩ := q.exists_extend
  have hQx (x : R) : Q x = q x := congrArg (fun f : R →ₗ[ℝ] V => f x) hQ
  have hgraph (g : G) : ∃ z ∈ congruenceGraph R Q G, congruenceGraphProjection z = g.val := by
    obtain ⟨a, ha⟩ := honto g
    exact exists_congruenceGraph_of_blockwise n R q Q hQ G g.val g.property a ha
  obtain ⟨r, hr⟩ := exists_congruenceLieLift R Q G hG hgraph
  let : FiniteDimensional ℝ (operatorSubgroupLie G) := finiteDimensional_operatorSubgroupLie G
  refine ⟨r, fun Z k => ?_, fun Z x => ?_⟩
  · let f := (blockTrace n k).comp r
    have hzero : f = 0 := lieHom_eq_zero_of_isAbelian_image f (by
      intro x y
      change f x * f y - f y * f x = 0
      rw [mul_comm, sub_self])
    exact congrArg (fun b : operatorSubgroupLie G →ₗ⁅ℝ⁆ ℂ => b Z) hzero
  · obtain ⟨hy, hq⟩ := hr Z x x.property
    refine ⟨⟨congruenceTangent (r Z) x, hy⟩, fun _ => rfl, ?_⟩
    simpa only [hQx ⟨congruenceTangent (r Z) x, hy⟩, hQx x] using hq

set_option backward.isDefEq.respectTransparency false in
/-- A fixed positive power of a dense subgroup suffices for every element of the
connected target to have a blockwise congruence lift. -/
theorem exists_blockCongruenceLift_of_dense_powers
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : Submodule ℝ A) (q : R →ₗ[ℝ] V) (b : Module.Basis σ ℝ V)
    (G D : Subgroup (V →L[ℝ] V)ˣ) (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ))
    [PreconnectedSpace G]
    (hDG : D ≤ G)
    (hdense : ((G.map (operatorMatrixUnit b)) : Set (Matrix σ σ ℝ)ˣ) ⊆
      matrixZariskiClosure (D.map (operatorMatrixUnit b)))
    {m : ℕ} (hm : m ≠ 0)
    (hp : ∀ d ∈ D, ∃ a : Aˣ, ∀ x : R, ∃ y : R,
      (∀ k, (y : A) k = (a : A) k * (x : A) k * ((a : A) k).conjTranspose) ∧
        q y = (d ^ m : (V →L[ℝ] V)ˣ).val (q x)) :
    ∀ g : G, ∃ a : Aˣ, ∀ x : R, ∃ y : R,
      (∀ k, (y : A) k = (a : A) k * (x : A) k * ((a : A) k).conjTranspose) ∧
        q y = (g.val : V →L[ℝ] V) (q x) := by
  obtain ⟨Q, hQ⟩ := q.exists_extend
  have hQx (x : R) : Q x = q x := congrArg (fun f : R →ₗ[ℝ] V => f x) hQ
  have hpow (d : (V →L[ℝ] V)ˣ) (hd : d ∈ D) :
      ∃ z ∈ congruenceGraph R Q ⊤, congruenceGraphProjection z = d ^ m := by
    obtain ⟨a, ha⟩ := hp d hd
    exact exists_congruenceGraph_of_blockwise n R q Q hQ ⊤ (d ^ m) (Subgroup.mem_top _) a ha
  have honto := congruenceGraph_projects_onto_of_dense_powers R Q b G D hG hDG hdense hm hpow
  intro g
  obtain ⟨z, hz, he⟩ := honto g
  let a := (MulEquiv.prodUnits z).1
  refine ⟨a, fun x => ?_⟩
  obtain ⟨hy, heq⟩ := ((mem_congruenceGraph R Q G z).mp hz).2.1 x x.property
  let y : R := ⟨congruenceLinear z.val.1 x, hy⟩
  refine ⟨y, fun _ => rfl, ?_⟩
  change Q y = (congruenceGraphProjection z).val (Q x) at heq
  rwa [hQx y, hQx x, he] at heq

end FiniteMemory.Tools
