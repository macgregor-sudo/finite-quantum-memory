module

public import FiniteMemory.Jordan.ConeNormalization
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import FiniteMemory.Jordan.RepresentationCandidate

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Tools Module
open scoped NNReal

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)
local notation "L" => J.product.product
local notation "U" => J.product.quadraticRepresentation

theorem exp_mul_mem_invariantCone (hJ : J.IsSimple) (C : Submodule ℝ≥0 E)
    (inv : ∀ g ∈ J.coneGroup, ∀ x ∈ C, g.val x ∈ C) (a : E) {x : E} (hx : x ∈ C) :
    expEnd (L a) x ∈ C := by
  let r := J.unitCoefficient a
  let z := J.traceZeroPart a
  have he : L a = r • (1 : End ℝ E) + L z := by
    ext y
    change L a y = r • y + L (a - r • J.unit) y
    simp [map_sub, J.product.unit_left]
  have hc : Commute (r • (1 : End ℝ E)) (L z) := (Commute.one_left _).smul_left r
  rw [he, expEnd_add_of_commute hc, mul_apply_eq_comp, expEnd_apply_eigenvector _ _ r (by rfl)]
  exact C.smul_mem ⟨_, (Real.exp_pos r).le⟩
    (inv _ (J.exp_multiplication_mem_coneGroup hJ z (J.trace_traceZeroPart hJ a)) _ hx)

theorem quadratic_mem_invariantCone (hJ : J.IsSimple) (C : Submodule ℝ≥0 E)
    (closed : IsClosed (C : Set E)) (inv : ∀ g ∈ J.coneGroup, ∀ x ∈ C, g.val x ∈ C)
    {a : E} (ha : a ∈ J.cone) {x : E} (hx : x ∈ C) : U a x ∈ C := by
  let B := J.product.product.toContinuousBilinearMap
  have hcont : Continuous (fun z : E => U z x) := by
    change Continuous (fun z : E => (2 : ℝ) • B z (B z x) - B (B z z) x)
    fun_prop
  apply closure_minimal (s := J.interiorCone) _ (closed.preimage hcont) _
  · intro z hz
    obtain ⟨n, F, c, h⟩ := J.spectral_resolution z
    change z = F.diagonal c at h
    have hpos := Frame.diagonal_interiorCone_pos J F c (h ▸ hz)
    let t (i : Fin n) := Real.log (c i)
    have he : F.diagonal (fun i => Real.exp (t i)) = z := by
      rw [h]
      congr 1
      funext i
      exact Real.exp_log (hpos i)
    have hq := F.exp_twice_multiplication_diagonal t
    rw [he] at hq
    change U z x ∈ C
    rw [← hq, ← map_smul]
    exact J.exp_mul_mem_invariantCone hJ C inv _ hx
  · rwa [J.closure_interiorCone]

end FiniteMemory.Jordan.EuclideanJordanData
