module

public import FiniteMemory.Amplitudes.ConeCompression
public import FiniteMemory.Tools.ZariskiGroup
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A quasi-realization whose units are Zariski dense in the group `G` (the identity
component of the determinant-one cone automorphisms), with nonzero start and readout, is minimal. -/

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Tools Module
open scoped NNReal

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)
local notation "L" => J.product.product

/-- A linear subspace invariant under the reduced group `G` is a Jordan ideal. -/
theorem invariantSubmodule_isIdeal (hJ : J.IsSimple) (W : Submodule ℝ E)
    (hW : ∀ g ∈ J.coneGroup, Set.MapsTo (g : End ℝ E) W W) :
    J.product.IsJordanIdeal W := by
  intro x hx a
  have horbit (t : ℝ) : expEnd (t • L a) x ∈ W := by
    rw [← map_smul]
    exact J.exp_mul_mem_invariantCone hJ (W.restrictScalars ℝ≥0)
      (fun g hg _ hz => hW g hg hz) (t • a) hx
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let e := End.toContinuousLinearMap (𝕜 := ℝ) E
  let A := e (L a)
  have hF : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const A (0 : ℝ)
  have hd : HasDerivAt (fun t : ℝ => expEnd (t • L a) x) (L a x) 0 := by
    have hv := hF.clm_apply (hasDerivAt_const (0 : ℝ) x)
    change HasDerivAt (fun t : ℝ => (NormedSpace.exp (e (t • L a))) x) (A x) 0
    simpa only [map_smul, map_zero, add_zero] using hv
  apply W.isClosed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope
  exact Filter.Eventually.of_forall fun t => by
    rw [slope_def_module]
    exact W.smul_mem _ (W.sub_mem (horbit t) (horbit 0))

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] {p : WordLaw A}

/-- Zariski-dense units in the reduced group `G` force both word spans to be
full. -/
theorem wordModel_minimal_of_dense (hJ : J.IsSimple) (b : Basis ι ℝ E)
    (M : LinearModel p E) (hdense : M.DenseWordUnitsIn b J.coneGroup) : M.Minimal := by
  have hstart : M.start ≠ 0 := by
    intro h
    have h' := M.readout_start
    rw [h, map_zero] at h'
    exact zero_ne_one h'
  have hreadout : M.readout ≠ 0 := by
    intro h
    have h' := M.readout_start
    rw [h, LinearMap.zero_apply] at h'
    exact zero_ne_one h'
  have hideal (W : Submodule ℝ E)
      (hW : ∀ a, Set.MapsTo (M.letter a) W W) : J.product.IsJordanIdeal W := by
    apply J.invariantSubmodule_isIdeal hJ
    intro g hg
    refine mapsTo_submodule_of_mem_relativeZariskiClosure b W ?_ (hdense hg)
    intro r hr
    exact M.mapsTo_of_mem_closedWordSemigroup W.isClosed_of_finiteDimensional
      (fun c _ x hx => W.smul_mem c hx) hW hr.1.1
  constructor
  · apply (hJ.2 M.reachable (hideal M.reachable ?_)).resolve_left
    · intro h
      apply hstart
      have hx : M.start ∈ M.reachable := by
        rw [LinearModel.reachable]
        exact Submodule.subset_span ⟨[],by simp [LinearModel.wordMap]⟩
      simpa [h] using hx
    · intro a
      change M.reachable ≤ M.reachable.comap (M.letter a)
      unfold LinearModel.reachable
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w,rfl⟩
      apply Submodule.mem_comap.mpr
      apply Submodule.subset_span
      refine ⟨w ++ [a],?_⟩
      change M.wordMap (w ++ [a]) M.start = M.letter a (M.wordMap w M.start)
      rw [M.wordMap_apply_append]
      rfl
  · let K := M.observable.dualCoannihilator
    have hchar (x : E) : x ∈ K ↔ ∀ w, M.readout (M.wordMap w x) = 0 := by
      rw [show K = M.observable.dualCoannihilator from rfl, Submodule.mem_dualCoannihilator]
      constructor
      · intro h w
        exact h (M.readout.comp (M.wordMap w)) (Submodule.subset_span ⟨w,rfl⟩)
      · intro h f hf
        have hle : M.observable ≤ LinearMap.ker (Module.Dual.eval ℝ E x) :=
          Submodule.span_le.mpr (by rintro _ ⟨w,rfl⟩; exact h w)
        exact hle hf
    have hK : K = ⊥ := by
      apply (hJ.2 K (hideal K ?_)).resolve_right
      · intro ht
        apply hreadout
        ext x
        have hx : x ∈ K := ht.symm ▸ Submodule.mem_top
        simpa [LinearModel.wordMap] using (hchar x).mp hx []
      · intro a x hx
        apply (hchar _).mpr
        intro w
        have h := (hchar x).mp hx ([a] ++ w)
        rw [M.wordMap_apply_append] at h
        exact h
    have h := Subspace.dualCoannihilator_dualAnnihilator_eq (W := M.observable)
    change K.dualAnnihilator = M.observable at h
    rw [hK, Submodule.dualAnnihilator_bot] at h
    exact h.symm

end FiniteMemory.Jordan.EuclideanJordanData
