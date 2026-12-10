module

public import FiniteMemory.Albert.FixedMenu
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
namespace FiniteMemory.Amplitudes
open FiniteMemory.Tools Module Set Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "GL" => (End ℝ V)ˣ
local instance : TopologicalSpace GL := endUnitTopology
local instance : IsTopologicalGroup GL := isTopologicalGroup_induced (endUnitToContinuous (V := V))

/-- Irrationally related periods in a closed matrix subgroup supply the full real line. -/
theorem exponentialLine_of_irrational_periods (G : Subgroup GL) (hg : IsClosed (G : Set GL))
    (X : End ℝ V) {a b : ℝ} (hab : Irrational (a/b))
    (ha : expEndUnit (a • X) ∈ G) (hb : expEndUnit (b • X) ∈ G) :
    ∀ t : ℝ, expEndUnit (t • X) ∈ G := by
  let P : AddSubgroup ℝ := {
    carrier := {t | expEndUnit (t • X) ∈ G}
    zero_mem' := by simp [expEndUnit_zero]
    add_mem' := fun {s t} hs ht => by rw [Set.mem_ofPred_eq,expEndUnit_smul_add]; exact G.mul_mem hs ht
    neg_mem' := fun {s} hs => by rw [Set.mem_ofPred_eq,neg_smul,expEndUnit_neg]; exact G.inv_mem hs }
  have hp : AddSubgroup.closure {a,b} ≤ P := by
    rw [AddSubgroup.closure_le]
    exact pair_subset ha hb
  have hclosed : IsClosed (P : Set ℝ) := hg.preimage (continuous_expEndUnit_smul X)
  have hd : Dense (P : Set ℝ) := (dense_addSubgroupClosure_pair_iff.mpr hab).mono hp
  intro t
  change t ∈ (P : Set ℝ)
  rw [← hclosed.closure_eq,hd.closure_eq]
  trivial

/-- On the determinant-one slice the Euclidean closure of positive multiples of a group
recovers the group closure. -/
theorem determinant_one_mem_closure_saturation (R : Subgroup GL)
    (hR : ∀ r ∈ R, LinearMap.det (r : End ℝ V) = 1)
    (hn : finrank ℝ V ≠ 0) (g : GL) (hg : LinearMap.det (g : End ℝ V) = 1) :
    let e := End.toContinuousLinearMap (𝕜 := ℝ) V
    e g.val ∈ closure {T | ∃ (c : ℝ) (r : GL), 0<c ∧ r ∈ R ∧ T = c • e r.val} ↔
      g ∈ R.topologicalClosure := by
  let e := End.toContinuousLinearMap (𝕜 := ℝ) V
  let j (g : GL) := e g.val
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hj : Topology.IsInducing j := Units.isOpenEmbedding_val.isInducing.comp
    (show Topology.IsInducing (endUnitToContinuous (V := V)) from ⟨rfl⟩)
  change j g ∈ closure _ ↔ g ∈ closure (R : Set GL)
  rw [hj.closure_eq_preimage_closure_image]
  change j g ∈ closure _ ↔ j g ∈ closure (j '' (R : Set GL))
  let n := finrank ℝ V
  let f (T : V →L[ℝ] V) := ((LinearMap.det T.toLinearMap) ^ ((n:ℝ)⁻¹))⁻¹ • T
  have hc : ContinuousAt f (j g) := by
    have hd : Continuous (fun T : V →L[ℝ] V => LinearMap.det T.toLinearMap) := ContinuousLinearMap.continuous_det
    have hne : LinearMap.det (j g).toLinearMap ≠ 0 := hg ▸ one_ne_zero
    have hp : (LinearMap.det (j g).toLinearMap ^ ((n:ℝ)⁻¹)) ≠ 0 := by
      rw [show LinearMap.det (j g).toLinearMap = 1 from hg,Real.one_rpow]
      exact one_ne_zero
    exact ((hd.continuousAt.rpow_const (.inl hne)).inv₀ hp).smul continuousAt_id
  have hf (c : ℝ) (hc : 0<c) (r : GL) (hr : r ∈ R) : f (c • j r) = j r := by
    change ((LinearMap.det (c • r.val)) ^ ((n:ℝ)⁻¹))⁻¹ • (c • j r) = _
    rw [LinearMap.det_smul,hR r hr,mul_one,Real.pow_rpow_inv_natCast hc.le hn,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  have hfg : f (j g) = j g := by
    change ((LinearMap.det g.val) ^ ((n:ℝ)⁻¹))⁻¹ • j g = _
    rw [hg,Real.one_rpow,inv_one,one_smul]
  constructor
  · intro h
    rw [← hfg]
    apply hc.continuousWithinAt.mem_closure h
    rintro _ ⟨c,r,hc,hr,rfl⟩
    exact ⟨r,hr,(hf c hc r hr).symm⟩
  · apply closure_mono
    rintro _ ⟨r,hr,rfl⟩
    exact ⟨1,r,zero_lt_one,hr,(one_smul _ _).symm⟩

end FiniteMemory.Amplitudes
