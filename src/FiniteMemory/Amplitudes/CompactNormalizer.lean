module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
open Set Module
open scoped Matrix Matrix.Norms.L2Operator

namespace FiniteMemory.Amplitudes

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- A projective intertwiner may be singular a priori. Its kernel, however,
is invariant under every member of the given irreducible family. -/
theorem det_ne_zero_of_intertwines_compact_family (S : Set M)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ), (∀ x ∈ S, Set.MapsTo (Matrix.toLin' x) W W) →
      W = ⊥ ∨ W = ⊤) (T : M) (hT : T ≠ 0)
    (h : ∀ x ∈ S, ∃ y ∈ S, T*x = y*T) : T.det ≠ 0 := by
  let f := Matrix.toLin' T
  have hi (x) (hx : x ∈ S) : Set.MapsTo (Matrix.toLin' x) (f.ker : Set _) f.ker := by
    intro v hv
    obtain ⟨y,_,hy⟩ := h x hx
    change T *ᵥ (x *ᵥ v) = 0
    change T *ᵥ v = 0 at hv
    rw [Matrix.mulVec_mulVec,hy,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
  rcases hirr f.ker hi with hb|ht
  · intro hd
    have hpos := LinearMap.bot_lt_ker_of_det_eq_zero (f := f)
      (by simpa [f,LinearMap.det_toLin'] using hd)
    exact hpos.ne hb.symm
  · exact (hT (Matrix.toLin'.injective ((LinearMap.ker_eq_top.mp ht).trans (map_zero _).symm))).elim

private def weakNormalizer (S : Set M) : Set M := {T | ∀ x ∈ S, ∃ y ∈ S, T*x=y*T}

private theorem weakNormalizer_closed {S : Set M} (hc : IsCompact S) : IsClosed (weakNormalizer S) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  have h (x : M) : IsClosed {T : M | ∃ y ∈ S, T*x=y*T} := by
    have hclosed : IsClosed {p : M × S | p.1*x=p.2.val*p.1} :=
      isClosed_eq (continuous_fst.mul continuous_const) ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)
    convert isClosedMap_fst_of_compactSpace _ hclosed using 1
    ext T
    simp [Set.mem_image,Subtype.exists]
  simpa [weakNormalizer,Set.ofPred_forall] using isClosed_biInter fun x (_ : x ∈ S) => h x

/-- The determinant-normalized intertwiners of a compact irreducible matrix family
form a compact set. Normalizing an escaping sequence would give a singular
intertwiner on the unit sphere. -/
theorem isCompact_normalizer_det_one (hn : 0 < n) {S : Set M} (hc : IsCompact S)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ), (∀ x ∈ S, Set.MapsTo (Matrix.toLin' x) W W) →
      W = ⊥ ∨ W = ⊤) :
    IsCompact {T : M | (∀ x ∈ S, ∃ y ∈ S, T*x=y*T) ∧ ‖T.det‖=1} := by
  let : NeZero n := ⟨hn.ne'⟩
  let K := weakNormalizer S ∩ Metric.sphere (0 : M) 1
  have hK : IsCompact K := (isCompact_sphere (0 : M) 1).inter_left (weakNormalizer_closed hc)
  have hone : (1 : M) ∈ K := by
    refine ⟨fun x hx => ⟨x,hx,by simp⟩,?_⟩
    simp
  have hdet : Continuous (fun T : M => ‖T.det‖) := continuous_id.matrix_det.norm
  obtain ⟨A,hA,hmin⟩ := hK.exists_isMinOn ⟨1,hone⟩ hdet.continuousOn
  have hnorm : ‖A‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hA.2
  have hpos : 0 < ‖A.det‖ := norm_pos_iff.mpr
    (det_ne_zero_of_intertwines_compact_family S hirr A (fun hh => by simp [hh] at hnorm) hA.1)
  let H := {T : M | (∀ x ∈ S, ∃ y ∈ S, T*x=y*T) ∧ ‖T.det‖=1}
  have hclosed : IsClosed H := (weakNormalizer_closed hc).inter (isClosed_eq hdet continuous_const)
  apply (isCompact_closedBall (0 : M) (max 1 ‖A.det‖⁻¹)).of_isClosed_subset hclosed
  intro T hT
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases hnorm : ‖T‖ ≤ 1
  · exact hnorm.trans (le_max_left _ _)
  have ht : 0 < ‖T‖ := by linarith [norm_nonneg T]
  let c : ℂ := (‖T‖⁻¹ : ℝ)
  have hcn : ‖c‖ = ‖T‖⁻¹ := by simp [c]
  have hk : c • T ∈ K := by
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,he⟩ := hT.1 x hx
      exact ⟨y,hy,by rw [smul_mul_assoc,mul_smul_comm,he]⟩
    · simp [norm_smul,hcn,ht.ne']
  have hle := hmin hk
  change ‖A.det‖ ≤ ‖(c • T).det‖ at hle
  rw [Matrix.det_smul,norm_mul,norm_pow,hcn,hT.2,mul_one,Fintype.card_fin] at hle
  have hu : ‖T‖⁻¹ ≤ 1 := (inv_le_one₀ ht).mpr (le_of_not_ge hnorm)
  have hpow : ‖T‖⁻¹ ^ n ≤ ‖T‖⁻¹ := by
    simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ ‖T‖⁻¹) hu hn
  exact (le_inv_comm₀ ht hpos |>.mpr (hle.trans hpow)).trans (le_max_right _ _)

def normalizerMonoid (S : Set M) : Submonoid M where
  carrier := {T | (∀ x ∈ S, ∃ y ∈ S, T*x=y*T) ∧ ‖T.det‖=1}
  one_mem' := ⟨fun x hx => ⟨x,hx,by simp⟩,by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, hda⟩ ⟨hb,hdb⟩
    refine ⟨fun x hx => ?_,by simp [Matrix.det_mul,hda,hdb]⟩
    obtain ⟨y,hy,he⟩ := hb x hx
    obtain ⟨z,hz,hf⟩ := ha y hy
    exact ⟨z,hz,by rw [mul_assoc,he,← mul_assoc,hf,mul_assoc]⟩

theorem normalizerUnits_compact (hn : 0 < n) {S : Set M} (hc : IsCompact S)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ), (∀ x ∈ S, Set.MapsTo (Matrix.toLin' x) W W) →
      W = ⊥ ∨ W = ⊤) :
    IsCompact ((normalizerMonoid S).units : Set Mˣ) :=
  Submonoid.units_isCompact (isCompact_normalizer_det_one hn hc hirr)

end FiniteMemory.Amplitudes
