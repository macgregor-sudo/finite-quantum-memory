module

public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section

open scoped BigOperators
open Set Metric Topology

namespace FiniteMemory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonempty cone face is a subconic hereditary subset of the parent cone. -/
structure IsConeFace (C : ProperCone ℝ E) (F : Set E) : Prop where
  subset : F ⊆ C
  zero_mem : 0 ∈ F
  add_mem : ∀ {x y}, x ∈ F → y ∈ F → x+y ∈ F
  smul_mem : ∀ {x} (a : ℝ), 0 ≤ a → x ∈ F → a • x ∈ F
  hereditary : ∀ {x y}, x ∈ C → y ∈ C → x+y ∈ F → x ∈ F ∧ y ∈ F

/-- Cone irreducibility means there is no invariant proper nonzero face. -/
def ConeIrreducible (C : ProperCone ℝ E) (T : E →ₗ[ℝ] E) : Prop :=
  ∀ F : Set E, IsConeFace C F → MapsTo T F F → F = {0} ∨ F = (C : Set E)

def ConePointed (C : ProperCone ℝ E) : Prop := ∀ x ∈ C, -x ∈ C → x = 0

end FiniteMemory

namespace ProperCone

open FiniteMemory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ProperCone ℝ E)

/-- An interior cone point remains interior after adding any element of the cone. -/
theorem interior_add_mem {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ C) :
    x+y ∈ interior (C : Set E) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨ε, hε, fun z hz => ?_⟩
  have hsub : z-y ∈ ball x ε := by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    convert hz using 2
    abel
  have hh := C.add_mem (hball hsub) hy
  rwa [sub_add_cancel] at hh

/-- Strictly positive scaling preserves the cone interior. -/
theorem interior_smul_pos {x : E} (hx : x ∈ interior (C : Set E)) {t : ℝ} (ht : 0 < t) :
    t • x ∈ interior (C : Set E) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨t*ε, mul_pos ht hε, fun y hy => ?_⟩
  have hsy : t⁻¹ • y ∈ ball x ε := by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have he : t⁻¹ • y - x = t⁻¹ • (y - t • x) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ ht).mpr (by simpa only [mul_comm] using hy)
  have hh := C.smul_mem (hball hsy) ht.le
  rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hh

private theorem normalized_norm {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem zero_notMem_interior [Nontrivial E] (hpt : ConePointed C) :
    (0 : E) ∉ interior (C : Set E) := by
  intro hzero
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  let w := (ε/2 : ℝ) • (‖v‖⁻¹ • v)
  have hw : ‖w‖ = ε/2 := by
    rw [show w = (ε/2 : ℝ) • (‖v‖⁻¹ • v) from rfl, norm_smul, normalized_norm hv,
      Real.norm_of_nonneg (by positivity), mul_one]
  have hm : w ∈ C := hball (by rw [mem_ball, dist_zero_right, hw]; linarith)
  have hn : -w ∈ C := hball (by rw [mem_ball, dist_zero_right, norm_neg, hw]; linarith)
  have he := hpt w hm hn
  rw [he, norm_zero] at hw
  linarith

/-- The principal face consists of cone elements dominated by a nonnegative
multiple of its generator. -/
def principalConeFace (x : E) : Set E := {y | y ∈ C ∧ ∃ t : ℝ, 0 ≤ t ∧ t • x - y ∈ C}

theorem principalConeFace_isFace (x : E) : IsConeFace C (C.principalConeFace x) := by
  refine ⟨fun _ h => h.1, ⟨C.zero_mem, 0, le_rfl, by simp⟩, ?_, ?_, ?_⟩
  · rintro y z ⟨hy, a, ha, hya⟩ ⟨hz, b, hb, hzb⟩
    refine ⟨C.add_mem hy hz, a+b, add_nonneg ha hb, ?_⟩
    have he : (a+b) • x - (y+z) = (a • x-y)+(b • x-z) := by rw [add_smul]; abel
    rw [he]
    exact C.add_mem hya hzb
  · rintro y a ha ⟨hy, b, hb, hby⟩
    refine ⟨C.smul_mem hy ha, a*b, mul_nonneg ha hb, ?_⟩
    rw [← smul_smul, ← smul_sub]
    exact C.smul_mem hby ha
  · intro y z hy hz h
    obtain ⟨_, a, ha, hzya⟩ := h
    refine ⟨⟨hy, a, ha, ?_⟩, ⟨hz, a, ha, ?_⟩⟩
    · have he : a • x-y = (a • x-(y+z))+z := by abel
      rw [he]
      exact C.add_mem hzya hz
    · have he : a • x-z = (a • x-(y+z))+y := by abel
      rw [he]
      exact C.add_mem hzya hy

theorem principalConeFace_self {x : E} (hx : x ∈ C) : x ∈ C.principalConeFace x :=
  ⟨hx, 1, zero_le_one, by rw [one_smul, sub_self]; exact C.zero_mem⟩

/-- Every nonzero cone eigenvector with nonnegative eigenvalue is interior
under irreducibility. -/
theorem eigenvector_interior [Nontrivial E] (hpt : ConePointed C)
    (hint : (interior (C : Set E)).Nonempty) (T : E →ₗ[ℝ] E) (hT : MapsTo T C C)
    (hirr : ConeIrreducible C T) {x : E} (hx : x ∈ C) (hx0 : x ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) (he : T x = r • x) : x ∈ interior (C : Set E) := by
  have hinv : MapsTo T (C.principalConeFace x) (C.principalConeFace x) := by
    rintro y ⟨hy, t, ht, hty⟩
    refine ⟨hT hy, t*r, mul_nonneg ht hr, ?_⟩
    have h := hT hty
    rwa [map_sub, map_smul, he, smul_smul] at h
  have hfull := (hirr _ (C.principalConeFace_isFace x) hinv).resolve_left (fun hz =>
    hx0 (by simpa only [hz, Set.mem_singleton_iff] using C.principalConeFace_self hx))
  obtain ⟨u, hu⟩ := hint
  have huM : u ∈ C.principalConeFace x := hfull ▸ interior_subset hu
  obtain ⟨_, t, ht, htu⟩ := huM
  have htp : 0 < t := ht.lt_of_ne (by
    intro hz
    have hn : -u ∈ C := by simpa [← hz] using htu
    have hu0 := hpt u (interior_subset hu) hn
    exact C.zero_notMem_interior hpt (hu0 ▸ hu))
  have hh := C.interior_add_mem hu htu
  have he' : u + (t • x-u) = t • x := by abel
  rw [he'] at hh
  have h := C.interior_smul_pos hh (inv_pos.mpr htp)
  rwa [smul_smul, inv_mul_cancel₀ htp.ne', one_smul] at h

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- A pointed closed cone has a continuous functional strictly positive on all
nonzero elements of the cone. The construction separates each normalized ray
and uses a finite cover of the closed unit slice. -/
theorem exists_strictlyPositive_dual (hpt : ConePointed C) :
    ∃ f : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ f x) ∧ (∀ x ∈ C, x ≠ 0 → 0 < f x) := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let S := sphere (0 : E) 1 ∩ (C : Set E)
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right C.isClosed
  have h (x : S) : ∃ f : StrongDual ℝ E, (∀ y ∈ C, 0 ≤ f y) ∧ 0 < f x.val := by
    have hxC : x.val ∈ C := x.property.2
    have hx : x.val ≠ 0 := by
      intro hz
      have hh : x.val ∈ sphere (0 : E) 1 := x.property.1
      simp [hz] at hh
    have hn : -x.val ∉ C := fun h => hx (hpt x.val hxC h)
    obtain ⟨f, hf, hpos⟩ := C.hyperplane_separation_point hn
    refine ⟨f, hf, ?_⟩
    rw [map_neg] at hpos
    linarith only [hpos]
  choose f hf hp using h
  let U (x : S) : Set E := {z | 0 < f x z}
  have hU (x : S) : IsOpen (U x) := isOpen_lt continuous_const (f x).continuous
  have hcov : S ⊆ ⋃ x, U x := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hp ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover U hU hcov
  let g := ∑ i ∈ s, f i
  have hg (x : E) (hx : x ∈ C) : 0 ≤ g x := by
    simp only [g, sum_apply]
    exact Finset.sum_nonneg (fun i _ => hf i x hx)
  refine ⟨g, hg, fun x hx hx0 => ?_⟩
  let y := ‖x‖⁻¹ • x
  have hyS : y ∈ S := by
    exact ⟨by rw [mem_sphere, dist_zero_right, normalized_norm hx0],
      C.smul_mem hx (inv_nonneg.mpr (norm_nonneg _))⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hyS)
  obtain ⟨hiS, hyU⟩ := Set.mem_iUnion.mp hi
  have hypos : 0 < g y := by
    simp only [g, sum_apply]
    exact Finset.sum_pos' (fun j _ => hf j y hyS.2) ⟨i, hiS, hyU⟩
  change 0 < g (‖x‖⁻¹ • x) at hypos
  rw [map_smul, smul_eq_mul] at hypos
  exact pos_of_mul_pos_right hypos (inv_nonneg.mpr (norm_nonneg x))

/-- The strictly positive trace-one section of a closed pointed cone is compact. -/
theorem isCompact_base (f : StrongDual ℝ E) (hpos : ∀ x ∈ C, x ≠ 0 → 0 < f x)
    (hC₀ : ∃ x ∈ C, x ≠ 0) : IsCompact {x : E | x ∈ C ∧ f x = 1} := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let S := sphere (0 : E) 1 ∩ (C : Set E)
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right C.isClosed
  have hne : S.Nonempty := by
    obtain ⟨x, hx, hx0⟩ := hC₀
    exact ⟨‖x‖⁻¹ • x, ⟨by rw [mem_sphere, dist_zero_right, normalized_norm hx0],
      C.smul_mem hx (inv_nonneg.mpr (norm_nonneg _))⟩⟩
  obtain ⟨u, hu, hu_min⟩ := hS.exists_isMinOn hne f.continuous.continuousOn
  have hu0 : u ≠ 0 := by
    intro hz
    have hh : u ∈ sphere (0 : E) 1 := hu.1
    simp [hz] at hh
  let ε := f u
  have hε : 0 < ε := hpos u hu.2 hu0
  refine (isCompact_closedBall (0 : E) ε⁻¹).of_isClosed_subset
    (C.isClosed.inter (isClosed_eq f.continuous continuous_const)) ?_
  intro x hx
  have hx0 : x ≠ 0 := by
    intro hz
    have he := hx.2
    rw [hz, map_zero] at he
    exact zero_ne_one he
  have hy : ‖x‖⁻¹ • x ∈ S :=
    ⟨by rw [mem_sphere, dist_zero_right, normalized_norm hx0],
      C.smul_mem hx.1 (inv_nonneg.mpr (norm_nonneg x))⟩
  have hm := (isMinOn_iff.mp hu_min) _ hy
  change ε ≤ f (‖x‖⁻¹ • x) at hm
  rw [map_smul, smul_eq_mul, hx.2, mul_one] at hm
  rw [mem_closedBall, dist_zero_right]
  have h := (inv_le_inv₀ (inv_pos.mpr (norm_pos_iff.mpr hx0)) hε).mpr hm
  simpa only [inv_inv] using h

end FiniteDimensional
end ProperCone
