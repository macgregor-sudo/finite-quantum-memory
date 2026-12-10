module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import FiniteMemory.Core.Word

@[expose] public section

open scoped BigOperators Topology

namespace FiniteMemory.Noise

private theorem box_neighborhood {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (U : Set (ι → ℝ)) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ S : Finset (ι → ℝ), (↑S : Set (ι → ℝ)) ⊆ U ∧
      x ∈ interior (convexHull ℝ (↑S : Set (ι → ℝ))) := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let v (b : ι → Bool) (i : ι) : ℝ := if b i then x i + r else x i - r
  let S : Finset (ι → ℝ) := Finset.univ.image v
  have hS : (↑S : Set (ι → ℝ)) = Set.pi Set.univ (fun i => {x i - r, x i + r}) := by
    ext y
    change y ∈ S ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, _, rfl⟩ i _
      cases hb : b i <;> simp [v, hb]
    · intro hy
      let b : ι → Bool := fun i => decide (y i = x i + r)
      refine ⟨b, Finset.mem_univ _, funext fun i => ?_⟩
      have h := hy i (Set.mem_univ i)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      by_cases he : y i = x i + r
      · simp [v, b, he]
      · simp only [v, b, decide_eq_true_eq]
        split
        · contradiction
        · exact (h.resolve_right he).symm
  have hbox : convexHull ℝ (↑S : Set (ι → ℝ)) =
      Set.pi Set.univ (fun i => Set.Icc (x i - r) (x i + r)) := by
    rw [hS, convexHull_pi]
    congr 1
    funext i
    rw [convexHull_pair, segment_eq_Icc (by linarith)]
  refine ⟨S, ?_, ?_⟩
  · intro y hy
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    have hc : y ∈ Set.pi Set.univ (fun i => Set.Icc (x i - r) (x i + r)) :=
      hbox ▸ subset_convexHull ℝ (↑S : Set (ι → ℝ)) hy
    intro i
    have hi := hc i (Set.mem_univ i)
    change ‖y i - x i‖ < ε
    rw [Real.norm_eq_abs, abs_lt]
    have ht : r < ε := by dsimp [r]; linarith
    constructor <;> linarith [hi.1, hi.2]
  · apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Metric.ball_mem_nhds x hr)
    intro y hy
    rw [hbox]
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr] at hy
    intro i _
    have hi := hy i
    change ‖y i - x i‖ < r at hi
    rw [Real.norm_eq_abs, abs_lt] at hi
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- Every compact set has a finite hull cover by vertices in any open neighborhood. -/
theorem compact_subset_finite_hull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (K U : Set V) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ S : Finset V, (↑S : Set V) ⊆ U ∧ K ⊆ convexHull ℝ (↑S : Set V) := by
  classical
  let e := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  have hloc (x : K) : ∃ S : Finset V, (↑S : Set V) ⊆ U ∧
      (x : V) ∈ interior (convexHull ℝ (↑S : Set V)) := by
    obtain ⟨Q, hQU, hQx⟩ := box_neighborhood (e x) (e.symm ⁻¹' U)
      (hU.preimage e.symm.continuous) (by simpa using hKU x.property)
    let S := Q.image e.symm
    have hS : (↑S : Set V) = e.symm '' (↑Q : Set _) := by simp [S]
    refine ⟨S, ?_, ?_⟩
    · rw [hS]
      rintro _ ⟨y, hy, rfl⟩
      exact hQU hy
    · have hHull : e.symm '' convexHull ℝ (↑Q : Set _) =
          convexHull ℝ (e.symm '' (↑Q : Set _)) :=
        e.symm.toLinearEquiv.toLinearMap.image_convexHull _
      have hInt : e.symm '' interior (convexHull ℝ (↑Q : Set _)) =
          interior (e.symm '' convexHull ℝ (↑Q : Set _)) :=
        e.symm.toHomeomorph.image_interior _
      rw [hS, ← hHull, ← hInt]
      exact ⟨e x, hQx, e.symm_apply_apply x⟩
  choose S hSU hSx using hloc
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : K => interior (convexHull ℝ (↑(S x) : Set V)))
    (fun _ => isOpen_interior) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hSx ⟨x, hx⟩⟩)
  let T := F.biUnion S
  refine ⟨T, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hy
    exact hSU x hx
  · intro y hy
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (hF hy)
    exact convexHull_mono (fun z hz => Finset.mem_biUnion.mpr ⟨x, hx, hz⟩)
      (interior_subset hy)


section Invariant

variable {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype A]

/-- Affine retraction onto the trace-one hyperplane when τ(e)=1. -/
def traceOneRetraction (τ : V →L[ℝ] ℝ) (e : V) : V →ᵃ[ℝ] V :=
  AffineMap.mk' (fun x => x + (1 - τ x) • e)
      (LinearMap.id - τ.toLinearMap.smulRight e) 0 (by
    intro x
    change x + (1 - τ x) • e = (x - 0 - τ (x - 0) • e) + (0 + (1 - τ 0) • e)
    simp only [sub_zero, map_zero, zero_add, one_smul]
    module)

/-- Normalize one letter action by its output trace. -/
noncomputable def normalizedLetter (τ : V →L[ℝ] ℝ) (H : A → V →L[ℝ] V) (a : A) (x : V) : V :=
  (τ (H a x))⁻¹ • H a x

omit [FiniteDimensional ℝ V] [Fintype A] in
private theorem trace_normalizedLetter (τ : V →L[ℝ] ℝ) (H : A → V →L[ℝ] V)
    (a : A) (x : V) (hx : 0 < τ (H a x)) :
    τ (normalizedLetter τ H a x) = 1 := by
  rw [normalizedLetter, map_smul, smul_eq_mul, inv_mul_cancel₀ hx.ne']

/-- Compact trace-one starts and a common open good region after two letters
give a finite normalized invariant hull. Every letter acts on its generators
with positive output trace. -/
theorem exists_twoStepInvariantHull (τ : V →L[ℝ] ℝ) (H : A → V →L[ℝ] V)
    (e : V) (he : τ e = 1) (K U : Set V) (hK : IsCompact K) (hU : IsOpen U)
    (hKtrace : ∀ x ∈ K, τ x = 1)
    (hUnorm : ∀ x ∈ U, 0 < τ x → (τ x)⁻¹ • x ∈ K)
    (hOne : ∀ x ∈ K, ∀ a, 0 < τ (H a x))
    (hTwo : ∀ x ∈ K, ∀ a b, H b (H a x) ∈ U ∧ 0 < τ (H b (H a x))) :
    ∃ S : Finset V, K ⊆ convexHull ℝ (↑S : Set V) ∧
      ∀ x ∈ S, τ x = 1 ∧ ∀ a, 0 < τ (H a x) ∧
        normalizedLetter τ H a x ∈ convexHull ℝ (↑S : Set V) := by
  classical
  let W : Set V := (⋂ a : A, {x | 0 < τ (H a x)}) ∩
    ⋂ a : A, ⋂ b : A, {x | H b (H a x) ∈ U ∧ 0 < τ (H b (H a x))}
  have hW : IsOpen W := by
    apply IsOpen.inter
    · apply isOpen_iInter_of_finite
      intro a
      exact isOpen_lt continuous_const (τ.continuous.comp (H a).continuous)
    · apply isOpen_iInter_of_finite
      intro a
      apply isOpen_iInter_of_finite
      intro b
      exact (hU.preimage ((H b).continuous.comp (H a).continuous)).inter
        (isOpen_lt continuous_const (τ.continuous.comp ((H b).continuous.comp (H a).continuous)))
  have hKW : K ⊆ W := by
    intro x hx
    exact ⟨Set.mem_iInter.mpr (hOne x hx), Set.mem_iInter.mpr fun a =>
      Set.mem_iInter.mpr fun b => hTwo x hx a b⟩
  let F := traceOneRetraction τ e
  have hF : Continuous F := by
    change Continuous (fun x => x + (1 - τ x) • e)
    fun_prop
  have hFtrace (x : V) : τ (F x) = 1 := by
    change τ (x + (1 - τ x) • e) = _
    rw [map_add, map_smul, smul_eq_mul, he, mul_one]
    ring
  have hFident (x : V) (hx : x ∈ K) : F x = x := by
    change x + (1 - τ x) • e = _
    rw [hKtrace x hx, sub_self, zero_smul, add_zero]
  obtain ⟨Q, hQW, hKQ⟩ := compact_subset_finite_hull K (F ⁻¹' W) hK (hW.preimage hF)
    (fun x hx => by change F x ∈ W; rw [hFident x hx]; exact hKW hx)
  let Q' := Q.image F
  have hQ' (x : V) (hx : x ∈ Q') : τ x = 1 ∧ x ∈ W := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hFtrace y, hQW hy⟩
  have hKQ' : K ⊆ convexHull ℝ (↑Q' : Set V) := by
    intro x hx
    rw [show (↑Q' : Set V) = F '' (↑Q : Set V) by simp [Q'], ← F.image_convexHull]
    exact ⟨x, hKQ hx, hFident x hx⟩
  let S := Q' ∪ Finset.univ.biUnion (fun a : A => Q'.image (normalizedLetter τ H a))
  have hQS : (↑Q' : Set V) ⊆ (↑S : Set V) := by
    intro x hx
    exact Finset.mem_union_left _ hx
  have hKS : K ⊆ convexHull ℝ (↑S : Set V) :=
    hKQ'.trans (convexHull_mono hQS)
  refine ⟨S, hKS, ?_⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hq | hi
  · obtain ⟨ht, hw⟩ := hQ' x hq
    refine ⟨ht, fun a => ⟨Set.mem_iInter.mp hw.1 a, subset_convexHull ℝ _ ?_⟩⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hq⟩)
  · obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, hw⟩ := hQ' y hy
    have h1 : 0 < τ (H a y) := Set.mem_iInter.mp hw.1 a
    refine ⟨trace_normalizedLetter τ H a y h1, fun b => ?_⟩
    have h2 : H b (H a y) ∈ U ∧ 0 < τ (H b (H a y)) := Set.mem_iInter.mp (Set.mem_iInter.mp hw.2 a) b
    refine ⟨?_, hKS ?_⟩
    · rw [normalizedLetter, map_smul, map_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr h1) h2.2
    · have hh : normalizedLetter τ H b (normalizedLetter τ H a y) =
          (τ (H b (H a y)))⁻¹ • H b (H a y) := by
        simp only [normalizedLetter, map_smul, smul_eq_mul, smul_smul]
        congr 1
        field_simp [h1.ne', h2.2.ne']
      rw [hh]
      exact hUnorm _ h2.1 h2.2

end Invariant

end FiniteMemory.Noise
