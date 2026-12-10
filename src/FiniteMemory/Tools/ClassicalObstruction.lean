/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Tools.ClassicalCone
public import FiniteMemory.Tools.ZariskiGroup
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.Topology.Connected.Clopen
public import TauCeti.Geometry.Toric.Algebraic.Ray.Generation

@[expose] public section

namespace FiniteMemory.Tools

open TauCeti.Toric
open scoped NNReal

universe v

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single real basis diagonalizes every member of the family. -/
def SimultaneouslyDiagonalizable (S : Set (Module.End ℝ V)ˣ) : Prop :=
  ∃ (κ : Type v) (b : Module.Basis κ ℝ V), ∀ g ∈ S, ∀ i, ∃ c : ℝ,
    (g : Module.End ℝ V) (b i) = c • b i

omit [FiniteDimensional ℝ V] in
/-- Maps diagonal in one real basis commute pairwise. -/
theorem commute_of_simultaneouslyDiagonalizable {S : Set (Module.End ℝ V)ˣ}
    (hS : SimultaneouslyDiagonalizable S) {g k : (Module.End ℝ V)ˣ}
    (hg : g ∈ S) (hk : k ∈ S) : g * k = k * g := by
  obtain ⟨κ, b, h⟩ := hS
  apply Units.ext
  apply b.ext
  intro i
  obtain ⟨a, ha⟩ := h g hg i
  obtain ⟨c, hc⟩ := h k hk i
  change (g : Module.End ℝ V) ((k : Module.End ℝ V) (b i)) =
    (k : Module.End ℝ V) ((g : Module.End ℝ V) (b i))
  rw [hc, ha, map_smul, map_smul, ha, hc, smul_smul, smul_smul, mul_comm c a]

omit [FiniteDimensional ℝ V] in
private theorem unit_apply_ne_zero {x : V} (hx : x ≠ 0) (g : (Module.End ℝ V)ˣ) :
    (g : Module.End ℝ V) x ≠ 0 := by
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv g
  change e x ≠ 0
  simpa using e.injective.ne hx

omit [FiniteDimensional ℝ V] in
private theorem exists_map_ray {C : PointedCone ℝ V} (r : ToricRay C)
    (g : (Module.End ℝ V)ˣ) (hg : C.map (g : Module.End ℝ V) = C) :
    ∃ s : ToricRay C, s.toPointedCone = r.toPointedCone.map (g : Module.End ℝ V) := by
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv g
  have he : (e : V →ₗ[ℝ] V) = (g : Module.End ℝ V) := rfl
  let D := r.toPointedCone.map (g : Module.End ℝ V)
  have hFace : D.IsFaceOf C := by
    have h := r.1.isFaceOf.map_equiv e
    rwa [he, hg] at h
  have hDim : Module.finrank ℝ (Submodule.span ℝ (D : Set V)) = 1 := by
    change Module.finrank ℝ (Submodule.span ℝ ((g : Module.End ℝ V) '' (r : Set V))) = 1
    rw [← Submodule.map_span, ← he, LinearEquiv.finrank_map_eq, r.finrank_span]
  exact ⟨⟨⟨D, hFace⟩, hDim⟩, rfl⟩

omit [FiniteDimensional ℝ V] in
private theorem ray_span_injective {C : PointedCone ℝ V} (hC : (C : ConvexCone ℝ V).Salient) :
    Function.Injective (fun r : ToricRay C => Submodule.span ℝ (r : Set V)) := by
  intro r s h
  obtain ⟨x, hxr, hx⟩ := r.exists_mem_ne_zero
  obtain ⟨y, hys, hy⟩ := s.exists_mem_ne_zero
  have hysSpan := Submodule.subset_span (R := ℝ) hys
  have hs : Submodule.span ℝ (s : Set V) = ℝ ∙ y :=
    eq_span_singleton_of_mem_of_finrank_eq_one s.finrank_span hysSpan hy
  have hxsSpan : x ∈ ℝ ∙ y := h.trans hs ▸ Submodule.subset_span hxr
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxsSpan
  have hxs : x ∈ s := by
    by_cases hc0 : 0 ≤ c
    · exact hc ▸ s.toPointedCone.smul_mem hc0 hys
    · have hneg : -x ∈ s := by
        rw [← hc, ← neg_smul]
        exact s.toPointedCone.smul_mem (by linarith) hys
      exact False.elim (hC x (r.1.isFaceOf.le hxr) hx (s.1.isFaceOf.le hneg))
  apply ToricRay.toPointedCone_injective
  rw [r.eq_hull_singleton (hC.anti r.1.isFaceOf.le) hxr hx,
    s.eq_hull_singleton (hC.anti s.1.isFaceOf.le) hxs hx]

private theorem continuous_unit_apply {G : Type*} [TopologicalSpace G]
    (ρ : G → (Module.End ℝ V)ˣ) (hρ : @Continuous G _ _ (endUnitTopology (V := V)) ρ) (x : V) :
    Continuous (fun g : G => (ρ g : Module.End ℝ V) x) := by
  let : TopologicalSpace (Module.End ℝ V)ˣ := endUnitTopology
  exact (continuous_apply_endUnit x).comp hρ

private theorem fixed_initial_line {G κ : Type*} [Group G] [TopologicalSpace G] [PreconnectedSpace G]
    [Fintype κ] (ρ : G →* (Module.End ℝ V)ˣ)
    (hρ : @Continuous G _ _ (endUnitTopology (V := V)) ρ)
    (W : κ → Submodule ℝ V) (hDim : ∀ i, Module.finrank ℝ (W i) = 1)
    (hInj : Function.Injective W) {i : κ} {x : V} (hx : x ≠ 0) (hxi : x ∈ W i)
    (hOrb : ∀ g : G, ∃ j, (ρ g : Module.End ℝ V) x ∈ W j) :
    ∀ g : G, (ρ g : Module.End ℝ V) x ∈ W i := by
  classical
  let F (j : κ) : Set G := {g | (ρ g : Module.End ℝ V) x ∈ W j}
  have hClosed (j : κ) : IsClosed (F j) :=
    (W j).isClosed_of_finiteDimensional.preimage (continuous_unit_apply ρ hρ x)
  have hDisj {j k : κ} (g : G) (hj : g ∈ F j) (hk : g ∈ F k) : j = k := by
    have hn := unit_apply_ne_zero hx (ρ g)
    exact hInj ((eq_span_singleton_of_mem_of_finrank_eq_one (hDim j) hj hn).trans
      (eq_span_singleton_of_mem_of_finrank_eq_one (hDim k) hk hn).symm)
  have hCompl : (F i)ᶜ = ⋃ j : {j : κ // j ≠ i}, F j.val := by
    ext g
    constructor
    · intro hg
      obtain ⟨j, hj⟩ := hOrb g
      exact Set.mem_iUnion.mpr ⟨⟨j, fun h => hg (h ▸ hj)⟩, hj⟩
    · intro hg hgi
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
      exact j.property (hDisj g hj hgi)
  have hOpen : IsOpen (F i) := isClosed_compl_iff.mp (by
    rw [hCompl]
    exact isClosed_iUnion_of_finite (fun j => hClosed j.val))
  have h1 : (1 : G) ∈ F i := by simpa [F] using hxi
  have hAll : F i = Set.univ := (show IsClopen (F i) from ⟨hClosed i, hOpen⟩).eq_univ ⟨1, h1⟩
  intro g
  show g ∈ F i
  rw [hAll]
  exact Set.mem_univ _

/-- A connected group in the relative Zariski closure of automorphisms of a
finitely generated spanning salient cone has a common real eigenbasis. -/
theorem simultaneouslyDiagonalizable_of_dense_preserves_cone {G : Type*} [Group G]
    [TopologicalSpace G] [PreconnectedSpace G] (ρ : G →* (Module.End ℝ V)ˣ)
    (hρ : @Continuous G _ _ (endUnitTopology (V := V)) ρ)
    (b : Module.Basis ι ℝ V) (R : Set (Module.End ℝ V)ˣ)
    (hDense : (ρ.range : Set (Module.End ℝ V)ˣ) ⊆ relativeZariskiClosure b R)
    (C : PointedCone ℝ V) (hFG : C.FG) (hSal : (C : ConvexCone ℝ V).Salient)
    (hSpan : Submodule.span ℝ (C : Set V) = ⊤)
    (hR : ∀ g ∈ R, C.map (g : Module.End ℝ V) = C) :
    SimultaneouslyDiagonalizable (ρ.range : Set (Module.End ℝ V)ˣ) := by
  classical
  let : Finite (ToricRay C) := ToricRay.finite_of_fg hFG
  let : Fintype (ToricRay C) := Fintype.ofFinite _
  let W (r : ToricRay C) := Submodule.span ℝ (r : Set V)
  choose y hy hy0 using fun r : ToricRay C => r.exists_mem_ne_zero
  have hW (r : ToricRay C) : W r = ℝ ∙ y r :=
    eq_span_singleton_of_mem_of_finrank_eq_one r.finrank_span
      (Submodule.subset_span (hy r)) (hy0 r)
  have hOrb (r : ToricRay C) (g : G) : ∃ s : ToricRay C, (ρ g : Module.End ℝ V) (y r) ∈ W s := by
    refine exists_mem_submodule_of_mem_relativeZariskiClosure b (y r) W ?_
      (hDense (show ρ g ∈ ρ.range from ⟨g, rfl⟩))
    intro T hT
    obtain ⟨s, hs⟩ := exists_map_ray r T (hR T hT)
    refine ⟨s, Submodule.subset_span ?_⟩
    show (T : Module.End ℝ V) (y r) ∈ s.toPointedCone
    rw [hs]
    exact PointedCone.mem_map.mpr ⟨y r, hy r, rfl⟩
  have hFixed (r : ToricRay C) (g : G) : (ρ g : Module.End ℝ V) (y r) ∈ W r :=
    fixed_initial_line ρ hρ W ToricRay.finrank_span (ray_span_injective hSal)
      (hy0 r) (Submodule.subset_span (hy r)) (hOrb r) g
  let S := Submodule.span ℝ (Set.range y)
  have hCS : C ≤ S.restrictScalars ℝ≥0 := by
    apply (ToricRay.iSup_toPointedCone hFG hSal).ge.trans
    apply iSup_le
    intro r x hx
    have hxW : x ∈ W r := Submodule.subset_span hx
    rw [hW] at hxW
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self r)) hxW
  have hS : S = ⊤ := top_unique (by
    rw [← hSpan]
    exact Submodule.span_le.mpr hCS)
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent ℝ (Set.range y)
  have hSet : Set.range ((↑) : s → V) = s := by ext x; simp
  have hB : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : s → V)) := by
    rw [hSet, hsp]
    exact hS.ge
  let B := Module.Basis.mk hli hB
  refine ⟨s, B, ?_⟩
  rintro g ⟨q, rfl⟩ i
  obtain ⟨r, hr⟩ := hs i.property
  have hBi : B i = y r := (Module.Basis.mk_apply ..).trans hr.symm
  rw [hBi]
  have h := hFixed r q
  rw [hW] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  exact ⟨c, hc.symm⟩

end FiniteMemory.Tools

namespace FiniteMemory.ClassicalRealization

open FiniteMemory.Tools

variable {A : Type*} {p : WordLaw A} {V ι G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
  [PreconnectedSpace G]

/-- For a minimal quasi-realization whose units in the represented connected group are
Zariski dense there, no nonnegative realization exists when that group has no simultaneous real
diagonalization. The readout is any nonnegative row vector, and no normalization is needed. -/
theorem no_classical_realization_of_dense_wordUnits (L : LinearModel p V) (hL : L.Minimal)
    (ρ : G →* (Module.End ℝ V)ˣ) (hρ : @Continuous G _ _ (endUnitTopology (V := V)) ρ)
    (b : Module.Basis ι ℝ V) (hDense : L.DenseWordUnitsIn b ρ.range)
    (hDiag : ¬ SimultaneouslyDiagonalizable (ρ.range : Set (Module.End ℝ V)ˣ)) :
    ∀ n : ℕ, ¬ Nonempty (ClassicalRealization p n) := by
  rintro n ⟨C⟩
  obtain ⟨K, hFG, _, hSal, hSpan, hK⟩ := C.exists_invariant_finitelyGenerated_cone L hL
  exact hDiag (simultaneouslyDiagonalizable_of_dense_preserves_cone ρ hρ b
    (L.wordUnits ⊓ ρ.range : Subgroup _) hDense K hFG hSal hSpan (fun g hg => hK g hg.1))

end FiniteMemory.ClassicalRealization
