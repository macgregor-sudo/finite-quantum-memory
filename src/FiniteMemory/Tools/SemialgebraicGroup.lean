/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Tools.ZariskiLie
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.Lie.Exponential.Generation
public import TauCeti.Geometry.Lie.Functor

@[expose] public section

namespace FiniteMemory.Tools

open Filter MvPolynomial Set
open scoped Matrix.Norms.Operator Topology

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G]

/-- The entry vectors of the elements of a matrix subgroup form a semialgebraic set. -/
def IsSemialgebraicMatrixSubgroup (Γ : Subgroup (Matrix ι ι ℝ)ˣ) : Prop :=
  TauCeti.IsSemialgebraic ((fun g : (Matrix ι ι ℝ)ˣ => matrixEntries (g : Matrix ι ι ℝ)) ''
    (Γ : Set (Matrix ι ι ℝ)ˣ))

private theorem entries_eq_iff {r s : (Matrix ι ι ℝ)ˣ} :
    matrixEntries (r : Matrix ι ι ℝ) = matrixEntries (s : Matrix ι ι ℝ) ↔ r = s := by
  constructor
  · intro h
    apply Units.ext
    ext i j
    exact congrFun h (i, j)
  · rintro rfl
    rfl

omit [DecidableEq ι] in
private theorem analyticAt_eval_matrix {f : ℝ → Matrix ι ι ℝ} {t : ℝ}
    (hf : AnalyticAt ℝ f t) (p : MvPolynomial (ι × ι) ℝ) :
    AnalyticAt ℝ (fun u => eval (matrixEntries (f u)) p) t := by
  change AnalyticAt ℝ (fun u => aeval (matrixEntries (f u)) p) t
  apply AnalyticAt.aeval_mvPolynomial _ p
  rintro ⟨i, j⟩
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (L.toContinuousLinearMap.analyticAt (f t)).comp hf

private theorem exists_eval_mul_ne_zero (ρ : G →* (Matrix ι ι ℝ)ˣ)
    (hPath : ∀ x y : G, ∃ γ : ℝ → G, γ 0 = x ∧ γ 1 = y ∧
      ∀ t, AnalyticAt ℝ (fun u => (ρ (γ u) : Matrix ι ι ℝ)) t)
    (p q : MvPolynomial (ι × ι) ℝ)
    (hp : ∃ x, eval (matrixEntries (ρ x : Matrix ι ι ℝ)) p ≠ 0)
    (hq : ∃ y, eval (matrixEntries (ρ y : Matrix ι ι ℝ)) q ≠ 0) :
    ∃ g, eval (matrixEntries (ρ g : Matrix ι ι ℝ)) (p * q) ≠ 0 := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hq
  obtain ⟨γ, hγ₀, hγ₁, hγ⟩ := hPath x y
  by_contra! heq
  let ep (t : ℝ) := eval (matrixEntries (ρ (γ t) : Matrix ι ι ℝ)) p
  let eq (t : ℝ) := eval (matrixEntries (ρ (γ t) : Matrix ι ι ℝ)) q
  have hep' : ep 0 ≠ 0 := by simpa [ep, hγ₀] using hx
  have hcont : Continuous ep := continuous_iff_continuousAt.mpr fun t =>
    (analyticAt_eval_matrix (hγ t) p).continuousAt
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ep t ≠ 0 :=
    (isOpen_ne_fun hcont continuous_const).eventually_mem hep'
  have heqnear : eq =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    filter_upwards [hnear] with t ht
    have h := heq (γ t)
    rw [map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left ht
  have hAna : AnalyticOnNhd ℝ eq univ := fun t _ => analyticAt_eval_matrix (hγ t) q
  have hzero : eq = fun _ => (0 : ℝ) := hAna.eq_of_eventuallyEq analyticOnNhd_const heqnear
  exact hy (by simpa [eq, hγ₁] using congrFun hzero 1)

private theorem eventually_same_real_sign {X : Type*} [TopologicalSpace X] {g : X → ℝ} {x : X}
    (hg : ContinuousAt g x) (hx : g x ≠ 0) :
    ∀ᶠ y in 𝓝 x, SignType.sign (g y) = SignType.sign (g x) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · filter_upwards [hg.eventually_lt continuousAt_const hneg] with y hy
    rw [sign_eq_neg_one_iff.mpr hy, sign_eq_neg_one_iff.mpr hneg]
  · filter_upwards [continuousAt_const.eventually_lt hg hpos] with y hy
    rw [sign_eq_one_iff.mpr hy, sign_eq_one_iff.mpr hpos]

section IntrinsicTopology

variable [TopologicalSpace G] [IsTopologicalGroup G] [PreconnectedSpace G]

/-- Sign-cell argument for a preconnected matrix group whose elements are joined by analytic paths.
The Lie group instance of this criterion comes from generation by one-parameter subgroups. -/
theorem le_semialgebraicSubgroup_of_dense_analyticJoins (ρ : G →* (Matrix ι ι ℝ)ˣ)
    (hρ : Continuous ρ)
    (hPath : ∀ x y : G, ∃ γ : ℝ → G, γ 0 = x ∧ γ 1 = y ∧
      ∀ t, AnalyticAt ℝ (fun u => (ρ (γ u) : Matrix ι ι ℝ)) t)
    (Γ R : Subgroup (Matrix ι ι ℝ)ˣ) (hΓ : IsSemialgebraicMatrixSubgroup Γ)
    (hRΓ : R ≤ Γ) (hRG : R ≤ ρ.range)
    (hDense : (ρ.range : Set (Matrix ι ι ℝ)ˣ) ⊆ matrixZariskiClosure R) : ρ.range ≤ Γ := by
  classical
  obtain ⟨m, p, condition, hcond⟩ := hΓ.exists_eq_setOf_sign_eval
  have hsign (g : (Matrix ι ι ℝ)ˣ) : g ∈ Γ ↔
      condition (fun i => SignType.sign (eval (matrixEntries (g : Matrix ι ι ℝ)) (p i))) := by
    have h (r : (Matrix ι ι ℝ)ˣ) :
        (r ∈ Γ) → matrixEntries (r : Matrix ι ι ℝ) ∈
          (fun h : (Matrix ι ι ℝ)ˣ => matrixEntries (h : Matrix ι ι ℝ)) '' (Γ : Set _) :=
      fun hr => ⟨r, hr, rfl⟩
    constructor
    · intro hg
      have hmem := h g hg
      rwa [hcond] at hmem
    · intro hg
      have hmem : matrixEntries (g : Matrix ι ι ℝ) ∈
          (fun h : (Matrix ι ι ℝ)ˣ => matrixEntries (h : Matrix ι ι ℝ)) '' (Γ : Set _) := by
        rwa [hcond]
      rcases hmem with ⟨r, hr, heq⟩
      exact (entries_eq_iff.mp heq) ▸ hr
  let active : Finset (Fin m) := Finset.univ.filter fun i =>
    ∃ g, eval (matrixEntries (ρ g : Matrix ι ι ℝ)) (p i) ≠ 0
  have hactive (s : Finset (Fin m)) (hs : s ⊆ active) :
      ∃ g, eval (matrixEntries (ρ g : Matrix ι ι ℝ)) (∏ i ∈ s, p i) ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact exists_eval_mul_ne_zero ρ hPath _ _
        (Finset.mem_filter.mp (hs (Finset.mem_insert_self i s))).2
        (ih (fun j hj => hs (Finset.mem_insert_of_mem hj)))
  let P := ∏ i ∈ active, p i
  obtain ⟨g, hg⟩ := hactive active Finset.Subset.rfl
  have hγ : ∃ r ∈ R, eval (matrixEntries (r : Matrix ι ι ℝ)) P ≠ 0 := by
    by_contra! hz
    exact hg (hDense (show ρ g ∈ ρ.range from ⟨g, rfl⟩) P hz)
  obtain ⟨r, hr, hPr⟩ := hγ
  obtain ⟨γ, hγρ⟩ := hRG hr
  have hγ : ρ γ ∈ Γ := hγρ.symm ▸ hRΓ hr
  let E (i : Fin m) (x : G) := eval (matrixEntries (ρ x : Matrix ι ι ℝ)) (p i)
  have hsigns (i : Fin m) : ∀ᶠ x in 𝓝 γ, SignType.sign (E i x) = SignType.sign (E i γ) := by
    by_cases hi : i ∈ active
    · have hn : E i γ ≠ 0 := by
        intro hz
        apply hPr
        rw [← hγρ, show P = ∏ j ∈ active, p j by rfl, map_prod]
        exact Finset.prod_eq_zero hi hz
      have hv : Continuous (fun x : G => (ρ x : Matrix ι ι ℝ)) := Units.continuous_val.comp hρ
      have he : Continuous (fun x : G => matrixEntries (ρ x : Matrix ι ι ℝ)) :=
        continuous_pi fun ij => hv.matrix_elem ij.1 ij.2
      exact eventually_same_real_sign ((p i).continuous_eval.comp he).continuousAt hn
    · have hz : ∀ x, E i x = 0 := by
        by_contra! h
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Eventually.of_forall (fun x => by rw [hz x, hz γ])
  have hneigh : (Γ.comap ρ : Set G) ∈ 𝓝 γ := by
    filter_upwards [(Filter.eventually_all_finite (Set.finite_univ : (univ : Set (Fin m)).Finite)).2
      (fun i _ => hsigns i)] with x hx
    apply (hsign (ρ x)).mpr
    have he : (fun i => SignType.sign (E i x)) = fun i => SignType.sign (E i γ) :=
      funext fun i => hx i (Set.mem_univ _)
    rw [he]
    exact (hsign (ρ γ)).mp hγ
  let H := Γ.comap ρ
  have ho : IsOpen (H : Set G) := H.isOpen_of_mem_nhds hneigh
  have hc : IsClopen (H : Set G) := ⟨H.isClosed_of_isOpen ho, ho⟩
  have ht : (H : Set G) = Set.univ := hc.eq_univ ⟨1, H.one_mem⟩
  rintro _ ⟨x, rfl⟩
  show x ∈ (H : Set G)
  rw [ht]
  exact Set.mem_univ _

end IntrinsicTopology

section LieGroup

open Manifold TauCeti.Lie
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I ∞ G] [PreconnectedSpace G]

local instance : CompleteSpace (Matrix ι ι ℝ) := FiniteDimensional.completeSpace ℝ _

set_option backward.isDefEq.respectTransparency false in
/-- The standard units chart read using the real matrix operator norm. -/
noncomputable abbrev matrixUnitsChartedSpace : ChartedSpace (Matrix ι ι ℝ) (Matrix ι ι ℝ)ˣ :=
  @Units.instChartedSpace (Matrix ι ι ℝ) inferInstance inferInstance

attribute [local instance] matrixUnitsChartedSpace

set_option backward.isDefEq.respectTransparency false in
private theorem matrix_lieGroup_analyticJoins
    (ρ : ContMDiffMonoidMorphism I 𝓘(ℝ, Matrix ι ι ℝ) ∞ G (Matrix ι ι ℝ)ˣ) :
    ∀ x y : G, ∃ γ : ℝ → G, γ 0 = x ∧ γ 1 = y ∧
      ∀ t, AnalyticAt ℝ (fun u => (ρ (γ u) : Matrix ι ι ℝ)) t := by
  let : T2Space G := I.t2Space_of_lieGroup ∞
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let paths : Subgroup G :=
    { carrier := {x | ∃ γ : ℝ → G, γ 0 = 1 ∧ γ 1 = x ∧
        ∀ t, AnalyticAt ℝ (fun u => (ρ (γ u) : Matrix ι ι ℝ)) t}
      one_mem' := ⟨fun _ => 1, rfl, rfl, fun _ => analyticAt_const⟩
      mul_mem' := by
        rintro x y ⟨γ, hγ₀, hγ₁, hγ⟩ ⟨δ, hδ₀, hδ₁, hδ⟩
        refine ⟨fun t => γ t * δ t, by simp [hγ₀, hδ₀], by simp [hγ₁, hδ₁], fun t => ?_⟩
        simpa only [map_mul, Units.val_mul] using! (hγ t).mul (hδ t)
      inv_mem' := by
        rintro x ⟨γ, hγ₀, hγ₁, hγ⟩
        refine ⟨fun t : ℝ => x⁻¹ * γ (1 - t), by simp [hγ₁], by simp [hγ₀], fun t => ?_⟩
        have htime : AnalyticAt ℝ (fun u : ℝ => 1 - u) t := analyticAt_const.sub analyticAt_id
        have hf : AnalyticAt ℝ (fun _ : ℝ => (ρ x⁻¹ : Matrix ι ι ℝ)) t := analyticAt_const
        simpa only [map_mul, Units.val_mul, Function.comp_def] using!
          hf.mul ((hγ (1 - t)).comp htime) }
  have hexp (X : LeftInvariantDerivation I G) : lieExp X ∈ paths := by
    refine ⟨fun t : ℝ => lieExp (t • X), by simp, by simp, fun t => ?_⟩
    let Y := unitsLieAlgebraEquiv (R := Matrix ι ι ℝ) (lieMap ρ X)
    have he (s : ℝ) : (ρ (lieExp (s • X)) : Matrix ι ι ℝ) = NormedSpace.exp (s • Y) := by
      rw [map_lieExp, lieExp_eq_expUnit, TauCeti.expUnit_coe, map_smul, map_smul]
    simp only [he]
    have hscale : AnalyticAt ℝ (fun s : ℝ => s • Y) t := by
      exact ((1 : ℝ →L[ℝ] ℝ).smulRight Y).analyticAt t
    exact AnalyticAt.comp (f := fun s : ℝ => s • Y)
      (NormedSpace.exp_analytic (𝕂 := ℝ) (t • Y)) hscale
  have hpaths : paths = ⊤ := top_unique (by
    rw [← TauCeti.closure_range_lieExp_eq_top (I := I) (G := G)]
    exact (Subgroup.closure_le paths).mpr (Set.range_subset_iff.mpr hexp))
  intro x y
  have hxy' : x⁻¹ * y ∈ paths := by rw [hpaths]; exact Subgroup.mem_top _
  obtain ⟨γ, hγ₀, hγ₁, hγ⟩ := hxy'
  refine ⟨fun t => x * γ t, by simp [hγ₀], by simp [hγ₁], fun t => ?_⟩
  simpa only [map_mul, Units.val_mul] using!
    (analyticAt_const (v := (ρ x : Matrix ι ι ℝ))).mul (hγ t)

set_option backward.isDefEq.respectTransparency false in
/-- A semialgebraic matrix subgroup containing Zariski-dense elements of a connected
immersed Lie subgroup contains the entire immersed subgroup. The domain of `ρ` carries
the intrinsic Lie group topology, which need not be its image's subspace topology. -/
theorem le_semialgebraicSubgroup_of_dense_immersedLieGroup
    (ρ : ContMDiffMonoidMorphism I 𝓘(ℝ, Matrix ι ι ℝ) ∞ G (Matrix ι ι ℝ)ˣ)
    (Γ R : Subgroup (Matrix ι ι ℝ)ˣ) (hΓ : IsSemialgebraicMatrixSubgroup Γ)
    (hRΓ : R ≤ Γ) (hRG : R ≤ ρ.toMonoidHom.range)
    (hDense : (ρ.toMonoidHom.range : Set (Matrix ι ι ℝ)ˣ) ⊆ matrixZariskiClosure R) :
    ρ.toMonoidHom.range ≤ Γ := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact le_semialgebraicSubgroup_of_dense_analyticJoins ρ.toMonoidHom ρ.contMDiff_toFun.continuous
    (matrix_lieGroup_analyticJoins ρ) Γ R hΓ hRΓ hRG hDense

set_option backward.isDefEq.respectTransparency false in
/-- It suffices that one fixed nonzero power of every dense group element belongs to the
semialgebraic subgroup. The exponentials of the connected target have roots of that order. -/
theorem le_semialgebraicSubgroup_of_dense_powers
    (ρ : ContMDiffMonoidMorphism I 𝓘(ℝ, Matrix ι ι ℝ) ∞ G (Matrix ι ι ℝ)ˣ)
    (Γ R : Subgroup (Matrix ι ι ℝ)ˣ) (hΓ : IsSemialgebraicMatrixSubgroup Γ)
    (hRG : R ≤ ρ.toMonoidHom.range)
    (hDense : (ρ.toMonoidHom.range : Set (Matrix ι ι ℝ)ˣ) ⊆ matrixZariskiClosure R)
    {m : ℕ} (hm : m ≠ 0) (hp : ∀ g ∈ R, g ^ m ∈ Γ) : ρ.toMonoidHom.range ≤ Γ := by
  let : T2Space G := I.t2Space_of_lieGroup ∞
  let S := Γ ⊓ ρ.toMonoidHom.range
  have hpow (g : (Matrix ι ι ℝ)ˣ) (hg : g ∈ R) : g ^ m ∈ S :=
    ⟨hp g hg, ρ.toMonoidHom.range.pow_mem (hRG hg) m⟩
  let K := (matrixZariskiSubgroup S).comap ρ.toMonoidHom
  have hclosure : Subgroup.closure (Set.range (lieExp (I := I) (G := G))) ≤ K := by
    apply (Subgroup.closure_le K).mpr
    rintro _ ⟨X, rfl⟩
    let y := lieExp ((m : ℝ)⁻¹ • X)
    have hy : ρ y ∈ matrixZariskiClosure R := hDense ⟨y, rfl⟩
    have hz := pow_mem_matrixZariskiClosure (S := (S : Set (Matrix ι ι ℝ)ˣ)) hpow hy
    have he : (ρ y) ^ m = ρ (lieExp X) := by
      rw [← map_pow, lieExp_inv_natCast_smul_pow X hm]
    change ρ (lieExp X) ∈ matrixZariskiClosure (S : Set (Matrix ι ι ℝ)ˣ)
    rw [← he]
    exact hz
  rw [TauCeti.closure_range_lieExp_eq_top] at hclosure
  apply le_semialgebraicSubgroup_of_dense_immersedLieGroup ρ Γ S hΓ inf_le_left inf_le_right
  rintro _ ⟨g, rfl⟩
  exact hclosure (Subgroup.mem_top g)

end LieGroup

end FiniteMemory.Tools
