module

public import FiniteMemory.Amplitudes.ConeStabilizer
public import FiniteMemory.Jordan.ConeGroupEquality
public import FiniteMemory.Tools.Vandermonde

@[expose] public section
noncomputable section
open AlbertSequential FiniteMemory.Tools Module
open scoped Matrix.Norms.Operator Topology
attribute [local instance 100] LieRing.ofAssociativeRing
namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] (J : EuclideanJordanData E)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : TopologicalSpace ((End ℝ E)ˣ) := endUnitTopology
local instance : IsTopologicalGroup ((End ℝ E)ˣ) := isTopologicalGroup_induced (endUnitToContinuous (V := E))

/-- The group `G` (the identity component of the determinant-one cone automorphisms) is joined
by products of real analytic
one-parameter subgroups in any chosen matrix basis. -/
theorem coneGroup_analyticJoins (hJ : J.IsSimple) (b : Basis ι ℝ E) :
    ∀ x y : J.coneGroup, ∃ γ : ℝ → J.coneGroup, γ 0 = x ∧ γ 1 = y ∧
      ∀ t, AnalyticAt ℝ (fun u => ((matrixUnit b (γ u).val).val)) t := by
  let ρ := (matrixUnit b).comp J.coneGroup.subtype
  let paths : Subgroup J.coneGroup :=
    { carrier := {x | ∃ γ : ℝ → J.coneGroup, γ 0 = 1 ∧ γ 1 = x ∧
        ∀ t, AnalyticAt ℝ (fun u => (ρ (γ u)).val) t}
      one_mem' := ⟨fun _ => 1, rfl, rfl, fun _ => analyticAt_const⟩
      mul_mem' := by
        rintro x y ⟨f,hf₀,hf₁,hf⟩ ⟨g,hg₀,hg₁,hg⟩
        exact ⟨fun t => f t * g t, by simp [hf₀,hg₀], by simp [hf₁,hg₁], fun t => by
          simpa only [map_mul, Units.val_mul] using! (hf t).mul (hg t)⟩
      inv_mem' := by
        rintro x ⟨f,h₀,h₁,h⟩
        refine ⟨fun t => x⁻¹ * f (1-t), by simp [h₁], by simp [h₀], fun t => ?_⟩
        have ht : AnalyticAt ℝ (fun u : ℝ => 1-u) t := analyticAt_const.sub analyticAt_id
        have hc : AnalyticAt ℝ (fun _ : ℝ => (ρ x⁻¹).val) t := analyticAt_const
        simpa only [map_mul, Units.val_mul, Function.comp_def] using! hc.mul ((h _).comp ht) }
  have hle : J.expGeneratedGroup ≤ paths.map J.coneGroup.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro g ⟨Z,hZ,rfl⟩
    let f (t : ℝ) : J.coneGroup := ⟨expEndUnit (t • Z), J.exp_reducedStructureLie_mem_coneGroup hJ
      (J.reducedStructureLie.smul_mem t hZ)⟩
    refine ⟨f 1, ⟨f, by apply Subtype.ext; simp [f], rfl, fun t => ?_⟩, by simp [f]⟩
    let Y := LinearMap.toMatrixAlgEquiv b Z
    have he (t : ℝ) : (ρ (f t)).val = NormedSpace.exp (t • Y) := by
      change (matrixUnit b (expEndUnit (t • Z))).val = _
      rw [matrixUnit_expEndUnit, coe_expMatrixUnit, map_smul]
    simp only [he]
    have ht : AnalyticAt ℝ (fun t : ℝ => t • Y) t := ((1 : ℝ →L[ℝ] ℝ).smulRight Y).analyticAt t
    exact AnalyticAt.comp (f := fun u : ℝ => u • Y) (NormedSpace.exp_analytic (𝕂 := ℝ) (t • Y)) ht
  rw [J.expGeneratedGroup_eq_coneGroup hJ] at hle
  intro x y
  obtain ⟨g,hg,he⟩ := hle (x⁻¹*y).property
  have hxy : g = x⁻¹*y := Subtype.ext he
  obtain ⟨f,h₀,h₁,h⟩ := hg
  refine ⟨fun t => x * f t, by simp [h₀], by simp [h₁,hxy], fun t => ?_⟩
  change AnalyticAt ℝ (fun u => (ρ (x * f u)).val) t
  simpa only [map_mul, Units.val_mul] using! (analyticAt_const (v := (ρ x).val)).mul (h t)

/-- Zariski density of a subgroup in the concrete group `G` suffices to extend membership
in any semialgebraic matrix subgroup. -/
theorem coneGroup_le_semialgebraic_of_dense (hJ : J.IsSimple) (b : Basis ι ℝ E)
    (Γ : Subgroup (Matrix ι ι ℝ)ˣ) (hΓ : IsSemialgebraicMatrixSubgroup Γ)
    (R : Subgroup (End ℝ E)ˣ) (hR : R ≤ J.coneGroup) (hRΓ : ∀ g ∈ R, matrixUnit b g ∈ Γ)
    (hd : (J.coneGroup : Set (End ℝ E)ˣ) ⊆ relativeZariskiClosure b R) :
    ∀ g ∈ J.coneGroup, matrixUnit b g ∈ Γ := by
  let ρ := (matrixUnit b).comp J.coneGroup.subtype
  let : ConnectedSpace J.coneGroup := isConnected_iff_connectedSpace.mp J.coneGroup_isConnected
  have hρ : Continuous ρ := (continuous_matrixUnit b).comp continuous_subtype_val
  have h := le_semialgebraicSubgroup_of_dense_analyticJoins ρ hρ (J.coneGroup_analyticJoins hJ b)
    Γ (R.map (matrixUnit b)) hΓ (by rintro _ ⟨g,hg,rfl⟩; exact hRΓ _ hg)
    (by rintro _ ⟨g,hg,rfl⟩; exact ⟨⟨g,hR hg⟩,rfl⟩)
    (by rintro _ ⟨g,rfl⟩; exact hd g.property)
  exact fun g hg => h ⟨⟨g,hg⟩,rfl⟩

end FiniteMemory.Jordan.EuclideanJordanData
