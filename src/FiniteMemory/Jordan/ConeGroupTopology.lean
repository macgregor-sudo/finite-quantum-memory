module

public import FiniteMemory.Jordan.ConeGroup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Connectedness of the determinant-one part of the cone identity component
follows from its retraction by positive scalar normalization. -/

@[expose] public section
noncomputable section

open FiniteMemory.Tools Module Set

namespace FiniteMemory.Tools

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem identityComponent_image_connected (K : Subgroup G) :
    IsConnected (((Subgroup.connectedComponentOfOne K).map K.subtype : Subgroup G) : Set G) :=
  isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

theorem connected_subgroup_le_component {K H : Subgroup G} (hc : IsConnected (K : Set G)) (h : K ≤ H) :
    K ≤ (Subgroup.connectedComponentOfOne H).map H.subtype := by
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hc
  let f (g : K) : H := ⟨g.val, h g.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  intro g hg
  exact ⟨f ⟨g,hg⟩, (isPreconnected_range hf).subset_connectedComponent ⟨1,rfl⟩ ⟨⟨g,hg⟩,rfl⟩, rfl⟩

end FiniteMemory.Tools

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

local instance : TopologicalSpace ((End ℝ E)ˣ) := endUnitTopology

local instance : IsTopologicalGroup ((End ℝ E)ˣ) :=
  isTopologicalGroup_induced (endUnitToContinuous (V := E))

abbrev coneIdentityComponent : Subgroup ((End ℝ E)ˣ) :=
  (Subgroup.connectedComponentOfOne J.openConeAutomorphisms).map
    J.openConeAutomorphisms.subtype

local notation "GL" => ((End ℝ E)ˣ)
local notation "C" => J.coneIdentityComponent
local notation "detU" => (fun g : GL => LinearMap.det (g : End ℝ E))

private theorem continuous_determinant : Continuous (detU : GL → ℝ) := by
  have hf : Continuous (endUnitToContinuous (V := E)) := continuous_induced_dom
  exact ContinuousLinearMap.continuous_det.comp (Units.continuous_val.comp hf)

private theorem coneIdentityComponent_isClosed : IsClosed (C : Set GL) :=
  J.openConeAutomorphisms_closed.isClosedMap_subtype_val _ isClosed_connectedComponent

theorem coneGroup_isClosed : IsClosed (J.coneGroup : Set GL) := by
  have hd : IsClosed (determinantOne E : Set GL) := by
    change IsClosed ({g : GL | g ∈ determinantOne E} : Set GL)
    simp_rw [mem_determinantOne]
    exact isClosed_eq (continuous_determinant (E := E)) continuous_const
  exact J.coneIdentityComponent_isClosed.inter hd

private theorem coneIdentityComponent_isConnected : IsConnected (C : Set GL) :=
  identityComponent_image_connected _

omit [FiniteDimensional ℝ E] in
private theorem determinant_ne_zero (g : GL) : detU g ≠ 0 :=
  (Units.map (LinearMap.det : End ℝ E →* ℝ) g).ne_zero

theorem determinant_pos_of_mem_coneIdentityComponent {g : GL} (hg : g ∈ C) : 0 < detU g := by
  by_contra! hn
  have h := J.coneIdentityComponent_isConnected.isPreconnected.image detU
    (continuous_determinant (E := E)).continuousOn
  have ha : detU g ∈ detU '' (C : Set GL) := ⟨g, hg, rfl⟩
  have hb : 1 ∈ detU '' (C : Set GL) :=
    ⟨1, J.coneIdentityComponent.one_mem, (LinearMap.det : End ℝ E →* ℝ).map_one⟩
  obtain ⟨k, _, hk⟩ := h.Icc_subset ha hb (show 0 ∈ Icc (detU g) 1 from ⟨hn, zero_le_one⟩)
  exact determinant_ne_zero k hk

private theorem exp_scalar_mem_coneIdentityComponent (a : ℝ) :
    expEndUnit (a • (1 : End ℝ E)) ∈ C := by
  have hL : J.product.product (a • J.unit) = a • (1 : End ℝ E) := by
    ext x
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, J.product.unit_left, one_apply_eq_self]
  obtain ⟨g, hg, hc⟩ := J.exp_multiplication_in_cone_identityComponent (a • J.unit)
  rw [hL] at hg
  exact ⟨g, hc, hg⟩

theorem coneGroup_isConnected [Nontrivial E] : IsConnected (J.coneGroup : Set GL) := by
  let d : ℝ := finrank ℝ E
  let a (g : GL) : ℝ := -(Real.log (detU g)) / d
  let normalize (g : GL) : GL := expEndUnit (a g • (1 : End ℝ E)) * g
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have ha : ContinuousOn a (C : Set GL) := by
    have hlog := Real.continuousOn_log.comp (continuous_determinant (E := E)).continuousOn
      (show MapsTo detU (C : Set GL) {0}ᶜ from fun g _ => determinant_ne_zero g)
    exact hlog.neg.div_const d
  have hcont : ContinuousOn normalize (C : Set GL) :=
    ((continuous_expEndUnit_smul (1 : End ℝ E)).comp_continuousOn ha).mul continuousOn_id
  have hdet (g : GL) (hg : g ∈ C) : detU (normalize g) = 1 := by
    have hp := J.determinant_pos_of_mem_coneIdentityComponent hg
    change LinearMap.det (↑(expEndUnit (a g • (1 : End ℝ E)) * g) : End ℝ E) = 1
    rw [Units.val_mul, map_mul, coe_expEndUnit, det_expEnd, map_smul, LinearMap.trace_one]
    change Real.exp (a g * d) * detU g = 1
    rw [show a g * d = -(Real.log (detU g)) by exact div_mul_cancel₀ _ hd,
      Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']
  have himage : normalize '' (C : Set GL) = (J.coneGroup : Set GL) := by
    ext g
    change g ∈ normalize '' (C : Set GL) ↔ g ∈ C ⊓ determinantOne E
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨J.coneIdentityComponent.mul_mem (J.exp_scalar_mem_coneIdentityComponent (a g)) hg,
        mem_determinantOne.mpr (hdet g hg)⟩
    · intro hg
      have h := mem_determinantOne.mp hg.2
      refine ⟨g, hg.1, ?_⟩
      simp [normalize, a, h]
  rw [← himage]
  exact J.coneIdentityComponent_isConnected.image normalize hcont

end FiniteMemory.Jordan.EuclideanJordanData
