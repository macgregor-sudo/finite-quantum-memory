module

public import FiniteMemory.Jordan.NativeCubic
public import FiniteMemory.Jordan.ConeGroupEquality

/-! The identity component of the Albert cubic norm stabilizer is the
determinant-one identity component of its cone automorphisms. -/

@[expose] public section
noncomputable section

open FiniteMemory.Tools Module Set

namespace FiniteMemory.Jordan.Native

local notation "E" => Glennie.Albert
local notation "GL" => ((End ℝ E)ˣ)
local notation "detU" => (fun g : GL => LinearMap.det (g : End ℝ E))

local instance : TopologicalSpace GL := endUnitTopology

local instance : IsTopologicalGroup GL := isTopologicalGroup_induced endUnitToContinuous

local instance : Nontrivial E := ⟨⟨data.unit, 0, isSimple.1⟩⟩

/-- The linear stabilizer of the cubic norm. -/
def cubicStabilizer : Subgroup GL where
  carrier := {g | ∀ x, cubicNorm (g.val x) = cubicNorm x}
  one_mem' := by intro x; rfl
  mul_mem' {g h} hg hh := fun x => (hg (h.val x)).trans (hh x)
  inv_mem' {g} hg := by
    intro x
    have h := hg (g⁻¹.val x)
    change cubicNorm ((g.val * g⁻¹.val) x) = _ at h
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq_self] at h
    exact h.symm

theorem cubicStabilizer_isClosed : IsClosed (cubicStabilizer : Set GL) := by
  have he : (cubicStabilizer : Set GL) = ⋂ x : E, {g : GL | cubicNorm (g.val x) = cubicNorm x} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [he]
  exact isClosed_iInter fun x => isClosed_eq
    (continuous_cubicNorm.comp (continuous_apply_endUnit x)) continuous_const

private theorem cubicNorm_jordanEquiv {g : GL}
    (he : g.val data.unit = data.unit)
    (hprod : ∀ x y, g.val (data.product.product x y) = data.product.product (g.val x) (g.val y))
    (x : E) : cubicNorm (g.val x) = cubicNorm x := by
  have ht (y : E) : data.trace (g.val y) = data.trace y :=
    data.trace_preserved_of_jordanEquiv (LinearMap.GeneralLinearGroup.toLinearEquiv g) hprod y
  have hp (y z : E) : data.traceForm (g.val y) (g.val z) = data.traceForm y z := by
    rw [EuclideanJordanData.traceForm, ← hprod, ht]
    rfl
  have ha : cubicAdjugate (g.val x) = g.val (cubicAdjugate x) := by
    simp only [cubicAdjugate, ht, hp, map_add, map_sub, map_smul, hprod, he]
  rw [cubicNorm_eq_trace, cubicNorm_eq_trace x, ha, hp]

private theorem determinant_one_of_positive_jordanEquiv {g : GL}
    (hprod : ∀ x y, g.val (data.product.product x y) = data.product.product (g.val x) (g.val y))
    (hpos : 0 < detU g) : detU g = 1 := by
  have h : g.val * g⁻¹.val = (1 : End ℝ E) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hd := congrArg (LinearMap.det : End ℝ E →* ℝ) h
  rw [map_mul, map_one, ← data.traceAdjoint_of_jordanEquiv hprod, data.det_traceAdjoint] at hd
  change detU g * detU g = 1 at hd
  nlinarith

theorem mem_cubicStabilizer_iff_mem_coneGroup {g : GL} (hg : g ∈ data.coneIdentityComponent) :
    g ∈ cubicStabilizer ↔ g ∈ data.coneGroup := by
  have hp := data.determinant_pos_of_mem_coneIdentityComponent hg
  obtain ⟨v, hv, rfl⟩ := hg
  obtain ⟨h, k, hk, he, hdecomp⟩ := data.orderUnit_normalization v.property
  have hprod := data.preserves_product_of_coneAutomorphism hk he
  have htr : LinearMap.trace ℝ E (data.product.product h) =
      (finrank ℝ E / (3 : ℝ)) * data.trace h := by
    change data.product.regularTrace h = _
    rw [data.regularTrace_eq_rank_scaled_trace isSimple, rank_eq_three]
    norm_num
  have hdet : detU v.val = Real.exp ((finrank ℝ E / (3 : ℝ)) * data.trace h) * detU k := by
    change LinearMap.det (v.val : End ℝ E) = _
    rw [hdecomp, Units.val_mul, map_mul, coe_expEndUnit, det_expEnd, htr]
  have hdetk : detU k = 1 := by
    apply determinant_one_of_positive_jordanEquiv hprod
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (hdet ▸ hp)
  have hfactor : (0 : ℝ) < finrank ℝ E / 3 := by
    exact div_pos (Nat.cast_pos.mpr Module.finrank_pos) (by norm_num)
  have hdet1 : detU v.val = 1 ↔ data.trace h = 0 := by
    rw [hdet, hdetk, mul_one, Real.exp_eq_one_iff]
    exact ⟨fun hh => (mul_eq_zero.mp hh).resolve_left hfactor.ne', fun hh => by rw [hh, mul_zero]⟩
  have hscale (x : E) : cubicNorm (v.val.val x) = Real.exp (data.trace h) * cubicNorm x := by
    rw [hdecomp, Units.val_mul, mul_apply_eq_comp, coe_expEndUnit,
      cubicNorm_eq_exp_trace_of_exp_multiplication, cubicNorm_jordanEquiv he hprod]
  have hnorm : v.val ∈ cubicStabilizer ↔ data.trace h = 0 := by
    constructor
    · intro hg
      have hh := hg data.unit
      change cubicNorm (v.val.val data.unit) = cubicNorm data.unit at hh
      rw [hscale, cubicNorm_unit, mul_one, Real.exp_eq_one_iff] at hh
      exact hh
    · intro hh x
      change cubicNorm (v.val.val x) = cubicNorm x
      rw [hscale, hh, Real.exp_zero, one_mul]
  exact hnorm.trans (hdet1.symm.trans (show detU v.val = 1 ↔ v.val ∈ data.coneGroup by
    constructor
    · intro hd
      exact ⟨⟨v, hv, rfl⟩,
        EuclideanJordanData.mem_determinantOne.mpr hd⟩
    · intro hd
      exact EuclideanJordanData.mem_determinantOne.mp hd.2))

theorem isConnected_identityComponent (K : Subgroup GL) :
    IsConnected (((Subgroup.connectedComponentOfOne K).map K.subtype : Subgroup GL) : Set GL) :=
  identityComponent_image_connected K

theorem connected_subgroup_le_identityComponent {K H : Subgroup GL}
    (hK : IsConnected (K : Set GL)) (hKH : K ≤ H) :
    K ≤ (Subgroup.connectedComponentOfOne H).map H.subtype :=
  connected_subgroup_le_component hK hKH

private theorem connected_cubic_subgroup_le_cone {K : Subgroup GL}
    (hK : IsConnected (K : Set GL)) (hKN : K ≤ cubicStabilizer) : K ≤ data.openConeAutomorphisms := by
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK
  have hmap (g : K) (x : E) (hx : x ∈ data.interiorCone) : g.val.val x ∈ data.interiorCone := by
    let T : Set K := {u | u.val.val x ∈ data.interiorCone}
    have hf : Continuous (fun u : K => u.val.val x) :=
      (continuous_apply_endUnit x).comp continuous_subtype_val
    have hn : cubicNorm x ≠ 0 := by
      have h : x ∈ data.cone ∩ {y | cubicNorm y ≠ 0} := cone_inter_nonzeroCubic ▸ hx
      exact h.2
    have hset : T = {u : K | u.val.val x ∈ data.cone} := by
      ext u
      change u.val.val x ∈ data.interiorCone ↔ u.val.val x ∈ data.cone
      rw [← cone_inter_nonzeroCubic]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      change cubicNorm (u.val.val x) ≠ 0
      rw [(hKN u.property) x]
      exact hn
    have hopen : IsOpen T := isOpen_interior.preimage hf
    have hclosed : IsClosed T := hset ▸ data.cone_closed.preimage hf
    have htop : T = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨1, hx⟩
    show g ∈ T
    rw [htop]
    exact Set.mem_univ _
  intro g hg x
  refine ⟨fun hx => ?_, hmap ⟨g, hg⟩ x⟩
  have hh := hmap ⟨g⁻¹, K.inv_mem hg⟩ (g.val x) hx
  change (g⁻¹.val * g.val) x ∈ data.interiorCone at hh
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self] at hh
  exact hh

/-- The concrete real Albert group, the identity component of the
cubic norm stabilizer. -/
def cubicStabilizerComponent : Subgroup GL :=
  (Subgroup.connectedComponentOfOne cubicStabilizer).map cubicStabilizer.subtype

theorem coneGroup_eq_cubicStabilizerComponent : data.coneGroup = cubicStabilizerComponent := by
  have hN : data.coneGroup ≤ cubicStabilizer :=
    fun _ hg => (mem_cubicStabilizer_iff_mem_coneGroup hg.1).mpr hg
  refine le_antisymm (connected_subgroup_le_identityComponent data.coneGroup_isConnected hN) ?_
  have hc := isConnected_identityComponent cubicStabilizer
  have hsub : cubicStabilizerComponent ≤ cubicStabilizer := by
    rintro _ ⟨g, _, rfl⟩
    exact g.property
  have hC := connected_subgroup_le_identityComponent hc (connected_cubic_subgroup_le_cone hc hsub)
  intro g hg
  exact (mem_cubicStabilizer_iff_mem_coneGroup (hC hg)).mp (hsub hg)

end FiniteMemory.Jordan.Native
