module

public import FiniteMemory.Jordan.SpinFamilyGeometry
public import FiniteMemory.Jordan.ConeGroupTopology
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! The group `G` of the spin-factor cone is the identity component of the
special orthogonal group of the form of signature `(1,m)`. -/

@[expose] public section
noncomputable section

open Module Set FiniteMemory.Tools FiniteMemory.Jordan
open scoped InnerProductSpace Topology

namespace AlbertSequential.SpinFactorCoordinates

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {J : EuclideanJordanData E} (S : SpinFactorCoordinates J.product W)

local notation "GL" => (End ℝ E)ˣ
local instance : TopologicalSpace GL := endUnitTopology
local instance : IsTopologicalGroup GL := isTopologicalGroup_induced endUnitToContinuous

/-- The time direction is positive, and its orthogonal space has minus the
original Euclidean inner product. -/
def lorentzForm : LinearMap.BilinForm ℝ E :=
  let t := (LinearMap.fst ℝ ℝ W).comp S.coordinates.toLinearMap
  let u := (LinearMap.snd ℝ ℝ W).comp S.coordinates.toLinearMap
  LinearMap.BilinForm.linMulLin t t - (innerₗ W).compl₁₂ u u

local notation "B" => S.lorentzForm
local notation "Q" => S.lorentzForm.toQuadraticMap

omit [FiniteDimensional ℝ W] in
theorem lorentzForm_apply (x y : E) : B x y =
    (S.coordinates x).1 * (S.coordinates y).1 - ⟪(S.coordinates x).2,(S.coordinates y).2⟫_ℝ := rfl

omit [FiniteDimensional ℝ W] in
private theorem form_symm (x y : E) : B x y = B y x := by
  rw [S.lorentzForm_apply, S.lorentzForm_apply, mul_comm, real_inner_comm]

omit [FiniteDimensional ℝ W] in
private theorem form_diagonal (x : E) : Q x = (S.coordinates x).1 ^ 2 - ‖(S.coordinates x).2‖ ^ 2 := by
  rw [LinearMap.BilinMap.toQuadraticMap_apply, S.lorentzForm_apply, real_inner_self_eq_norm_sq]
  ring

omit [FiniteDimensional ℝ W] in
private theorem form_expand (a : ℝ) (x y : E) :
    Q (a • x + y) = a ^ 2 * Q x + 2 * a * B x y + Q y := by
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [S.form_symm y x]
  ring

private theorem null_image {g : GL} (hg : g ∈ J.openConeAutomorphisms) (x : E)
    (hx : ‖(S.coordinates x).2‖ = (S.coordinates x).1) : Q (g.val x) = 0 := by
  have hc := (J.mem_openConeAutomorphisms_iff_cone.mp hg x).mpr ((S.mem_cone_iff_norm_le x).mpr hx.le)
  have hi : g.val x ∉ J.interiorCone := fun h =>
    (S.mem_interiorCone_iff_norm_lt x).mp ((hg x).mp h) |>.ne hx
  have he : ‖(S.coordinates (g.val x)).2‖ = (S.coordinates (g.val x)).1 :=
    le_antisymm ((S.mem_cone_iff_norm_le _).mp hc) (le_of_not_gt (fun h => hi ((S.mem_interiorCone_iff_norm_lt _).mpr h)))
  rw [S.form_diagonal, he, sub_self]

/-- Two opposite boundary rays fix the quadratic form up to one positive scalar. -/
theorem lorentzForm_similarity {g : GL} (hg : g ∈ J.openConeAutomorphisms) :
    0 < Q (g.val J.unit) ∧ ∀ x, Q (g.val x) = Q (g.val J.unit) * Q x := by
  have hpos := (S.mem_interiorCone_iff_norm_lt _).mp ((hg J.unit).mpr J.unit_mem_interiorCone)
  refine ⟨?_, fun x => ?_⟩
  · rw [S.form_diagonal]
    exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hpos.le)).mpr hpos)
  · let t := (S.coordinates x).1
    let v := (S.coordinates x).2
    let z := S.coordinates.symm (0,v)
    have hz : S.coordinates z = (0,v) := S.coordinates.apply_symm_apply _
    have hx : x = t • J.unit + z := by
      apply S.coordinates.injective
      rw [map_add, map_smul, S.unit, hz]
      exact Prod.ext (by simp [t]) (by simp [v])
    by_cases hv : v = 0
    · have hz₀ : z = 0 := S.coordinates.injective (by rw [hz,hv,map_zero]; rfl)
      rw [hx, hz₀, add_zero, map_smul, QuadraticMap.map_smul, QuadraticMap.map_smul]
      have hu : Q J.unit = 1 := by rw [S.form_diagonal,S.unit]; norm_num
      rw [hu]
      simp [smul_eq_mul, mul_comm]
    · have hplus := S.null_image hg (‖v‖ • J.unit + z) (by rw [map_add,map_smul,S.unit,hz]; simp)
      have hminus := S.null_image hg (‖v‖ • J.unit + (-z)) (by rw [map_add,map_smul,map_neg,S.unit,hz]; simp)
      rw [map_add,map_smul,S.form_expand] at hplus
      rw [map_add,map_smul,map_neg,S.form_expand,map_neg,QuadraticMap.map_neg] at hminus
      have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hcross : B (g.val J.unit) (g.val z) = 0 := by
        rcases mul_eq_zero.mp (show ‖v‖ * B (g.val J.unit) (g.val z) = 0 by linarith) with hr | h
        · exact (hp.ne' hr).elim
        · exact h
      rw [hcross,mul_zero,add_zero] at hplus
      have hqx : Q x = t ^ 2 - ‖v‖ ^ 2 := S.form_diagonal x
      rw [hqx, hx, map_add, map_smul, S.form_expand, hcross, mul_zero, add_zero]
      linarith

omit [FiniteDimensional ℝ W] in
private theorem form_nondegenerate : (B).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  have ht := hx J.unit
  rw [S.lorentzForm_apply, S.unit] at ht
  simp only [mul_one,inner_zero_right,sub_zero] at ht
  have hv := hx x
  rw [S.lorentzForm_apply, ht, zero_mul, zero_sub, neg_eq_zero, inner_self_eq_zero] at hv
  exact S.coordinates.injective (by rw [map_zero]; exact Prod.ext ht hv)

private theorem preserves_lorentzForm_of_det_one [Nontrivial E] {g : GL}
    (hg : g ∈ J.openConeAutomorphisms) (hd : LinearMap.det g.val = 1) : ∀ x, Q (g.val x) = Q x := by
  classical
  let c := Q (g.val J.unit)
  obtain ⟨hc, he⟩ := S.lorentzForm_similarity hg
  have hQ : (Q).comp g.val = c • Q := QuadraticMap.ext fun x => he x
  let b := Module.finBasis ℝ E
  have hB : (Q).associated = B := QuadraticMap.associated_left_inverse ℝ S.form_symm
  have hdisc : QuadraticForm.discr b (Q) ≠ 0 := by
    unfold QuadraticForm.discr QuadraticForm.toMatrix
    rw [hB]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp S.form_nondegenerate
  have h := congrArg (QuadraticForm.discr b) hQ
  rw [QuadraticForm.discr_comp b, LinearMap.det_toMatrix, hd, one_mul, one_mul,
    QuadraticForm.discr_smul, Fintype.card_fin] at h
  have hc' : c ^ finrank ℝ E = 1 := (mul_left_inj' hdisc).mp (h.symm.trans (one_mul _).symm)
  have hc1 := (pow_eq_one_iff_of_nonneg hc.le (Module.finrank_pos (R := ℝ) (M := E)).ne').mp hc'
  intro x
  simpa only [hc1, one_mul] using (he x : Q (g.val x) = c * Q x)

/-- The ordinary special orthogonal group of the displayed Minkowski form,
as real operators in the original spin-factor coordinates. -/
def specialLorentzGroup : Subgroup GL where
  carrier := {g | LinearMap.det g.val = 1 ∧ ∀ x, Q (g.val x) = Q x}
  one_mem' := ⟨map_one _, fun _ => rfl⟩
  mul_mem' {g h} hg hh := ⟨by rw [Units.val_mul, map_mul, hg.1, hh.1, one_mul],
    fun x => (hg.2 (h.val x)).trans (hh.2 x)⟩
  inv_mem' {g} hg := by
    refine ⟨EuclideanJordanData.mem_determinantOne.mp ((EuclideanJordanData.determinantOne E).inv_mem
      (EuclideanJordanData.mem_determinantOne.mpr hg.1)), fun x => ?_⟩
    have h := hg.2 (g⁻¹.val x)
    change Q ((g.val * g⁻¹.val) x) = _ at h
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq_self] at h
    exact h.symm

/-- The identity component convention for the proper orthochronous Lorentz group. -/
abbrev properLorentzComponent : Subgroup GL :=
  (Subgroup.connectedComponentOfOne S.specialLorentzGroup).map S.specialLorentzGroup.subtype

/-- The defining orthogonal group uses the quadratic form, and its connected
component automatically preserves the future sheet. -/
theorem coneGroup_eq_properLorentzComponent [Nontrivial E] : J.coneGroup = S.properLorentzComponent := by
  have hi : S.properLorentzComponent ≤ S.specialLorentzGroup := by
    rintro _ ⟨g,_,rfl⟩
    exact g.property
  have hc := identityComponent_image_connected S.specialLorentzGroup
  refine le_antisymm (connected_subgroup_le_component J.coneGroup_isConnected ?_) ?_
  · intro g hg
    obtain ⟨hd,k,rfl,_⟩ := J.mem_coneGroup.mp hg
    exact ⟨hd,S.preserves_lorentzForm_of_det_one k.property hd⟩
  · have hmaps (g : S.properLorentzComponent) (x : E) (hx : x ∈ J.interiorCone) :
        g.val.val x ∈ J.interiorCone := by
      let : ConnectedSpace S.properLorentzComponent := isConnected_iff_connectedSpace.mp hc
      let T := {k : S.properLorentzComponent | k.val.val x ∈ J.interiorCone}
      have heval : Continuous (fun k : S.properLorentzComponent => k.val.val x) :=
        (continuous_apply_endUnit x).comp continuous_subtype_val
      have hT : T = {k : S.properLorentzComponent | k.val.val x ∈ J.cone} := by
        ext k
        change k.val.val x ∈ J.interiorCone ↔ k.val.val x ∈ J.cone
        refine ⟨fun h => interior_subset h, fun h => ?_⟩
        have hle := (S.mem_cone_iff_norm_le _).mp h
        apply (S.mem_interiorCone_iff_norm_lt _).mpr
        refine hle.lt_of_ne fun hn => ?_
        have he := (hi k.property).2 x
        have hx' := (S.mem_interiorCone_iff_norm_lt _).mp hx
        rw [S.form_diagonal,S.form_diagonal,hn,sub_self] at he
        exact ((sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hx'.le)).mpr hx').ne (by linarith)
      have ht : IsClopen T := ⟨hT ▸ J.cone_closed.preimage heval, isOpen_interior.preimage heval⟩
      have hu := ht.eq_univ ⟨1,hx⟩
      exact show g ∈ T from hu ▸ Set.mem_univ _
    have hcone : S.properLorentzComponent ≤ J.openConeAutomorphisms := by
      intro g hg x
      refine ⟨fun h => ?_, fun h => hmaps ⟨g,hg⟩ x h⟩
      have h' := hmaps ⟨g⁻¹,S.properLorentzComponent.inv_mem hg⟩ (g.val x) h
      change (g⁻¹.val * g.val) x ∈ J.interiorCone at h'
      rwa [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self] at h'
    intro g hg
    exact ⟨connected_subgroup_le_component hc hcone hg, EuclideanJordanData.mem_determinantOne.mpr (hi hg).1⟩

end AlbertSequential.SpinFactorCoordinates
