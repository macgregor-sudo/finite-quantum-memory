module

public import FiniteMemory.Albert.FrameFilter
public import FiniteMemory.Jordan.NativeInnerDerivations
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section
noncomputable section

open scoped BigOperators InnerProductSpace
open Filter Topology

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.FiveTest FiniteMemory.Albert FiniteMemory.Jordan

local notation "E" => Glennie.Albert

private def diagonalMap (F : NativeJordanFrame) : (Fin 3 → ℝ) →ₗ[ℝ] E where
  toFun := (Native.frame F).diagonal
  map_add' x y := by simp [EuclideanJordanData.Frame.diagonal, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [EuclideanJordanData.Frame.diagonal, Pi.smul_apply, smul_smul, Finset.smul_sum]

private abbrev diagonalSpace (F : NativeJordanFrame) := (diagonalMap F).range

private theorem atom_mem_diagonalSpace (F : NativeJordanFrame) (j : Fin 3) :
    (Native.frame F).atom j ∈ diagonalSpace F := by
  classical
  refine ⟨fun i => if i = j then 1 else 0, ?_⟩
  change (∑ i : Fin 3, (if i = j then (1:ℝ) else 0) • (Native.frame F).atom i) = _
  simp [ite_smul]

private theorem slot_mem_diagonalOrthogonal (F : NativeJordanFrame) {i j : Fin 3}
    {x : E} (hx : x ∈ (Native.frame F).slot i j) : x ∈ (diagonalSpace F)ᗮ := by
  let f := Native.frame F
  have ha (k : Fin 3) : ⟪f.atom k, x⟫_ℝ = 0 := by
    have h := Native.data.traceForm_associative (f.atom k) (f.atom k) x
    rw [(f.isAtom k).1, Native.traceForm_eq_inner, Native.traceForm_eq_inner] at h
    by_cases hi : k = i
    · subst k
      rw [f.mul_atom_slot_left hx, inner_smul_right] at h
      linarith
    by_cases hj : k = j
    · subst k
      rw [f.mul_atom_slot_right hx, inner_smul_right] at h
      linarith
    rw [f.mul_atom_slot_other hx hi hj, inner_zero_right] at h
    exact h
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro y ⟨c, rfl⟩
  change ⟪∑ k : Fin 3, c k • f.atom k, x⟫_ℝ = 0
  simp [sum_inner, inner_smul_left, ha]

def frameSettingChannelHilbert (F : NativeJordanFrame) : Module.End ℝ E :=
  ∑ j : Fin 3, Native.coordinateEquiv.toLinearMap.comp
    ((frameFilter F (1/2) j).comp Native.coordinateEquiv.symm.toLinearMap)

private theorem setting_eval (F : NativeJordanFrame) (x : Albert) :
    frameSettingChannelHilbert F (Native.coordinateEquiv x) =
      ∑ j : Fin 3, Native.coordinateEquiv (frameFilter F (1/2) j x) := by
  simp only [frameSettingChannelHilbert, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 300000 in
/-- Each unread setting is `5/6` times the identity plus `1/6` times
orthogonal projection onto its diagonal space at the sharpness `1/2`. -/
private theorem frameSettingChannelHilbert_eq (F : NativeJordanFrame) :
    frameSettingChannelHilbert F = (5/6 : ℝ) • (1 : Module.End ℝ E) +
      (1/6 : ℝ) • (diagonalSpace F).starProjection.toLinearMap := by
  let f := Native.frame F
  apply f.linear_ext
  · intro k
    simp only [f, Native.frame]
    rw [setting_eval F (F.atom k)]
    have h (j : Fin 3) : frameFilter F (1/2) j (F.atom k) =
        (if k = j then frameHigh (1/2) else frameLow (1/2)) • F.atom k := by
      simpa only [one_smul] using frameFilter_atom F (1/2) (by norm_num) (by norm_num) j k 1
    simp only [h, map_smul, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      ContinuousLinearMap.coe_coe]
    have hp : (diagonalSpace F).starProjection (Native.coordinateEquiv (F.atom k)) =
        Native.coordinateEquiv (F.atom k) :=
      Submodule.starProjection_eq_self_iff.mpr (atom_mem_diagonalSpace F k)
    rw [hp]
    change ∑ j : Fin 3, (if k = j then frameHigh (1/2) else frameLow (1/2)) • f.atom k = _
    rw [← Finset.sum_smul, ← add_smul]
    congr 1
    fin_cases k <;> norm_num [Fin.sum_univ_three, frameHigh, frameLow]
  · intro j k hjk x hx
    have h : ∀ o : Fin 3, (Native.coordinateEquiv.toLinearMap.comp
        ((frameFilter F (1/2) o).comp Native.coordinateEquiv.symm.toLinearMap)) x =
        (if j = o ∨ k = o then (1/3 : ℝ) else 1/6) • x := by
      intro o
      have hx' : Native.coordinateEquiv.symm x ∈ nativeFrameSlot F j k := by
        change Native.coordinateEquiv (Native.coordinateEquiv.symm x) ∈ f.slot j k
        simpa only [LinearEquiv.apply_symm_apply] using hx
      have he := frameFilter_slot F (1/2) (by norm_num) (by norm_num) o j k (ne_of_lt hjk)
        (Native.coordinateEquiv.symm x) hx'
      have hrat : frameHigh (1/2) * frameLow (1/2) = (1/3 : ℝ)^2 := by norm_num [frameHigh, frameLow]
      rw [hrat, Real.sqrt_sq (by norm_num), show frameLow (1/2) = 1/6 by norm_num [frameLow]] at he
      change Native.coordinateEquiv (frameFilter F (1/2) o (Native.coordinateEquiv.symm x)) = _
      rw [he, map_smul, LinearEquiv.apply_symm_apply]
    have hp := (Submodule.starProjection_apply_eq_zero_iff (diagonalSpace F)).mpr
      (slot_mem_diagonalOrthogonal F hx)
    simp only [frameSettingChannelHilbert, LinearMap.sum_apply, h, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, ContinuousLinearMap.coe_coe, hp, smul_zero, add_zero]
    rw [← Finset.sum_smul]
    congr 1
    fin_cases j <;> fin_cases k <;> norm_num at hjk <;> norm_num [Fin.sum_univ_three]

def unreadNineLetter : Module.End ℝ Albert := ∑ a : NineLetter, nineLetterMap a

def unreadNineLetterHilbert : Module.End ℝ E := (1/3 : ℝ) • ∑ i : Fin 3, frameSettingChannelHilbert (rationalFrames i)

theorem unreadNineLetter_transport (x : Albert) :
    Native.coordinateEquiv (unreadNineLetter x) = unreadNineLetterHilbert (Native.coordinateEquiv x) := by
  simp only [unreadNineLetter, LinearMap.sum_apply, map_sum, Fintype.sum_prod_type, nineLetterMap_eq_frameFilter,
    LinearMap.smul_apply, map_smul, unreadNineLetterHilbert, setting_eval, Finset.smul_sum]

private def nativeSlotReal (k : Fin 3) : Albert →ₗ[ℝ] ℝ where
  toFun x := octonionReal (x.2 k)
  map_add' x y := octonionReal_add (x.2 k) (y.2 k)
  map_smul' _ _ := octonionReal_smul _ _

private theorem frameX_slot0 (j : Fin 3) :
    nativeSlotReal 0 (rationalFrameX.atom j) = ![(0 : ℝ), 3/10, -3/10] j := by
  change octonionReal (castO (spectralCoordinates rationalXCoordinates 5 j).o0) = _
  rw [← castO_real]
  have h : (spectralCoordinates rationalXCoordinates 5 j).o0.real = ![(0 : ℚ), 3/10, -3/10] j := by
    fin_cases j <;> decide +kernel
  rw [h]
  fin_cases j <;> norm_num

private theorem frameX_slot1 (j : Fin 3) :
    nativeSlotReal 1 (rationalFrameX.atom j) = ![(-12/25 : ℝ), 6/25, 6/25] j := by
  change octonionReal (castO (spectralCoordinates rationalXCoordinates 5 j).o1) = _
  rw [← castO_real]
  have h : (spectralCoordinates rationalXCoordinates 5 j).o1.real = ![(-12/25 : ℚ), 6/25, 6/25] j := by
    fin_cases j <;> decide +kernel
  rw [h]
  fin_cases j <;> norm_num

private theorem common_diagonal_scalar {x : E} (h₀ : x ∈ diagonalSpace (rationalFrames 0))
    (h₁ : x ∈ diagonalSpace (rationalFrames 1)) : ∃ c : ℝ, x = c • Native.data.unit := by
  obtain ⟨a, ha⟩ := h₀
  obtain ⟨b, hb⟩ := h₁
  have he : (∑ j : Fin 3, a j • diagAtom j) = ∑ j : Fin 3, b j • rationalFrameX.atom j := by
    apply Native.coordinateEquiv.injective
    simp only [map_sum, map_smul]
    exact ha.trans hb.symm
  have hd (k j : Fin 3) : nativeSlotReal k (diagAtom j) = 0 := by
    change octonionReal ((diagAtom j).2 k) = 0
    simp [diagAtom, octonionReal_zero]
  have h0 := congrArg (nativeSlotReal 0) he
  have h1 := congrArg (nativeSlotReal 1) he
  simp only [map_sum, map_smul, hd, smul_zero, Finset.sum_const_zero, frameX_slot0, frameX_slot1] at h0 h1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, smul_eq_mul] at h0 h1
  change 0 = b 0 * 0 + b 1 * (3/10) + b 2 * (-3/10) at h0
  change 0 = b 0 * (-12/25) + b 1 * (6/25) + b 2 * (6/25) at h1
  have hb2 : b 2 = b 1 := by linarith [h0]
  have hb0 : b 0 = b 1 := by linarith [h1]
  have hb' : b = fun _ => b 1 := by
    funext i
    fin_cases i
    · exact hb0
    · rfl
    · exact hb2
  refine ⟨b 1, hb.symm.trans ?_⟩
  rw [hb']
  change (∑ i : Fin 3, b 1 • (Native.frame rationalFrameX).atom i) = _
  rw [← Finset.smul_sum, (Native.frame rationalFrameX).sum_eq_unit]

private theorem setting_norm_le (i : Fin 3) (x : E) : ‖frameSettingChannelHilbert (rationalFrames i) x‖ ≤ ‖x‖ := by
  rw [frameSettingChannelHilbert_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, ContinuousLinearMap.coe_coe]
  apply (norm_add_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (5/6 : ℝ)),
    abs_of_nonneg (by norm_num : 0 ≤ (1/6 : ℝ))]
  linarith only [(diagonalSpace (rationalFrames i)).norm_starProjection_apply_le x]

private theorem setting_norm_lt (i : Fin 3) (x : E) (hx : x ∉ diagonalSpace (rationalFrames i)) :
    ‖frameSettingChannelHilbert (rationalFrames i) x‖ < ‖x‖ := by
  have hp := (diagonalSpace (rationalFrames i)).norm_starProjection_apply_le x
  have hlt := lt_of_le_of_ne hp (fun h => hx (((diagonalSpace (rationalFrames i)).mem_iff_norm_starProjection x).mpr h))
  rw [frameSettingChannelHilbert_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, ContinuousLinearMap.coe_coe]
  apply (norm_add_le _ _).trans_lt
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (5/6 : ℝ)),
    abs_of_nonneg (by norm_num : 0 ≤ (1/6 : ℝ))]
  linarith only [hlt]

/-- The unread nine-letter update strictly reduces the trace norm from
the Euclidean Jordan inner product on every nonzero trace-zero vector. -/
theorem unreadNineLetterHilbert_norm_lt {x : E} (ht : Native.data.trace x = 0) (hx : x ≠ 0) :
    ‖unreadNineLetterHilbert x‖ < ‖x‖ := by
  have hex : x ∉ diagonalSpace (rationalFrames 0) ∨ x ∉ diagonalSpace (rationalFrames 1) := by
    by_contra! h
    obtain ⟨c, rfl⟩ := common_diagonal_scalar h.1 h.2
    rw [map_smul, Native.data.trace_unit_eq_frame_size Native.standardFrame, smul_eq_mul] at ht
    norm_num at ht
    apply hx
    rw [show c = 0 by linarith, zero_smul]
  have hn (i : Fin 3) := setting_norm_le i x
  simp only [unreadNineLetterHilbert, LinearMap.smul_apply, LinearMap.sum_apply, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/3 : ℝ))]
  have hsum := norm_sum_le (ι := Fin 3) Finset.univ (fun i => frameSettingChannelHilbert (rationalFrames i) x)
  simp only [Fin.sum_univ_three] at hsum ⊢
  rcases hex with h | h
  · linarith only [hsum, setting_norm_lt 0 x h, hn 1, hn 2]
  · linarith only [hsum, hn 0, setting_norm_lt 1 x h, hn 2]

end FiniteMemory.Chains
