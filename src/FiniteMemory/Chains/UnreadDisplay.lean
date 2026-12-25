module

public import FiniteMemory.Chains.UnreadChannel

/-! The unread update of the nine-letter process (setting and outcome both discarded) is
`(1/3) ∑_s (5/6 + (1/6) P_s)`, where `P_s` projects orthogonally onto the span of frame `s`. The
inner product on
the Albert coordinates of the dependency is the trace form (`Native.traceForm_eq_inner`). -/

@[expose] public section
noncomputable section

open scoped BigOperators InnerProductSpace

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.FiveTest FiniteMemory.Albert FiniteMemory.Jordan

local notation "E" => Glennie.Albert

private theorem setting_eval' (F : NativeJordanFrame) (x : Albert) :
    frameSettingChannelHilbert F (Native.coordinateEquiv x) =
      ∑ j : Fin 3, Native.coordinateEquiv (frameFilter F (1/2) j x) := by
  simp only [frameSettingChannelHilbert, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

private theorem slot_mem_frameSpan_orthogonal (F : NativeJordanFrame) {i j : Fin 3}
    {x : E} (hx : x ∈ (Native.frame F).slot i j) :
    x ∈ (Submodule.span ℝ (Set.range (Native.frame F).atom))ᗮ := by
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
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact ha k
  | zero => exact inner_zero_left x
  | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
  | smul c y _ hy => rw [inner_smul_left, hy, mul_zero]

set_option maxHeartbeats 300000 in
/-- One unread setting: `5/6` times the identity plus `1/6` times the orthogonal projection onto
the span of the frame. -/
theorem frameSettingChannelHilbert_eq_span (F : NativeJordanFrame) :
    frameSettingChannelHilbert F = (5/6 : ℝ) • (1 : Module.End ℝ E) +
      (1/6 : ℝ) • (Submodule.span ℝ (Set.range (Native.frame F).atom)).starProjection.toLinearMap := by
  let f := Native.frame F
  have hmem (k : Fin 3) : Native.coordinateEquiv (F.atom k) ∈
      Submodule.span ℝ (Set.range (Native.frame F).atom) :=
    Submodule.subset_span ⟨k, rfl⟩
  have hp (k : Fin 3) :
      (Submodule.span ℝ (Set.range (Native.frame F).atom)).starProjection
        (Native.coordinateEquiv (F.atom k)) = Native.coordinateEquiv (F.atom k) :=
    Submodule.starProjection_eq_self_iff.mpr (hmem k)
  apply f.linear_ext
  · intro k
    rw [show f.atom k = Native.coordinateEquiv (F.atom k) from rfl]
    rw [setting_eval' F (F.atom k)]
    have h (j : Fin 3) : frameFilter F (1/2) j (F.atom k) =
        (if k = j then frameHigh (1/2) else frameLow (1/2)) • F.atom k := by
      simpa only [one_smul] using frameFilter_atom F (1/2) (by norm_num) (by norm_num) j k 1
    simp only [h, map_smul, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      ContinuousLinearMap.coe_coe, hp]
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
    have hp0 := (Submodule.starProjection_apply_eq_zero_iff
      (Submodule.span ℝ (Set.range (Native.frame F).atom))).mpr
      (slot_mem_frameSpan_orthogonal F hx)
    simp only [frameSettingChannelHilbert, LinearMap.sum_apply, h, LinearMap.add_apply,
      LinearMap.smul_apply, one_apply_eq_self, ContinuousLinearMap.coe_coe, hp0, smul_zero,
      add_zero]
    rw [← Finset.sum_smul]
    congr 1
    fin_cases j <;> fin_cases k <;> norm_num at hjk <;> norm_num [Fin.sum_univ_three]

/-- In trace-inner-product coordinates, the unread update is `(1/3) ∑_s (5/6 + (1/6) P_s)`. -/
theorem unreadNineLetterHilbert_eq :
    unreadNineLetterHilbert = (1/3 : ℝ) • ∑ s : Fin 3, ((5/6 : ℝ) • (1 : Module.End ℝ E) +
      (1/6 : ℝ) • (Submodule.span ℝ
        (Set.range (Native.frame (rationalFrames s)).atom)).starProjection.toLinearMap) := by
  simp only [unreadNineLetterHilbert, frameSettingChannelHilbert_eq_span]

/-- The unread update in the coordinate model `Albert`, by the coordinate isomorphism. -/
theorem unreadNineLetter_display (x : Albert) :
    Native.coordinateEquiv (unreadNineLetter x) = (1/3 : ℝ) • ∑ s : Fin 3,
      ((5/6 : ℝ) • Native.coordinateEquiv x + (1/6 : ℝ) •
        (Submodule.span ℝ (Set.range (Native.frame (rationalFrames s)).atom)).starProjection
          (Native.coordinateEquiv x)) := by
  rw [unreadNineLetter_transport, unreadNineLetterHilbert_eq]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply, one_apply_eq_self,
    ContinuousLinearMap.coe_coe]

end FiniteMemory.Chains
