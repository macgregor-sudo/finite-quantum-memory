module

public import FiniteMemory.Noise.HiddenRank
public import FiniteMemory.Albert.MenuLie
public import FiniteMemory.Jordan.NativeInnerDerivations
public import FiniteMemory.Jordan.SpectralFrame
public import GeneralEJAFrameFusion
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section
noncomputable section

open scoped BigOperators InnerProductSpace
open Module

namespace FiniteMemory.Discussion

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert FiniteMemory.Jordan

local notation "E" => Glennie.Albert
local notation "J" => Native.data
local notation "L" => Native.data.product.product

/-- Transport updates to the Albert algebra with its trace inner product, `‖x‖² = tr(x ∘ x)`. -/
def liftNativeEnd (T : End ℝ Albert) : End ℝ E :=
  Native.coordinateEquiv.toLinearMap.comp (T.comp Native.coordinateEquiv.symm.toLinearMap)

@[simp] theorem liftNativeEnd_apply (T : End ℝ Albert) (x : Albert) :
    liftNativeEnd T (Native.coordinateEquiv x) = Native.coordinateEquiv (T x) := by
  change Native.coordinateEquiv (T (Native.coordinateEquiv.symm (Native.coordinateEquiv x))) = _
  rw [Native.coordinateEquiv.symm_apply_apply]

/-- The unread update (setting and outcome both discarded) of a recorded set of settings, on the
Albert algebra with its trace inner product. -/
def unreadMenuHilbert {m : ℕ} (F : Fin m → UnsharpSetting) (π : Fin m → ℝ) :
    End ℝ E := liftNativeEnd (∑ a, recordedMenuLetter F π a)

def settingChannel (s : UnsharpSetting) : End ℝ Albert := ∑ o, s.update o

def atomBlockProjection (p : Albert) : End ℝ Albert := 1 - nativeHalfProjection p

def frameDiagonalProjection (F : NativeJordanFrame) : End ℝ Albert :=
  ∑ i, quadraticMapLinear (F.atom i)

def settingProjection (s : UnsharpSetting) : End ℝ Albert :=
  match s with
  | .binary p .. => atomBlockProjection p
  | .frame F .. => frameDiagonalProjection F

private theorem atomBlockProjection_idempotent (p : Albert) (hp : IsAtom p) (x : Albert) :
    atomBlockProjection p (atomBlockProjection p x) = atomBlockProjection p x := by
  change (x - nativeHalfProjection p x) -
    nativeHalfProjection p (x - nativeHalfProjection p x) = _
  rw [map_sub, nativeHalfProjection_idempotent p x hp.1, sub_self, sub_zero]
  rfl

private theorem atomBlockProjection_symmetric (p x y : Albert) :
    tracePairing (atomBlockProjection p x) y = tracePairing x (atomBlockProjection p y) := by
  simp only [atomBlockProjection, LinearMap.sub_apply, one_apply_eq_self, tracePairing_sub_left,
    tracePairing_sub_right, nativeHalfProjection_self_adjoint]

private theorem frameDiagonalProjection_apply (F : NativeJordanFrame) (x : Albert) :
    frameDiagonalProjection F x = ∑ i, tracePairing (F.atom i) x • F.atom i := by
  simp only [frameDiagonalProjection, LinearMap.sum_apply, quadraticMapLinear_apply,
    AlbertSequential.quadraticMap_atom _ _ (F.atoms _)]

private theorem frameDiagonalProjection_atom (F : NativeJordanFrame) (i : Fin 3) :
    frameDiagonalProjection F (F.atom i) = F.atom i := by
  classical
  rw [frameDiagonalProjection_apply, Finset.sum_eq_single i]
  · rw [FiniteMemory.Noise.tracePairing_atom_self _ (F.atoms i), one_smul]
  · intro j _ hj
    rw [tracePairing, F.orthogonal j i hj, albertTrace_zero, zero_smul]
  · simp

private theorem frameDiagonalProjection_idempotent (F : NativeJordanFrame) (x : Albert) :
    frameDiagonalProjection F (frameDiagonalProjection F x) = frameDiagonalProjection F x := by
  calc
    _ = frameDiagonalProjection F (∑ i, tracePairing (F.atom i) x • F.atom i) :=
      congrArg (frameDiagonalProjection F) (frameDiagonalProjection_apply F x)
    _ = ∑ i, tracePairing (F.atom i) x • F.atom i := by
      simp only [map_sum, map_smul, frameDiagonalProjection_atom]
    _ = _ := (frameDiagonalProjection_apply F x).symm

private theorem frameDiagonalProjection_symmetric (F : NativeJordanFrame) (x y : Albert) :
    tracePairing (frameDiagonalProjection F x) y = tracePairing x (frameDiagonalProjection F y) := by
  simp only [frameDiagonalProjection, LinearMap.sum_apply,
    show ∀ (f : Fin 3 → Albert) z, tracePairing (∑ i, f i) z = ∑ i, tracePairing (f i) z by
      intro f z
      simpa only [one_smul, one_mul] using tracePairing_sum_smul_left z f (fun _ => 1),
    show ∀ (f : Fin 3 → Albert) z, tracePairing z (∑ i, f i) = ∑ i, tracePairing z (f i) by
      intro f z
      simpa only [one_smul, one_mul] using tracePairing_sum_smul_right z f (fun _ => 1),
    quadraticMapLinear_apply, quadraticMap_self_adjoint]

/-- Each unsharp setting has unread update equal to a convex combination, with positive weight on
the projection, of the identity and its orthogonal block projection. -/
theorem settingChannel_eq_projection (s : UnsharpSetting) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ x : Albert, settingChannel s x = (1 - c) • x + c • settingProjection s x := by
  classical
  cases s with
  | binary p hp r hr =>
    let a := r / Real.sqrt (1+r^2)
    let b := 1 / Real.sqrt (1+r^2)
    let c := (a-b)^2
    have hs : 0 < 1+r^2 := by positivity
    have hsq : a^2 + b^2 = 1 := by
      dsimp [a,b]
      rw [div_pow, div_pow, Real.sq_sqrt hs.le]
      field_simp
      ring
    have hab : 0 < a-b := by
      dsimp [a,b]
      rw [← sub_div]
      exact div_pos (sub_pos.mpr hr) (Real.sqrt_pos.mpr hs)
    have ha : 0 < a := div_pos (by linarith) (Real.sqrt_pos.mpr hs)
    have hb : 0 < b := div_pos zero_lt_one (Real.sqrt_pos.mpr hs)
    refine ⟨c, by dsimp [c]; positivity, by dsimp [c]; nlinarith [mul_nonneg ha.le hb.le], ?_⟩
    intro x
    change settingChannel (.binary p hp r hr) x =
      (1-c) • x + c • (x - nativeHalfProjection p x)
    have ht : settingChannel (.binary p hp r hr) x =
        binaryFilter r p true x + binaryFilter r p false x := by
      unfold settingChannel
      rw [LinearMap.sum_apply]
      change (∑ o : Bool, binaryFilter r p o x) = _
      rw [Fintype.sum_bool]
    have htrue : binaryFilter r p true x =
        b^2 • x + (2*b*(a-b)) • jordanMul p x + (a-b)^2 • quadraticMap p x := by
      rw [binaryFilter, quadraticMapLinear_apply, binaryOutcomeElement_eq_split]
      exact FiniteMemory.Noise.quadratic_split_action p x hp.1 a b
    have hfalse : binaryFilter r p false x =
        a^2 • x + (2*a*(b-a)) • jordanMul p x + (b-a)^2 • quadraticMap p x := by
      rw [binaryFilter, quadraticMapLinear_apply, binaryOutcomeElement_eq_split]
      exact FiniteMemory.Noise.quadratic_split_action p x hp.1 b a
    rw [ht, htrue, hfalse, nativeHalfProjection_eq]
    dsimp only [c]
    linear_combination (norm := module) hsq • x
  | frame F η hη hη' =>
    let a := Real.sqrt (frameHigh η)
    let b := Real.sqrt (frameLow η)
    let c := (a-b)^2
    have ha : 0 < frameHigh η := by unfold frameHigh; linarith
    have hb : 0 < frameLow η := by unfold frameLow; linarith
    have hle : frameLow η < frameHigh η := by unfold frameLow frameHigh; linarith
    have hab : 0 < a-b := sub_pos.mpr (Real.sqrt_lt_sqrt hb.le hle)
    have hsq : a^2 + 2*b^2 = 1 := by
      dsimp only [a,b]
      rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
      unfold frameHigh frameLow
      ring
    refine ⟨c, by dsimp [c]; positivity, by
      dsimp only [c]
      have h1 : 0 ≤ a := Real.sqrt_nonneg _
      have h2 : 0 ≤ b := Real.sqrt_nonneg _
      nlinarith [sq_nonneg b, mul_nonneg h1 h2], ?_⟩
    intro x
    change settingChannel (.frame F η hη hη') x = (1-c) • x + c • frameDiagonalProjection F x
    have ht : settingChannel (.frame F η hη hη') x = ∑ o : Fin 3, frameFilter F η o x := by
      unfold settingChannel
      rw [LinearMap.sum_apply]
      rfl
    have hf (i : Fin 3) : frameFilter F η i x =
        b^2 • x + (2*b*(a-b)) • jordanMul (F.atom i) x + c • quadraticMap (F.atom i) x := by
      change quadraticMap (b • (albertUnit - F.atom i) + a • F.atom i) x = _
      rw [add_comm]
      exact FiniteMemory.Noise.quadratic_split_action _ x (F.atoms i).1 a b
    have hsum : ∑ i : Fin 3, jordanMul (F.atom i) x = x := by
      simp_rw [jordanMul_comm (F.atom _) x]
      change (∑ i : Fin 3, nativeMultiplicationOperator x (F.atom i)) = x
      rw [← map_sum, F.sum_unit]
      exact jordanMul_albertUnit_right x
    rw [ht]
    simp only [hf, Finset.sum_add_distrib, ← Finset.smul_sum, hsum, frameDiagonalProjection,
      LinearMap.sum_apply, quadraticMapLinear_apply]
    rw [Fin.sum_univ_three]
    dsimp only [c]
    linear_combination (norm := module) hsq • x


private theorem settingProjection_idempotent (s : UnsharpSetting) (x : Albert) :
    settingProjection s (settingProjection s x) = settingProjection s x := by
  cases s with
  | binary p hp r hr => exact atomBlockProjection_idempotent p hp x
  | frame F η hη hη' => exact frameDiagonalProjection_idempotent F x

private theorem settingProjection_symmetric (s : UnsharpSetting) (x y : Albert) :
    tracePairing (settingProjection s x) y = tracePairing x (settingProjection s y) := by
  cases s with
  | binary p hp r hr => exact atomBlockProjection_symmetric p x y
  | frame F η hη hη' => exact frameDiagonalProjection_symmetric F x y

private theorem settingProjection_norm (s : UnsharpSetting) (x : E) :
    ‖liftNativeEnd (settingProjection s) x‖ ≤ ‖x‖ ∧
      (liftNativeEnd (settingProjection s) x ≠ x → ‖liftNativeEnd (settingProjection s) x‖ < ‖x‖) := by
  let P := liftNativeEnd (settingProjection s)
  have hid (x : E) : P (P x) = P x := by
    obtain ⟨y, rfl⟩ := Native.coordinateEquiv.surjective x
    simp only [P, liftNativeEnd_apply, settingProjection_idempotent]
  have hs (x y : E) : ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := by
    obtain ⟨a, rfl⟩ := Native.coordinateEquiv.surjective x
    obtain ⟨b, rfl⟩ := Native.coordinateEquiv.surjective y
    simp only [P, liftNativeEnd_apply, ← Native.traceForm_eq_inner, Native.map_traceForm,
      settingProjection_symmetric]
  have horth : ⟪P x, x - P x⟫_ℝ = 0 := by
    calc
      _ = ⟪P (P x), x - P x⟫_ℝ := by rw [hid x]
      _ = ⟪P x, P (x - P x)⟫_ℝ := hs _ _
      _ = 0 := by rw [map_sub, hid x, sub_self, inner_zero_right]
  have hsq := norm_add_sq_real (P x) (x - P x)
  rw [show P x + (x - P x) = x by abel, horth, mul_zero, add_zero] at hsq
  change ‖P x‖ ≤ ‖x‖ ∧ (P x ≠ x → ‖P x‖ < ‖x‖)
  constructor
  · nlinarith [sq_nonneg ‖x - P x‖, norm_nonneg (P x), norm_nonneg x]
  · intro hne
    have hp : 0 < ‖x - P x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    nlinarith [sq_pos_of_pos hp, norm_nonneg (P x), norm_nonneg x]

/-- An unread ideal binary test is the same orthogonal block projection. -/
theorem idealBinaryHilbert_norm_le (p : Albert) (hp : IsAtom p) (x : E) :
    ‖liftNativeEnd (quadraticMapLinear p + quadraticMapLinear (albertUnit - p)) x‖ ≤ ‖x‖ := by
  have h := (settingProjection_norm (.binary p hp 2 (by norm_num)) x).1
  have he : atomBlockProjection p = quadraticMapLinear p + quadraticMapLinear (albertUnit - p) := by
    change (1 : End ℝ Albert) - (LinearMap.id - quadraticMapLinear p - quadraticMapLinear (albertUnit - p)) = _
    change (1 : End ℝ Albert) - (1 - quadraticMapLinear p - quadraticMapLinear (albertUnit - p)) = _
    abel
  change ‖liftNativeEnd (atomBlockProjection p) x‖ ≤ ‖x‖ at h
  rwa [he] at h

/-- An unread ideal complete frame is its orthogonal diagonal projection. -/
theorem idealFrameHilbert_norm_le (F : NativeJordanFrame) (x : E) :
    ‖liftNativeEnd (∑ i, quadraticMapLinear (F.atom i)) x‖ ≤ ‖x‖ :=
  (settingProjection_norm (.frame F (1/2) (by norm_num) (by norm_num)) x).1

private theorem settingChannel_norm (s : UnsharpSetting) (x : E) :
    ‖liftNativeEnd (settingChannel s) x‖ ≤ ‖x‖ ∧
      (liftNativeEnd (settingProjection s) x ≠ x → ‖liftNativeEnd (settingChannel s) x‖ < ‖x‖) := by
  obtain ⟨c, hc, hc₁, hC⟩ := settingChannel_eq_projection s
  have hEq : liftNativeEnd (settingChannel s) x =
      (1-c) • x + c • liftNativeEnd (settingProjection s) x := by
    obtain ⟨y, rfl⟩ := Native.coordinateEquiv.surjective x
    simp only [liftNativeEnd_apply, hC, map_add, map_smul]
  obtain ⟨hb, hs⟩ := settingProjection_norm s x
  have hTri := norm_add_le ((1-c) • x) (c • liftNativeEnd (settingProjection s) x)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.le, abs_of_nonneg (sub_nonneg.mpr hc₁)] at hTri
  rw [hEq]
  refine ⟨hTri.trans ?_, fun h => hTri.trans_lt ?_⟩
  · nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hb)]
  · nlinarith [mul_pos hc (sub_pos.mpr (hs h))]

private theorem atomBlockProjection_fixed_commute (p x : Albert) (hp : IsAtom p)
    (hx : atomBlockProjection p x = x) :
    Commute (L (Native.coordinateEquiv x)) (L (Native.coordinateEquiv p)) := by
  let u := quadraticMap p x
  let v := quadraticMap (albertUnit - p) x
  change x - nativeHalfProjection p x = x at hx
  rw [nativeHalfProjection_apply] at hx
  have hx' : x = u + v := by
    dsimp only [u, v]
    linear_combination (norm := module) -hx
  have hp' : L (Native.coordinateEquiv p) (Native.coordinateEquiv p) = Native.coordinateEquiv p := by
    rw [← Native.map_product, hp.1]
  have hu : L (Native.coordinateEquiv p) (Native.coordinateEquiv u) = Native.coordinateEquiv u := by
    rw [← Native.map_product]
    exact congrArg Native.coordinateEquiv (native_idempotent_quadratic_mem_one p x hp.1)
  have hv : L (Native.coordinateEquiv p) (Native.coordinateEquiv v) = 0 := by
    rw [← Native.map_product, native_complement_quadratic_mem_zero p x hp.1, map_zero]
  have hcu : Commute (L (Native.coordinateEquiv u)) (L (Native.coordinateEquiv p)) := by
    apply Commute.symm
    apply LinearMap.ext
    intro y
    change L (Native.coordinateEquiv p) (L (Native.coordinateEquiv u) y) =
      L (Native.coordinateEquiv u) (L (Native.coordinateEquiv p) y)
    exact (J).product.peirceOne_commute _ _ y hp' hu
  have hcv : Commute (L (Native.coordinateEquiv v)) (L (Native.coordinateEquiv p)) := by
    apply Commute.symm
    apply LinearMap.ext
    intro y
    change L (Native.coordinateEquiv p) (L (Native.coordinateEquiv v) y) =
      L (Native.coordinateEquiv v) (L (Native.coordinateEquiv p) y)
    exact (J).product.peirceZero_commute _ _ y hp' hv
  rw [hx', map_add, map_add]
  exact hcu.add_left hcv

private theorem settingProjection_fixed_commute (s : UnsharpSetting) (x : E)
    (hx : liftNativeEnd (settingProjection s) x = x) (o : s.Outcome) :
    Commute (L x) (L (Native.coordinateEquiv (s.atom o))) := by
  obtain ⟨y, rfl⟩ := Native.coordinateEquiv.surjective x
  rw [liftNativeEnd_apply] at hx
  have hy := Native.coordinateEquiv.injective hx
  cases s with
  | binary p hp r hr => exact atomBlockProjection_fixed_commute p y hp hy
  | frame F η hη hη' =>
    let f := Native.frame F
    let a (i : Fin 3) := tracePairing (F.atom i) y
    let o' : Fin 3 := o
    let b (i : Fin 3) : ℝ := if i = o' then 1 else 0
    have hD : Native.coordinateEquiv y = f.diagonal a := by
      change frameDiagonalProjection F y = y at hy
      rw [← hy, frameDiagonalProjection_apply, map_sum]
      simp only [map_smul]
      rfl
    have he : f.diagonal b = f.atom o' := by
      classical
      simp [EuclideanJordanData.Frame.diagonal, b, ite_smul]
    change Commute (L (Native.coordinateEquiv y)) (L (f.atom o'))
    rw [hD, ← he]
    exact f.commute_diagonal_multiplications a b

section Lie

attribute [local instance 100] LieRing.ofAssociativeRing

private def multiplicationCentralizer (x : E) : LieSubalgebra ℝ (End ℝ E) where
  carrier := {Y | Commute (L x) Y}
  zero_mem' := Commute.zero_right _
  add_mem' := fun hY hZ => hY.add_right hZ
  smul_mem' := fun r _ hY => hY.smul_right r
  lie_mem' {Y Z} hY hZ := by
    change Commute (L x) (Y * Z - Z * Y)
    exact (hY.mul_right hZ).sub_right (hZ.mul_right hY)

private theorem setting_atom_isAtom (s : UnsharpSetting) (o : s.Outcome) : IsAtom (s.atom o) := by
  cases s with
  | binary p hp r hr => exact hp
  | frame F η hη hη' => exact F.atoms o

private theorem fixed_commutes_all {m : ℕ} (F : Fin m → UnsharpSetting)
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2)) (x : E)
    (hFix : ∀ j, liftNativeEnd (settingProjection (F j)) x = x) :
    ∀ y : E, Commute (L x) (L y) := by
  let H := multiplicationCentralizer x
  have hu : L (J).unit = (1 : End ℝ E) := by
    apply LinearMap.ext
    intro z
    exact (J).product.unit_left z
  have ha (a : MenuLetter F) : centeredMultiplication ((F a.1).atom a.2) 1 ∈ H := by
    change Commute (L x) (centeredMultiplication ((F a.1).atom a.2) 1)
    rw [centeredMultiplication, one_smul, map_sub, map_smul, hu]
    exact (settingProjection_fixed_commute (F a.1) x (hFix a.1) a.2).sub_right
      ((Commute.one_right (L x)).smul_right (1/3 : ℝ))
  intro y
  have h := centeredMultiplications_mem_of_generates
    (fun a : MenuLetter F => (F a.1).atom a.2)
    (fun a => setting_atom_isAtom (F a.1) a.2) hgen H ha y
  change Commute (L x) (L ((J).traceZeroPart y)) at h
  rw [(J).traceZeroPart_apply, map_sub, map_smul, hu] at h
  have h' := h.add_right ((Commute.one_right (L x)).smul_right ((J).unitCoefficient y))
  simpa only [sub_add_cancel] using h'

end Lie

private theorem scalar_of_commutes_all (x : E) (h : ∀ y : E, Commute (L x) (L y)) :
    ∃ c : ℝ, x = c • (J).unit := by
  obtain ⟨F, a, he⟩ := (J).spectral_resolution_at_rank x
  change x = F.diagonal a at he
  have hh (i j : Fin (J).rank) : a i = a j := by
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨v, hv, hv₀⟩ : ∃ v ∈ F.slot i j, v ≠ 0 := by
      by_contra! he
      exact F.slot_nonzero Native.isSimple hij ((Submodule.eq_bot_iff _).mpr he)
    have hf := LinearMap.congr_fun (h v).eq (F.atom i)
    change L x (L v (F.atom i)) = L v (L x (F.atom i)) at hf
    rw [he, (J).product.commutative v (F.atom i), F.mul_atom_slot_left hv,
      map_smul, F.mul_diagonal_slot a hij hv, F.mul_diagonal_atom, map_smul,
      (J).product.commutative v (F.atom i), F.mul_atom_slot_left hv, smul_smul, smul_smul] at hf
    have hcoef := smul_left_injective ℝ hv₀ hf
    linarith
  let i : Fin (J).rank := ⟨0, by rw [Native.rank_eq_three]; decide⟩
  refine ⟨a i, ?_⟩
  rw [he]
  unfold EuclideanJordanData.Frame.diagonal
  simp_rw [hh _ i, ← Finset.smul_sum, F.sum_eq_unit]

/-- For a generating collection of unsharp binary or frame settings with positive setting
probabilities summing to one, the averaged unread update strictly contracts every nonzero
traceless vector in the norm `‖x‖² = tr(x ∘ x)` of the Jordan trace form. -/
theorem unreadMenuHilbert_norm_lt {m : ℕ} (F : Fin m → UnsharpSetting)
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (π : Fin m → ℝ) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1)
    (x : E) (ht : (J).trace x = 0) (hx : x ≠ 0) :
    ‖unreadMenuHilbert F π x‖ < ‖x‖ := by
  have hsome : ∃ j, liftNativeEnd (settingProjection (F j)) x ≠ x := by
    by_contra! h
    obtain ⟨c, rfl⟩ := scalar_of_commutes_all x (fixed_commutes_all F hgen x h)
    rw [map_smul, (J).trace_unit_eq_frame_size Native.standardFrame, smul_eq_mul] at ht
    have hc : c = 0 := by norm_num at ht; linarith
    exact hx (by rw [hc, zero_smul])
  obtain ⟨j, hj⟩ := hsome
  have hEval : unreadMenuHilbert F π x = ∑ i, π i • liftNativeEnd (settingChannel (F i)) x := by
    obtain ⟨y, rfl⟩ := Native.coordinateEquiv.surjective x
    simp only [unreadMenuHilbert, liftNativeEnd_apply, LinearMap.sum_apply, Fintype.sum_sigma,
      recordedMenuLetter, conditionalMenuLetter, LinearMap.smul_apply, ← Finset.smul_sum,
      map_sum, map_smul, settingChannel]
  rw [hEval]
  apply (norm_sum_le Finset.univ _).trans_lt
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hπ _).le]
  have hs : (∑ i, π i * ‖liftNativeEnd (settingChannel (F i)) x‖) < (∑ i, π i * ‖x‖) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (settingChannel_norm (F i) x).1 (hπ i).le
    · exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left ((settingChannel_norm (F j) x).2 hj) (hπ j)⟩
  rw [← Finset.sum_mul, hπsum, one_mul] at hs
  exact hs

end FiniteMemory.Discussion
