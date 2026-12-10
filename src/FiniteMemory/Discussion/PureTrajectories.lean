module

public import FiniteMemory.Albert.NineLetter
public import FiniteMemory.Albert.BinaryFilter
public import FiniteMemory.Jordan.Native
public import NativePureStates

@[expose] public section

noncomputable section

open scoped BigOperators
open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert

namespace FiniteMemory.Discussion

/-- Normalized post-measurement update of a positive letter. -/
def normalizedAlbertUpdate (T : Module.End ℝ Albert) (p : Albert) : Albert :=
  (albertTrace (T p))⁻¹ • T p

private theorem positive_trace_of_ne_zero (x : Albert) (hx : IsPositive x) (hn : x ≠ 0) :
    0 < albertTrace x :=
  lt_of_le_of_ne (isPositive_trace_nonnegative x hx)
    (fun he => hn ((isPositive_trace_eq_zero x hx).mp he.symm))

/-- A positive invertible map with positive inverse sends normalized extreme points to
normalized extreme points. -/
theorem normalizedConeUpdate_extreme {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (tr : E →ₗ[ℝ] ℝ)
    (hscale : ∀ (a : ℝ) (x : E), 0 ≤ a → x ∈ C → a • x ∈ C)
    (htrace : ∀ x, x ∈ C → x ≠ 0 → 0 < tr x)
    (T R : Module.End ℝ E) (hT : ∀ x ∈ C, T x ∈ C) (hR : ∀ x ∈ C, R x ∈ C)
    (hRT : R * T = 1) (hTR : T * R = 1)
    (p : E) (hp : p ∈ Set.extremePoints ℝ {x ∈ C | tr x = 1}) :
    0 < tr (T p) ∧ (tr (T p))⁻¹ • T p ∈ Set.extremePoints ℝ {x ∈ C | tr x = 1} := by
  have hpState := (mem_extremePoints_iff_left.mp hp).1
  have hrt x : R (T x) = x := congrArg (fun S : Module.End ℝ E => S x) hRT
  have htr x : T (R x) = x := congrArg (fun S : Module.End ℝ E => S x) hTR
  have hp₀ : p ≠ 0 := fun h => by simpa [h] using hpState.2
  let t := tr (T p)
  have ht : 0 < t := htrace _ (hT _ hpState.1)
    (fun h => hp₀ (by simpa [h] using (hrt p).symm))
  refine ⟨ht, ?_⟩
  apply mem_extremePoints_iff_left.mpr
  refine ⟨⟨hscale _ _ (inv_nonneg.mpr ht.le) (hT _ hpState.1),
    by change tr (t⁻¹ • T p) = 1; rw [map_smul]; exact inv_mul_cancel₀ ht.ne'⟩, ?_⟩
  rintro y hy z hz ⟨a, b, ha, hb, _, hsplit⟩
  let u := tr (R y)
  let v := tr (R z)
  have hRy := hR y hy.1
  have hRz := hR z hz.1
  have hu : 0 < u := htrace _ hRy (fun h => by
    have hz : y = 0 := by simpa [h] using (htr y).symm
    simpa [hz, map_zero] using hy.2)
  have hv : 0 < v := htrace _ hRz (fun h => by
    have hz' : z = 0 := by simpa [h] using (htr z).symm
    simpa [hz', map_zero] using hz.2)
  have hrescale : (t * a * u) • (u⁻¹ • R y) + (t * b * v) • (v⁻¹ • R z) = p := by
    have h := congrArg (fun x => t • R x) hsplit
    change t • R (a • y + b • z) = t • R (t⁻¹ • T p) at h
    simp only [map_add, map_smul, smul_add, smul_smul, hrt] at h
    rw [mul_inv_cancel₀ ht.ne', one_smul] at h
    simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hu.ne', mul_inv_cancel₀ hv.ne', mul_one]
    simpa [mul_assoc] using h
  have hsum : t * a * u + t * b * v = 1 := by
    have h := congrArg tr hrescale
    simp only [map_add, map_smul, smul_eq_mul, hpState.2] at h
    change t * a * u * (u⁻¹ * u) + t * b * v * (v⁻¹ * v) = 1 at h
    simpa only [inv_mul_cancel₀ hu.ne', inv_mul_cancel₀ hv.ne', mul_one] using h
  have he : u⁻¹ • R y = p :=
    (mem_extremePoints_iff_left.mp hp).2
      (u⁻¹ • R y) ⟨hscale _ _ (inv_nonneg.mpr hu.le) hRy,
        by rw [map_smul]; exact inv_mul_cancel₀ hu.ne'⟩
      (v⁻¹ • R z) ⟨hscale _ _ (inv_nonneg.mpr hv.le) hRz,
        by rw [map_smul]; exact inv_mul_cancel₀ hv.ne'⟩
      ⟨t*a*u, t*b*v, by positivity, by positivity, hsum, hrescale⟩
  have hyT : u⁻¹ • y = T p := by
    have h := congrArg T he
    simpa only [map_smul, htr] using h
  have huT : u⁻¹ = t := by
    simpa only [map_smul, smul_eq_mul, hy.2, mul_one] using congrArg tr hyT
  change y = t⁻¹ • T p
  rw [← hyT, ← huT, smul_smul, inv_mul_cancel₀ (inv_ne_zero hu.ne'), one_smul]

/-- Positive order isomorphisms preserve the normalized atom rays. -/
theorem normalizedAlbertUpdate_isAtom (T R : Module.End ℝ Albert)
    (hT : ∀ x, IsPositive x → IsPositive (T x))
    (hR : ∀ x, IsPositive x → IsPositive (R x))
    (hRT : R * T = 1) (hTR : T * R = 1) (p : Albert) (hp : IsAtom p) :
    0 < albertTrace (T p) ∧ IsAtom (normalizedAlbertUpdate T p) := by
  have h := normalizedConeUpdate_extreme {x | IsPositive x} Jordan.Native.nativeTrace
    isPositive_smul (fun x hx hne => (Jordan.Native.nativeTrace_apply x).symm ▸
      positive_trace_of_ne_zero x hx hne) T R hT hR hRT hTR p
    (by simpa only [Jordan.Native.nativeTrace_apply, Set.mem_ofPred_eq, IsDensity] using (nativePureState_iff_atom p).mpr hp)
  refine ⟨by simpa only [Jordan.Native.nativeTrace_apply] using h.1, (nativePureState_iff_atom _).mp ?_⟩
  simpa only [Jordan.Native.nativeTrace_apply, Set.mem_ofPred_eq, IsDensity, normalizedAlbertUpdate] using h.2

theorem nineLetterMap_eq_binaryFilter (a : NineLetter) :
    nineLetterMap a = (5/18 : ℝ) • binaryFilter 2 (nineLetterAtom a) true := by
  ext x
  rw [nineLetterMap_apply]
  change (1/18 : ℝ) • quadraticMap (albertUnit + nineLetterAtom a) x =
    (5/18 : ℝ) • quadraticMap (binaryOutcomeElement 2 (nineLetterAtom a) true) x
  have h : binaryOutcomeElement 2 (nineLetterAtom a) true =
      (Real.sqrt 5)⁻¹ • (albertUnit + nineLetterAtom a) := by
    unfold binaryOutcomeElement
    norm_num
  rw [h, quadraticMap_smul_left, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
    smul_smul]
  norm_num

/-- Every nine-letter emission has positive probability and stays on the atom space. -/
theorem nineLetter_pureStep (a : NineLetter) (p : Albert) (hp : IsAtom p) :
    0 < albertTrace (nineLetterMap a p) ∧ IsAtom (normalizedAlbertUpdate (nineLetterMap a) p) := by
  have ha : IsAtom (nineLetterAtom a) := (rationalFrames a.1).atoms a.2
  let R := (45/2 : ℝ) • binaryFilter 2 (nineLetterAtom a) false
  apply normalizedAlbertUpdate_isAtom _ R (fun x hx => nineLetterMap_positive a hx)
    (fun x hx => isPositive_smul _ _ (by norm_num) (isPositive_quadraticMap _ x hx)) _ _ p hp
  · rw [nineLetterMap_eq_binaryFilter, smul_mul_smul]
    change ((45/2 : ℝ)*(5/18)) • (binaryFilter 2 _ false * binaryFilter 2 _ (!false)) = _
    rw [binaryFilter_pair _ _ ha, smul_smul]
    norm_num
  · rw [nineLetterMap_eq_binaryFilter, smul_mul_smul]
    change ((5/18 : ℝ)*(45/2)) • (binaryFilter 2 _ true * binaryFilter 2 _ (!true)) = _
    rw [binaryFilter_pair _ _ ha, smul_smul]
    norm_num

/-- A positive depolarizing update sends every pure state to the same mixed state. -/
def nativeDepolarizing : Module.End ℝ Albert :=
  Jordan.Native.nativeTrace.smulRight tracialStart

theorem nativeDepolarizing_positive (x : Albert) (hx : IsPositive x) :
    IsPositive (nativeDepolarizing x) :=
  isPositive_smul _ _ ((Jordan.Native.nativeTrace_apply x).symm ▸ isPositive_trace_nonnegative x hx)
    tracialStart_density.1

theorem nativeDepolarizing_not_pure (p : Albert) (hp : IsAtom p) :
    ¬ IsAtom (normalizedAlbertUpdate nativeDepolarizing p) := by
  have hD : nativeDepolarizing p = tracialStart := by
    change Jordan.Native.nativeTrace p • tracialStart = _
    rw [Jordan.Native.nativeTrace_apply, hp.2, one_smul]
  rw [normalizedAlbertUpdate, hD, tracialStart_density.2, inv_one, one_smul]
  intro h
  have he := h.1
  simp only [tracialStart, jordanMul_smul_left, jordanMul_smul_right,
    jordanMul_albertUnit_left] at he
  have ht := congrArg albertTrace he
  simp only [albertTrace_smul] at ht
  have hu := tracialStart_density.2
  change albertTrace ((1/3 : ℝ) • albertUnit) = 1 at hu
  rw [albertTrace_smul] at hu
  linarith

end FiniteMemory.Discussion
