module

public import FiniteMemory.Noise.HiddenAtoms
public import NativeHankelRank

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Noise

open AlbertSequential AlbertSequential.NativeAnalysis

theorem binaryFilter_ne_zero (p : Albert) (hp : IsAtom p) (r : ℝ) (hr : 1 < r)
    (o : Bool) (x : Albert) (hx : x ≠ 0) : Albert.binaryFilter r p o x ≠ 0 := by
  intro he
  have h := congrArg (fun T : Module.End ℝ Albert => T x) (Albert.binaryFilter_pair r p hp (!o))
  have hf : 0 < r := by linarith
  simp only [mul_apply_eq_comp, Bool.not_not, he, map_zero, LinearMap.smul_apply] at h
  exact (smul_ne_zero (by positivity : (r^2/(1+r^2)^2 : ℝ) ≠ 0) hx) (by simpa using h.symm)

theorem binaryFilter_trace_pos (p : Albert) (hp : IsAtom p) (r : ℝ) (hr : 1 < r)
    (o : Bool) (x : Albert) (hx : IsPositive x) (hx₀ : x ≠ 0) :
    0 < albertTrace (Albert.binaryFilter r p o x) := by
  have hpos : IsPositive (Albert.binaryFilter r p o x) := isPositive_quadraticMap _ _ hx
  have hne := binaryFilter_ne_zero p hp r hr o x hx₀
  exact lt_of_le_of_ne (isPositive_trace_nonnegative _ hpos)
    (fun hz => hne ((isPositive_trace_eq_zero _ hpos).mp hz.symm))

theorem averagedBinaryLetter_trace_pos {m : ℕ} (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j))
    (r π : Fin m → ℝ) (hr : ∀ j, 1 < r j) (hπ : ∀ j, 0 < π j)
    (hπsum : ∑ j, π j = 1) (o : Bool) (x : Albert) (hx : IsPositive x) (hx₀ : x ≠ 0) :
    0 < albertTrace (averagedBinaryLetter p r π o x) := by
  have hm : 0 < m := by
    by_contra! hm
    have he : m = 0 := by omega
    subst m
    simp at hπsum
  rw [← Jordan.Native.nativeTrace_apply]
  simp only [averagedBinaryLetter, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, smul_eq_mul, Jordan.Native.nativeTrace_apply]
  have hterm (j : Fin m) : 0 < π j * albertTrace (Albert.binaryFilter (r j) (p j) o x) :=
    mul_pos (hπ j) (binaryFilter_trace_pos _ (hp j) _ (hr j) o x hx hx₀)
  exact lt_of_lt_of_le (hterm ⟨0, hm⟩)
    (Finset.single_le_sum (fun j _ => (hterm j).le) (Finset.mem_univ _))

theorem quadratic_split_action (p x : Albert) (hp : jordanMul p p = p) (α β : ℝ) :
    quadraticMap (α • p + β • (albertUnit - p)) x =
      β^2 • x + (2 * β * (α - β)) • jordanMul p x + (α - β)^2 • quadraticMap p x := by
  rw [show α • p + β • (albertUnit - p) = β • albertUnit + (α - β) • p by module]
  simp only [quadraticMap, jordanMul_add_left, jordanMul_add_right, jordanMul_smul_left,
    jordanMul_smul_right, jordanMul_albertUnit_left, jordanMul_albertUnit_right, hp]
  module

theorem binaryFilter_expansion (p : Albert) (hp : IsAtom p) (r : ℝ) (hr : 1 < r) (o : Bool) :
    ∃ α β : ℝ, α ≠ β ∧ ∀ x, Albert.binaryFilter r p o x =
      β^2 • x + (2 * β * (α - β)) • jordanMul p x + (α - β)^2 • quadraticMap p x := by
  let s := Real.sqrt (1+r^2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hne : r / s ≠ 1 / s := by
    intro h
    have he := (div_left_inj₀ hs.ne').mp h
    linarith
  cases o
  · refine ⟨1 / s, r / s, hne.symm, fun x => ?_⟩
    rw [Albert.binaryFilter, quadraticMapLinear_apply, Albert.binaryOutcomeElement_eq_split]
    exact quadratic_split_action p x hp.1 _ _
  · refine ⟨r / s, 1 / s, hne, fun x => ?_⟩
    rw [Albert.binaryFilter, quadraticMapLinear_apply, Albert.binaryOutcomeElement_eq_split]
    exact quadratic_split_action p x hp.1 _ _

theorem averagedBinaryLetter_selfAdjoint {m : ℕ} (p : Fin m → Albert)
    (r π : Fin m → ℝ) (o : Bool) (x y : Albert) :
    tracePairing (averagedBinaryLetter p r π o x) y =
      tracePairing x (averagedBinaryLetter p r π o y) := by
  simp only [averagedBinaryLetter, LinearMap.sum_apply, LinearMap.smul_apply,
    tracePairing_sum_smul_left, tracePairing_sum_smul_right,
    Albert.binaryFilter, quadraticMapLinear_apply, quadraticMap_self_adjoint]

/-- On a generating set of settings an averaged outcome takes an atom off every rank-one ray. -/
theorem averagedBinaryLetter_atom_not_ray {m : ℕ}
    (p : Fin m → Albert) (hp : ∀ j, IsAtom (p j)) (hgen : GeneratesAlbert p)
    (r π : Fin m → ℝ) (hr : ∀ j, 1 < r j) (hπ : ∀ j, 0 < π j)
    (o : Bool) (x q : Albert) (hx : IsAtom x) (hq : IsAtom q) (c₀ : ℝ) :
    averagedBinaryLetter p r π o x ≠ c₀ • q := by
  classical
  intro hEq
  let Y (j : Fin m) := Albert.binaryFilter (r j) (p j) o x
  have hY (j : Fin m) : IsPositive (Y j) := isPositive_quadraticMap _ _ (isPositive_idempotent x hx.1)
  have hX : x ≠ 0 := native_atom_ne_zero x hx
  have hYne (j : Fin m) : Y j ≠ 0 := binaryFilter_ne_zero _ (hp j) _ (hr j) o _ hX
  have hcomp : IsPositive (albertUnit - q) := isPositive_idempotent _ (complementary_idempotent q hq.1)
  have hqcomp : tracePairing (albertUnit - q) q = 0 := by
    rw [tracePairing, jordanMul_sub_left, jordanMul_albertUnit_left, hq.1, sub_self, albertTrace_zero]
  have hSumZero : (∑ j, π j * tracePairing (albertUnit - q) (Y j)) = 0 := by
    have h := congrArg (tracePairing (albertUnit - q)) hEq
    simp only [averagedBinaryLetter, LinearMap.sum_apply, LinearMap.smul_apply] at h
    change tracePairing (albertUnit - q) (∑ j, π j • Y j) = _ at h
    rwa [tracePairing_sum_smul_right, tracePairing_smul_right, hqcomp, mul_zero] at h
  have hTerm (j : Fin m) : 0 ≤ π j * tracePairing (albertUnit - q) (Y j) :=
    mul_nonneg (hπ j).le (tracePairing_positive_nonnegative _ _ hcomp (hY j))
  have hRay (j : Fin m) : Y j = albertTrace (Y j) • q := by
    have hb := Finset.single_le_sum (fun i _ => hTerm i) (Finset.mem_univ j)
    rw [hSumZero] at hb
    exact ray_of_complement_pairing_zero q _ hq (hY j)
      ((mul_eq_zero.mp (le_antisymm hb (hTerm j))).resolve_left (hπ j).ne')
  have hCross (z : Albert) (hzx : jordanMul x z = 0) (hzq : tracePairing z q = 0) (j : Fin m) :
      tracePairing z (p j) * tracePairing (p j) x = 0 := by
    have hzx' : tracePairing z x = 0 := by
      rw [tracePairing, jordanMul_comm z x, hzx, albertTrace_zero]
    have hzj : tracePairing z (jordanMul (p j) x) = 0 := by
      rw [jordanMul_comm (p j) x, ← tracePairing_associative, jordanMul_comm z x,
        hzx, tracePairing, jordanMul_zero_left, albertTrace_zero]
    obtain ⟨α, β, hne, hfilter⟩ := binaryFilter_expansion _ (hp j) _ (hr j) o
    have h := congrArg (tracePairing z) (hRay j)
    change tracePairing z (Albert.binaryFilter (r j) (p j) o x) =
      tracePairing z (albertTrace (Y j) • q) at h
    rw [tracePairing_smul_right, hzq, mul_zero, hfilter x,
      tracePairing_add_right, tracePairing_add_right, tracePairing_smul_right,
      tracePairing_smul_right, tracePairing_smul_right, hzx', hzj, mul_zero,
      mul_zero, zero_add, zero_add, NativeAnalysis.quadraticMap_atom _ _ (hp j),
      tracePairing_smul_right] at h
    have hd : (α - β)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
    have hh := (mul_eq_zero.mp h).resolve_left hd
    rwa [mul_comm] at hh
  by_cases he : q = x
  · subst q
    apply (not_generates_of_line p x hx ?_) hgen
    intro j
    apply (mem_lineSubalgebra_iff x hx (p j)).mpr
    by_cases hj : tracePairing (p j) x = 0
    · rw [tracePairing_comm x (p j), hj, zero_smul]
      exact (tracePairing_eq_zero_iff_jordanMul_eq_zero_of_isPositive x (p j) hx
        (isPositive_idempotent _ (hp j).1)).mp (by rw [tracePairing_comm]; exact hj)
    · obtain ⟨a,b,_,_,_,hs,_⟩ := nativeCorner_spectralAtoms x hx 0
      have ha₀ : jordanMul x a = 0 := a.property
      have hb₀ : jordanMul x b = 0 := b.property
      have ha : tracePairing (a : Albert) (p j) = 0 := by
        apply (mul_eq_zero.mp (hCross a ha₀ ?_ j)).resolve_right hj
        rw [tracePairing, jordanMul_comm, ha₀, albertTrace_zero]
      have hb : tracePairing (b : Albert) (p j) = 0 := by
        apply (mul_eq_zero.mp (hCross b hb₀ ?_ j)).resolve_right hj
        rw [tracePairing, jordanMul_comm, hb₀, albertTrace_zero]
      have hc : (a : Albert) + (b : Albert) = albertUnit - x := congrArg Subtype.val hs
      have hzero : tracePairing (albertUnit - x) (p j) = 0 := by
        rw [← hc, tracePairing_add_left, ha, hb, add_zero]
      have hray := ray_of_complement_pairing_zero x (p j) hx
        (isPositive_idempotent _ (hp j).1) hzero
      rw [(hp j).2, one_smul] at hray
      rw [hray, hx.1, tracePairing_atom_self _ hx, one_smul]
  · obtain ⟨z, hz, hzx, hzq⟩ := exists_common_orthogonal_atom x q hx hq
    apply (not_generates_of_line p z hz ?_) hgen
    intro j
    have hpjx : tracePairing (p j) x ≠ 0 := by
      intro hj
      have hzj := (tracePairing_eq_zero_iff_jordanMul_eq_zero_of_isPositive (p j) x
        (hp j) (isPositive_idempotent _ hx.1)).mp hj
      let c := if o then 1/(1 + r j^2) else r j^2/(1 + r j^2)
      have hy : Y j = c • x := Albert.binaryFilter_peirce_zero _ _ (hp j) o x hzj
      have hc : c ≠ 0 := fun h => hYne j (by rw [hy, h, zero_smul])
      have hyt : albertTrace (Y j) = c := by rw [hy, albertTrace_smul, hx.2, mul_one]
      have h := hRay j
      rw [hyt, hy] at h
      exact he ((smul_right_injective Albert hc h).symm)
    have hzj := (mul_eq_zero.mp (hCross z hzx hzq j)).resolve_right hpjx
    apply (mem_lineSubalgebra_iff z hz (p j)).mpr
    rw [hzj, zero_smul]
    exact (tracePairing_eq_zero_iff_jordanMul_eq_zero_of_isPositive z (p j) hz
      (isPositive_idempotent _ (hp j).1)).mp hzj

end FiniteMemory.Noise
