module

public import AcceptedRootAtomAdapter
public import NativeAutomorphisms
public import NativeWordPositivity

/-! Native binary outcome elements and their three Peirce eigenvalues. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential AlbertSequential.NativeAnalysis

def binaryOutcomeElement (r : ℝ) (p : Albert) (yes : Bool) : Albert :=
  if yes then (Real.sqrt (1 + r^2))⁻¹ • (albertUnit + (r-1) • p)
  else (Real.sqrt (1 + r^2))⁻¹ • (r • albertUnit - (r-1) • p)

def binaryFilter (r : ℝ) (p : Albert) (yes : Bool) : Module.End ℝ Albert :=
  quadraticMapLinear (binaryOutcomeElement r p yes)

theorem binaryOutcomeElement_eq_split (r : ℝ) (p : Albert) (yes : Bool) :
    binaryOutcomeElement r p yes =
      (if yes then r / Real.sqrt (1+r^2) else 1 / Real.sqrt (1+r^2)) • p +
      (if yes then 1 / Real.sqrt (1+r^2) else r / Real.sqrt (1+r^2)) • (albertUnit - p) := by
  cases yes <;> simp only [binaryOutcomeElement, Bool.false_eq_true, ↓reduceIte, div_eq_mul_inv] <;> module

private theorem split_mul_eigen (p x : Albert) (a b l : ℝ) (h : jordanMul p x = l • x) :
    jordanMul (a • p + b • (albertUnit - p)) x = (b + (a-b)*l) • x := by
  simp only [jordanMul_add_left, jordanMul_smul_left, jordanMul_sub_left, jordanMul_albertUnit_left, h]
  module

theorem split_idempotent_square (p : Albert) (hp : jordanMul p p = p) (a b : ℝ) :
    jordanMul (a • p + b • (albertUnit - p)) (a • p + b • (albertUnit - p)) =
      (a^2 : ℝ) • p + (b^2 : ℝ) • (albertUnit - p) := by
  simp only [jordanMul_add_left, jordanMul_add_right, jordanMul_smul_left, jordanMul_smul_right,
    jordanMul_sub_left, jordanMul_sub_right, jordanMul_albertUnit_left, jordanMul_albertUnit_right, hp]
  module

theorem quadratic_split_eigen (p : Albert) (hp : jordanMul p p = p) (x : Albert)
    (a b l : ℝ) (h : jordanMul p x = l • x) :
    quadraticMap (a • p + b • (albertUnit - p)) x =
      (2 * (b + (a-b)*l)^2 - (b^2 + (a^2-b^2)*l)) • x := by
  unfold quadraticMap
  rw [split_idempotent_square _ hp, split_mul_eigen p x a b l h, jordanMul_smul_right,
    split_mul_eigen p x a b l h, split_mul_eigen p x (a^2) (b^2) l h]
  module

private theorem sqrt_strength_mul (r : ℝ) :
    Real.sqrt (1+r^2) * Real.sqrt (1+r^2) = 1+r^2 :=
  Real.mul_self_sqrt (by positivity)

theorem binaryFilter_peirce_one (r : ℝ) (p : Albert) (hp : IsAtom p) (o : Bool)
    (x : Albert) (hx : jordanMul p x = x) :
    binaryFilter r p o x = (if o then r^2/(1+r^2) else 1/(1+r^2)) • x := by
  rw [binaryFilter, quadraticMapLinear_apply, binaryOutcomeElement_eq_split,
    quadratic_split_eigen p hp.1 x _ _ 1 (by simpa only [one_smul] using hx)]
  congr 1
  have he (a b : ℝ) : 2 * (b + (a-b)*1)^2 - (b^2 + (a^2-b^2)*1) = a^2 := by ring
  rw [he]
  cases o <;> simp only [Bool.false_eq_true, ↓reduceIte, div_pow, one_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 1+r^2)]

theorem binaryFilter_peirce_zero (r : ℝ) (p : Albert) (hp : IsAtom p) (o : Bool)
    (x : Albert) (hx : jordanMul p x = 0) :
    binaryFilter r p o x = (if o then 1/(1+r^2) else r^2/(1+r^2)) • x := by
  rw [binaryFilter, quadraticMapLinear_apply, binaryOutcomeElement_eq_split,
    quadratic_split_eigen p hp.1 x _ _ 0 (by simpa only [zero_smul] using hx)]
  congr 1
  cases o <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero,
    div_pow, Real.sq_sqrt (by positivity : 0 ≤ 1+r^2)] <;> ring

theorem binaryFilter_peirce_half (r : ℝ) (p : Albert) (hp : IsAtom p) (o : Bool)
    (x : Albert) (hx : jordanMul p x = (1/2 : ℝ) • x) :
    binaryFilter r p o x = (r/(1+r^2)) • x := by
  rw [binaryFilter, quadraticMapLinear_apply, binaryOutcomeElement_eq_split,
    quadratic_split_eigen p hp.1 x _ _ (1/2) hx]
  congr 1
  have hmul (a b : ℝ) : 2 * (b + (a-b)*(1/2))^2 -
      (b^2+(a^2-b^2)*(1/2)) = a*b := by ring
  rw [hmul]
  cases o <;> simp only [Bool.false_eq_true, ↓reduceIte, div_mul_div_comm, one_mul, mul_one,
    sqrt_strength_mul]

/-- Either temporal order of the two different outcomes has the same scalar update. -/
theorem binaryFilter_pair (r : ℝ) (p : Albert) (hp : IsAtom p) (o : Bool) :
    binaryFilter r p o * binaryFilter r p (!o) =
      (r^2/(1+r^2)^2 : ℝ) • (1 : Module.End ℝ Albert) := by
  ext x
  let a := quadraticMap p x
  let b := (4 : ℝ) • (jordanMul p x - jordanMul p (jordanMul p x))
  let c := quadraticMap (albertUnit - p) x
  obtain ⟨hs, ha, hb, hc⟩ : a+b+c=x ∧ jordanMul p a=a ∧
      jordanMul p b=(1/2 : ℝ) • b ∧ jordanMul p c=0 := peirce_decomposition hp.1 x
  have uA : binaryFilter r p o (binaryFilter r p (!o) a) = (r^2/(1+r^2)^2 : ℝ) • a := by
    rw [binaryFilter_peirce_one r p hp (!o) a ha, map_smul,
      binaryFilter_peirce_one r p hp o a ha, smul_smul]
    cases o <;> simp <;> congr 1 <;> field_simp
  have uB : binaryFilter r p o (binaryFilter r p (!o) b) = (r^2/(1+r^2)^2 : ℝ) • b := by
    rw [binaryFilter_peirce_half r p hp (!o) b hb, map_smul,
      binaryFilter_peirce_half r p hp o b hb, smul_smul]
    congr 1
    field_simp
  have uC : binaryFilter r p o (binaryFilter r p (!o) c) = (r^2/(1+r^2)^2 : ℝ) • c := by
    rw [binaryFilter_peirce_zero r p hp (!o) c hc, map_smul,
      binaryFilter_peirce_zero r p hp o c hc, smul_smul]
    cases o <;> simp <;> congr 1 <;> field_simp
  change binaryFilter r p o (binaryFilter r p (!o) x) = (r^2/(1+r^2)^2 : ℝ) • x
  rw [← hs]
  simp only [map_add, uA, uB, uC, smul_add]

theorem binaryOutcome_square_sum (r : ℝ) (p : Albert) (hp : IsAtom p) :
    jordanMul (binaryOutcomeElement r p true) (binaryOutcomeElement r p true) +
      jordanMul (binaryOutcomeElement r p false) (binaryOutcomeElement r p false) = albertUnit := by
  simp only [binaryOutcomeElement_eq_split, ↓reduceIte, Bool.false_eq_true,
    split_idempotent_square _ hp.1, div_pow, one_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 1+r^2)]
  have hden : 1 + r^2 ≠ 0 := (by positivity : 0 < 1+r^2).ne'
  have hcoef : r^2/(1+r^2) + 1/(1+r^2) = (1 : ℝ) := by
    field_simp
    ring
  calc
    _ = (r^2/(1+r^2) + 1/(1+r^2) : ℝ) • p +
        (r^2/(1+r^2) + 1/(1+r^2) : ℝ) • (albertUnit - p) := by module
    _ = _ := by rw [hcoef]; module

theorem binaryFilter_trace_sum (r : ℝ) (p : Albert) (hp : IsAtom p) (x : Albert) :
    albertTrace (binaryFilter r p true x) + albertTrace (binaryFilter r p false x) =
      albertTrace x := by
  simp only [binaryFilter, quadraticMapLinear_apply, albertTrace_quadraticMap,
    ← tracePairing_add_left, binaryOutcome_square_sum r p hp, tracePairing_comm albertUnit,
    tracePairing_unit_right]

theorem binaryFilter_unit_sum (r : ℝ) (p : Albert) (hp : IsAtom p) :
    binaryFilter r p true albertUnit + binaryFilter r p false albertUnit = albertUnit := by
  simp only [binaryFilter, quadraticMapLinear_apply, quadraticMap_unit_argument,
    binaryOutcome_square_sum r p hp]

end FiniteMemory.Albert
