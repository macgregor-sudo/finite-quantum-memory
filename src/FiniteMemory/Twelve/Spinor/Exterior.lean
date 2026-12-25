module

public import FiniteMemory.Twelve.Defs

/-!
The exterior model `Δ = ∧^even ℂ⁵`, `Δ' = ∧^odd ℂ⁵` of the half-spin representation, with
`(e, f) · s = e ∧ s + ι_f s` for `(e, f) ∈ ℂ⁵ ⊕ ℂ⁵`, in explicit coordinates:
spinor index 0 is `∧⁰`, 1–10 are `e_ij` (i<j, lexicographic), 11+k is the 4-form `±e_{[5]∖k}` with
`e_k ∧ (·) = e₀₁₂₃₄`; vector indices 0–4 are `e`, 5–9 are `f`.
Write `s = s₀ + β + γ` with `β` the 2-form and `γ` the 4-form component, and `g ∈ ℂ⁵` for the
coordinate vector of `γ`. The quadratic map is `θ(s) = (−ι_g β, s₀γ − β∧β/2)`, written
`xTheta s = xBF s s`, and `θ(s) · s = 0` is a polynomial identity.

Chart lemmas at points with `s₀ ≠ 0`: with `δ = s₀γ − β∧β/2`, an annihilating vector `n` satisfies
`f ∧ δ = 0`, so `Ann(s)` lies on a line when `δ ≠ 0` and is five-dimensional when `δ = 0`, and
`θ(s) = 0` exactly when `δ = 0`. These give facts (i) and (ii) of step 5 by direct computation,
in place of the cited results of Liu and Manivel. The coordinate formulas were produced by computer
algebra; Lean checks each identity.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Spinor

open FiniteMemory.Twelve Module

def xActF (n : SpinVec) (s : Spinor) : Spinor :=
  ![n 0 * s 0 - n 6 * s 1 - n 7 * s 2 - n 8 * s 3 - n 9 * s 4,
    n 1 * s 0 + n 5 * s 1 - n 7 * s 5 - n 8 * s 6 - n 9 * s 7,
    n 2 * s 0 + n 5 * s 2 + n 6 * s 5 - n 8 * s 8 - n 9 * s 9,
    n 3 * s 0 + n 5 * s 3 + n 6 * s 6 + n 7 * s 8 - n 9 * s 10,
    n 4 * s 0 + n 5 * s 4 + n 6 * s 7 + n 7 * s 9 + n 8 * s 10,
    n 2 * s 10 + n 4 * s 8 + n 6 * s 11 - n 3 * s 9 - n 5 * s 12,
    n 3 * s 7 + n 7 * s 11 - n 1 * s 10 - n 4 * s 6 - n 5 * s 13,
    n 1 * s 9 + n 4 * s 5 + n 8 * s 11 - n 2 * s 7 - n 5 * s 14,
    n 2 * s 6 + n 9 * s 11 - n 1 * s 8 - n 3 * s 5 - n 5 * s 15,
    n 0 * s 10 + n 4 * s 3 + n 7 * s 12 - n 3 * s 4 - n 6 * s 13,
    n 2 * s 4 + n 8 * s 12 - n 0 * s 9 - n 4 * s 2 - n 6 * s 14,
    n 0 * s 8 + n 3 * s 2 + n 9 * s 12 - n 2 * s 3 - n 6 * s 15,
    n 0 * s 7 + n 4 * s 1 + n 8 * s 13 - n 1 * s 4 - n 7 * s 14,
    n 1 * s 3 + n 9 * s 13 - n 0 * s 6 - n 3 * s 1 - n 7 * s 15,
    n 0 * s 5 + n 2 * s 1 + n 9 * s 14 - n 1 * s 2 - n 8 * s 15,
    n 0 * s 11 + n 1 * s 12 + n 2 * s 13 + n 3 * s 14 + n 4 * s 15]

def xBF (s t : Spinor) : SpinVec :=
  ![(1/2) * s 1 * t 12 + (1/2) * s 12 * t 1 + (1/2) * s 13 * t 2 + (1/2) * s 14 * t 3 + (1/2) * s 15 * t 4 + (1/2) * s 2 * t 13 + (1/2) * s 3 * t 14 + (1/2) * s 4 * t 15,
    (1/2) * s 13 * t 5 + (1/2) * s 14 * t 6 + (1/2) * s 15 * t 7 + (1/2) * s 5 * t 13 + (1/2) * s 6 * t 14 + (1/2) * s 7 * t 15 + (-1/2) * s 1 * t 11 + (-1/2) * s 11 * t 1,
    (1/2) * s 14 * t 8 + (1/2) * s 15 * t 9 + (1/2) * s 8 * t 14 + (1/2) * s 9 * t 15 + (-1/2) * s 11 * t 2 + (-1/2) * s 12 * t 5 + (-1/2) * s 2 * t 11 + (-1/2) * s 5 * t 12,
    (1/2) * s 10 * t 15 + (1/2) * s 15 * t 10 + (-1/2) * s 11 * t 3 + (-1/2) * s 12 * t 6 + (-1/2) * s 13 * t 8 + (-1/2) * s 3 * t 11 + (-1/2) * s 6 * t 12 + (-1/2) * s 8 * t 13,
    (-1/2) * s 10 * t 14 + (-1/2) * s 11 * t 4 + (-1/2) * s 12 * t 7 + (-1/2) * s 13 * t 9 + (-1/2) * s 14 * t 10 + (-1/2) * s 4 * t 11 + (-1/2) * s 7 * t 12 + (-1/2) * s 9 * t 13,
    (1/2) * s 0 * t 11 + (1/2) * s 11 * t 0 + (1/2) * s 6 * t 9 + (1/2) * s 9 * t 6 + (-1/2) * s 10 * t 5 + (-1/2) * s 5 * t 10 + (-1/2) * s 7 * t 8 + (-1/2) * s 8 * t 7,
    (1/2) * s 0 * t 12 + (1/2) * s 10 * t 2 + (1/2) * s 12 * t 0 + (1/2) * s 2 * t 10 + (1/2) * s 4 * t 8 + (1/2) * s 8 * t 4 + (-1/2) * s 3 * t 9 + (-1/2) * s 9 * t 3,
    (1/2) * s 0 * t 13 + (1/2) * s 13 * t 0 + (1/2) * s 3 * t 7 + (1/2) * s 7 * t 3 + (-1/2) * s 1 * t 10 + (-1/2) * s 10 * t 1 + (-1/2) * s 4 * t 6 + (-1/2) * s 6 * t 4,
    (1/2) * s 0 * t 14 + (1/2) * s 1 * t 9 + (1/2) * s 14 * t 0 + (1/2) * s 4 * t 5 + (1/2) * s 5 * t 4 + (1/2) * s 9 * t 1 + (-1/2) * s 2 * t 7 + (-1/2) * s 7 * t 2,
    (1/2) * s 0 * t 15 + (1/2) * s 15 * t 0 + (1/2) * s 2 * t 6 + (1/2) * s 6 * t 2 + (-1/2) * s 1 * t 8 + (-1/2) * s 3 * t 5 + (-1/2) * s 5 * t 3 + (-1/2) * s 8 * t 1]

def xIota (s : Spinor) (f : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![-f 1 * s 1 - f 2 * s 2 - f 3 * s 3 - f 4 * s 4,
    f 0 * s 1 - f 2 * s 5 - f 3 * s 6 - f 4 * s 7,
    f 0 * s 2 + f 1 * s 5 - f 3 * s 8 - f 4 * s 9,
    f 0 * s 3 + f 1 * s 6 + f 2 * s 8 - f 4 * s 10,
    f 0 * s 4 + f 1 * s 7 + f 2 * s 9 + f 3 * s 10]

def xPhiF (s : Spinor) (f : Fin 5 → ℂ) : SpinVec :=
  ![f 1 * s 1 + f 2 * s 2 + f 3 * s 3 + f 4 * s 4,
    f 2 * s 5 + f 3 * s 6 + f 4 * s 7 - f 0 * s 1,
    f 3 * s 8 + f 4 * s 9 - f 0 * s 2 - f 1 * s 5,
    f 4 * s 10 - f 0 * s 3 - f 1 * s 6 - f 2 * s 8,
    -f 0 * s 4 - f 1 * s 7 - f 2 * s 9 - f 3 * s 10,
    f 0 * s 0,
    f 1 * s 0,
    f 2 * s 0,
    f 3 * s 0,
    f 4 * s 0]


theorem xActF_add_left (a b : SpinVec) (s : Spinor) : xActF (a + b) s = xActF a s + xActF b s := by
  funext i; fin_cases i <;> simp [xActF] <;> ring
theorem xActF_smul_left (c : ℂ) (a : SpinVec) (s : Spinor) : xActF (c • a) s = c • xActF a s := by
  funext i; fin_cases i <;> simp [xActF] <;> ring
theorem xActF_add_right (a : SpinVec) (s t : Spinor) : xActF a (s + t) = xActF a s + xActF a t := by
  funext i; fin_cases i <;> simp [xActF] <;> ring
theorem xActF_smul_right (c : ℂ) (a : SpinVec) (s : Spinor) : xActF a (c • s) = c • xActF a s := by
  funext i; fin_cases i <;> simp [xActF] <;> ring

def xAct : SpinVec →ₗ[ℂ] Spinor →ₗ[ℂ] Spinor :=
  LinearMap.mk₂ ℂ xActF xActF_add_left xActF_smul_left xActF_add_right xActF_smul_right

theorem xAct_apply (n : SpinVec) (s : Spinor) : xAct n s = xActF n s := rfl

theorem xBF_add_left (a b t : Spinor) : xBF (a + b) t = xBF a t + xBF b t := by
  funext i; fin_cases i <;> simp [xBF] <;> ring
theorem xBF_smul_left (c : ℂ) (a t : Spinor) : xBF (c • a) t = c • xBF a t := by
  funext i; fin_cases i <;> simp [xBF] <;> ring
theorem xBF_add_right (a s t : Spinor) : xBF a (s + t) = xBF a s + xBF a t := by
  funext i; fin_cases i <;> simp [xBF] <;> ring
theorem xBF_smul_right (c : ℂ) (a s : Spinor) : xBF a (c • s) = c • xBF a s := by
  funext i; fin_cases i <;> simp [xBF] <;> ring

/-- The symmetric bilinear map with `θ(s) = xB s s`. -/
def xB : Spinor →ₗ[ℂ] Spinor →ₗ[ℂ] SpinVec :=
  LinearMap.mk₂ ℂ xBF xBF_add_left xBF_smul_left xBF_add_right xBF_smul_right

theorem xB_apply (s t : Spinor) : xB s t = xBF s t := rfl

/-- The quadratic map `θ`. -/
@[irreducible] def xTheta (s : Spinor) : SpinVec := xBF s s

theorem xBF_comm (s t : Spinor) : xBF s t = xBF t s := by
  funext i; fin_cases i <;> simp [xBF] <;> ring

theorem xTheta_add (s t : Spinor) : xTheta (s + t) = xTheta s + xTheta t + (2 : ℂ) • xBF s t := by
  funext i; fin_cases i <;> simp [xTheta, xBF] <;> ring

/-- `θ(s) · s = 0`. -/
theorem xTheta_annihil (s : Spinor) : xActF (xTheta s) s = 0 := by
  funext i; fin_cases i <;> simp [xActF, xTheta, xBF] <;> ring

/-- The annihilator of `s` in the exterior model. -/
def xAnn (s : Spinor) : Submodule ℂ SpinVec := LinearMap.ker (xAct.flip s)

theorem mem_xAnn {s : Spinor} {n : SpinVec} : n ∈ xAnn s ↔ xActF n s = 0 := by
  simp [xAnn, xAct_apply]

theorem xTheta_mem_xAnn (s : Spinor) : xTheta s ∈ xAnn s := mem_xAnn.2 (xTheta_annihil s)

def fpart (n : SpinVec) : Fin 5 → ℂ := ![n 5, n 6, n 7, n 8, n 9]
def dpart (s : Spinor) : Fin 5 → ℂ := ![xTheta s 5, xTheta s 6, xTheta s 7, xTheta s 8, xTheta s 9]

theorem xPhiF_add (s : Spinor) (f g : Fin 5 → ℂ) : xPhiF s (f + g) = xPhiF s f + xPhiF s g := by
  funext i; fin_cases i <;> simp [xPhiF] <;> ring
theorem xPhiF_smul (s : Spinor) (c : ℂ) (f : Fin 5 → ℂ) : xPhiF s (c • f) = c • xPhiF s f := by
  funext i; fin_cases i <;> simp [xPhiF] <;> ring

/-- `f ↦ (−ι_f β, s₀ f)`, whose image is the annihilator when `s₀ ≠ 0` and `θ(s) = 0`. -/
def xPhi (s : Spinor) : (Fin 5 → ℂ) →ₗ[ℂ] SpinVec where
  toFun := xPhiF s
  map_add' := xPhiF_add s
  map_smul' := xPhiF_smul s

theorem xPhi_apply (s : Spinor) (f : Fin 5 → ℂ) : xPhi s f = xPhiF s f := rfl

theorem xPhi_injective {s : Spinor} (hs : s 0 ≠ 0) : Function.Injective (xPhi s) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, xPhi_apply] at hf
  have h := fun i => congrFun hf i
  simp only [xPhiF, Matrix.cons_val, Pi.zero_apply] at h
  rw [Submodule.mem_bot]
  funext k
  fin_cases k
  · simpa [hs] using h 5
  · simpa [hs] using h 6
  · simpa [hs] using h 7
  · simpa [hs] using h 8
  · simpa [hs] using h 9

theorem smul_eq_phi {s : Spinor} {n : SpinVec} (h : xActF n s = 0) :
    s 0 • n = xPhiF s (fpart n) := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  have e8 := congrFun h 8
  have e9 := congrFun h 9
  have e10 := congrFun h 10
  have e11 := congrFun h 11
  have e12 := congrFun h 12
  have e13 := congrFun h 13
  have e14 := congrFun h 14
  have e15 := congrFun h 15
  simp only [xActF, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  funext j
  fin_cases j
  · simp [xPhiF, xIota, fpart]; linear_combination e0
  · simp [xPhiF, xIota, fpart]; linear_combination e1
  · simp [xPhiF, xIota, fpart]; linear_combination e2
  · simp [xPhiF, xIota, fpart]; linear_combination e3
  · simp [xPhiF, xIota, fpart]; linear_combination e4
  · simp [xPhiF, fpart] <;> ring
  · simp [xPhiF, fpart] <;> ring
  · simp [xPhiF, fpart] <;> ring
  · simp [xPhiF, fpart] <;> ring
  · simp [xPhiF, fpart] <;> ring

theorem ann_rel01 {s : Spinor} {n : SpinVec} (h : xActF n s = 0) :
    n 5 * xTheta s 6 = n 6 * xTheta s 5 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  have e8 := congrFun h 8
  have e9 := congrFun h 9
  have e10 := congrFun h 10
  have e11 := congrFun h 11
  have e12 := congrFun h 12
  have e13 := congrFun h 13
  have e14 := congrFun h 14
  have e15 := congrFun h 15
  simp only [xActF, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  simp only [xTheta, xBF, Matrix.cons_val]
  linear_combination (s 10) * e2 + (-s 9) * e3 + (s 8) * e4 + (-s 0) * e5

theorem ann_rel02 {s : Spinor} {n : SpinVec} (h : xActF n s = 0) :
    n 5 * xTheta s 7 = n 7 * xTheta s 5 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  have e8 := congrFun h 8
  have e9 := congrFun h 9
  have e10 := congrFun h 10
  have e11 := congrFun h 11
  have e12 := congrFun h 12
  have e13 := congrFun h 13
  have e14 := congrFun h 14
  have e15 := congrFun h 15
  simp only [xActF, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  simp only [xTheta, xBF, Matrix.cons_val]
  linear_combination (-s 10) * e1 + (s 7) * e3 + (-s 6) * e4 + (-s 0) * e6

theorem ann_rel03 {s : Spinor} {n : SpinVec} (h : xActF n s = 0) :
    n 5 * xTheta s 8 = n 8 * xTheta s 5 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  have e8 := congrFun h 8
  have e9 := congrFun h 9
  have e10 := congrFun h 10
  have e11 := congrFun h 11
  have e12 := congrFun h 12
  have e13 := congrFun h 13
  have e14 := congrFun h 14
  have e15 := congrFun h 15
  simp only [xActF, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  simp only [xTheta, xBF, Matrix.cons_val]
  linear_combination (s 9) * e1 + (-s 7) * e2 + (s 5) * e4 + (-s 0) * e7

theorem ann_rel04 {s : Spinor} {n : SpinVec} (h : xActF n s = 0) :
    n 5 * xTheta s 9 = n 9 * xTheta s 5 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  have e8 := congrFun h 8
  have e9 := congrFun h 9
  have e10 := congrFun h 10
  have e11 := congrFun h 11
  have e12 := congrFun h 12
  have e13 := congrFun h 13
  have e14 := congrFun h 14
  have e15 := congrFun h 15
  simp only [xActF, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  simp only [xTheta, xBF, Matrix.cons_val]
  linear_combination (-s 8) * e1 + (s 6) * e2 + (-s 5) * e3 + (-s 0) * e8

theorem ann_rel12 {s : Spinor} {n : SpinVec} (h : xActF n s = 0) :
    n 6 * xTheta s 7 = n 7 * xTheta s 6 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  have e8 := congrFun h 8
  have e9 := congrFun h 9
  have e10 := congrFun h 10
  have e11 := congrFun h 11
  have e12 := congrFun h 12
  have e13 := congrFun h 13
  have e14 := congrFun h 14
  have e15 := congrFun h 15
  simp only [xActF, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  simp only [xTheta, xBF, Matrix.cons_val]
  linear_combination (s 10) * e0 + (-s 4) * e3 + (s 3) * e4 + (-s 0) * e9

theorem ann_rel13 {s : Spinor} {n : SpinVec} (h : xActF n s = 0) :
    n 6 * xTheta s 8 = n 8 * xTheta s 6 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  have e8 := congrFun h 8
  have e9 := congrFun h 9
  have e10 := congrFun h 10
  have e11 := congrFun h 11
  have e12 := congrFun h 12
  have e13 := congrFun h 13
  have e14 := congrFun h 14
  have e15 := congrFun h 15
  simp only [xActF, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  simp only [xTheta, xBF, Matrix.cons_val]
  linear_combination (-s 9) * e0 + (s 4) * e2 + (-s 2) * e4 + (-s 0) * e10

theorem ann_rel14 {s : Spinor} {n : SpinVec} (h : xActF n s = 0) :
    n 6 * xTheta s 9 = n 9 * xTheta s 6 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  have e8 := congrFun h 8
  have e9 := congrFun h 9
  have e10 := congrFun h 10
  have e11 := congrFun h 11
  have e12 := congrFun h 12
  have e13 := congrFun h 13
  have e14 := congrFun h 14
  have e15 := congrFun h 15
  simp only [xActF, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  simp only [xTheta, xBF, Matrix.cons_val]
  linear_combination (s 8) * e0 + (-s 3) * e2 + (s 2) * e3 + (-s 0) * e11

theorem ann_rel23 {s : Spinor} {n : SpinVec} (h : xActF n s = 0) :
    n 7 * xTheta s 8 = n 8 * xTheta s 7 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  have e8 := congrFun h 8
  have e9 := congrFun h 9
  have e10 := congrFun h 10
  have e11 := congrFun h 11
  have e12 := congrFun h 12
  have e13 := congrFun h 13
  have e14 := congrFun h 14
  have e15 := congrFun h 15
  simp only [xActF, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  simp only [xTheta, xBF, Matrix.cons_val]
  linear_combination (s 7) * e0 + (-s 4) * e1 + (s 1) * e4 + (-s 0) * e12

theorem ann_rel24 {s : Spinor} {n : SpinVec} (h : xActF n s = 0) :
    n 7 * xTheta s 9 = n 9 * xTheta s 7 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  have e8 := congrFun h 8
  have e9 := congrFun h 9
  have e10 := congrFun h 10
  have e11 := congrFun h 11
  have e12 := congrFun h 12
  have e13 := congrFun h 13
  have e14 := congrFun h 14
  have e15 := congrFun h 15
  simp only [xActF, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  simp only [xTheta, xBF, Matrix.cons_val]
  linear_combination (-s 6) * e0 + (s 3) * e1 + (-s 1) * e3 + (-s 0) * e13

theorem ann_rel34 {s : Spinor} {n : SpinVec} (h : xActF n s = 0) :
    n 8 * xTheta s 9 = n 9 * xTheta s 8 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  have e8 := congrFun h 8
  have e9 := congrFun h 9
  have e10 := congrFun h 10
  have e11 := congrFun h 11
  have e12 := congrFun h 12
  have e13 := congrFun h 13
  have e14 := congrFun h 14
  have e15 := congrFun h 15
  simp only [xActF, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  simp only [xTheta, xBF, Matrix.cons_val]
  linear_combination (s 5) * e0 + (-s 2) * e1 + (s 1) * e2 + (-s 0) * e14

theorem ann_rel {s : Spinor} {n : SpinVec} (h : xActF n s = 0) :
    ∀ k l : Fin 5, fpart n k * dpart s l = fpart n l * dpart s k := by
  intro k l
  fin_cases k <;> fin_cases l
  · rfl
  · exact ann_rel01 h
  · exact ann_rel02 h
  · exact ann_rel03 h
  · exact ann_rel04 h
  · exact (ann_rel01 h).symm
  · rfl
  · exact ann_rel12 h
  · exact ann_rel13 h
  · exact ann_rel14 h
  · exact (ann_rel02 h).symm
  · exact (ann_rel12 h).symm
  · rfl
  · exact ann_rel23 h
  · exact ann_rel24 h
  · exact (ann_rel03 h).symm
  · exact (ann_rel13 h).symm
  · exact (ann_rel23 h).symm
  · rfl
  · exact ann_rel34 h
  · exact (ann_rel04 h).symm
  · exact (ann_rel14 h).symm
  · exact (ann_rel24 h).symm
  · exact (ann_rel34 h).symm
  · rfl

theorem phi_key0 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 0 = 0 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key1 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 1 = 0 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key2 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 2 = 0 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key3 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 3 = 0 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key4 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 4 = 0 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key5 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 5 = (f 1 * s 0) * xTheta s 5 + (-f 0 * s 0) * xTheta s 6 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key6 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 6 = (f 2 * s 0) * xTheta s 5 + (-f 0 * s 0) * xTheta s 7 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key7 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 7 = (f 3 * s 0) * xTheta s 5 + (-f 0 * s 0) * xTheta s 8 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key8 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 8 = (f 4 * s 0) * xTheta s 5 + (-f 0 * s 0) * xTheta s 9 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key9 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 9 = (f 2 * s 0) * xTheta s 6 + (-f 1 * s 0) * xTheta s 7 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key10 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 10 = (f 3 * s 0) * xTheta s 6 + (-f 1 * s 0) * xTheta s 8 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key11 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 11 = (f 4 * s 0) * xTheta s 6 + (-f 1 * s 0) * xTheta s 9 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key12 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 12 = (f 3 * s 0) * xTheta s 7 + (-f 2 * s 0) * xTheta s 8 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key13 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 13 = (f 4 * s 0) * xTheta s 7 + (-f 2 * s 0) * xTheta s 9 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key14 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 14 = (f 4 * s 0) * xTheta s 8 + (-f 3 * s 0) * xTheta s 9 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_key15 (s : Spinor) (f : Fin 5 → ℂ) :
    s 0 * xActF (xPhiF s f) s 15 = (f 1 * s 1 + f 2 * s 2 + f 3 * s 3 + f 4 * s 4) * xTheta s 5 + (f 2 * s 5 + f 3 * s 6 + f 4 * s 7 - f 0 * s 1) * xTheta s 6 + (f 3 * s 8 + f 4 * s 9 - f 0 * s 2 - f 1 * s 5) * xTheta s 7 + (f 4 * s 10 - f 0 * s 3 - f 1 * s 6 - f 2 * s 8) * xTheta s 8 + (-f 0 * s 4 - f 1 * s 7 - f 2 * s 9 - f 3 * s 10) * xTheta s 9 := by
  simp only [xActF, xPhiF, xIota, xTheta, xBF, Matrix.cons_val]; ring

theorem phi_mem {s : Spinor} (hs : s 0 ≠ 0) (hd : dpart s = 0) (f : Fin 5 → ℂ) :
    xActF (xPhiF s f) s = 0 := by
  have h5 : xTheta s 5 = 0 := by simpa [dpart] using congrFun hd 0
  have h6 : xTheta s 6 = 0 := by simpa [dpart] using congrFun hd 1
  have h7 : xTheta s 7 = 0 := by simpa [dpart] using congrFun hd 2
  have h8 : xTheta s 8 = 0 := by simpa [dpart] using congrFun hd 3
  have h9 : xTheta s 9 = 0 := by simpa [dpart] using congrFun hd 4
  funext r
  fin_cases r
  · have key := phi_key0 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key1 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key2 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key3 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key4 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key5 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key6 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key7 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key8 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key9 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key10 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key11 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key12 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key13 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key14 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := phi_key15 s f
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs

theorem theta_key0 (s : Spinor) : s 0 * xTheta s 0 = (s 1) * xTheta s 6 + (s 2) * xTheta s 7 + (s 3) * xTheta s 8 + (s 4) * xTheta s 9 := by
  simp only [xTheta, xBF, Matrix.cons_val]; ring

theorem theta_key1 (s : Spinor) : s 0 * xTheta s 1 = (-s 1) * xTheta s 5 + (s 5) * xTheta s 7 + (s 6) * xTheta s 8 + (s 7) * xTheta s 9 := by
  simp only [xTheta, xBF, Matrix.cons_val]; ring

theorem theta_key2 (s : Spinor) : s 0 * xTheta s 2 = (-s 2) * xTheta s 5 + (-s 5) * xTheta s 6 + (s 8) * xTheta s 8 + (s 9) * xTheta s 9 := by
  simp only [xTheta, xBF, Matrix.cons_val]; ring

theorem theta_key3 (s : Spinor) : s 0 * xTheta s 3 = (-s 3) * xTheta s 5 + (-s 6) * xTheta s 6 + (-s 8) * xTheta s 7 + (s 10) * xTheta s 9 := by
  simp only [xTheta, xBF, Matrix.cons_val]; ring

theorem theta_key4 (s : Spinor) : s 0 * xTheta s 4 = (-s 4) * xTheta s 5 + (-s 7) * xTheta s 6 + (-s 9) * xTheta s 7 + (-s 10) * xTheta s 8 := by
  simp only [xTheta, xBF, Matrix.cons_val]; ring

theorem theta_of_dpart {s : Spinor} (hs : s 0 ≠ 0) (hd : dpart s = 0) : xTheta s = 0 := by
  have h5 : xTheta s 5 = 0 := by simpa [dpart] using congrFun hd 0
  have h6 : xTheta s 6 = 0 := by simpa [dpart] using congrFun hd 1
  have h7 : xTheta s 7 = 0 := by simpa [dpart] using congrFun hd 2
  have h8 : xTheta s 8 = 0 := by simpa [dpart] using congrFun hd 3
  have h9 : xTheta s 9 = 0 := by simpa [dpart] using congrFun hd 4
  funext r
  fin_cases r
  · have key := theta_key0 s
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := theta_key1 s
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := theta_key2 s
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := theta_key3 s
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · have key := theta_key4 s
    try simp only [h5, h6, h7, h8, h9, mul_zero, add_zero, zero_add] at key
    exact (mul_eq_zero.1 key).resolve_left hs
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

theorem dpart_of_theta {s : Spinor} (h : xTheta s = 0) : dpart s = 0 := by
  funext k; fin_cases k <;> simp [dpart, h]

/-- If `f ∧ d = 0` coordinatewise and `d ≠ 0`, then `f` is a multiple of `d`. -/
theorem exists_smul_of_cross {m : ℕ} {d f : Fin m → ℂ} (hd : d ≠ 0)
    (h : ∀ i j, f i * d j = f j * d i) : ∃ c : ℂ, f = c • d := by
  obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hd (funext hcon)
  refine ⟨f k / d k, funext fun j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h j k

theorem xAnn_eq_range {s : Spinor} (hs : s 0 ≠ 0) (h : xTheta s = 0) :
    xAnn s = LinearMap.range (xPhi s) := by
  ext n
  rw [mem_xAnn, LinearMap.mem_range]
  constructor
  · intro hn
    refine ⟨(s 0)⁻¹ • fpart n, ?_⟩
    rw [map_smul, xPhi_apply, ← smul_eq_phi hn, smul_smul, inv_mul_cancel₀ hs, one_smul]
  · rintro ⟨f, rfl⟩
    exact phi_mem hs (dpart_of_theta h) f

theorem chart_five {s : Spinor} (hs : s 0 ≠ 0) (h : xTheta s = 0) : finrank ℂ (xAnn s) = 5 := by
  rw [xAnn_eq_range hs h, LinearMap.finrank_range_of_inj (xPhi_injective hs)]
  simp

theorem chart_le_one {s : Spinor} (hs : s 0 ≠ 0) (hd : dpart s ≠ 0) : finrank ℂ (xAnn s) ≤ 1 := by
  have hle : xAnn s ≤ ℂ ∙ xPhiF s (dpart s) := by
    intro n hn
    rw [mem_xAnn] at hn
    obtain ⟨c, hc⟩ := exists_smul_of_cross hd (ann_rel hn)
    have h1 := smul_eq_phi hn
    rw [hc, ← xPhi_apply, map_smul, xPhi_apply] at h1
    rw [Submodule.mem_span_singleton]
    refine ⟨(s 0)⁻¹ * c, ?_⟩
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hs, one_smul]
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({_} : Set SpinVec)).trans (by simp))

/-- The two properties of a spinor established chart by chart: `θ(s) = 0` implies `dim Ann(s) = 5`,
and `dim Ann(s) ≥ 2` implies `θ(s) = 0`. -/
def CoreProp (s : Spinor) : Prop :=
  (xTheta s = 0 → finrank ℂ (xAnn s) = 5) ∧ (2 ≤ finrank ℂ (xAnn s) → xTheta s = 0)

theorem chart_core {s : Spinor} (hs : s 0 ≠ 0) : CoreProp s := by
  refine ⟨chart_five hs, fun h2 => ?_⟩
  by_contra hθ
  have hd : dpart s ≠ 0 := fun hd => hθ (theta_of_dpart hs hd)
  have := chart_le_one hs hd
  omega

/-- A symmetry of the exterior model (an element of `Spin(10)` acting by signed permutations). -/
structure XSym where
  P : Spinor →ₗ[ℂ] Spinor
  Pinj : Function.Injective P
  Q : Spinor → Spinor
  Qinj : Function.Injective Q
  Q0 : Q 0 = 0
  L : SpinVec ≃ₗ[ℂ] SpinVec
  inter : ∀ n s, Q (xActF n s) = xActF (L n) (P s)
  theta : ∀ s, xTheta (P s) = L (xTheta s)

namespace XSym

theorem ann_eq (g : XSym) (s : Spinor) : xAnn s = (xAnn (g.P s)).comap (g.L : SpinVec →ₗ[ℂ] SpinVec) := by
  ext n
  rw [Submodule.mem_comap, mem_xAnn, mem_xAnn]
  constructor
  · intro h; have := g.inter n s; rw [h, g.Q0] at this; exact this.symm
  · intro h; apply g.Qinj; have := g.inter n s; rw [g.Q0, this]; exact h

theorem finrank_ann (g : XSym) (s : Spinor) : finrank ℂ (xAnn (g.P s)) = finrank ℂ (xAnn s) := by
  rw [g.ann_eq s, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

theorem theta_zero_iff (g : XSym) (s : Spinor) : xTheta (g.P s) = 0 ↔ xTheta s = 0 := by
  rw [g.theta]
  exact g.L.map_eq_zero_iff

theorem core (g : XSym) {s : Spinor} (h : CoreProp (g.P s)) : CoreProp s := by
  obtain ⟨h1, h2⟩ := h
  rw [g.finrank_ann, g.theta_zero_iff] at h1 h2
  exact ⟨h1, h2⟩

/-- The identity symmetry. -/
def id : XSym where
  P := LinearMap.id
  Pinj := Function.injective_id
  Q := fun y => y
  Qinj := Function.injective_id
  Q0 := rfl
  L := LinearEquiv.refl ℂ SpinVec
  inter := fun _ _ => rfl
  theta := fun _ => rfl

/-- Composition: first `g`, then `h`. -/
def comp (g h : XSym) : XSym where
  P := h.P ∘ₗ g.P
  Pinj := h.Pinj.comp g.Pinj
  Q := h.Q ∘ g.Q
  Qinj := h.Qinj.comp g.Qinj
  Q0 := by simp [g.Q0, h.Q0]
  L := g.L.trans h.L
  inter := fun n s => by
    show h.Q (g.Q (xActF n s)) = _
    rw [g.inter, h.inter]; rfl
  theta := fun s => by
    show xTheta (h.P (g.P s)) = _
    rw [h.theta, g.theta]; rfl

theorem comp_P (g h : XSym) (s : Spinor) : (g.comp h).P s = h.P (g.P s) := rfl

end XSym

end FiniteMemory.Twelve.Spinor
