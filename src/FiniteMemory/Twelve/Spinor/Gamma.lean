module

public import FiniteMemory.Twelve.Defs

/-!
The half-spin model `n · s = (n₀ + γ(𝐧)) s` of step 5 of the proof of Theorem 6.9, in explicit
real coordinates (octonion basis `1, i, j, k, ℓ, iℓ, jℓ, kℓ`), its Clifford relations, and
`MatchesGamma`. The coordinate formulas are explicit, and Lean checks each
identity.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Spinor

open FiniteMemory.Twelve AlbertSequential

/-- The paper's `n · s = (n₀ + γ(𝐧)) s`, in coordinates. -/
def gActF (n : SpinVec) (s : Spinor) : Spinor :=
  ![n 0 * s 0 + n 1 * s 0 + n 2 * s 8 - n 3 * s 9 - n 4 * s 10 - n 5 * s 11 - n 6 * s 12 - n 7 * s 13 - n 8 * s 14 - n 9 * s 15,
    n 0 * s 1 + n 1 * s 1 + n 2 * s 9 + n 3 * s 8 + n 4 * s 11 + n 6 * s 13 + n 9 * s 14 - n 5 * s 10 - n 7 * s 12 - n 8 * s 15,
    n 0 * s 2 + n 1 * s 2 + n 2 * s 10 + n 4 * s 8 + n 5 * s 9 + n 6 * s 14 + n 7 * s 15 - n 3 * s 11 - n 8 * s 12 - n 9 * s 13,
    n 0 * s 3 + n 1 * s 3 + n 2 * s 11 + n 3 * s 10 + n 5 * s 8 + n 6 * s 15 + n 8 * s 13 - n 4 * s 9 - n 7 * s 14 - n 9 * s 12,
    n 0 * s 4 + n 1 * s 4 + n 2 * s 12 + n 6 * s 8 + n 7 * s 9 + n 8 * s 10 + n 9 * s 11 - n 3 * s 13 - n 4 * s 14 - n 5 * s 15,
    n 0 * s 5 + n 1 * s 5 + n 2 * s 13 + n 3 * s 12 + n 5 * s 14 + n 7 * s 8 + n 9 * s 10 - n 4 * s 15 - n 6 * s 9 - n 8 * s 11,
    n 0 * s 6 + n 1 * s 6 + n 2 * s 14 + n 3 * s 15 + n 4 * s 12 + n 7 * s 11 + n 8 * s 8 - n 5 * s 13 - n 6 * s 10 - n 9 * s 9,
    n 0 * s 7 + n 1 * s 7 + n 2 * s 15 + n 4 * s 13 + n 5 * s 12 + n 8 * s 9 + n 9 * s 8 - n 3 * s 14 - n 6 * s 11 - n 7 * s 10,
    n 0 * s 8 + n 2 * s 0 + n 3 * s 1 + n 4 * s 2 + n 5 * s 3 + n 6 * s 4 + n 7 * s 5 + n 8 * s 6 + n 9 * s 7 - n 1 * s 8,
    n 0 * s 9 + n 2 * s 1 + n 5 * s 2 + n 7 * s 4 + n 8 * s 7 - n 1 * s 9 - n 3 * s 0 - n 4 * s 3 - n 6 * s 5 - n 9 * s 6,
    n 0 * s 10 + n 2 * s 2 + n 3 * s 3 + n 8 * s 4 + n 9 * s 5 - n 1 * s 10 - n 4 * s 0 - n 5 * s 1 - n 6 * s 6 - n 7 * s 7,
    n 0 * s 11 + n 2 * s 3 + n 4 * s 1 + n 7 * s 6 + n 9 * s 4 - n 1 * s 11 - n 3 * s 2 - n 5 * s 0 - n 6 * s 7 - n 8 * s 5,
    n 0 * s 12 + n 2 * s 4 + n 3 * s 5 + n 4 * s 6 + n 5 * s 7 - n 1 * s 12 - n 6 * s 0 - n 7 * s 1 - n 8 * s 2 - n 9 * s 3,
    n 0 * s 13 + n 2 * s 5 + n 4 * s 7 + n 6 * s 1 + n 8 * s 3 - n 1 * s 13 - n 3 * s 4 - n 5 * s 6 - n 7 * s 0 - n 9 * s 2,
    n 0 * s 14 + n 2 * s 6 + n 5 * s 5 + n 6 * s 2 + n 9 * s 1 - n 1 * s 14 - n 3 * s 7 - n 4 * s 4 - n 7 * s 3 - n 8 * s 0,
    n 0 * s 15 + n 2 * s 7 + n 3 * s 6 + n 6 * s 3 + n 7 * s 2 - n 1 * s 15 - n 4 * s 5 - n 5 * s 4 - n 8 * s 1 - n 9 * s 0]

/-- `n ↦ n₀ − γ(𝐧)`, the dual action. -/
def gDualF (n : SpinVec) (s : Spinor) : Spinor :=
  ![n 0 * s 0 + n 3 * s 9 + n 4 * s 10 + n 5 * s 11 + n 6 * s 12 + n 7 * s 13 + n 8 * s 14 + n 9 * s 15 - n 1 * s 0 - n 2 * s 8,
    n 0 * s 1 + n 5 * s 10 + n 7 * s 12 + n 8 * s 15 - n 1 * s 1 - n 2 * s 9 - n 3 * s 8 - n 4 * s 11 - n 6 * s 13 - n 9 * s 14,
    n 0 * s 2 + n 3 * s 11 + n 8 * s 12 + n 9 * s 13 - n 1 * s 2 - n 2 * s 10 - n 4 * s 8 - n 5 * s 9 - n 6 * s 14 - n 7 * s 15,
    n 0 * s 3 + n 4 * s 9 + n 7 * s 14 + n 9 * s 12 - n 1 * s 3 - n 2 * s 11 - n 3 * s 10 - n 5 * s 8 - n 6 * s 15 - n 8 * s 13,
    n 0 * s 4 + n 3 * s 13 + n 4 * s 14 + n 5 * s 15 - n 1 * s 4 - n 2 * s 12 - n 6 * s 8 - n 7 * s 9 - n 8 * s 10 - n 9 * s 11,
    n 0 * s 5 + n 4 * s 15 + n 6 * s 9 + n 8 * s 11 - n 1 * s 5 - n 2 * s 13 - n 3 * s 12 - n 5 * s 14 - n 7 * s 8 - n 9 * s 10,
    n 0 * s 6 + n 5 * s 13 + n 6 * s 10 + n 9 * s 9 - n 1 * s 6 - n 2 * s 14 - n 3 * s 15 - n 4 * s 12 - n 7 * s 11 - n 8 * s 8,
    n 0 * s 7 + n 3 * s 14 + n 6 * s 11 + n 7 * s 10 - n 1 * s 7 - n 2 * s 15 - n 4 * s 13 - n 5 * s 12 - n 8 * s 9 - n 9 * s 8,
    n 0 * s 8 + n 1 * s 8 - n 2 * s 0 - n 3 * s 1 - n 4 * s 2 - n 5 * s 3 - n 6 * s 4 - n 7 * s 5 - n 8 * s 6 - n 9 * s 7,
    n 0 * s 9 + n 1 * s 9 + n 3 * s 0 + n 4 * s 3 + n 6 * s 5 + n 9 * s 6 - n 2 * s 1 - n 5 * s 2 - n 7 * s 4 - n 8 * s 7,
    n 0 * s 10 + n 1 * s 10 + n 4 * s 0 + n 5 * s 1 + n 6 * s 6 + n 7 * s 7 - n 2 * s 2 - n 3 * s 3 - n 8 * s 4 - n 9 * s 5,
    n 0 * s 11 + n 1 * s 11 + n 3 * s 2 + n 5 * s 0 + n 6 * s 7 + n 8 * s 5 - n 2 * s 3 - n 4 * s 1 - n 7 * s 6 - n 9 * s 4,
    n 0 * s 12 + n 1 * s 12 + n 6 * s 0 + n 7 * s 1 + n 8 * s 2 + n 9 * s 3 - n 2 * s 4 - n 3 * s 5 - n 4 * s 6 - n 5 * s 7,
    n 0 * s 13 + n 1 * s 13 + n 3 * s 4 + n 5 * s 6 + n 7 * s 0 + n 9 * s 2 - n 2 * s 5 - n 4 * s 7 - n 6 * s 1 - n 8 * s 3,
    n 0 * s 14 + n 1 * s 14 + n 3 * s 7 + n 4 * s 4 + n 7 * s 3 + n 8 * s 0 - n 2 * s 6 - n 5 * s 5 - n 6 * s 2 - n 9 * s 1,
    n 0 * s 15 + n 1 * s 15 + n 4 * s 5 + n 5 * s 4 + n 8 * s 1 + n 9 * s 0 - n 2 * s 7 - n 3 * s 6 - n 6 * s 3 - n 7 * s 2]

theorem gActF_add_left (a b : SpinVec) (s : Spinor) : gActF (a + b) s = gActF a s + gActF b s := by
  funext i; fin_cases i <;> simp [gActF] <;> ring
theorem gActF_smul_left (c : ℂ) (a : SpinVec) (s : Spinor) : gActF (c • a) s = c • gActF a s := by
  funext i; fin_cases i <;> simp [gActF] <;> ring
theorem gActF_add_right (a : SpinVec) (s t : Spinor) : gActF a (s + t) = gActF a s + gActF a t := by
  funext i; fin_cases i <;> simp [gActF] <;> ring
theorem gActF_smul_right (c : ℂ) (a : SpinVec) (s : Spinor) : gActF a (c • s) = c • gActF a s := by
  funext i; fin_cases i <;> simp [gActF] <;> ring
theorem gDualF_add_left (a b : SpinVec) (s : Spinor) : gDualF (a + b) s = gDualF a s + gDualF b s := by
  funext i; fin_cases i <;> simp [gDualF] <;> ring
theorem gDualF_smul_left (c : ℂ) (a : SpinVec) (s : Spinor) : gDualF (c • a) s = c • gDualF a s := by
  funext i; fin_cases i <;> simp [gDualF] <;> ring
theorem gDualF_add_right (a : SpinVec) (s t : Spinor) : gDualF a (s + t) = gDualF a s + gDualF a t := by
  funext i; fin_cases i <;> simp [gDualF] <;> ring
theorem gDualF_smul_right (c : ℂ) (a : SpinVec) (s : Spinor) : gDualF a (c • s) = c • gDualF a s := by
  funext i; fin_cases i <;> simp [gDualF] <;> ring

def gAct : SpinVec →ₗ[ℂ] Spinor →ₗ[ℂ] Spinor :=
  LinearMap.mk₂ ℂ gActF gActF_add_left gActF_smul_left gActF_add_right gActF_smul_right

def gDual : SpinVec →ₗ[ℂ] Spinor →ₗ[ℂ] Spinor :=
  LinearMap.mk₂ ℂ gDualF gDualF_add_left gDualF_smul_left gDualF_add_right gDualF_smul_right

theorem gAct_apply (n : SpinVec) (s : Spinor) : gAct n s = gActF n s := rfl
theorem gDual_apply (n : SpinVec) (s : Spinor) : gDual n s = gDualF n s := rfl

theorem g_clifford (n : SpinVec) (s : Spinor) : gDualF n (gActF n s) = qform n • s := by
  funext i; fin_cases i <;> simp [gDualF, gActF, qform, Fin.sum_univ_succ] <;> ring

theorem g_clifford' (n : SpinVec) (s : Spinor) : gActF n (gDualF n s) = qform n • s := by
  funext i; fin_cases i <;> simp [gDualF, gActF, qform, Fin.sum_univ_succ] <;> ring

/-- The paper's model of step 5. -/
def gammaModel : HalfSpinModel where
  act := gAct
  actDual := gDual
  clifford := g_clifford
  clifford' := g_clifford'

theorem gammaModel_act : gammaModel.act = gAct := rfl


section realVecLemmas
variable (t : ℝ) (m : Octonion)
theorem realVec_0 : realVec t m 0 = 1 := rfl
theorem realVec_1 : realVec t m 1 = (t : ℂ) := rfl
theorem realVec_2 : realVec t m 2 = ((octCoord m 0 : ℝ) : ℂ) := rfl
theorem realVec_3 : realVec t m 3 = ((octCoord m 1 : ℝ) : ℂ) := rfl
theorem realVec_4 : realVec t m 4 = ((octCoord m 2 : ℝ) : ℂ) := rfl
theorem realVec_5 : realVec t m 5 = ((octCoord m 3 : ℝ) : ℂ) := rfl
theorem realVec_6 : realVec t m 6 = ((octCoord m 4 : ℝ) : ℂ) := rfl
theorem realVec_7 : realVec t m 7 = ((octCoord m 5 : ℝ) : ℂ) := rfl
theorem realVec_8 : realVec t m 8 = ((octCoord m 6 : ℝ) : ℂ) := rfl
theorem realVec_9 : realVec t m 9 = ((octCoord m 7 : ℝ) : ℂ) := rfl
end realVecLemmas

theorem octCoord_eq (x : Octonion) : octCoord x =
    ![x.1.re, x.1.imI, x.1.imJ, x.1.imK, x.2.re, x.2.imI, x.2.imJ, x.2.imK] := rfl

theorem oct_add_fst (x y : Octonion) : (x + y).1 = x.1 + y.1 := rfl
theorem oct_add_snd (x y : Octonion) : (x + y).2 = x.2 + y.2 := rfl
theorem oct_sub_fst (x y : Octonion) : (x - y).1 = x.1 - y.1 := rfl
theorem oct_sub_snd (x y : Octonion) : (x - y).2 = x.2 - y.2 := rfl
theorem oct_smul_fst (r : ℝ) (x : Octonion) : (r • x).1 = r • x.1 := rfl
theorem oct_smul_snd (r : ℝ) (x : Octonion) : (r • x).2 = r • x.2 := rfl

theorem gammaModel_matchesGamma : gammaModel.MatchesGamma := by
  intro t m z
  funext i
  simp only [pairCoord, octCoord_eq, realGamma, oct_add_fst, oct_add_snd, oct_sub_fst, oct_sub_snd, oct_smul_fst,
    oct_smul_snd]
  simp only [octonionMul, octonionConj]
  fin_cases i <;>
    simp [gammaModel, gAct_apply, gActF, realVec_0, realVec_1, realVec_2, realVec_3, realVec_4,
      realVec_5, realVec_6, realVec_7, realVec_8, realVec_9, octCoord_eq, pairCoord, realGamma,
      octonionMul, octonionConj, Fin.append, Fin.addCases, oct_add_fst, oct_add_snd, oct_sub_fst,
      oct_sub_snd, oct_smul_fst, oct_smul_snd] <;> push_cast <;> ring

end FiniteMemory.Twelve.Spinor
