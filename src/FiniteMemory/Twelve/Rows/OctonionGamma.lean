module

public import FiniteMemory.Twelve.Spinor.Gamma

/-!
Octonion facts behind (♠) of step 6 of the proof of Theorem 6.9, in the coordinates of
`pairCoord`.

* `gamma_symm`: `γ(t, m)` is symmetric for the coordinate dot product on `ℝ¹⁶`.
* `Tq_add_gamma`: for `|(t, m)| = 1` and `q = (qU t m, qB t m)` (so that `𝐧_q = (t, m)`),
  `T_q (z + γ z) = 0`, i.e. the `+1` eigenspace of `γ` lies in `ker T_q`.
* `orth_gamma`: a vector orthogonal to `ker T_q` is killed by `1 + γ`.
* `Tq_surj`: `T_q` is onto `𝕆`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.RowsOct

open FiniteMemory.Twelve FiniteMemory.Twelve.Spinor AlbertSequential

/-- Coordinate dot product on `ℝ¹⁶`. -/
def dot16 (a b : Fin 16 → ℝ) : ℝ := ∑ k, a k * b k

theorem dot16_pairCoord (z z' : Octonion × Octonion) :
    dot16 (pairCoord z) (pairCoord z') =
      z.1.1.re * z'.1.1.re + z.1.1.imI * z'.1.1.imI + z.1.1.imJ * z'.1.1.imJ +
      z.1.1.imK * z'.1.1.imK + z.1.2.re * z'.1.2.re + z.1.2.imI * z'.1.2.imI +
      z.1.2.imJ * z'.1.2.imJ + z.1.2.imK * z'.1.2.imK +
      z.2.1.re * z'.2.1.re + z.2.1.imI * z'.2.1.imI + z.2.1.imJ * z'.2.1.imJ +
      z.2.1.imK * z'.2.1.imK + z.2.2.re * z'.2.2.re + z.2.2.imI * z'.2.2.imI +
      z.2.2.imJ * z'.2.2.imJ + z.2.2.imK * z'.2.2.imK := by
  change ∑ k : Fin (8 + 8), Fin.append (octCoord z.1) (octCoord z.2) k *
    Fin.append (octCoord z'.1) (octCoord z'.2) k = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, octCoord_eq, Fin.sum_univ_eight]
  simp
  ring

theorem pairCoord_add (z z' : Octonion × Octonion) :
    pairCoord (z + z') = pairCoord z + pairCoord z' := by
  funext k
  simp only [pairCoord, Pi.add_apply]
  refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.append_left, octCoord_eq, Prod.fst_add, oct_add_fst, oct_add_snd]
    fin_cases i <;> simp
  · simp only [Fin.append_right, octCoord_eq, Prod.snd_add, oct_add_fst, oct_add_snd]
    fin_cases i <;> simp

theorem gamma_symm (t : ℝ) (m : Octonion) (z z' : Octonion × Octonion) :
    dot16 (pairCoord (realGamma t m z)) (pairCoord z') =
      dot16 (pairCoord z) (pairCoord (realGamma t m z')) := by
  rw [dot16_pairCoord, dot16_pairCoord]
  simp only [realGamma, oct_add_fst, oct_add_snd, oct_sub_fst, oct_sub_snd, oct_smul_fst,
    oct_smul_snd]
  simp only [octonionMul, octonionConj, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_smul, Quaternion.imI_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_neg, Quaternion.imI_neg,
    Quaternion.imJ_neg, Quaternion.imK_neg, smul_eq_mul]
  ring

theorem oct_zero_fst : (0 : Octonion).1 = 0 := rfl
theorem oct_zero_snd : (0 : Octonion).2 = 0 := rfl
theorem oct_neg_fst (x : Octonion) : (-x).1 = -x.1 := rfl
theorem oct_neg_snd (x : Octonion) : (-x).2 = -x.2 := rfl
theorem mul_fst (x y : Octonion) : (octonionMul x y).1 = x.1 * y.1 - star y.2 * x.2 := rfl
theorem mul_snd (x y : Octonion) : (octonionMul x y).2 = y.2 * x.1 + x.2 * star y.1 := rfl
theorem conj_fst (x : Octonion) : (octonionConj x).1 = star x.1 := rfl
theorem conj_snd (x : Octonion) : (octonionConj x).2 = -x.2 := rfl
theorem scal_fst (r : ℝ) : (octonionScalar r).1 = ⟨r, 0, 0, 0⟩ := rfl
theorem scal_snd (r : ℝ) : (octonionScalar r).2 = 0 := rfl

/-- Simp set for octonion components. -/
macro "oct_simp" : tactic => `(tactic| simp only [Tq, realGamma, Prod.fst_add, Prod.snd_add,
  Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, RingHom.id_apply,
  oct_add_fst, oct_add_snd, oct_sub_fst, oct_sub_snd, oct_smul_fst, oct_smul_snd, oct_zero_fst,
  oct_zero_snd, oct_neg_fst, oct_neg_snd, mul_fst, mul_snd, conj_fst, conj_snd, scal_fst, scal_snd,
  Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_sub,
  Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_smul,
  Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_mul,
  Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
  Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_neg,
  Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_zero,
  Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, smul_eq_mul])

/-- The parameters `q = (u, b)` of the atom with `𝐧_q = (t, m)`. -/
def qU (t : ℝ) (m : Octonion) : Octonion := if t = -1 then octonionScalar 1 else -m
def qB (t : ℝ) (m : Octonion) : ℝ := if t = -1 then 0 else 1 + t

theorem qU_qB_ne (t : ℝ) (m : Octonion) : qU t m ≠ 0 ∨ qB t m ≠ 0 := by
  by_cases ht : t = -1
  · left
    simp only [qU, ht, ite_true]
    intro h
    have := congrArg (fun x : Octonion => x.1.re) h
    simp [octonionScalar, oct_zero_fst] at this
  · right
    simp only [qB, ht, ite_false]
    intro h; apply ht; linarith

theorem Tq_add_gamma (t : ℝ) (m : Octonion) (h : t ^ 2 + octNormSq m = 1)
    (z : Octonion × Octonion) : Tq (qU t m) (qB t m) (z + realGamma t m z) = 0 := by
  rw [octNormSq_eq_coords] at h
  by_cases ht : t = -1
  · subst ht
    have hm : m = 0 := by
      have h0 : octNormSq m = 0 := by rw [octNormSq_eq_coords]; nlinarith
      exact (octNormSq_eq_zero m).mp h0
    subst hm
    simp only [qU, qB, ite_true]
    apply Prod.ext <;> ext <;> oct_simp <;> ring
  · simp only [qU, qB, ht, ite_false]
    apply Prod.ext <;> ext <;> oct_simp
    · linear_combination (-(z.2.1.re)) * h
    · linear_combination (z.2.1.imI) * h
    · linear_combination (z.2.1.imJ) * h
    · linear_combination (z.2.1.imK) * h
    · linear_combination (z.2.2.re) * h
    · linear_combination (z.2.2.imI) * h
    · linear_combination (z.2.2.imJ) * h
    · linear_combination (z.2.2.imK) * h

theorem Tq_surj (t : ℝ) (m : Octonion) (o : Octonion) :
    ∃ z, Tq (qU t m) (qB t m) z = o := by
  by_cases ht : t = -1
  · refine ⟨(octonionConj o, 0), ?_⟩
    simp only [qU, qB, ht, ite_true]
    apply Prod.ext <;> ext <;> oct_simp <;> ring
  · have h1 : (1 + t) ≠ 0 := fun h => ht (by linarith)
    refine ⟨(0, (1 + t)⁻¹ • octonionConj o), ?_⟩
    simp only [qU, qB, ht, ite_false]
    apply Prod.ext <;> ext <;> oct_simp <;> field_simp <;> ring

/-- `T_q` as a real-linear map. -/
def TqL (u : Octonion) (b : ℝ) : (Octonion × Octonion) →ₗ[ℝ] Octonion where
  toFun z := Tq u b z
  map_add' z z' := by apply Prod.ext <;> ext <;> oct_simp <;> ring
  map_smul' r z := by apply Prod.ext <;> ext <;> oct_simp <;> ring

theorem finrank_oct : Module.finrank ℝ Octonion = 8 := by
  show Module.finrank ℝ (Quaternion ℝ × Quaternion ℝ) = 8
  simp [Module.finrank_prod, Quaternion.finrank_eq_four]

theorem finrank_oct2 : Module.finrank ℝ (Octonion × Octonion) = 16 := by
  rw [Module.finrank_prod, finrank_oct]

theorem finrank_ker_TqL (t : ℝ) (m : Octonion) :
    Module.finrank ℝ (LinearMap.ker (TqL (qU t m) (qB t m))) = 8 := by
  have h := LinearMap.finrank_range_add_finrank_ker (TqL (qU t m) (qB t m))
  have hr : LinearMap.range (TqL (qU t m) (qB t m)) = ⊤ := by
    rw [LinearMap.range_eq_top]; exact Tq_surj t m
  rw [hr, finrank_top, finrank_oct, finrank_oct2] at h
  omega

theorem dot16_add_l (a a' b : Fin 16 → ℝ) : dot16 (a + a') b = dot16 a b + dot16 a' b := by
  simp only [dot16, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot16_add_r (a b b' : Fin 16 → ℝ) : dot16 a (b + b') = dot16 a b + dot16 a b' := by
  simp only [dot16, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot16_self_eq_zero {a : Fin 16 → ℝ} (h : dot16 a a = 0) : a = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (a k))).mp h
  funext k; exact mul_self_eq_zero.mp (this k (Finset.mem_univ k))

/-- A vector orthogonal to `ker T_q` is killed by `1 + γ`. -/
theorem orth_gamma (t : ℝ) (m : Octonion) (h : t ^ 2 + octNormSq m = 1) (a : Octonion × Octonion)
    (ha : ∀ z', Tq (qU t m) (qB t m) z' = 0 → dot16 (pairCoord a) (pairCoord z') = 0) :
    pairCoord a + pairCoord (realGamma t m a) = 0 := by
  have key : ∀ z', dot16 (pairCoord a + pairCoord (realGamma t m a)) (pairCoord z') = 0 := by
    intro z'
    rw [dot16_add_l, gamma_symm, ← dot16_add_r, ← pairCoord_add]
    exact ha _ (Tq_add_gamma t m h z')
  apply dot16_self_eq_zero
  have := key (a + realGamma t m a)
  rwa [pairCoord_add] at this

end FiniteMemory.Twelve.RowsOct
