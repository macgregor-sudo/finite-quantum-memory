module

public import FiniteMemory.Twelve.Spread

/-!
Step 4 of the proof of Theorem 6.9 (rank one), and the rank-one case of the real bound in
Proposition 7.1.

* `D_injective`: equation (6.7) with `(u, b) = (1, 0)` and `(0, 1)` makes `D` injective.
* `Tq_zero_of_mulI`: if `D w' = i · D w` then `T_q w = 0 → T_q w' = 0` for every `q`, because the
  left side of (6.7) only sees `D w (D w)*`, which is unchanged by `i`.
* `rankOneBound`: for `j = 1`, `E = im D` has real dimension `16` in `ℂ^m = ℝ^{2m}`, so
  `U = E ∩ iE` has dimension at least `32 - 2m`; `U` with `I = i·` and the map
  `X ↦ conj (D⁻¹ X)` satisfies the hypotheses of Lemma 6.7 (`SpreadData`), so `32 - 2m ≤ 10`.
* `realRankOneBound`: for real `D`, `w ↦ Re (D w)` embeds `ℝ¹⁶` in `ℝ^m`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve

open AlbertSequential
open scoped Matrix ComplexOrder

theorem finrank_chartSpace : Module.finrank ℝ ChartSpace = 16 := by
  simp [ChartSpace, Module.finrank_prod, Quaternion.finrank_eq_four]

theorem Tq_one_zero (z : Octonion × Octonion) :
    Tq (octonionScalar 1) 0 z = octonionConj z.1 := by
  simp [Tq, octonionMul_scalar_right]

theorem Tq_zero_one (z : Octonion × Octonion) : Tq 0 1 z = octonionConj z.2 := by
  simp [Tq, octonionMul_zero_right]

theorem Tq_neg_one (m : Octonion) (z : Octonion × Octonion) :
    Tq (-m) 1 z = octonionConj z.2 - octonionMul (octonionConj z.1) m := by
  simp only [Tq, octonionMul_neg_right, one_smul]; abel

theorem denom_pos {u : Octonion} {b : ℝ} (huv : u ≠ 0 ∨ b ≠ 0) : 0 < octNormSq u + b ^ 2 := by
  rcases huv with h | h
  · have : 0 < octNormSq u :=
      lt_of_le_of_ne (octNormSq_nonneg u) (fun h' => h ((octNormSq_eq_zero u).mp h'.symm))
    positivity
  · have := octNormSq_nonneg u
    have : 0 < b ^ 2 := by positivity
    linarith

theorem Tq_zero_of_D_zero (H : HessianData) (u : Octonion) (b : ℝ) (huv : u ≠ 0 ∨ b ≠ 0)
    (w : ChartSpace) (hw : H.D w = 0) : Tq u b (toOctPair w) = 0 := by
  have h := H.identity u b huv w
  rw [hw] at h
  simp only [Matrix.mul_zero, Matrix.conjTranspose_zero, Matrix.trace_zero,
    Complex.zero_re] at h
  have hd := denom_pos huv
  have hN : octNormSq (Tq u b (toOctPair w)) = 0 := by
    rcases (div_eq_zero_iff.mp h.symm) with h' | h'
    · exact h'
    · exact absurd h' hd.ne'
  exact (octNormSq_eq_zero _).mp hN

theorem D_injective (H : HessianData) : Function.Injective H.D := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have h1 := Tq_zero_of_D_zero H (octonionScalar 1) 0
    (Or.inl (fun h => by
      have := congrArg octonionReal h
      simp [octonionReal_scalar, octonionReal_zero] at this)) w hw
  have h2 := Tq_zero_of_D_zero H 0 1 (Or.inr one_ne_zero) w hw
  rw [Tq_one_zero] at h1
  rw [Tq_zero_one] at h2
  have e1 : (toOctPair w).1 = 0 := by
    have := congrArg octonionConj h1
    rwa [octonionConj_conj, show octonionConj (0 : Octonion) = 0 by
      simpa using octonionConj_smul 0 (0 : Octonion)] at this
  have e2 : (toOctPair w).2 = 0 := by
    have := congrArg octonionConj h2
    rwa [octonionConj_conj, show octonionConj (0 : Octonion) = 0 by
      simpa using octonionConj_smul 0 (0 : Octonion)] at this
  exact Prod.ext e1 e2

theorem trace_mulI (β : Matrix (Fin m) (Fin m) ℂ) (X : Matrix (Fin m) (Fin j) ℂ) :
    ((β * (Complex.I • X) * (Complex.I • X)ᴴ).trace).re = ((β * X * Xᴴ).trace).re := by
  simp [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Complex.conj_I]

theorem Tq_zero_of_mulI (H : HessianData) (u : Octonion) (b : ℝ) (huv : u ≠ 0 ∨ b ≠ 0)
    (w w' : ChartSpace) (hw' : H.D w' = Complex.I • H.D w)
    (hT : Tq u b (toOctPair w) = 0) : Tq u b (toOctPair w') = 0 := by
  have h := H.identity u b huv w
  have h' := H.identity u b huv w'
  rw [hw', trace_mulI, h, hT, (octNormSq_eq_zero 0).mpr rfl, zero_div] at h'
  have hd := denom_pos huv
  have hN : octNormSq (Tq u b (toOctPair w')) = 0 := by
    rcases (div_eq_zero_iff.mp h'.symm) with h'' | h''
    · exact h''
    · exact absurd h'' hd.ne'
  exact (octNormSq_eq_zero _).mp hN

/-- Multiplication by `i`, as a real-linear equivalence of `m × 1` complex matrices. -/
def mulIEquiv (m : ℕ) : Matrix (Fin m) (Fin 1) ℂ ≃ₗ[ℝ] Matrix (Fin m) (Fin 1) ℂ where
  toFun X := Complex.I • X
  invFun X := (-Complex.I) • X
  left_inv X := by simp [smul_smul]
  right_inv X := by simp [smul_smul]
  map_add' X Y := smul_add _ _ _
  map_smul' r X := smul_comm Complex.I r X

/-- `toOctPair` as a linear map (it is the identity in coordinates). -/
def toOctPairL : ChartSpace →ₗ[ℝ] Octonion × Octonion where
  toFun := toOctPair
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Conjugation of both coordinates. -/
def conjPairL : (Octonion × Octonion) →ₗ[ℝ] Octonion × Octonion where
  toFun z := (octonionConj z.1, octonionConj z.2)
  map_add' z z' := by simp [octonionConj_add]
  map_smul' r z := by simp [octonionConj_smul]

theorem finrank_col (m : ℕ) : Module.finrank ℝ (Matrix (Fin m) (Fin 1) ℂ) = 2 * m := by
  rw [Module.finrank_matrix, Complex.finrank_real_complex]
  simp; ring

/-- Step 4. -/
theorem rankOneBound : RankOneBound := by
  intro H hj
  have hinjH := D_injective H
  obtain ⟨j, m, hj1, D, β, hβ, hid⟩ := H
  simp only at hj hinjH ⊢
  subst hj
  set H : HessianData := ⟨1, m, hj1, D, β, hβ, hid⟩
  let M := Matrix (Fin m) (Fin 1) ℂ
  let E : Submodule ℝ M := LinearMap.range D
  let iE : Submodule ℝ M := E.map (mulIEquiv m : M →ₗ[ℝ] M)
  let U : Submodule ℝ M := E ⊓ iE
  have hE : Module.finrank ℝ E = 16 := by
    rw [LinearMap.finrank_range_of_inj hinjH, finrank_chartSpace]
  have hiE : Module.finrank ℝ iE = 16 := by
    rw [LinearEquiv.finrank_map_eq, hE]
  have hU : 32 ≤ Module.finrank ℝ ↥(E ⊓ iE) + 2 * m := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq E iE
    have hle := Submodule.finrank_le (E ⊔ iE)
    rw [finrank_col] at hle
    omega
  -- `U` is stable under `i`
  have hclos : ∀ X ∈ U, Complex.I • X ∈ U := by
    rintro X ⟨hXE, hXiE⟩
    refine ⟨?_, ⟨X, hXE, rfl⟩⟩
    obtain ⟨Y, hYE, rfl⟩ := hXiE
    · show Complex.I • (Complex.I • Y) ∈ E
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      exact E.neg_mem hYE
  let J : U →ₗ[ℝ] U :=
    ((mulIEquiv m : M →ₗ[ℝ] M).comp U.subtype).codRestrict U (fun X => hclos X X.2)
  have hJ : ∀ X : U, (J X : M) = Complex.I • (X : M) := fun _ => rfl
  let eD := LinearEquiv.ofInjective D hinjH
  have hle : U ≤ E := inf_le_left
  let pre : U →ₗ[ℝ] ChartSpace := eD.symm.toLinearMap.comp (Submodule.inclusion hle)
  have hpre : ∀ X : U, D (pre X) = X := by
    intro X
    simp [eD, pre]
  have hpreJ : ∀ X : U, D (pre (J X)) = Complex.I • D (pre X) := by
    intro X; rw [hpre, hpre, hJ]
  let f : U →ₗ[ℝ] Octonion × Octonion := conjPairL.comp (toOctPairL.comp pre)
  have hf : ∀ X : U, f X = (octonionConj (toOctPair (pre X)).1,
      octonionConj (toOctPair (pre X)).2) := fun _ => rfl
  have hfinj : Function.Injective f := by
    intro X Y h
    rw [hf, hf, Prod.mk.injEq] at h
    have h1 := congrArg octonionConj h.1
    have h2 := congrArg octonionConj h.2
    rw [octonionConj_conj, octonionConj_conj] at h1 h2
    have hp : pre X = pre Y := Prod.ext h1 h2
    apply Subtype.ext
    rw [← hpre X, ← hpre Y, hp]
  have hone : octonionScalar 1 ≠ 0 := fun h => by
    have := congrArg octonionReal h
    simp [octonionReal_scalar, octonionReal_zero] at this
  let S : SpreadData U :=
    { f := f
      inj := hfinj
      J := J
      JJ := fun X => by
        apply Subtype.ext
        rw [hJ, hJ, smul_smul, Complex.I_mul_I, neg_one_smul]; rfl
      inf := fun X hX => by
        rw [hf] at hX ⊢
        have hT : Tq (octonionScalar 1) 0 (toOctPair (pre X)) = 0 := by
          rw [Tq_one_zero]; exact hX
        have := Tq_zero_of_mulI H _ _ (Or.inl hone) _ _ (hpreJ X) hT
        rwa [Tq_one_zero] at this
      slope := fun mm X hX => by
        rw [hf] at hX ⊢
        have hT : Tq (-mm) 1 (toOctPair (pre X)) = 0 := by
          rw [Tq_neg_one, sub_eq_zero]; exact hX
        have := Tq_zero_of_mulI H _ _ (Or.inr one_ne_zero) _ _ (hpreJ X) hT
        rwa [Tq_neg_one, sub_eq_zero] at this }
  have h10 : Module.finrank ℝ U ≤ 10 := S.finrank_le_ten
  change Module.finrank ℝ ↥(E ⊓ iE) ≤ 10 at h10
  show 12 ≤ 1 + m
  omega

/-- The `j = 1` case of the real bound in Proposition 7.1. -/
theorem realRankOneBound : RealRankOneBound := by
  intro H hreal hj
  have hinjH := D_injective H
  obtain ⟨j, m, hj1, D, β, hβ, hid⟩ := H
  obtain ⟨hDr, -⟩ := hreal
  simp only at hj hinjH hDr ⊢
  subst hj
  let Dr : ChartSpace →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w i => (D w i 0).re
      map_add' := fun w w' => by funext i; simp [map_add]
      map_smul' := fun r w => by funext i; simp [map_smul] }
  have hinj : Function.Injective Dr := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply hinjH
    rw [map_zero]
    ext i k
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    apply Complex.ext
    · exact congrFun hw i
    · exact hDr w i 0
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_chartSpace, Module.finrank_fin_fun] at this
  show 17 ≤ 1 + m
  omega

end FiniteMemory.Twelve
