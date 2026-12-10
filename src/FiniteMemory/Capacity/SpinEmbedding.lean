/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Capacity.CliffordMatrices
public import SpinFactorTables

@[expose] public section

noncomputable section

namespace AlbertSequential.SpinFactorCoordinates

open FiniteMemory Matrix Module

variable {E W : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {P : UnitalJordanProduct E}

/-- The spin factor on `ℝ × W` has a faithful Hermitian realization on
`2^(finrank ℝ W / 2)` complex dimensions when `finrank ℝ W ≥ 2`. -/
theorem exists_sharpEmbedding (S : SpinFactorCoordinates P W) (hn : 2 ≤ finrank ℝ W) :
    Nonempty (FaithfulHermitianJordanEmbedding P (2 ^ (finrank ℝ W / 2))) := by
  let n := finrank ℝ W
  let d := 2 ^ (n / 2)
  obtain ⟨C⟩ := CliffordMatrixSystem.exists_sharp n
  let b : OrthonormalBasis (Fin n) ℝ W := stdOrthonormalBasis ℝ W
  let V : W →ₗ[ℝ] ComplexMatrix d := {
    toFun u := ∑ i, inner ℝ (b i) u • C.matrix i
    map_add' u v := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
    map_smul' r u := by simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hHerm (u : W) : (V u).conjTranspose = V u := by
    change (∑ i, inner ℝ (b i) u • C.matrix i).conjTranspose = _
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial, C.hermitian]
    rfl
  have hTrace (u : W) : (V u).trace = 0 := by
    have hT (i : Fin n) : (C.matrix i).trace = 0 := by
      have hn' : 2 ≤ n := hn
      let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨1, by omega⟩
      have h₀₁ : i₀ ≠ i₁ := fun he => by
        have hv := congrArg Fin.val he
        norm_num [i₀, i₁] at hv
      by_cases hi : i = i₀
      · exact C.trace_eq_zero_of_ne (hi ▸ h₀₁)
      · exact C.trace_eq_zero_of_ne hi
    change Matrix.trace (∑ i, inner ℝ (b i) u • C.matrix i) = 0
    simp [Matrix.trace_sum, hT]
  have hprod (u v : W) : V u * V v + V v * V u = (2 * inner ℝ u v) • (1 : ComplexMatrix d) := by
    let a (w : W) (i : Fin n) := inner ℝ (b i) w
    have hmul (x y : W) : V x * V y = ∑ i, ∑ j, (a x i * a y j) • (C.matrix i * C.matrix j) := by
      change (∑ i, a x i • C.matrix i) * (∑ j, a y j • C.matrix j) = _
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm (a y j) (a x i)]
    have hswap : (∑ i, ∑ j, (a v i * a u j) • (C.matrix i * C.matrix j)) =
        ∑ i, ∑ j, (a u i * a v j) • (C.matrix j * C.matrix i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (a v j) (a u i)]
    have hinner : (∑ i, a u i * a v i) = inner ℝ u v := by
      simpa only [a, real_inner_comm u] using b.sum_inner_mul_inner u v
    calc
      _ = ∑ i, ∑ j, (a u i * a v j) • (C.matrix i * C.matrix j + C.matrix j * C.matrix i) := by
        rw [hmul u v, hmul v u, hswap]
        simp only [smul_add, Finset.sum_add_distrib]
      _ = ∑ i, ((a u i * a v i) * 2) • (1 : ComplexMatrix d) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single i]
        · rw [C.square, ← two_smul ℝ (1 : ComplexMatrix d), smul_smul]
        · intro j _ h
          rw [C.anticommute i j h.symm, smul_zero]
        · intro h
          exact (h (Finset.mem_univ i)).elim
      _ = _ := by rw [← Finset.sum_smul, ← Finset.sum_mul, hinner, mul_comm]
  let g : E →ₗ[ℝ] ComplexMatrix d := {
    toFun x := (S.coordinates x).1 • (1 : ComplexMatrix d) + V (S.coordinates x).2
    map_add' x y := by
      simp only [map_add, Prod.fst_add, Prod.snd_add, add_smul]
      abel
    map_smul' r x := by
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul,
        smul_eq_mul] }
  refine ⟨⟨g, ?_, ?_, ?_, ?_⟩⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let a := (S.coordinates x).1
    let u := (S.coordinates x).2
    change a • (1 : ComplexMatrix d) + V u = 0 at hx
    have htrace := congrArg Matrix.trace hx
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hTrace, add_zero, Matrix.trace_zero] at htrace
    have hreal : a * (d : ℝ) = 0 := by
      simpa [Complex.real_smul] using congrArg Complex.re htrace
    have hd : 0 < d := Nat.pow_pos (by decide : 0 < 2)
    have ha : a = 0 := (mul_eq_zero.mp hreal).resolve_right (Nat.cast_ne_zero.mpr hd.ne')
    have hu : V u = 0 := by simpa [ha] using hx
    have hs : (2 * inner ℝ u u) • (1 : ComplexMatrix d) = 0 := by
      simpa only [hu, zero_mul, add_zero] using (hprod u u).symm
    let i : Fin d := ⟨0, hd⟩
    have hi : (2 * inner ℝ u u) • (1 : ℂ) = 0 := by
      simpa only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply] using
        congrArg (fun A : ComplexMatrix d => A i i) hs
    have hreal' : 2 * inner ℝ u u = 0 := by
      simpa only [Complex.real_smul, mul_one, Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re hi
    have huu : inner ℝ u u = 0 := by linarith only [hreal']
    have hu0 : u = 0 := inner_self_eq_zero.mp huu
    apply S.coordinates.injective
    rw [map_zero]
    exact Prod.ext ha hu0
  · intro x
    change ((S.coordinates x).1 • (1 : ComplexMatrix d) + V (S.coordinates x).2).conjTranspose = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial, hHerm]
    rfl
  · change (S.coordinates P.unit).1 • (1 : ComplexMatrix d) + V (S.coordinates P.unit).2 = 1
    simp [S.unit]
  · intro x y
    let a := (S.coordinates x).1
    let c := (S.coordinates y).1
    let u := (S.coordinates x).2
    let v := (S.coordinates y).2
    change (S.coordinates (P.product x y)).1 • (1 : ComplexMatrix d) + V (S.coordinates (P.product x y)).2 =
      (1 / 2 : ℝ) • ((a • 1 + V u) * (c • 1 + V v) + (c • 1 + V v) * (a • 1 + V u))
    rw [S.product]
    change (a * c + inner ℝ u v) • (1 : ComplexMatrix d) + V (a • v + c • u) = _
    calc
      _ = (1 / 2 : ℝ) • ((2 * (a * c)) • (1 : ComplexMatrix d) +
          (2 : ℝ) • (a • V v + c • V u) + (V u * V v + V v * V u)) := by
        rw [hprod, map_add, map_smul, map_smul]
        module
      _ = _ := by
        simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, smul_smul]
        module

end AlbertSequential.SpinFactorCoordinates
