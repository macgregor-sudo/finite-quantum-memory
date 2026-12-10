module

public import FiniteMemory.Chains.Operations

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

noncomputable def backwardEffect {A : Type*} [Fintype A] {m n : ℕ} (T : A → RectCPMap m n)
    (B : Square m) : Square n :=
  ∑ a, (T a).algebraicAdjoint B

theorem backwardEffect_positive {A : Type*} [Fintype A] {m n : ℕ} (T : A → RectCPMap m n)
    {B : Square m} (hB : B.PosSemidef) : (backwardEffect T B).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ (fun a _ => (T a).algebraicAdjoint.positive hB)

theorem backwardEffect_trace {A : Type*} [Fintype A] {m n : ℕ} (T : A → RectCPMap m n)
    (B : Square m) (X : Square n) :
    Matrix.trace (backwardEffect T B * X) = ∑ a, Matrix.trace (B * T a X) := by
  unfold backwardEffect
  rw [Matrix.sum_mul, Matrix.trace_sum]
  simp_rw [RectCPMap.trace_duality]

namespace RectCPMap

noncomputable def chosenKraus {m n : ℕ} (T : RectCPMap m n) : List (Rect m n) := T.isCP.choose

theorem apply_eq_sum_kraus {m n : ℕ} (T : RectCPMap m n) (X : Square n) :
    T X = ∑ i : Fin T.chosenKraus.length,
      (T.chosenKraus.get i) * X * (T.chosenKraus.get i)ᴴ := by
  rw [T.isCP.choose_spec X, ← rectKrausAction_ofFn, List.ofFn_get]
  rfl

theorem algebraicAdjoint_eq_sum_kraus {m n : ℕ} (T : RectCPMap m n) (B : Square m) :
    T.algebraicAdjoint B = ∑ i : Fin T.chosenKraus.length,
      (T.chosenKraus.get i)ᴴ * B * (T.chosenKraus.get i) := by
  change AlbertSequential.rectangularKrausAction (T.chosenKraus.map Matrix.conjTranspose) B = _
  have hList : T.chosenKraus.map Matrix.conjTranspose =
      List.ofFn (fun i : Fin T.chosenKraus.length => (T.chosenKraus.get i)ᴴ) := by
    calc
      _ = (List.ofFn T.chosenKraus.get).map Matrix.conjTranspose := by rw [List.ofFn_get]
      _ = _ := by rw [List.map_ofFn]; rfl
  rw [hList, rectKrausAction_ofFn]
  simp

end RectCPMap

/-- Each backward-weighted Kraus operator kills the kernel of the previous effect. -/
theorem backwardKraus_annihilate_kernel {A : Type*} [Fintype A] {m n : ℕ}
    (T : A → RectCPMap m n) {B : Square m} (hB : B.PosSemidef)
    (a : A) (i : Fin (T a).chosenKraus.length) :
    (AlbertSequential.finiteSpectralSupport hB).root * (T a).chosenKraus.get i *
      (1 - (AlbertSequential.finiteSpectralSupport (backwardEffect_positive T hB)).support) = 0 := by
  let S := AlbertSequential.finiteSpectralSupport hB
  let H := AlbertSequential.finiteSpectralSupport (backwardEffect_positive T hB)
  let P := 1 - H.support
  let K (a : A) (i : Fin (T a).chosenKraus.length) := (T a).chosenKraus.get i
  let V (a : A) (i : Fin (T a).chosenKraus.length) := S.root * K a i * P
  have hPH : Pᴴ = P := by
    simp [P, H.support_hermitian]
  have hann : backwardEffect T B * P = 0 := H.effect_complement
  have hGram (a : A) (i : Fin (T a).chosenKraus.length) :
      (V a i)ᴴ * V a i = P * ((K a i)ᴴ * B * K a i) * P := by
    simp only [V, Matrix.conjTranspose_mul, hPH, S.root_hermitian]
    calc
      _ = P * ((K a i)ᴴ * (S.root * S.root) * K a i) * P := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [S.root_sq]
  have hSum : (∑ a, ∑ i : Fin (T a).chosenKraus.length, (V a i)ᴴ * V a i) = 0 := by
    have he (a : A) : (∑ i : Fin (T a).chosenKraus.length, (V a i)ᴴ * V a i) =
        P * (T a).algebraicAdjoint B * P := by
      simp only [hGram]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, (T a).algebraicAdjoint_eq_sum_kraus]
    simp only [he]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    change P * (backwardEffect T B) * P = 0
    rw [Matrix.mul_assoc, hann, Matrix.mul_zero]
  let f (a : A) (i : Fin (T a).chosenKraus.length) :=
    (Matrix.trace ((V a i)ᴴ * V a i)).re
  have hpos (a : A) (i : Fin (T a).chosenKraus.length) : 0 ≤ f a i :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (V a i)).trace_nonneg).1
  have hsum0 : (∑ a, ∑ i, f a i) = 0 := by
    simp_rw [f, ← Complex.re_sum, ← Matrix.trace_sum, hSum, Matrix.trace_zero, Complex.zero_re]
  have ha : (∑ i, f a i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Finset.sum_nonneg (fun j _ => hpos b j))).mp
      hsum0 a (Finset.mem_univ a)
  have hi : f a i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos a j)).mp ha i (Finset.mem_univ i)
  have ht : (Matrix.trace ((V a i)ᴴ * V a i)) = 0 := by
    apply Complex.ext
    · exact hi
    · exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (V a i)).trace_nonneg).2.symm
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ht

end FiniteMemory.Chains
