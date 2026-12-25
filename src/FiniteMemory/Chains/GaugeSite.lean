module

public import FiniteMemory.Chains.GaugeSupport

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

open AlbertSequential

namespace FiniteSpectralSupport

theorem complement_hermitian {d : ℕ} {B : Square d} (S : FiniteSpectralSupport B) :
    (1 - S.support)ᴴ = 1 - S.support := by simp [S.support_hermitian]

theorem complement_positive {d : ℕ} {B : Square d} (S : FiniteSpectralSupport B) :
    (1 - S.support).PosSemidef := by
  have h : (1 - S.support)ᴴ * (1 - S.support) = 1 - S.support := by
    rw [complement_hermitian, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, S.support_sq]
    simp
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem complement_root {d : ℕ} {B : Square d} (S : FiniteSpectralSupport B) :
    (1 - S.support) * S.root = 0 := by
  have h := congrArg Matrix.conjTranspose S.root_complement
  simpa only [Matrix.conjTranspose_mul, complement_hermitian, S.root_hermitian,
    Matrix.conjTranspose_zero] using h

end FiniteSpectralSupport

section

variable {A : Type*} [Fintype A] [DecidableEq A] {m n : ℕ}

/-- Conjugation by the square roots of successive backward effects, completed by a
positive measure-and-prepare operation on the earlier effect's kernel. -/
noncomputable def gaugedLetter (T : A → RectCPMap m n) {B : Square m} (hB : B.PosSemidef)
    (τ : Square m) (hτ : τ.PosSemidef) (a₀ a : A) : RectCPMap m n :=
  let S := finiteSpectralSupport hB
  let H := finiteSpectralSupport (backwardEffect_positive T hB)
  let F := (RectCPMap.congruence S.root).comp
    ((T a).comp (RectCPMap.congruence H.inverseRoot))
  if a = a₀ then F.add (RectCPMap.measurePrepare τ hτ (1 - H.support)
    (FiniteSpectralSupport.complement_positive H)) else F

theorem gaugedLetter_apply (T : A → RectCPMap m n) {B : Square m} (hB : B.PosSemidef)
    (τ : Square m) (hτ : τ.PosSemidef) (a₀ a : A) (X : Square n) :
    let S := finiteSpectralSupport hB
    let H := finiteSpectralSupport (backwardEffect_positive T hB)
    gaugedLetter T hB τ hτ a₀ a X =
      S.root * T a (H.inverseRoot * X * H.inverseRoot) * S.root +
        if a = a₀ then Matrix.trace ((1 - H.support) * X) • τ else 0 := by
  dsimp
  by_cases h : a = a₀ <;>
    simp [gaugedLetter, h, (finiteSpectralSupport hB).root_hermitian,
      (finiteSpectralSupport (backwardEffect_positive T hB)).inverse_hermitian]

/-- Each site map after conjugation by the normalizing matrices carries a conjugated state to the
conjugate of the original output, even when either backward effect is singular. -/
theorem gaugedLetter_intertwines (T : A → RectCPMap m n) {B : Square m} (hB : B.PosSemidef)
    (τ : Square m) (hτ : τ.PosSemidef) (a₀ a : A) (X : Square n) :
    let S := finiteSpectralSupport hB
    let H := finiteSpectralSupport (backwardEffect_positive T hB)
    gaugedLetter T hB τ hτ a₀ a (H.root * X * H.root) = S.root * T a X * S.root := by
  let S := finiteSpectralSupport hB
  let H := finiteSpectralSupport (backwardEffect_positive T hB)
  change gaugedLetter T hB τ hτ a₀ a (H.root * X * H.root) = S.root * T a X * S.root
  rw [gaugedLetter_apply]
  change S.root * T a (H.inverseRoot * (H.root * X * H.root) * H.inverseRoot) * S.root +
    (if a = a₀ then Matrix.trace ((1 - H.support) * (H.root * X * H.root)) • τ else 0) = _
  have hzero : (1 - H.support) * (H.root * X * H.root) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, FiniteSpectralSupport.complement_root H,
      Matrix.zero_mul, Matrix.zero_mul]
  have hInv : H.inverseRoot * (H.root * X * H.root) * H.inverseRoot =
      H.support * X * H.support := by
    calc
      _ = (H.inverseRoot * H.root) * X * (H.root * H.inverseRoot) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [H.inverse_root, H.root_inverse]
  rw [hInv, hzero, Matrix.trace_zero, zero_smul]
  simp only [ite_self, add_zero]
  rw [(T a).apply_eq_sum_kraus, (T a).apply_eq_sum_kraus, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  let K := (T a).chosenKraus.get i
  have hk : S.root * K * H.support = S.root * K := by
    have h := backwardKraus_annihilate_kernel T hB a i
    change S.root * K * (1 - H.support) = 0 at h
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at h
  have hkc : H.support * (Kᴴ * S.root) = Kᴴ * S.root := by
    have h := congrArg Matrix.conjTranspose hk
    simpa only [Matrix.conjTranspose_mul, H.support_hermitian, S.root_hermitian] using h
  change S.root * (K * (H.support * X * H.support) * Kᴴ) * S.root =
    S.root * (K * X * Kᴴ) * S.root
  calc
    _ = (S.root * K * H.support) * X * (H.support * (Kᴴ * S.root)) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hk, hkc]; simp only [Matrix.mul_assoc]

/-- The corrected maps of the letters are jointly trace preserving on the entire input matrix
space. -/
theorem gaugedLetter_trace_sum (T : A → RectCPMap m n) {B : Square m} (hB : B.PosSemidef)
    (τ : Square m) (hτ : τ.PosSemidef) (htrace : Matrix.trace τ = 1) (a₀ : A) (X : Square n) :
    (∑ a, Matrix.trace (gaugedLetter T hB τ hτ a₀ a X)) = Matrix.trace X := by
  let S := finiteSpectralSupport hB
  let H := finiteSpectralSupport (backwardEffect_positive T hB)
  let Y := H.inverseRoot * X * H.inverseRoot
  have hc (a : A) : Matrix.trace (gaugedLetter T hB τ hτ a₀ a X) =
      Matrix.trace (B * T a Y) + if a = a₀ then Matrix.trace ((1-H.support)*X) else 0 := by
    rw [gaugedLetter_apply, Matrix.trace_add]
    change Matrix.trace (S.root * T a Y * S.root) +
      Matrix.trace (if a = a₀ then Matrix.trace ((1-H.support)*X) • τ else 0) = _
    have hS : Matrix.trace (S.root * T a Y * S.root) = Matrix.trace (B * T a Y) := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, S.root_sq]
    rw [hS]
    by_cases h : a = a₀ <;> simp [h, Matrix.trace_smul, htrace]
  simp_rw [hc]
  rw [Finset.sum_add_distrib, ← backwardEffect_trace]
  have ht : Matrix.trace (backwardEffect T B * Y) = Matrix.trace (H.support * X) := by
    change Matrix.trace (backwardEffect T B * (H.inverseRoot * X * H.inverseRoot)) = _
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      H.inverse_effect]
  rw [ht]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sub_mul, Matrix.one_mul,
    Matrix.trace_sub]
  ring

end
end FiniteMemory.Chains
