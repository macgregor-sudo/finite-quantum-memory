module

public import Mathlib

/-!
Linear algebra for step 6 of the proof of Theorem 6.9.

* `indep_cofinite`: vectors depending polynomially on `t ∈ ℂ` that are linearly independent at one
  value of `t` are independent for all but finitely many `t` (a nonzero determinant).
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.RowsAlg

open Polynomial
open scoped Matrix

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A polynomial curve of vectors: `t ↦ ∑_d t^d • a d`. -/
def pcurve {D : ℕ} (a : Fin D → W) (t : ℂ) : W := ∑ d : Fin D, (t ^ (d : ℕ)) • a d

theorem pcurve_map {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {D : ℕ} (f : W →ₗ[ℂ] W')
    (a : Fin D → W) (t : ℂ) : f (pcurve a t) = pcurve (fun d => f (a d)) t := by
  simp [pcurve, map_sum, map_smul]

/-- Independence at one point forces independence off a finite set. -/
theorem indep_cofinite {p D : ℕ} (a : Fin p → Fin D → W) (t₀ : ℂ)
    (h : LinearIndependent ℂ (fun b => pcurve (a b) t₀)) :
    {t : ℂ | ¬ LinearIndependent ℂ (fun b => pcurve (a b) t)}.Finite := by
  classical
  set f : Fin p → W := fun b => pcurve (a b) t₀
  set L : (Fin p → ℂ) →ₗ[ℂ] W := Fintype.linearCombination ℂ f
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp h
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective L hL
  have hΨf : ∀ b, Ψ (f b) = Pi.single b 1 := by
    intro b
    have : L (Pi.single b 1) = f b := by
      simp [L, Fintype.linearCombination_apply, Pi.single_apply]
    rw [← this]
    exact congrArg (fun g => g (Pi.single b 1)) hΨ
  let M : ℂ → Matrix (Fin p) (Fin p) ℂ := fun t => Matrix.of fun i b => Ψ (pcurve (a b) t) i
  -- the polynomial matrix
  let P : Matrix (Fin p) (Fin p) ℂ[X] :=
    Matrix.of fun i b => ∑ d : Fin D, C (Ψ (a b d) i) * X ^ (d : ℕ)
  have hP : ∀ t, (P.map (Polynomial.eval t)) = M t := by
    intro t
    ext i b
    rw [Matrix.map_apply]
    simp only [P, M, Matrix.of_apply, pcurve, map_sum, map_smul,
      Polynomial.eval_finsetSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eval_mul, eval_C,
      eval_pow, eval_X]
    exact Finset.sum_congr rfl (fun d _ => mul_comm _ _)
  have hdet : ∀ t, (P.det).eval t = (M t).det := by
    intro t
    rw [← hP t]
    simpa using (RingHom.map_det (Polynomial.evalRingHom t) P)
  have h0 : (P.det).eval t₀ = 1 := by
    rw [hdet]
    have : M t₀ = 1 := by
      ext i b
      have := congrFun (hΨf b) i
      simp only [f] at this
      simp only [M, Matrix.of_apply]
      rw [this, Matrix.one_apply, Pi.single_apply]
    rw [this, Matrix.det_one]
  have hne : P.det ≠ 0 := by
    intro hz
    rw [hz, Polynomial.eval_zero] at h0
    exact zero_ne_one h0
  apply Set.Finite.subset (P.det.roots.toFinset.finite_toSet)
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, IsRoot.def]
  by_contra hroot
  apply ht
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hM : M t *ᵥ c = 0 := by
    ext i
    have := congrArg (fun w => Ψ w i) hc
    simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at this
    simp only [M, Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply]
    rw [← this]
    exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
  have := Matrix.eq_zero_of_mulVec_eq_zero (by rwa [← hdet]) hM
  intro b
  exact congrFun this b

end FiniteMemory.Twelve.RowsAlg
