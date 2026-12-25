module

public import FiniteMemory.Twelve.CodimensionTwo.PolynomialCurves
public import FiniteMemory.Twelve.Rows.Inequalities

/-!
Polynomial null curves and polynomial kernel sections, for step 7 of the proof of Theorem 6.9.

* `exists_curve_between`: through two null vectors `a, b` the conic
  `(1-t)² a + t² b + t(1-t) m` (`m ⊥ a, b`, `(m,m) = -2 (a,b)`) lies in the null quadric;
* `exists_tangent_curve`: through a nonzero null `n`, with velocity `x ⊥ n`, a polynomial null curve
  `n + t x + t² w(t)` (the cubic curve of `Rows.NullCurves`, moved by a signed permutation);
* `exists_section`: along a polynomial curve `n(t)` on which `rank K_{n(t)}|_R` is maximal at `t₀`,
  every `ξ₀ ∈ R` with `K_{n(t₀)} ξ₀ = 0` extends to a polynomial `σ(t) ∈ R` with `K_{n(t)} σ(t) = 0`
  for all `t` and `σ(t₀) = ξ₀` (Cramer's rule with the adjugate).
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.CodimCurve

open Polynomial Module FiniteMemory.Twelve FiniteMemory.Twelve.CodimPoly
  FiniteMemory.Twelve.Spinor FiniteMemory.Twelve.RowsCone FiniteMemory.Twelve.RowsAlg
open scoped Matrix

/-! ### Null curves -/

theorem qform_smul' (c : ℂ) (n : SpinVec) : qform (c • n) = c ^ 2 * qform n := by
  simp only [qform, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero]; ring

theorem qform_conic (a b m : SpinVec) (t : ℂ) :
    qform ((1 - t) ^ 2 • a + t ^ 2 • b + (t * (1 - t)) • m) =
      (1 - t) ^ 4 * qform a + t ^ 4 * qform b + (t * (1 - t)) ^ 2 * qform m +
        2 * ((1 - t) ^ 2 * t ^ 2) * polar a b + 2 * ((1 - t) ^ 2 * (t * (1 - t))) * polar a m +
        2 * (t ^ 2 * (t * (1 - t))) * polar b m := by
  simp only [qform, polar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  ring

theorem exists_conic_mid {a b : SpinVec} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ m : SpinVec, polar a m = 0 ∧ polar b m = 0 ∧ qform m = -2 * polar a b := by
  by_cases hp : polar a b = 0
  · exact ⟨0, by simp [polar], by simp [polar], by simp [qform, hp]⟩
  set Wa := LinearMap.ker (polarB a)
  set Wb := LinearMap.ker (polarB b)
  have h1 : finrank ℂ Wa = 9 := Rows.finrank_perp ha
  have h2 : finrank ℂ Wb = 9 := Rows.finrank_perp hb
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq Wa Wb
  have h4 := Submodule.finrank_le (Wa ⊔ Wb)
  simp only [Module.finrank_fin_fun] at h4
  have hW : 8 ≤ finrank ℂ ↥(Wa ⊓ Wb) := by omega
  have hex : ∃ w ∈ Wa ⊓ Wb, qform w ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hiso : ∀ x ∈ Wa ⊓ Wb, ∀ y ∈ Wa ⊓ Wb, polar x y = 0 := by
      intro x hx y hy
      have := qform_add x y
      rw [hcon x hx, hcon y hy, hcon (x + y) ((Wa ⊓ Wb).add_mem hx hy)] at this
      have h2' : (2 : ℂ) * polar x y = 0 := by linear_combination -this
      exact (mul_eq_zero.mp h2').resolve_left two_ne_zero
    have := finrank_le_five_of_isotropic _ hiso
    omega
  obtain ⟨w, hw, hqw⟩ := hex
  have hwa : polar a w = 0 := by
    have : polarB a w = 0 := (Submodule.mem_inf.mp hw).1
    rwa [polarB_apply] at this
  have hwb : polar b w = 0 := by
    have : polarB b w = 0 := (Submodule.mem_inf.mp hw).2
    rwa [polarB_apply] at this
  set x : ℂ := -2 * polar a b / qform w
  set c : ℂ := x ^ ((2 : ℕ)⁻¹ : ℂ)
  have hc : c ^ 2 = x := by
    have := Complex.cpow_nat_inv_pow x (n := 2) (by norm_num)
    simpa [c] using this
  refine ⟨c • w, by rw [polar_smul_r, hwa, mul_zero], by rw [polar_smul_r, hwb, mul_zero], ?_⟩
  rw [qform_smul', hc, show x = -2 * polar a b / qform w from rfl]
  field_simp

/-- A polynomial null curve through two null vectors. -/
theorem exists_curve_between {a b : SpinVec} (ha : a ≠ 0) (hb : b ≠ 0) (hqa : qform a = 0)
    (hqb : qform b = 0) :
    ∃ n : ℂ → SpinVec, IsPoly n ∧ (∀ t, qform (n t) = 0) ∧ n 0 = a ∧ n 1 = b := by
  obtain ⟨m, hma, hmb, hmm⟩ := exists_conic_mid ha hb
  refine ⟨fun t => (1 - t) ^ 2 • a + t ^ 2 • b + (t * (1 - t)) • m, ?_, ?_, ?_, ?_⟩
  · have e1 : IsPoly (fun t : ℂ => (1 - t) ^ 2) := isPoly_scalar_iff.2 ⟨(1 - X) ^ 2, by simp⟩
    have e2 : IsPoly (fun t : ℂ => t ^ 2) := isPoly_scalar_iff.2 ⟨X ^ 2, by simp⟩
    have e3 : IsPoly (fun t : ℂ => t * (1 - t)) := isPoly_scalar_iff.2 ⟨X * (1 - X), by simp⟩
    exact ((e1.smul (isPoly_const a)).add (e2.smul (isPoly_const b))).add
      (e3.smul (isPoly_const m))
  · intro t
    rw [qform_conic, hqa, hqb, hma, hmb, hmm]; ring
  · simp
  · simp

/-- A polynomial null curve through `n` with velocity `x`. -/
theorem exists_tangent_curve {n x : SpinVec} (hn : n ≠ 0) (hq : qform n = 0) (hp : polar n x = 0) :
    ∃ w : ℂ → SpinVec, IsPoly w ∧ ∀ t, qform (n + t • x + t ^ 2 • w t) = 0 := by
  obtain ⟨σ, hσ⟩ := exists_sperm n hn
  obtain ⟨g, hg0, hg1, hgq⟩ := exists_null_curve (n := σ.L n) (nd := σ.L x)
    (by rw [σ.qform_L]; exact hq) hσ (by rw [σ.polar_L]; exact hp)
  refine ⟨fun t => σ.L (g 2 + t • g 3), ?_, fun t => ?_⟩
  · exact ((isPoly_const (g 2)).add (isPoly_const (g 3)).id_smul).map σ.L
  · have h := hgq t
    rw [pcurve_four, hg0, hg1] at h
    rw [← σ.qform_L]
    convert h using 2
    simp only [map_add, map_smul, σ.L_L, smul_add, smul_smul]
    rw [show t ^ 3 = t ^ 2 * t by ring]; abel

/-! ### Kernel sections -/

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem exists_section (R : Submodule ℂ V) (K : SpinVec →ₗ[ℂ] V →ₗ[ℂ] W) {n : ℂ → SpinVec}
    (hn : IsPoly n) (t₀ : ℂ)
    (hmax : ∀ t, finrank ℂ (LinearMap.range (K.compl₂ R.subtype (n t))) ≤
      finrank ℂ (LinearMap.range (K.compl₂ R.subtype (n t₀))))
    {ξ₀ : V} (hξR : ξ₀ ∈ R) (hξ : K (n t₀) ξ₀ = 0) :
    ∃ σ : ℂ → V, IsPoly σ ∧ (∀ t, σ t ∈ R) ∧ (∀ t, K (n t) (σ t) = 0) ∧ σ t₀ = ξ₀ := by
  classical
  set Kf := K.compl₂ R.subtype
  set r := finrank ℂ (LinearMap.range (Kf (n t₀)))
  obtain ⟨e, he⟩ := RealDensity.exists_indep_preimages (Kf (n t₀))
  have hKf : ∀ t (y : R), Kf (n t) y = K (n t) (y : V) := fun _ _ => rfl
  set L : (Fin r → ℂ) →ₗ[ℂ] W := Fintype.linearCombination ℂ (fun b => Kf (n t₀) (e b))
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp he
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective L hL
  have hΨe : ∀ b, Ψ (K (n t₀) (e b : V)) = Pi.single b 1 := by
    intro b
    have : L (Pi.single b 1) = Kf (n t₀) (e b) := by
      simp [L, Fintype.linearCombination_apply, Pi.single_apply]
    rw [← hKf, ← this]
    exact congrArg (fun g => g (Pi.single b 1)) hΨ
  -- polynomial entries
  have hent : ∀ i b, ∃ q : ℂ[X], ∀ t, Ψ (K (n t) (e b : V)) i = q.eval t := fun i b =>
    isPoly_scalar_iff.1 ((hn.map (K.flip (e b : V))).map ((LinearMap.proj i).comp Ψ))
  choose P hP using hent
  have hyent : ∀ i, ∃ q : ℂ[X], ∀ t, Ψ (K (n t) ξ₀) i = q.eval t := fun i =>
    isPoly_scalar_iff.1 ((hn.map (K.flip ξ₀)).map ((LinearMap.proj i).comp Ψ))
  choose Q hQ using hyent
  let Mt : ℂ → Matrix (Fin r) (Fin r) ℂ := fun t => Matrix.of fun i b => Ψ (K (n t) (e b : V)) i
  let yt : ℂ → Fin r → ℂ := fun t i => Ψ (K (n t) ξ₀) i
  let PM : Matrix (Fin r) (Fin r) ℂ[X] := Matrix.of fun i b => P i b
  let c : Fin r → ℂ[X] := PM.adjugate *ᵥ Q
  have hPM : ∀ t, PM.map (Polynomial.eval t) = Mt t := by
    intro t; ext i b; simp [PM, Mt, hP]
  have hdet : ∀ t, (PM.det).eval t = (Mt t).det := by
    intro t
    rw [← hPM t]
    simpa using (RingHom.map_det (Polynomial.evalRingHom t) PM)
  have hc : ∀ t b, (c b).eval t = ((Mt t).adjugate *ᵥ yt t) b := by
    intro t b
    have := RingHom.map_mulVec (Polynomial.evalRingHom t) PM.adjugate Q b
    simp only [coe_evalRingHom] at this
    have hadj := RingHom.map_adjugate (Polynomial.evalRingHom t) PM
    simp only [RingHom.mapMatrix_apply, coe_evalRingHom] at hadj
    rw [this, hadj, hPM t]
    congr 1
    funext i; simp [yt, hQ]
  have hM0 : Mt t₀ = 1 := by
    ext i b
    have := congrFun (hΨe b) i
    simp only [Mt, Matrix.of_apply]
    rw [this, Matrix.one_apply, Pi.single_apply]
  have hy0 : yt t₀ = 0 := by funext i; simp [yt, hξ]
  let σ : ℂ → V := fun t => (PM.det).eval t • ξ₀ - ∑ b, (c b).eval t • (e b : V)
  have hσR : ∀ t, σ t ∈ R := fun t =>
    R.sub_mem (R.smul_mem _ hξR) (R.sum_mem fun b _ => R.smul_mem _ (e b).2)
  have hσP : IsPoly σ :=
    ((isPoly_const ξ₀).smul_poly _).sub (IsPoly.sum _ fun b => (isPoly_const _).smul_poly _)
  have hΨσ : ∀ t, Ψ (K (n t) (σ t)) = 0 := by
    intro t
    have hlin : Ψ (K (n t) (σ t)) = (Mt t).det • yt t - Mt t *ᵥ ((Mt t).adjugate *ᵥ yt t) := by
      funext i
      simp only [σ, map_sub, map_smul, map_sum, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, hdet, hc]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Mt, Matrix.of_apply, yt]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [hlin, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_self]
  have hzero : ∀ t, (PM.det).eval t ≠ 0 → K (n t) (σ t) = 0 := by
    intro t hdt
    rw [hdet] at hdt
    have hind : LinearIndependent ℂ (fun b => Kf (n t) (e b)) := by
      rw [Fintype.linearIndependent_iff]
      intro d hd
      have hM : Mt t *ᵥ d = 0 := by
        ext i
        have := congrArg (fun w => Ψ w i) hd
        simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, hKf] at this
        simp only [Mt, Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply]
        rw [← this]
        exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdt hM)
    have hspan : Submodule.span ℂ (Set.range (fun b => Kf (n t) (e b))) =
        LinearMap.range (Kf (n t)) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact ⟨e b, rfl⟩
      · rw [finrank_span_eq_card hind, Fintype.card_fin]
        exact le_antisymm (by
          have := RealDensity.card_le_finrank_range (Kf (n t)) e hind
          omega) (hmax t)
    have hmem : K (n t) (σ t) ∈ Submodule.span ℂ (Set.range (fun b => Kf (n t) (e b))) := by
      rw [hspan]; exact ⟨⟨σ t, hσR t⟩, rfl⟩
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    have hM : Mt t *ᵥ d = 0 := by
      ext i
      have := congrArg (fun w => Ψ w i) hd
      rw [hΨσ t] at this
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hKf,
        Pi.zero_apply] at this
      simp only [Mt, Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply]
      simpa [mul_comm] using this
    have hd0 := Matrix.eq_zero_of_mulVec_eq_zero hdt hM
    rw [← hd, hd0]; simp
  have hdet0 : (PM.det).eval t₀ ≠ 0 := by rw [hdet, hM0, Matrix.det_one]; exact one_ne_zero
  have hfin := (isPoly_eval PM.det).finite_zero hdet0
  refine ⟨σ, hσP, hσR, ?_, ?_⟩
  · apply (IsPoly.bilin K hn hσP).eq_zero_of_cofinite
    refine hfin.subset fun t ht => ?_
    simp only [Set.mem_ofPred_eq] at ht ⊢
    by_contra h; exact ht (hzero t h)
  · simp only [σ, hc, hy0, Matrix.mulVec_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      sub_zero, hdet, hM0, Matrix.det_one, one_smul]

end FiniteMemory.Twelve.CodimCurve
