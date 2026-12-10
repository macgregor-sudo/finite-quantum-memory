module

public import FiniteMemory.Twelve.Rows.RealPoint

/-!
Polynomial curves `ℂ → V` (every linear coordinate is a polynomial), for step 7 of the proof of
Theorem 6.9.

* closure under sums, polynomial scalars, linear and bilinear maps;
* a polynomial curve vanishing at infinitely many points vanishes; nonvanishing at one point
  means vanishing at finitely many;
* `f t = f 0 + t • τ t` with `τ` polynomial;
* independence at one point gives independence off a finite set, and so ranks of
  `B (x t)` are lower semicontinuous along polynomial `x`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.CodimPoly

open Polynomial Module
open scoped Matrix

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- `f` is a polynomial curve: every linear functional of `f t` is a polynomial in `t`. -/
def IsPoly (f : ℂ → V) : Prop := ∀ φ : Module.Dual ℂ V, ∃ p : ℂ[X], ∀ t, φ (f t) = p.eval t

theorem isPoly_const (v : V) : IsPoly (fun _ : ℂ => v) := fun φ => ⟨C (φ v), fun t => by simp⟩

theorem IsPoly.add {f g : ℂ → V} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun t => f t + g t) := by
  intro φ
  obtain ⟨p, hp⟩ := hf φ
  obtain ⟨q, hq⟩ := hg φ
  exact ⟨p + q, fun t => by simp [hp, hq]⟩

theorem IsPoly.neg {f : ℂ → V} (hf : IsPoly f) : IsPoly (fun t => -f t) := by
  intro φ
  obtain ⟨p, hp⟩ := hf φ
  exact ⟨-p, fun t => by simp [hp]⟩

theorem IsPoly.sub {f g : ℂ → V} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun t => f t - g t) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsPoly.smul_poly {f : ℂ → V} (hf : IsPoly f) (p : ℂ[X]) :
    IsPoly (fun t => p.eval t • f t) := by
  intro φ
  obtain ⟨q, hq⟩ := hf φ
  exact ⟨p * q, fun t => by simp [hq]⟩

theorem IsPoly.const_smul {f : ℂ → V} (hf : IsPoly f) (c : ℂ) : IsPoly (fun t => c • f t) := by
  simpa using hf.smul_poly (C c)

theorem IsPoly.id_smul {f : ℂ → V} (hf : IsPoly f) : IsPoly (fun t => t • f t) := by
  simpa using hf.smul_poly X

theorem IsPoly.pow_smul {f : ℂ → V} (hf : IsPoly f) (k : ℕ) : IsPoly (fun t => t ^ k • f t) := by
  simpa using hf.smul_poly (X ^ k)

theorem IsPoly.map {f : ℂ → V} (hf : IsPoly f) (L : V →ₗ[ℂ] W) : IsPoly (fun t => L (f t)) :=
  fun φ => hf (φ ∘ₗ L)

theorem IsPoly.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → V} (hf : ∀ i, IsPoly (f i)) :
    IsPoly (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPoly_const (0 : V)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

theorem isPoly_scalar_iff {f : ℂ → ℂ} : IsPoly f ↔ ∃ p : ℂ[X], ∀ t, f t = p.eval t := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h (LinearMap.id)
    exact ⟨p, fun t => by simpa using hp t⟩
  · rintro ⟨p, hp⟩ φ
    refine ⟨C (φ 1) * p, fun t => ?_⟩
    have : φ (f t) = f t * φ 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [this, hp]; simp [mul_comm]

theorem isPoly_eval (p : ℂ[X]) : IsPoly (fun t => p.eval t) := isPoly_scalar_iff.2 ⟨p, fun _ => rfl⟩

theorem IsPoly.smul {f : ℂ → V} {c : ℂ → ℂ} (hc : IsPoly c) (hf : IsPoly f) :
    IsPoly (fun t => c t • f t) := by
  obtain ⟨p, hp⟩ := isPoly_scalar_iff.1 hc
  simpa [hp] using hf.smul_poly p

/-- Coordinates in a basis. -/
theorem IsPoly.expand [FiniteDimensional ℂ V] {f : ℂ → V} (hf : IsPoly f) :
    ∃ p : Fin (finrank ℂ V) → ℂ[X], ∀ t, f t = ∑ i, (p i).eval t • Module.finBasis ℂ V i := by
  let b := Module.finBasis ℂ V
  choose p hp using fun i => hf (b.coord i)
  refine ⟨p, fun t => ?_⟩
  conv_lhs => rw [← b.sum_repr (f t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hp i]; rfl

theorem IsPoly.bilin [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] (B : X →ₗ[ℂ] Y →ₗ[ℂ] W)
    {f : ℂ → X} {g : ℂ → Y} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun t => B (f t) (g t)) := by
  obtain ⟨p, hp⟩ := hf.expand
  obtain ⟨q, hq⟩ := hg.expand
  have e : (fun t => B (f t) (g t)) = fun t => ∑ i, ∑ k,
      ((p i).eval t * (q k).eval t) • B (Module.finBasis ℂ X i) (Module.finBasis ℂ Y k) := by
    funext t
    rw [hp t, hq t]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  rw [e]
  refine IsPoly.sum _ fun i => IsPoly.sum _ fun k => ?_
  have := (isPoly_const (B (Module.finBasis ℂ X i) (Module.finBasis ℂ Y k))).smul_poly
    (p i * q k)
  simpa using this

theorem IsPoly.apply_curve [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (B : X →ₗ[ℂ] Y →ₗ[ℂ] W) {f : ℂ → X} (hf : IsPoly f) (y : Y) :
    IsPoly (fun t => B (f t) y) := hf.map (B.flip y)

/-! ### Zeros -/

theorem IsPoly.eq_zero_of_infinite {f : ℂ → V} (hf : IsPoly f) (h : {t | f t = 0}.Infinite) :
    ∀ t, f t = 0 := by
  intro t
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  obtain ⟨p, hp⟩ := hf φ
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine h.mono fun s hs => ?_
    simp only [Set.mem_ofPred_eq] at hs ⊢
    rw [IsRoot.def, ← hp s, hs, map_zero]
  rw [hp t, hp0, eval_zero]

theorem IsPoly.finite_zero {f : ℂ → V} (hf : IsPoly f) {t₀ : ℂ} (h : f t₀ ≠ 0) :
    {t | f t = 0}.Finite := by
  by_contra hinf
  exact h (hf.eq_zero_of_infinite hinf t₀)

theorem infinite_of_finite_compl {P : ℂ → Prop} (h : {t | ¬ P t}.Finite) : {t | P t}.Infinite := by
  have : {t | P t} = {t | ¬ P t}ᶜ := by ext; simp
  rw [this]; exact h.infinite_compl

theorem IsPoly.eq_zero_of_cofinite {f : ℂ → V} (hf : IsPoly f) (h : {t | ¬ f t = 0}.Finite) :
    ∀ t, f t = 0 := hf.eq_zero_of_infinite (infinite_of_finite_compl h)

/-- Membership in a subspace off a finite set gives membership everywhere. -/
theorem IsPoly.mem_of_cofinite {f : ℂ → V} (hf : IsPoly f) (S : Submodule ℂ V)
    (h : {t | f t ∉ S}.Finite) : ∀ t, f t ∈ S := by
  intro t
  have h2 := (hf.map S.mkQ).eq_zero_of_cofinite (by
    refine h.subset fun s hs => ?_
    simp only [Set.mem_ofPred_eq] at hs ⊢
    intro hm; apply hs; rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hm) t
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2

/-- `f t = f 0 + t • τ t`. -/
theorem IsPoly.div_t [FiniteDimensional ℂ V] {f : ℂ → V} (hf : IsPoly f) :
    ∃ τ : ℂ → V, IsPoly τ ∧ ∀ t, f t = f 0 + t • τ t := by
  obtain ⟨p, hp⟩ := hf.expand
  have hdvd : ∀ i, X ∣ p i - C ((p i).eval 0) := by
    intro i
    rw [Polynomial.X_dvd_iff]
    simp [Polynomial.coeff_zero_eq_eval_zero]
  choose q hq using hdvd
  refine ⟨fun t => ∑ i, (q i).eval t • Module.finBasis ℂ V i, ?_, fun t => ?_⟩
  · exact IsPoly.sum _ fun i => (isPoly_const _).smul_poly (q i)
  · rw [hp t, hp 0, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg (Polynomial.eval t) (hq i)
    simp only [eval_sub, eval_C, eval_mul, eval_X] at this
    rw [smul_smul, ← add_smul]
    congr 1
    linear_combination this

/-! ### Independence off a finite set -/

theorem indep_cofinite [FiniteDimensional ℂ V] {p : ℕ} (f : Fin p → ℂ → V) (hf : ∀ b, IsPoly (f b))
    (t₀ : ℂ) (h : LinearIndependent ℂ (fun b => f b t₀)) :
    {t : ℂ | ¬ LinearIndependent ℂ (fun b => f b t)}.Finite := by
  classical
  set L : (Fin p → ℂ) →ₗ[ℂ] V := Fintype.linearCombination ℂ (fun b => f b t₀)
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp h
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective L hL
  have hΨf : ∀ b, Ψ (f b t₀) = Pi.single b 1 := by
    intro b
    have : L (Pi.single b 1) = f b t₀ := by
      simp [L, Fintype.linearCombination_apply, Pi.single_apply]
    rw [← this]
    exact congrArg (fun g => g (Pi.single b 1)) hΨ
  have hent : ∀ i b, ∃ q : ℂ[X], ∀ t, Ψ (f b t) i = q.eval t := fun i b =>
    isPoly_scalar_iff.1 ((hf b).map ((LinearMap.proj i).comp Ψ))
  choose P hP using hent
  let Mt : ℂ → Matrix (Fin p) (Fin p) ℂ := fun t => Matrix.of fun i b => Ψ (f b t) i
  let PM : Matrix (Fin p) (Fin p) ℂ[X] := Matrix.of fun i b => P i b
  have hPM : ∀ t, PM.map (Polynomial.eval t) = Mt t := by
    intro t; ext i b; simp [PM, Mt, hP]
  have hdet : ∀ t, (PM.det).eval t = (Mt t).det := by
    intro t
    rw [← hPM t]
    simpa using (RingHom.map_det (Polynomial.evalRingHom t) PM)
  have h0 : (PM.det).eval t₀ = 1 := by
    rw [hdet]
    have : Mt t₀ = 1 := by
      ext i b
      have := congrFun (hΨf b) i
      simp only [Mt, Matrix.of_apply]
      rw [this, Matrix.one_apply, Pi.single_apply]
    rw [this, Matrix.det_one]
  have hne : PM.det ≠ 0 := by
    intro hz; rw [hz, eval_zero] at h0; exact zero_ne_one h0
  apply Set.Finite.subset (PM.det.roots.toFinset.finite_toSet)
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, IsRoot.def]
  by_contra hroot
  apply ht
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hM : Mt t *ᵥ c = 0 := by
    ext i
    have := congrArg (fun w => Ψ w i) hc
    simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at this
    simp only [Mt, Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply]
    rw [← this]
    exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
  have := Matrix.eq_zero_of_mulVec_eq_zero (by rwa [← hdet]) hM
  intro b
  exact congrFun this b

/-- Lower semicontinuity of rank along a polynomial curve. -/
theorem rank_cofinite [FiniteDimensional ℂ X] [FiniteDimensional ℂ W]
    (B : X →ₗ[ℂ] Y →ₗ[ℂ] W) {x : ℂ → X} (hx : IsPoly x) (t₀ : ℂ) :
    {t | finrank ℂ (LinearMap.range (B (x t))) < finrank ℂ (LinearMap.range (B (x t₀)))}.Finite := by
  obtain ⟨ys, hys⟩ := RealDensity.exists_indep_preimages (B (x t₀))
  have hfin := indep_cofinite (fun b t => B (x t) (ys b)) (fun b => hx.map (B.flip (ys b))) t₀ hys
  refine hfin.subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq] at ht ⊢
  intro hli
  have := RealDensity.card_le_finrank_range (B (x t)) ys hli
  omega

end FiniteMemory.Twelve.CodimPoly
