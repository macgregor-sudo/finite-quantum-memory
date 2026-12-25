module

public import FiniteMemory.Twelve.Rows.NullCurves

/-!
Real points of the null quadric, in the form used in step 6 of the proof of Theorem 6.9 (where
the printed proof uses Zariski density of the real points `[1 : 𝐧]`, `𝐧 ∈ S⁸`): for a linear
family `K : ℂ¹⁰ → Hom(V, W)`, the rank of `K n` at any nonzero null `n` is attained or exceeded at
some real point `(1, 𝐧)`, `|𝐧| = 1`.

Move `n` to `n₀ + n₁ ≠ 0` by a signed permutation, write it as `c · nw(w)` with `w ∈ ℂ⁸`, and
follow the polynomial path `t ↦ nw(Re w + t Im w)`, which passes through `w` at `t = i`;
independence of finitely many vectors holds off a finite set of `t`, so at some real `t`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.RealDensity

open FiniteMemory.Twelve FiniteMemory.Twelve.RowsAlg FiniteMemory.Twelve.RowsCone Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W]

theorem card_le_finrank_range (f : V →ₗ[ℂ] W) {p : ℕ} (v : Fin p → V)
    (h : LinearIndependent ℂ (fun b => f (v b))) : p ≤ finrank ℂ (LinearMap.range f) := by
  have hcard := finrank_span_eq_card h
  have hspan : Submodule.span ℂ (Set.range (fun b => f (v b))) ≤ LinearMap.range f := by
    rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact ⟨v b, rfl⟩
  have hle := Submodule.finrank_mono hspan
  rw [hcard, Fintype.card_fin] at hle
  exact hle

omit [FiniteDimensional ℂ W] in
theorem range_smul_eq (f : V →ₗ[ℂ] W) {c : ℂ} (hc : c ≠ 0) :
    LinearMap.range (c • f) = LinearMap.range f := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨c • x, by simp⟩
  · rintro ⟨x, rfl⟩; exact ⟨c⁻¹ • x, by simp [smul_smul, hc]⟩

theorem finrank_range_smul (K : SpinVec →ₗ[ℂ] V →ₗ[ℂ] W) (n : SpinVec) {c : ℂ} (hc : c ≠ 0) :
    finrank ℂ (LinearMap.range (K (c • n))) = finrank ℂ (LinearMap.range (K n)) := by
  rw [map_smul, range_smul_eq _ hc]

/-- Some independent preimages of a basis of `range f`. -/
theorem exists_indep_preimages (f : V →ₗ[ℂ] W) :
    ∃ v : Fin (finrank ℂ (LinearMap.range f)) → V, LinearIndependent ℂ (fun b => f (v b)) := by
  let bs := Module.finBasis ℂ (LinearMap.range f)
  have hpre : ∀ b, ∃ x, f x = (bs b : W) := fun b => (bs b).2
  choose v hv using hpre
  refine ⟨v, ?_⟩
  have : (fun b => f (v b)) = fun b => ((bs b : LinearMap.range f) : W) := funext hv
  rw [this]
  exact bs.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)

/-- The case `n = nw w`, `w ∈ ℂ⁸`: the rank there is reached or exceeded at some real `w`. -/
theorem exists_real_nw (K : SpinVec →ₗ[ℂ] V →ₗ[ℂ] W) (w : Fin 8 → ℂ) :
    ∃ x : Fin 8 → ℝ, finrank ℂ (LinearMap.range (K (nw w))) ≤
      finrank ℂ (LinearMap.range (K (nw (fun i => (x i : ℂ))))) := by
  obtain ⟨ξs, hξs⟩ := exists_indep_preimages (K (nw w))
  set xr : Fin 8 → ℂ := fun i => ((w i).re : ℂ)
  set xi : Fin 8 → ℂ := fun i => ((w i).im : ℂ)
  let h : Fin 3 → SpinVec := ![mk (1 + d8 xr xr) (1 - d8 xr xr) ((2 : ℂ) • xr),
    mk (2 * d8 xr xi) (-(2 * d8 xr xi)) ((2 : ℂ) • xi), mk (d8 xi xi) (-(d8 xi xi)) 0]
  have hpath : ∀ t : ℂ, pcurve h t = nw (xr + t • xi) := by
    intro t
    have hdd : d8 (xr + t • xi) (xr + t • xi) = d8 xr xr + t * (2 * d8 xr xi) + t ^ 2 * d8 xi xi := by
      simp only [d8_add_l, d8_add_r, d8_smul_l, d8_smul_r]; rw [d8_comm xi xr]; ring
    have hp3 : pcurve h t = h 0 + t • h 1 + t ^ 2 • h 2 := by
      simp [pcurve, Fin.sum_univ_three]
    rw [hp3]
    have e0 : h 0 = mk (1 + d8 xr xr) (1 - d8 xr xr) ((2 : ℂ) • xr) := rfl
    have e1 : h 1 = mk (2 * d8 xr xi) (-(2 * d8 xr xi)) ((2 : ℂ) • xi) := rfl
    have e2 : h 2 = mk (d8 xi xi) (-(d8 xi xi)) 0 := rfl
    rw [e0, e1, e2]
    simp only [mk_smul, mk_add, nw, hdd]
    apply mk_ext
    · ring
    · ring
    · funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  let a : Fin (finrank ℂ (LinearMap.range (K (nw w)))) → Fin 3 → W := fun b d => K (h d) (ξs b)
  have ha : ∀ b t, pcurve (a b) t = K (nw (xr + t • xi)) (ξs b) := by
    intro b t
    rw [← hpath]
    have := pcurve_map (K.flip (ξs b)) h t
    simpa using this.symm
  have hI : xr + Complex.I • xi = w := by
    funext i; simp only [xr, xi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]; exact Complex.re_add_im (w i)
  have h0 : LinearIndependent ℂ (fun b => pcurve (a b) Complex.I) := by
    simp only [ha, hI]; exact hξs
  have hfin := indep_cofinite a Complex.I h0
  have hinf : (Set.range (fun r : ℝ => (r : ℂ))).Infinite :=
    Set.infinite_range_of_injective Complex.ofReal_injective
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := (hinf.sdiff hfin).nonempty
  simp only [Set.mem_ofPred_eq, not_not] at hr
  refine ⟨fun i => (w i).re + r * (w i).im, ?_⟩
  have hx : (fun i => (((w i).re + r * (w i).im : ℝ) : ℂ)) = xr + (r : ℂ) • xi := by
    funext i; simp [xr, xi]
  rw [hx]
  apply card_le_finrank_range
  simpa only [ha] using hr

/-- Real points `(1, 𝐧)` with `|𝐧| = 1`, written as `v` with `v₀ = 1`, `∑ vₓ² = 2`. -/
def IsRealUnit (v : Fin 10 → ℝ) : Prop := v 0 = 1 ∧ ∑ x, v x ^ 2 = 2

theorem nw_real_eq (x : Fin 8 → ℝ) :
    ∃ N : ℂ, N ≠ 0 ∧ ∃ v : Fin 10 → ℝ, IsRealUnit v ∧
      nw (fun i => (x i : ℂ)) = N • (fun k => (v k : ℂ)) := by
  set S : ℝ := ∑ i, x i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hN : (0 : ℝ) < 1 + S := by linarith
  let v : Fin 10 → ℝ := Fin.cons 1 (Fin.cons ((1 - S) / (1 + S)) (fun i => 2 * x i / (1 + S)))
  refine ⟨((1 + S : ℝ) : ℂ), by exact_mod_cast hN.ne', v, ⟨rfl, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [v, Fin.cons_zero, Fin.cons_succ]
    have : ∑ i : Fin 8, (2 * x i / (1 + S)) ^ 2 = 4 * S / (1 + S) ^ 2 := by
      rw [hS, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by field_simp; ring
    rw [this]; field_simp; ring
  · have hNc : (1 + (S : ℂ)) ≠ 0 := by exact_mod_cast hN.ne'
    have hd : d8 (fun i => (x i : ℂ)) (fun i => (x i : ℂ)) = (S : ℂ) := by
      simp [d8, hS, pow_two]
    rw [nw, hd, eq_mk (((1 + S : ℝ) : ℂ) • fun k => (v k : ℂ))]
    apply mk_ext
    · simp [v]
    · simp only [Pi.smul_apply, smul_eq_mul, v, Fin.cons_zero, Fin.cons_succ, Fin.cons_one]
      push_cast; field_simp
    · funext i
      simp only [tail8, Pi.smul_apply, smul_eq_mul, v, Fin.cons_succ]
      push_cast; field_simp

/-- Density of real points, in the form used: at any nonzero null `n`, some real point `(1, 𝐧)`,
`𝐧 ∈ S⁸`, has rank at least that of `K n`. -/
theorem exists_real_point (K : SpinVec →ₗ[ℂ] V →ₗ[ℂ] W) {n : SpinVec} (hn : n ≠ 0)
    (hq : qform n = 0) :
    ∃ v : Fin 10 → ℝ, IsRealUnit v ∧ finrank ℂ (LinearMap.range (K n)) ≤
      finrank ℂ (LinearMap.range (K (fun k => (v k : ℂ)))) := by
  obtain ⟨σ, hσ⟩ := exists_sperm n hn
  have hq' : qform (σ.L n) = 0 := by rw [σ.qform_L]; exact hq
  have hc : (σ.L n 0 + σ.L n 1) / 2 ≠ 0 := div_ne_zero hσ two_ne_zero
  have heq := eq_smul_nw hq' hσ
  set w := (1 / (σ.L n 0 + σ.L n 1)) • tail8 (σ.L n)
  let K' := K ∘ₗ σ.L
  obtain ⟨x, hx⟩ := exists_real_nw K' w
  obtain ⟨N, hN, v, hv, hnv⟩ := nw_real_eq x
  obtain ⟨v', hv'0, hv'1, hLv⟩ := σ.L_real v hv.1 hv.2
  refine ⟨v', ⟨hv'0, hv'1⟩, ?_⟩
  have e1 : finrank ℂ (LinearMap.range (K n)) = finrank ℂ (LinearMap.range (K' (nw w))) := by
    have : K n = K (σ.L (σ.L n)) := by rw [σ.L_L]
    rw [this]
    show _ = finrank ℂ (LinearMap.range (K (σ.L (nw w))))
    rw [heq, map_smul, finrank_range_smul K _ hc]
  have e2 : finrank ℂ (LinearMap.range (K' (nw (fun i => (x i : ℂ))))) =
      finrank ℂ (LinearMap.range (K (fun k => (v' k : ℂ)))) := by
    show finrank ℂ (LinearMap.range (K (σ.L (nw (fun i => (x i : ℂ)))))) = _
    rw [hnv, map_smul, finrank_range_smul K _ hN, hLv]
  rw [e1, ← e2]; exact hx

end FiniteMemory.Twelve.RealDensity
