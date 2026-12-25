module

public import FiniteMemory.Twelve.Spinor.CommonKernel
public import FiniteMemory.Twelve.Rows.GenericIndependence

/-!
The null quadric `qform n = 0` in `ℂ¹⁰`, for step 6 of the proof of Theorem 6.9.

* `nw x = (1 + x·x, 1 - x·x, 2x)`: the stereographic parametrization; `c • nw x` covers every null
  vector with `n₀ + n₁ ≠ 0`.
* `exists_null_curve`: through a null `n` with `n₀ + n₁ ≠ 0`, and for every `ṅ ⊥ n`, a cubic
  polynomial curve inside the quadric with velocity `ṅ` at `t = 0`.
* `SPerm`: signed permutations of the coordinates fixing `n₀`, preserving `qform`, `polar` and the
  real points `(1, 𝐧)`, `𝐧 ∈ S⁸`; one of them brings any nonzero null vector to `n₀ + n₁ ≠ 0`.
* `tangent_lift`: at a point of maximal rank on the quadric, if `ξ ∈ ker K_n` and `(n, ṅ) = 0`, then
  `K_ṅ ξ` lies in the range of `K_n`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.RowsCone

open FiniteMemory.Twelve FiniteMemory.Twelve.RowsAlg

/-- The bilinear dot product on `ℂ⁸`. -/
def d8 (x y : Fin 8 → ℂ) : ℂ := ∑ i, x i * y i

theorem d8_comm (x y : Fin 8 → ℂ) : d8 x y = d8 y x := by
  simp only [d8]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem d8_add_l (x y z : Fin 8 → ℂ) : d8 (x + y) z = d8 x z + d8 y z := by
  simp [d8, add_mul, Finset.sum_add_distrib]
theorem d8_add_r (x y z : Fin 8 → ℂ) : d8 x (y + z) = d8 x y + d8 x z := by
  simp [d8, mul_add, Finset.sum_add_distrib]
theorem d8_smul_l (c : ℂ) (x y : Fin 8 → ℂ) : d8 (c • x) y = c * d8 x y := by
  simp [d8, Finset.mul_sum, mul_assoc]
theorem d8_smul_r (c : ℂ) (x y : Fin 8 → ℂ) : d8 x (c • y) = c * d8 x y := by
  simp [d8, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
theorem d8_sub_r (x y z : Fin 8 → ℂ) : d8 x (y - z) = d8 x y - d8 x z := by
  simp [d8, mul_sub, Finset.sum_sub_distrib]

/-- The last eight coordinates. -/
def tail8 (n : SpinVec) : Fin 8 → ℂ := fun i => n i.succ.succ

theorem qform_eq (n : SpinVec) : qform n = n 0 ^ 2 - n 1 ^ 2 - d8 (tail8 n) (tail8 n) := by
  simp only [qform, d8, tail8, Fin.sum_univ_succ (n := 8)]
  simp only [Fin.succ_zero_eq_one, pow_two]; ring

theorem polar_eq (a b : SpinVec) : polar a b = a 0 * b 0 - a 1 * b 1 - d8 (tail8 a) (tail8 b) := by
  simp only [polar, d8, tail8, Fin.sum_univ_succ (n := 8)]
  simp only [Fin.succ_zero_eq_one]; ring

/-- Build a vector of `ℂ¹⁰` from `n₀`, `n₁` and the last eight coordinates. -/
def mk (a b : ℂ) (v : Fin 8 → ℂ) : SpinVec := Fin.cons a (Fin.cons b v)

@[simp] theorem mk_zero (a b : ℂ) (v : Fin 8 → ℂ) : mk a b v 0 = a := rfl
@[simp] theorem mk_one (a b : ℂ) (v : Fin 8 → ℂ) : mk a b v 1 = b := rfl
@[simp] theorem tail8_mk (a b : ℂ) (v : Fin 8 → ℂ) : tail8 (mk a b v) = v := rfl

theorem eq_mk (n : SpinVec) : n = mk (n 0) (n 1) (tail8 n) := by
  funext x
  refine Fin.cases rfl (fun y => Fin.cases rfl (fun z => rfl) y) x

theorem mk_ext {a b a' b' : ℂ} {v v' : Fin 8 → ℂ} (h0 : a = a') (h1 : b = b') (h2 : v = v') :
    mk a b v = mk a' b' v' := by rw [h0, h1, h2]

theorem mk_add (a b a' b' : ℂ) (v v' : Fin 8 → ℂ) :
    mk a b v + mk a' b' v' = mk (a + a') (b + b') (v + v') := by
  rw [eq_mk (mk a b v + mk a' b' v')]; rfl

theorem mk_smul (c a b : ℂ) (v : Fin 8 → ℂ) : c • mk a b v = mk (c * a) (c * b) (c • v) := by
  rw [eq_mk (c • mk a b v)]; rfl

theorem mk_zero_vec : (0 : SpinVec) = mk 0 0 0 := by rw [eq_mk 0]; rfl

theorem pcurve_four {W : Type*} [AddCommGroup W] [Module ℂ W] (g : Fin 4 → W) (t : ℂ) :
    pcurve g t = g 0 + t • g 1 + t ^ 2 • g 2 + t ^ 3 • g 3 := by
  simp [pcurve, Fin.sum_univ_four]

/-- Stereographic parametrization of the null quadric. -/
def nw (x : Fin 8 → ℂ) : SpinVec := mk (1 + d8 x x) (1 - d8 x x) ((2 : ℂ) • x)

theorem qform_nw (x : Fin 8 → ℂ) : qform (nw x) = 0 := by
  rw [qform_eq, nw, mk_zero, mk_one, tail8_mk, d8_smul_l, d8_smul_r]; ring

theorem qform_smul (c : ℂ) (n : SpinVec) : qform (c • n) = c ^ 2 * qform n := by
  simp only [qform, Pi.smul_apply, smul_eq_mul, mul_pow]; rw [mul_sub, Finset.mul_sum]

/-- Every null vector with `n₀ + n₁ ≠ 0` is `c • nw x`, with `c = (n₀ + n₁)/2`. -/
theorem eq_smul_nw {n : SpinVec} (hq : qform n = 0) (h : n 0 + n 1 ≠ 0) :
    n = ((n 0 + n 1) / 2) • nw ((1 / (n 0 + n 1)) • tail8 n) := by
  rw [qform_eq] at hq
  have hS : d8 (tail8 n) (tail8 n) = n 0 ^ 2 - n 1 ^ 2 := by linear_combination (-1 : ℂ) * hq
  rw [nw, mk_smul, eq_mk n]
  simp only [mk_zero, mk_one, tail8_mk, d8_smul_l, d8_smul_r, hS]
  apply mk_ext
  · field_simp; ring
  · field_simp; ring
  · funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp

/-- The cubic null curve through `n` with velocity `ṅ` (for `n₀ + n₁ ≠ 0`, `ṅ ⊥ n`). -/
theorem exists_null_curve {n nd : SpinVec} (hq : qform n = 0) (h : n 0 + n 1 ≠ 0)
    (hp : polar n nd = 0) :
    ∃ g : Fin 4 → SpinVec, g 0 = n ∧ g 1 = nd ∧ ∀ t, qform (pcurve g t) = 0 := by
  set c : ℂ := (n 0 + n 1) / 2 with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact div_ne_zero h two_ne_zero
  set cd : ℂ := (nd 0 + nd 1) / 2 with hcd
  set w : Fin 8 → ℂ := (1 / (2 * c)) • tail8 n with hw
  set wd : Fin 8 → ℂ := (1 / (2 * c)) • tail8 nd - (cd / (2 * c ^ 2)) • tail8 n with hwd
  set W0 := d8 w w
  set W1 := 2 * d8 w wd
  set W2 := d8 wd wd
  let g0 := mk (c * (1 + W0)) (c * (1 - W0)) ((2 * c) • w)
  let g1 := mk (cd * (1 + W0) + c * W1) (cd * (1 - W0) - c * W1) ((2 * cd) • w + (2 * c) • wd)
  let g2 := mk (cd * W1 + c * W2) (-(cd * W1 + c * W2)) ((2 * cd) • wd)
  let g3 := mk (cd * W2) (-(cd * W2)) 0
  let g : Fin 4 → SpinVec := ![g0, g1, g2, g3]
  have hcurve : ∀ t, pcurve g t = (c + t * cd) • nw (w + t • wd) := by
    intro t
    have hdd : d8 (w + t • wd) (w + t • wd) = W0 + t * W1 + t ^ 2 * W2 := by
      simp only [d8_add_l, d8_add_r, d8_smul_l, d8_smul_r, W0, W1, W2]
      rw [d8_comm wd w]; ring
    rw [pcurve_four]
    have e0 : g 0 = g0 := rfl
    have e1 : g 1 = g1 := rfl
    have e2 : g 2 = g2 := rfl
    have e3 : g 3 = g3 := rfl
    rw [e0, e1, e2, e3]
    simp only [g0, g1, g2, g3, mk_smul, mk_add, nw, hdd]
    apply mk_ext
    · ring
    · ring
    · funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
  have hq' := hq
  rw [qform_eq] at hq'
  have hp' := hp
  rw [polar_eq] at hp'
  have hS : d8 (tail8 n) (tail8 n) = n 0 ^ 2 - n 1 ^ 2 := by linear_combination (-1 : ℂ) * hq'
  have hS' : d8 (tail8 n) (tail8 nd) = n 0 * nd 0 - n 1 * nd 1 := by
    linear_combination (-1 : ℂ) * hp'
  refine ⟨g, ?_, ?_, ?_⟩
  · show mk _ _ _ = n
    rw [eq_mk n]
    simp only [W0, w, d8_smul_l, d8_smul_r, hS]
    apply mk_ext
    · rw [hc]; field_simp; ring
    · rw [hc]; field_simp; ring
    · funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  · show mk _ _ _ = nd
    rw [eq_mk nd]
    simp only [W0, W1, w, wd, d8_smul_l, d8_smul_r, d8_sub_r, hS, hS']
    apply mk_ext
    · rw [hcd, hc]; field_simp; ring
    · rw [hcd, hc]; field_simp; ring
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hcd]; field_simp; ring
  · intro t
    rw [hcurve, qform_smul, qform_nw, mul_zero]

/-! ## Signed permutations of the coordinates -/

theorem qform_eq_all (n : SpinVec) : qform n = 2 * n 0 ^ 2 - ∑ x, n x ^ 2 := by
  simp only [qform, Fin.sum_univ_succ (n := 9)]; ring

/-- A signed permutation of the coordinates fixing `n₀`, involutive. -/
structure SPerm where
  τ : Equiv.Perm (Fin 10)
  s : Fin 10 → ℝ
  τ0 : τ 0 = 0
  invol : ∀ x, τ (τ x) = x
  s0 : s 0 = 1
  ss : ∀ x, s x * s (τ x) = 1
  s2 : ∀ x, s x ^ 2 = 1

namespace SPerm

variable (σ : SPerm)

def L : SpinVec →ₗ[ℂ] SpinVec where
  toFun n := fun x => (σ.s x : ℂ) * n (σ.τ x)
  map_add' a b := by funext x; simp [mul_add]
  map_smul' c a := by funext x; simp; ring

theorem L_apply (n : SpinVec) (x : Fin 10) : σ.L n x = (σ.s x : ℂ) * n (σ.τ x) := rfl

theorem L_L (n : SpinVec) : σ.L (σ.L n) = n := by
  funext x
  simp only [L_apply, σ.invol]
  rw [← mul_assoc, ← Complex.ofReal_mul, σ.ss, Complex.ofReal_one, one_mul]

theorem s2c (x : Fin 10) : (σ.s x : ℂ) ^ 2 = 1 := by
  rw [← Complex.ofReal_pow, σ.s2, Complex.ofReal_one]

theorem qform_L (n : SpinVec) : qform (σ.L n) = qform n := by
  rw [qform_eq_all, qform_eq_all]
  simp only [L_apply, σ.τ0, σ.s0, Complex.ofReal_one, one_mul, mul_pow, σ.s2c]
  congr 1
  exact Equiv.sum_comp σ.τ (fun x => n x ^ 2)

theorem polar_L (a b : SpinVec) : polar (σ.L a) (σ.L b) = polar a b := by
  have h := σ.qform_L (a + b)
  rw [map_add, Spinor.qform_add, Spinor.qform_add, σ.qform_L, σ.qform_L] at h
  linear_combination h / 2

/-- Real points `(1, 𝐧)`, `𝐧 ∈ S⁸`, go to real points of the same form. -/
theorem L_real (v : Fin 10 → ℝ) (h0 : v 0 = 1) (h1 : ∑ x, v x ^ 2 = 2) :
    ∃ v' : Fin 10 → ℝ, v' 0 = 1 ∧ ∑ x, v' x ^ 2 = 2 ∧
      σ.L (fun x => (v x : ℂ)) = fun x => (v' x : ℂ) := by
  refine ⟨fun x => σ.s x * v (σ.τ x), ?_, ?_, ?_⟩
  · simp [σ.τ0, σ.s0, h0]
  · simp only [mul_pow, σ.s2, one_mul]
    rw [Equiv.sum_comp σ.τ (fun x => v x ^ 2)]; exact h1
  · funext x; simp [L_apply]

def id : SPerm where
  τ := 1
  s := fun _ => 1
  τ0 := rfl
  invol := fun _ => rfl
  s0 := rfl
  ss := fun _ => by simp
  s2 := fun _ => by simp

def neg1 : SPerm where
  τ := 1
  s := fun x => if x = 1 then -1 else 1
  τ0 := rfl
  invol := fun _ => rfl
  s0 := by simp
  ss := fun x => by by_cases h : x = 1 <;> simp [h]
  s2 := fun x => by by_cases h : x = 1 <;> simp [h]

def swap (k : Fin 10) (hk : k ≠ 0) : SPerm where
  τ := Equiv.swap 1 k
  s := fun _ => 1
  τ0 := by rw [Equiv.swap_apply_of_ne_of_ne (by decide) hk.symm]
  invol := fun x => Equiv.swap_apply_self _ _ _
  s0 := rfl
  ss := fun _ => by simp
  s2 := fun _ => by simp

end SPerm

/-- Every nonzero vector is moved to `n₀ + n₁ ≠ 0` by some signed permutation. -/
theorem exists_sperm (n : SpinVec) (hn : n ≠ 0) :
    ∃ σ : SPerm, σ.L n 0 + σ.L n 1 ≠ 0 := by
  by_cases h1 : n 0 + n 1 ≠ 0
  · exact ⟨SPerm.id, by simpa [SPerm.L_apply, SPerm.id] using h1⟩
  by_cases h2 : n 0 - n 1 ≠ 0
  · refine ⟨SPerm.neg1, ?_⟩
    simp only [SPerm.L_apply, SPerm.neg1]
    simpa [sub_eq_add_neg] using h2
  push Not at h1 h2
  have hn0 : n 0 = 0 := by linear_combination (h1 + h2) / 2
  have hn1 : n 1 = 0 := by linear_combination (h1 - h2) / 2
  obtain ⟨k, hk⟩ : ∃ k, n k ≠ 0 := by
    by_contra hall; push Not at hall; exact hn (funext hall)
  have hk0 : k ≠ 0 := fun h => hk (h ▸ hn0)
  refine ⟨SPerm.swap k hk0, ?_⟩
  simp only [SPerm.L_apply, SPerm.swap, Complex.ofReal_one, one_mul, Equiv.swap_apply_left]
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) hk0.symm, hn0, zero_add]
  exact hk

/-! ## Rank along a null curve (the tangent form of the row count) -/

theorem pcurve_zero {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ℕ} (a : Fin (D + 1) → W) :
    pcurve a 0 = a 0 := by
  rw [pcurve, Fin.sum_univ_succ]
  simp

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
theorem pcurve_shift {D : ℕ} (b : Fin (D + 2) → W) (t : ℂ) :
    pcurve b t = b 0 + t • pcurve (fun d : Fin (D + 2) =>
      if h : d.val + 1 < D + 2 then b ⟨d.val + 1, h⟩ else 0) t := by
  rw [pcurve, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul]
  congr 1
  conv_rhs => rw [pcurve, Fin.sum_univ_castSucc]
  have hl : ¬ ((Fin.last (D + 1)).val + 1 < D + 2) := by simp
  rw [dif_neg hl, smul_zero, add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd : (Fin.castSucc d).val + 1 < D + 2 := by simp only [Fin.val_castSucc]; omega
  rw [dif_pos hd, smul_smul]
  congr 1
  simp only [Fin.val_succ, Fin.val_castSucc, pow_succ, mul_comm]

/-- If the rank of `K n` is maximal on the null quadric, a null curve through `n` with velocity `ṅ`
gives `K ṅ (ker K n) ⊆ range K n`. -/
theorem range_of_curve (K : SpinVec →ₗ[ℂ] V →ₗ[ℂ] W) {D : ℕ} (g : Fin (D + 2) → SpinVec)
    (hnull : ∀ t, qform (pcurve g t) = 0)
    (hmax : ∀ n', qform n' = 0 →
      Module.finrank ℂ (LinearMap.range (K n')) ≤ Module.finrank ℂ (LinearMap.range (K (g 0))))
    (ξ : V) (hξ : K (g 0) ξ = 0) : K (g 1) ξ ∈ LinearMap.range (K (g 0)) := by
  classical
  by_contra hnot
  set n := g 0 with hn
  set r := Module.finrank ℂ (LinearMap.range (K n))
  let bs := Module.finBasis ℂ (LinearMap.range (K n))
  have hpre : ∀ b, ∃ x, K n x = (bs b : W) := fun b => (bs b).2
  choose ξs hξs using hpre
  let sh : Fin (D + 2) → W := fun d =>
    if h : d.val + 1 < D + 2 then K (g ⟨d.val + 1, h⟩) ξ else 0
  let a : Fin (r + 1) → Fin (D + 2) → W :=
    Fin.snoc (fun b d => K (g d) (ξs b)) sh
  have hcur : ∀ b t, pcurve (fun d => K (g d) (ξs b)) t = K (pcurve g t) (ξs b) := by
    intro b t
    have := pcurve_map (K.flip (ξs b)) g t
    simpa using this.symm
  -- independence at `t = 0`
  have h0 : LinearIndependent ℂ (fun i => pcurve (a i) 0) := by
    have he : (fun i => pcurve (a i) 0) = Fin.snoc (fun b => (bs b : W)) (K (g 1) ξ) := by
      funext i
      refine Fin.lastCases ?_ (fun b => ?_) i
      · simp only [a, Fin.snoc_last, pcurve_zero, sh]
        rw [Fin.snoc_last (α := fun _ => W)]
        rw [dif_pos (by simp)]
        congr 2
      · simp only [a, Fin.snoc_castSucc, pcurve_zero]
        exact hξs b
    rw [he, linearIndependent_finSnoc]
    refine ⟨?_, ?_⟩
    · exact bs.linearIndependent.map' (LinearMap.range (K n)).subtype
        (Submodule.ker_subtype _)
    · intro hmem
      apply hnot
      refine (Submodule.span_le.mpr ?_) hmem
      rintro _ ⟨b, rfl⟩
      exact (bs b).2
  have hfin := indep_cofinite a 0 h0
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t ∉ {t : ℂ | ¬ LinearIndependent ℂ (fun i => pcurve (a i) t)} ∪ {0} :=
    (hfin.union (Set.finite_singleton 0)).infinite_compl.nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_not] at ht
  obtain ⟨hli, ht0⟩ := ht
  -- the scaled family lies in `range K(γ t)`
  set γ := pcurve g t
  have hlast : K γ ξ = t • pcurve sh t := by
    have h1 : pcurve (fun d => K (g d) ξ) t = K γ ξ := by
      have := pcurve_map (K.flip ξ) g t
      simpa using this.symm
    rw [← h1, pcurve_shift, hξ, zero_add]
  -- the family `K γ ξs, K γ ξ` is independent
  let u : Fin (r + 1) → ℂˣ := Fin.snoc (fun _ => 1) (Units.mk0 t ht0)
  have hli2 := hli.units_smul u
  have hfam : (u • fun i => pcurve (a i) t) =
      Fin.snoc (fun b => K γ (ξs b)) (K γ ξ) := by
    funext i
    refine Fin.lastCases ?_ (fun b => ?_) i
    · simp only [Pi.smul_apply', u, a, Fin.snoc_last, hlast, Units.smul_mk0]
      exact (Fin.snoc_last (α := fun _ => W) _ _).symm
    · simp only [Pi.smul_apply', u, a, Fin.snoc_castSucc, one_smul, hcur]
      rfl
  rw [hfam] at hli2
  have hspan : Submodule.span ℂ (Set.range (Fin.snoc (fun b => K γ (ξs b)) (K γ ξ) :
      Fin (r + 1) → W)) ≤ LinearMap.range (K γ) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun b => ?_) i
    · simp
    · simp
  have hcard := finrank_span_eq_card hli2
  have hle := Submodule.finrank_mono hspan
  have hm := hmax γ (hnull t)
  rw [hcard, Fintype.card_fin] at hle
  omega

/-- Tangent form: at a null `n ≠ 0` where `rank K` is maximal on the quadric, every `ṅ ⊥ n` lifts:
`K ṅ (ker K n) ⊆ range K n`. -/
theorem tangent_lift (K : SpinVec →ₗ[ℂ] V →ₗ[ℂ] W) {n : SpinVec} (hn : n ≠ 0) (hq : qform n = 0)
    (hmax : ∀ n', qform n' = 0 →
      Module.finrank ℂ (LinearMap.range (K n')) ≤ Module.finrank ℂ (LinearMap.range (K n)))
    {nd : SpinVec} (hp : polar n nd = 0) {ξ : V} (hξ : K n ξ = 0) :
    K nd ξ ∈ LinearMap.range (K n) := by
  obtain ⟨σ, hσ⟩ := exists_sperm n hn
  obtain ⟨g, hg0, hg1, hgq⟩ := exists_null_curve (n := σ.L n) (nd := σ.L nd)
    (by rw [σ.qform_L]; exact hq) hσ (by rw [σ.polar_L]; exact hp)
  have key := range_of_curve (K ∘ₗ σ.L) (D := 2) g hgq ?_ ξ ?_
  · simp only [LinearMap.comp_apply, hg0, hg1, σ.L_L] at key
    exact key
  · intro n' hn'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hg0, σ.L_L]
    exact hmax _ (by rw [σ.qform_L]; exact hn')
  · simp only [LinearMap.comp_apply, hg0, σ.L_L]; exact hξ

end FiniteMemory.Twelve.RowsCone
