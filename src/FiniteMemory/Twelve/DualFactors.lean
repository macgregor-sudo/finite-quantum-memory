module

public import FiniteMemory.Twelve.Defs

/-!
Step 1 of Theorem 6.9 restricts each complex psd lift of the Albert cone to matrices supported on
the range of a maximal-support psd element. On this sub-slice each atom `q` has a psd factor `B_q`
with `Tr(B_q X) = ⟨q, χ X⟩`. The restricted lift has the same size and image cone.

The printed proof compresses to this support and applies the bipolar theorem to a closed dual cone.
Here a psd element `X₀` of the original slice with least kernel supplies the support. Its kernel lies
in the kernel of every psd element of the slice, so all these elements survive the restriction.
The functional `X ↦ ⟨q, χ X⟩` on the sub-slice extends by the Riesz extension theorem to a functional
nonnegative on all matrices that are nonnegative on the support. Its representing matrix is the
dual factor. For lifts over the reals, the real part of the complex factor gives a real dual
factor on the restricted slice.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.FactorsAux

open AlbertSequential Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n]

theorem psd_factor [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} (h : A.PosSemidef) :
    ∃ B : Matrix n n 𝕜, A = Bᴴ * B := by
  obtain ⟨a, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨a, by simpa [star_eq_conjTranspose] using ha⟩

theorem psd_add_mulVec_eq_zero {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {v : n → ℂ} (h : (A + B) *ᵥ v = 0) : A *ᵥ v = 0 ∧ B *ᵥ v = 0 := by
  have h0 : star v ⬝ᵥ A *ᵥ v + star v ⬝ᵥ B *ᵥ v = 0 := by
    rw [← dotProduct_add, ← add_mulVec, h, dotProduct_zero]
  have hA0 := hA.dotProduct_mulVec_nonneg v
  have hB0 := hB.dotProduct_mulVec_nonneg v
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg hA0 hB0).mp h0
  exact ⟨hA.dotProduct_mulVec_zero_iff.mp ha, hB.dotProduct_mulVec_zero_iff.mp hb⟩

/-- A psd element of a slice whose kernel is contained in the kernel of every psd element. -/
theorem exists_max_support (S : Submodule ℝ (Matrix n n ℂ)) :
    ∃ X0 ∈ S, X0.PosSemidef ∧
      ∀ Y ∈ S, Y.PosSemidef → ∀ v, X0 *ᵥ v = 0 → Y *ᵥ v = 0 := by
  classical
  let K : Matrix n n ℂ → Submodule ℂ (n → ℂ) := fun X => LinearMap.ker X.mulVecLin
  have hex : ∃ m, ∃ X ∈ S, X.PosSemidef ∧ Module.finrank ℂ (K X) = m :=
    ⟨_, 0, S.zero_mem, PosSemidef.zero, rfl⟩
  obtain ⟨X0, hX0S, hX0, hm⟩ := Nat.find_spec hex
  refine ⟨X0, hX0S, hX0, fun Y hYS hY v hv => ?_⟩
  have hle : K (X0 + Y) ≤ K X0 := fun w hw =>
    (psd_add_mulVec_eq_zero hX0 hY (by simpa [K, add_mulVec] using hw)).1
  have hmin : Nat.find hex ≤ Module.finrank ℂ (K (X0 + Y)) :=
    Nat.find_min' hex ⟨X0 + Y, S.add_mem hX0S hYS, hX0.add hY, rfl⟩
  have heq : K (X0 + Y) = K X0 :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [hm]; exact hmin)
  have hv' : v ∈ K (X0 + Y) := by rw [heq]; simpa [K] using hv
  exact (psd_add_mulVec_eq_zero hX0 hY (by simpa [K, add_mulVec] using hv')).2

theorem star_U_dot [DecidableEq n] {U : Matrix n n ℂ} (hU : star U * U = 1) (a b : n → ℂ) :
    star (U *ᵥ a) ⬝ᵥ (U *ᵥ b) = star a ⬝ᵥ b := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, hU, one_mulVec]

theorem herm_dot_swap {X : Matrix n n ℂ} (hX : X.IsHermitian) (x y : n → ℂ) :
    star x ⬝ᵥ X *ᵥ y = star (star y ⬝ᵥ X *ᵥ x) := by
  rw [eq_comm, star_dotProduct, star_star, star_mulVec, hX.eq, ← dotProduct_mulVec]

theorem re_dot_self (x : n → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp [dotProduct, Complex.re_sum, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]

/-- The elementary bound `Re ⟨x, y x⟩ ≥ - (∑ |y_ij|) ∑ |x_i|²`. -/
theorem re_dot_ge (y : Matrix n n ℂ) (x : n → ℂ) :
    -((∑ i, ∑ j, ‖y i j‖) * ∑ i, ‖x i‖ ^ 2) ≤ (star x ⬝ᵥ y *ᵥ x).re := by
  have hS : ∀ i j, ‖x i‖ * ‖x j‖ ≤ ∑ l, ‖x l‖ ^ 2 := by
    intro i j
    have hi : ‖x i‖ ^ 2 ≤ ∑ l, ‖x l‖ ^ 2 :=
      Finset.single_le_sum (f := fun l => ‖x l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ i)
    have hj : ‖x j‖ ^ 2 ≤ ∑ l, ‖x l‖ ^ 2 :=
      Finset.single_le_sum (f := fun l => ‖x l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_nonneg (‖x i‖ - ‖x j‖), norm_nonneg (x i), norm_nonneg (x j)]
  have hexp : star x ⬝ᵥ y *ᵥ x = ∑ i, ∑ j, star (x i) * y i j * x j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hexp, Complex.re_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.re_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : |(star (x i) * y i j * x j).re| ≤ ‖y i j‖ * (‖x i‖ * ‖x j‖) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_star]; ring_nf; rfl
  have h2 : ‖y i j‖ * (‖x i‖ * ‖x j‖) ≤ ‖y i j‖ * ∑ l, ‖x l‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (hS i j) (norm_nonneg _)
  linarith [neg_abs_le (star (x i) * y i j * x j).re]

theorem dot_swap (X : Matrix n n ℂ) (x y : n → ℂ) :
    star x ⬝ᵥ X *ᵥ y = star (star y ⬝ᵥ Xᴴ *ᵥ x) := by
  rw [eq_comm, star_dotProduct, star_star, star_mulVec, conjTranspose_conjTranspose,
    ← dotProduct_mulVec]

/-- The convex cone, containing `0`, of matrices whose real quadratic form is nonnegative on a set
of vectors. -/
def testCone (T : Set (n → ℂ)) : PointedCone ℝ (Matrix n n ℂ) where
  carrier := {X | ∀ w ∈ T, 0 ≤ (star w ⬝ᵥ X *ᵥ w).re}
  add_mem' {X Y} hX hY w hw := by
    rw [add_mulVec, dotProduct_add, Complex.add_re]
    exact add_nonneg (hX w hw) (hY w hw)
  zero_mem' w _ := by simp
  smul_mem' c X hX w hw := by
    change 0 ≤ (star w ⬝ᵥ ((c : ℝ) • X) *ᵥ w).re
    rw [smul_mulVec, dotProduct_smul, Complex.smul_re]
    exact mul_nonneg c.2 (hX w hw)

theorem psd_mem_testCone (T : Set (n → ℂ)) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    X ∈ testCone T := fun w _ => hX.re_dotProduct_nonneg w

theorem antiherm_mem_testCone (T : Set (n → ℂ)) {A : Matrix n n ℂ} (hA : Aᴴ = -A) :
    A ∈ testCone T := by
  intro w _
  have h := dot_swap A w w
  rw [hA, neg_mulVec, dotProduct_neg, star_neg] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h2
  linarith

theorem le_zero_of_antiherm (T : Set (n → ℂ)) (g : Matrix n n ℂ →ₗ[ℝ] ℝ)
    (hg : ∀ X ∈ testCone T, 0 ≤ g X) {A : Matrix n n ℂ} (hA : Aᴴ = -A) : g A = 0 := by
  have h1 := hg A (antiherm_mem_testCone T hA)
  have h2 := hg (-A) (antiherm_mem_testCone T (by rw [conjTranspose_neg, hA]))
  rw [map_neg] at h2
  linarith

/-- The matrix representing a real-linear functional through `Re tr(B ·)`. -/
def repMatrix [DecidableEq n] (g : Matrix n n ℂ →ₗ[ℝ] ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => ⟨g (single j i 1), -g (single j i Complex.I)⟩

theorem single_re_im [DecidableEq n] (a b : n) (z : ℂ) :
    single a b z = z.re • single a b (1 : ℂ) + z.im • single a b Complex.I := by
  ext i j
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    apply Complex.ext <;> simp
  · simp [single_apply, h]

theorem repMatrix_trace [DecidableEq n] (g : Matrix n n ℂ →ₗ[ℝ] ℝ) (X : Matrix n n ℂ) :
    ((repMatrix g * X).trace).re = g X := by
  have hterm : ∀ i j, (repMatrix g i j * X j i).re = g (single j i (X j i)) := by
    intro i j
    rw [single_re_im, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.mul_re]
    simp only [repMatrix, of_apply]
    ring
  have hl : (repMatrix g * X).trace = ∑ i, ∑ j, repMatrix g i j * X j i := by
    rw [trace]; simp only [diag_apply]
    exact Finset.sum_congr rfl fun i _ => Matrix.mul_apply
  conv_rhs => rw [matrix_eq_sum_single X]
  rw [hl]
  simp only [Complex.re_sum, map_sum, hterm]
  exact Finset.sum_comm

theorem repMatrix_posSemidef [DecidableEq n] (T : Set (n → ℂ)) (g : Matrix n n ℂ →ₗ[ℝ] ℝ)
    (hg : ∀ X ∈ testCone T, 0 ≤ g X) : (repMatrix g).PosSemidef := by
  have hherm : (repMatrix g).IsHermitian := by
    ext i j
    have h1 : g (single j i (1 : ℂ)) = g (single i j 1) := by
      have := le_zero_of_antiherm T g hg (A := single j i (1 : ℂ) - single i j 1) (by
        rw [conjTranspose_sub, conjTranspose_single, conjTranspose_single]; simp)
      rw [map_sub] at this; linarith
    have h2 : g (single j i Complex.I) = -g (single i j Complex.I) := by
      have := le_zero_of_antiherm T g hg (A := single j i Complex.I + single i j Complex.I) (by
        rw [conjTranspose_add, conjTranspose_single, conjTranspose_single]
        simp [single_neg])
      rw [map_add] at this; linarith
    apply Complex.ext <;> simp [repMatrix, h1, h2]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
  have hre : (star x ⬝ᵥ repMatrix g *ᵥ x).re = g (vecMulVec x (star x)) := by
    rw [← repMatrix_trace]
    congr 1
    simp [dotProduct, mulVec, trace, mul_apply, vecMulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [vecMulVec_apply, Pi.star_apply, Complex.star_def]
    ring
  have him : (star x ⬝ᵥ repMatrix g *ᵥ x).im = 0 := by
    have h := dot_swap (repMatrix g) x x
    rw [hherm.eq] at h
    have h2 := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith
  rw [Complex.nonneg_iff]
  exact ⟨hre ▸ hg _ (psd_mem_testCone T (posSemidef_vecMulVec_self_star x)), him.symm⟩

/-- Cone duality on a slice supported on the range of one of its psd elements: every
functional nonnegative on the psd part of the slice is `Re tr(B ·)` for a psd `B`
(M. Riesz extension through a cone with an order unit in the slice). -/
theorem exists_dual_factor [DecidableEq n] (S : Submodule ℝ (Matrix n n ℂ))
    (hS : ∀ X ∈ S, X.IsHermitian) (X0 : Matrix n n ℂ) (hX0S : X0 ∈ S) (hX0 : X0.PosSemidef)
    (hsupp : ∀ X ∈ S, ∀ v, X0 *ᵥ v = 0 → X *ᵥ v = 0) (φ : S →ₗ[ℝ] ℝ)
    (hφ : ∀ X : S, (X : Matrix n n ℂ).PosSemidef → 0 ≤ φ X) :
    ∃ B : Matrix n n ℂ, B.PosSemidef ∧ ∀ X : S, ((B * (X : Matrix n n ℂ)).trace).re = φ X := by
  classical
  set hH := hX0.isHermitian
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set lam := hH.eigenvalues
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : X0 = U * diagonal (fun i => (lam i : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  have hlam0 : ∀ i, 0 ≤ lam i := hX0.eigenvalues_nonneg
  -- `X0 (U a) = U (λ a)`
  have hX0U : ∀ a : n → ℂ, X0 *ᵥ (U *ᵥ a) = U *ᵥ (fun i => (lam i : ℂ) * a i) := by
    intro a
    rw [hspec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one,
      ← mulVec_mulVec]
    congr 1; funext i; rw [mulVec_diagonal]
  let T : Set (n → ℂ) := {w | ∃ a : n → ℂ, (∀ i, lam i = 0 → a i = 0) ∧ w = U *ᵥ a}
  let s := testCone T
  -- elements of the slice in the cone are psd
  have hpsd : ∀ X ∈ S, X ∈ s → X.PosSemidef := by
    intro X hXS hXs
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hS X hXS) fun w => ?_
    set v := star U *ᵥ w
    let a : n → ℂ := fun i => if lam i = 0 then 0 else v i
    let r : n → ℂ := v - a
    have hw : w = U *ᵥ a + U *ᵥ r := by
      rw [← mulVec_add, show a + r = v by simp [r], mulVec_mulVec, hUU', one_mulVec]
    have hr : X0 *ᵥ (U *ᵥ r) = 0 := by
      rw [hX0U]
      convert mulVec_zero U using 2
      funext i
      by_cases h : lam i = 0 <;> simp [r, a, h]
    have hXr : X *ᵥ (U *ᵥ r) = 0 := hsupp X hXS _ hr
    have heq : star w ⬝ᵥ X *ᵥ w = star (U *ᵥ a) ⬝ᵥ X *ᵥ (U *ᵥ a) := by
      have hcross : star (U *ᵥ r) ⬝ᵥ X *ᵥ (U *ᵥ a) = 0 := by
        rw [herm_dot_swap (hS X hXS), hXr, dotProduct_zero, star_zero]
      rw [hw, mulVec_add, hXr, add_zero, star_add, add_dotProduct, hcross, add_zero]
    have hre : 0 ≤ (star w ⬝ᵥ X *ᵥ w).re := by
      rw [heq]
      exact hXs _ ⟨a, fun i hi => by simp [a, hi], rfl⟩
    have him : (star w ⬝ᵥ X *ᵥ w).im = 0 := by
      have h := herm_dot_swap (hS X hXS) w w
      have h2 := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at h2
      linarith
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
  let f : Matrix n n ℂ →ₗ.[ℝ] ℝ := { domain := S, toFun := φ }
  have hnonneg : ∀ x : f.domain, (x : Matrix n n ℂ) ∈ s → 0 ≤ f x := fun x hx =>
    hφ x (hpsd x x.2 hx)
  have hdense : ∀ y : Matrix n n ℂ, ∃ x : f.domain, (x : Matrix n n ℂ) + y ∈ s := by
    intro y
    set Tb := ∑ i, ∑ j, ‖y i j‖
    have hTb : 0 ≤ Tb := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    set t : ℝ := ∑ i, if lam i = 0 then 0 else Tb / lam i
    have ht : ∀ i, lam i ≠ 0 → Tb ≤ t * lam i := by
      intro i hi
      have hpos : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm hi)
      have : Tb / lam i ≤ t := by
        have := Finset.single_le_sum (f := fun i => if lam i = 0 then 0 else Tb / lam i)
          (fun j _ => by split_ifs <;> [exact le_rfl; exact div_nonneg hTb (hlam0 j)])
          (Finset.mem_univ i)
        simpa [hi] using this
      rwa [div_le_iff₀ hpos] at this
    refine ⟨⟨t • X0, S.smul_mem t hX0S⟩, ?_⟩
    rintro w ⟨a, ha, rfl⟩
    change 0 ≤ (star (U *ᵥ a) ⬝ᵥ (t • X0 + y) *ᵥ (U *ᵥ a)).re
    rw [add_mulVec, dotProduct_add, Complex.add_re, smul_mulVec, dotProduct_smul,
      Complex.smul_re, hX0U, star_U_dot hUU]
    have h1 := re_dot_ge y (U *ᵥ a)
    rw [← re_dot_self, star_U_dot hUU, re_dot_self] at h1
    have h2 : (star a ⬝ᵥ fun i => (lam i : ℂ) * a i).re = ∑ i, lam i * ‖a i‖ ^ 2 := by
      simp [dotProduct, Complex.re_sum, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    have h3 : Tb * ∑ i, ‖a i‖ ^ 2 ≤ t * ∑ i, lam i * ‖a i‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : lam i = 0
      · simp [ha i hi]
      · have := ht i hi
        nlinarith [sq_nonneg ‖a i‖]
    have hTbdef : Tb = ∑ i, ∑ j, ‖y i j‖ := rfl
    rw [smul_eq_mul]
    linarith
  obtain ⟨g, hgf, hgs⟩ := riesz_extension s f hnonneg hdense
  refine ⟨repMatrix g, repMatrix_posSemidef T g hgs, fun X => ?_⟩
  rw [repMatrix_trace]
  exact hgf X

end FiniteMemory.Twelve.FactorsAux

namespace FiniteMemory.Twelve

open AlbertSequential Matrix FactorsAux
open scoped Matrix ComplexOrder

/-- The trace pairing with a fixed element, as a real-linear functional. -/
def pairingLM (q : Albert) : Albert →ₗ[ℝ] ℝ where
  toFun := tracePairing q
  map_add' := tracePairing_add_right q
  map_smul' r x := tracePairing_smul_right r q x

theorem atom_pairing_nonneg {q x : Albert} (hq : IsAtom q) (hx : IsPositive x) :
    0 ≤ tracePairing q x := by
  have h := (NativeAnalysis.isPositive_iff_dual_squares x).mp hx q
  rw [hq.1, tracePairing_comm] at h
  exact h

/-- Step 1: every complex psd lift contains (as a sub-slice with the restricted
projection) a lift of the same size carrying psd dual factors `B_q` for all atoms `q`. -/
theorem exists_factoredLift_le {k : ℕ} (L : ComplexPsdLift k) :
    ∃ F : FactoredLift k, F.slice ≤ L.slice := by
  classical
  obtain ⟨X0, hX0S, hX0, hmax⟩ := exists_max_support L.slice
  let S0 : Submodule ℝ (Matrix (Fin k) (Fin k) ℂ) :=
    { carrier := {X | X ∈ L.slice ∧ ∀ v, X0 *ᵥ v = 0 → X *ᵥ v = 0}
      add_mem' := fun {X Y} hX hY => ⟨L.slice.add_mem hX.1 hY.1, fun v hv => by
        rw [add_mulVec, hX.2 v hv, hY.2 v hv, add_zero]⟩
      zero_mem' := ⟨L.slice.zero_mem, fun v _ => zero_mulVec v⟩
      smul_mem' := fun c X hX => ⟨L.slice.smul_mem c hX.1, fun v hv => by
        rw [smul_mulVec, hX.2 v hv, smul_zero]⟩ }
  have hle : S0 ≤ L.slice := fun X hX => hX.1
  let proj : S0 →ₗ[ℝ] Albert := L.projection.comp (Submodule.inclusion hle)
  have hpsdS0 : ∀ X ∈ L.slice, X.PosSemidef → X ∈ S0 := fun X hX hpsd =>
    ⟨hX, hmax X hX hpsd⟩
  have himage : proj '' {X : S0 | (X : Matrix (Fin k) (Fin k) ℂ).PosSemidef} = AlbertCone := by
    rw [← L.image_psd]
    ext x
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨Submodule.inclusion hle X, hX, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨⟨X, hpsdS0 X X.2 hX⟩, hX, rfl⟩
  have hX0S0 : X0 ∈ S0 := ⟨hX0S, fun v hv => hv⟩
  have hdual : ∀ q, AlbertSequential.IsAtom q → ∃ B : Matrix (Fin k) (Fin k) ℂ, B.PosSemidef ∧
      ∀ X : S0, ((B * (X : Matrix (Fin k) (Fin k) ℂ)).trace).re = tracePairing q (proj X) := by
    intro q hq
    refine exists_dual_factor S0 (fun X hX => L.hermitian X hX.1) X0 hX0S0 hX0
      (fun X hX => hX.2) ((pairingLM q).comp proj) fun X hX => ?_
    have hx : proj X ∈ AlbertCone := himage ▸ ⟨X, hX, rfl⟩
    exact atom_pairing_nonneg hq hx
  choose! B hBpsd hBpair using hdual
  refine ⟨{ slice := S0
            hermitian := fun X hX => L.hermitian X hX.1
            projection := proj
            image_psd := himage
            dual := B
            dual_psd := hBpsd
            dual_pairing := hBpair }, hle⟩

theorem factorsStatement : FactorsStatement := by
  intro k ⟨L⟩
  obtain ⟨F, -⟩ := exists_factoredLift_le L
  exact ⟨k, le_rfl, ⟨F⟩⟩

/-! ### The real version -/

section Real

variable {n : Type*} [Fintype n]

/-- Real matrices as complex ones. -/
def ofRealM : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℂ where
  toFun X := X.map (fun r => (r : ℂ))
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp

theorem ofRealM_injective : Function.Injective (ofRealM : Matrix n n ℝ → Matrix n n ℂ) := by
  intro X Y h
  ext i j
  have := congrFun (congrFun h i) j
  simpa [ofRealM] using this

theorem ofRealM_conjTranspose (X : Matrix n n ℝ) : (ofRealM X)ᴴ = ofRealM Xᵀ := by
  ext i j; simp [ofRealM]

theorem ofRealM_dot (M : Matrix n n ℝ) (x : n → ℝ) :
    star (fun i => (x i : ℂ)) ⬝ᵥ ofRealM M *ᵥ (fun i => (x i : ℂ)) =
      ((x ⬝ᵥ M *ᵥ x : ℝ) : ℂ) := by
  simp [ofRealM, dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]

theorem posSemidef_ofRealM [DecidableEq n] {M : Matrix n n ℝ} (h : M.PosSemidef) :
    (ofRealM M).PosSemidef := by
  obtain ⟨B, rfl⟩ := psd_factor h
  have : ofRealM (Bᴴ * B) = (ofRealM B)ᴴ * ofRealM B := by
    ext i j
    simp only [ofRealM, LinearMap.coe_mk, AddHom.coe_mk, map_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem posSemidef_of_ofRealM {M : Matrix n n ℝ} (h : (ofRealM M).PosSemidef) :
    M.PosSemidef := by
  have hherm : M.IsHermitian := by
    apply ofRealM_injective
    rw [conjTranspose_eq_transpose_of_trivial, ← ofRealM_conjTranspose]
    exact h.isHermitian.eq
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
  have := h.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
  rw [ofRealM_dot] at this
  simpa using Complex.zero_le_real.mp this

theorem posSemidef_ofRealM_iff [DecidableEq n] (M : Matrix n n ℝ) :
    (ofRealM M).PosSemidef ↔ M.PosSemidef :=
  ⟨posSemidef_of_ofRealM, posSemidef_ofRealM⟩

/-- The entrywise real part of a complex psd matrix is psd. -/
theorem posSemidef_rePart [DecidableEq n] {B : Matrix n n ℂ} (h : B.PosSemidef) :
    (B.map fun z => ((z.re : ℝ) : ℂ)).PosSemidef := by
  let Br : Matrix n n ℝ := B.map Complex.re
  have hBr : Br.PosSemidef := by
    have hherm : Br.IsHermitian := by
      ext i j
      have := congrFun (congrFun h.isHermitian.eq i) j
      simp only [conjTranspose_apply] at this
      simp [Br, ← this]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
    have h1 := h.re_dotProduct_nonneg (fun i => (x i : ℂ))
    have h2 : RCLike.re (star (fun i => (x i : ℂ)) ⬝ᵥ B *ᵥ fun i => (x i : ℂ)) =
        star x ⬝ᵥ Br *ᵥ x := by
      simp [Br, dotProduct, mulVec, Complex.re_sum, Finset.mul_sum]
    rw [h2] at h1
    exact h1
  have := posSemidef_ofRealM hBr
  convert this using 1
  ext i j; simp [Br, ofRealM]

end Real

/-- A real psd lift seen as a complex psd lift with real slice. -/
def RealPsdLift.toComplex {k : ℕ} (R : RealPsdLift k) : ComplexPsdLift k where
  slice := R.slice.map ofRealM
  hermitian X hX := by
    obtain ⟨Y, hY, rfl⟩ := hX
    change (ofRealM Y)ᴴ = ofRealM Y
    rw [ofRealM_conjTranspose, R.symmetric Y hY]
  projection := R.projection.comp
    (Submodule.equivMapOfInjective ofRealM ofRealM_injective R.slice).symm.toLinearMap
  image_psd := by
    rw [← R.image_psd]
    ext x
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨(Submodule.equivMapOfInjective ofRealM ofRealM_injective R.slice).symm X, ?_, rfl⟩
      set Y := (Submodule.equivMapOfInjective ofRealM ofRealM_injective R.slice).symm X
      have hXY : (X : Matrix (Fin k) (Fin k) ℂ) = ofRealM (Y : Matrix (Fin k) (Fin k) ℝ) := by
        conv_lhs => rw [← (Submodule.equivMapOfInjective ofRealM ofRealM_injective
          R.slice).apply_symm_apply X]
        rfl
      change (Y : Matrix (Fin k) (Fin k) ℝ).PosSemidef
      rw [← posSemidef_ofRealM_iff, ← hXY]
      exact hX
    · rintro ⟨Y, hY, rfl⟩
      refine ⟨Submodule.equivMapOfInjective ofRealM ofRealM_injective R.slice Y, ?_, ?_⟩
      · change (ofRealM (Y : Matrix (Fin k) (Fin k) ℝ)).PosSemidef
        exact (posSemidef_ofRealM_iff _).mpr hY
      · simp

theorem realFactorsStatement : RealFactorsStatement := by
  intro k ⟨R⟩
  obtain ⟨F, hle⟩ := exists_factoredLift_le R.toComplex
  have hreal : ∀ X ∈ F.slice, ∀ i j, (X i j).im = 0 := by
    intro X hX i j
    obtain ⟨Y, -, rfl⟩ := hle hX
    simp [ofRealM]
  let F' : FactoredLift k :=
    { F with
      dual := fun q => (F.dual q).map fun z => ((z.re : ℝ) : ℂ)
      dual_psd := fun q hq => posSemidef_rePart (F.dual_psd q hq)
      dual_pairing := fun q hq X => by
        rw [← F.dual_pairing q hq X]
        simp only [trace, diag_apply, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Matrix.mul_apply, Matrix.mul_apply, Complex.re_sum, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp [Complex.mul_re, hreal X X.2] }
  exact ⟨k, le_rfl, F', hreal, fun q _ i j => by simp [F']⟩

end FiniteMemory.Twelve
