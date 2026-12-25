module

public import FiniteMemory.Twelve.WordDensity.Congruence

/-!
For Lemma 6.8: the commutator of the letters `(0,1)` and `(1,1)` is `ψ(O (B ⊕ 1) Oᵀ)` with
`B = [[7/8, 3/8], [-3/16, 17/16]]` (determinant `1`, trace `31/16`). `B` preserves the positive
definite form `[[2,-1],[-1,4]]`, so its powers are bounded; no positive power is the identity,
because the lower-left entry of every positive power of the integer matrix `16 B` is odd. Hence some
powers tend to the identity. The printed proof argues with algebraic integers instead.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Psi

open Topology Filter AlbertSequential FiniteMemory.Albert FiniteMemory.Chains FiniteMemory.Tools
  FiniteMemory.Jordan AlbertSequential.AppF AlbertSequential.HorizonFive

/-! ## Matrix algebra -/

/-- The orthonormal basis `e₂, (3,0,4)/5, (4,0,-3)/5` as columns. -/
def Omat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 3/5, 4/5; 1, 0, 0; 0, 4/5, -3/5]

def Bmat : Matrix (Fin 2) (Fin 2) ℝ := !![7/8, 3/8; -3/16, 17/16]
def Bimat : Matrix (Fin 2) (Fin 2) ℝ := !![17/16, -3/8; 3/16, 7/8]

theorem Bmat_mul_Bimat : Bmat * Bimat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bmat, Bimat, Matrix.mul_apply] <;> norm_num
theorem Bimat_mul_Bmat : Bimat * Bmat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bmat, Bimat, Matrix.mul_apply] <;> norm_num

theorem Omat_orth : Omat.transpose * Omat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Omat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
theorem Omat_orth' : Omat * Omat.transpose = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Omat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- `X ⊕ 1`. -/
def ext3Fun (X : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![X 0 0, X 0 1, 0; X 1 0, X 1 1, 0; 0, 0, 1]

/-- `X ↦ O (X ⊕ 1) Oᵀ`, a monoid homomorphism. -/
def embO : Matrix (Fin 2) (Fin 2) ℝ →* Matrix (Fin 3) (Fin 3) ℝ where
  toFun X := Omat * ext3Fun X * Omat.transpose
  map_one' := by
    have h : ext3Fun 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ext3Fun]
    rw [h, Matrix.mul_one, Omat_orth']
  map_mul' X Y := by
    have h : ext3Fun (X * Y) = ext3Fun X * ext3Fun Y := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ext3Fun, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    calc Omat * ext3Fun (X * Y) * Omat.transpose
        = Omat * ext3Fun X * (Omat.transpose * Omat) * ext3Fun Y * Omat.transpose := by
          rw [h, Omat_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

theorem embO_Bmat : embO Bmat = P01 * P11 * Q01 * Q11 := by
  change Omat * ext3Fun Bmat * Omat.transpose = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Omat, ext3Fun, Bmat, P01, P11, Q01, Q11, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

/-- The transported congruence on `2 × 2` blocks. -/
def Phi : Matrix (Fin 2) (Fin 2) ℝ →* AlbertEnd := Phi0.comp embO

theorem commUnit_val' : (commUnit : AlbertEnd) = Phi Bmat := by
  rw [commUnit_val, ← embO_Bmat]; rfl

theorem commUnit_inv_val : ((commUnit⁻¹ : AlbertEndˣ) : AlbertEnd) = Phi Bimat := by
  have h1 : (commUnit : AlbertEnd) * Phi Bimat = 1 := by
    rw [commUnit_val', ← map_mul, Bmat_mul_Bimat, map_one]
  calc ((commUnit⁻¹ : AlbertEndˣ) : AlbertEnd)
      = ((commUnit⁻¹ : AlbertEndˣ) : AlbertEnd) * ((commUnit : AlbertEnd) * Phi Bimat) := by
        rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem commUnit_pow_val (k : ℕ) : ((commUnit ^ k : AlbertEndˣ) : AlbertEnd) = Phi (Bmat ^ k) := by
  rw [Units.val_pow_eq_pow_val, commUnit_val', map_pow]

theorem commUnit_pow_inv_val (k : ℕ) :
    (((commUnit ^ k)⁻¹ : AlbertEndˣ) : AlbertEnd) = Phi (Bimat ^ k) := by
  rw [← inv_pow, Units.val_pow_eq_pow_val, commUnit_inv_val, map_pow]

/-! ## The powers of `B` are never the identity -/

def Dint : Matrix (Fin 2) (Fin 2) ℤ := !![14, 6; -3, 17]

theorem Dint_parity (k : ℕ) (hk : 1 ≤ k) :
    (Dint ^ k) 1 0 % 2 = 1 ∧ (Dint ^ k) 1 1 % 2 = 1 ∧ (Dint ^ k) 0 0 % 2 = 0 ∧
      (Dint ^ k) 0 1 % 2 = 0 := by
  induction k, hk using Nat.le_induction with
  | base => simp [Dint]
  | succ k _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [pow_succ]
    generalize Dint ^ k = A at *
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Dint, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    omega

theorem Dint_cast (k : ℕ) :
    (Dint ^ k).map (Int.cast : ℤ → ℝ) = (16 : ℝ) ^ k • Bmat ^ k := by
  have h : Dint.map (Int.cast : ℤ → ℝ) = (16 : ℝ) • Bmat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Dint, Bmat] <;> norm_num
  have hm : (Dint ^ k).map (Int.cast : ℤ → ℝ) = (Dint.map (Int.cast : ℤ → ℝ)) ^ k :=
    map_pow (Int.castRingHom ℝ).mapMatrix Dint k
  rw [hm, h, smul_pow]

theorem Bmat_pow_entry_ne (k : ℕ) (hk : 1 ≤ k) : (Bmat ^ k) 1 0 ≠ 0 := by
  have h := congrFun (congrFun (Dint_cast k) 1) 0
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  intro h0
  rw [h0, mul_zero] at h
  have hz : (Dint ^ k) 1 0 = 0 := by exact_mod_cast h
  have := (Dint_parity k hk).1
  omega

theorem embO_entry (X : Matrix (Fin 2) (Fin 2) ℝ) : embO X 0 1 = 3 / 5 * X 1 0 := by
  change (Omat * ext3Fun X * Omat.transpose) 0 1 = _
  simp [Omat, ext3Fun, Matrix.mul_apply, Fin.sum_univ_three]

def E22 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1, 0; 0, 0, 0]

theorem congr3_matCtoO (M H : ComplexMatrix3) :
    congr3 M (matCtoO H) = matCtoO (M * H * M.conjTranspose) := by
  rw [congr3, matCtoO_mul, matCtoO_mul]

theorem Phi_ne_one (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X 1 0 ≠ 0) : Phi X ≠ 1 := by
  intro h
  have hψ : psiR (embO X) = 1 := by
    apply T.injective
    rw [map_one]
    exact h
  let H : Hermitian3 := ⟨cplx E22, cplx_isHermitian (by
    ext i j; fin_cases i <;> fin_cases j <;> rfl)⟩
  have hz := congrArg (fun f : Module.End ℝ Albert => f (standardComplexWindow.embedding H)) hψ
  have hz' : psiFun (cplx (embO X)) (standardComplexWindow.embedding H) =
      standardComplexWindow.embedding H := hz
  have hm := congrArg albertMatrix hz'
  rw [albertMatrix_psiFun, albertMatrix_standardComplexWindow, congr3_matCtoO] at hm
  have h00 := congrArg (fun Z : Fin 3 → Fin 3 → Octonion => (Z 0 0).1.re) hm
  change ((cplx (embO X) * cplx E22 * (cplx (embO X)).conjTranspose) 0 0).re =
    ((cplx E22) 0 0).re at h00
  rw [cplx_conjTranspose, ← map_mul, ← map_mul] at h00
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.ofReal_re] at h00
  have hE : (embO X * E22 * (embO X).transpose) 0 0 = (embO X 0 1) ^ 2 := by
    simp [E22, Matrix.mul_apply, Fin.sum_univ_three]; ring
  rw [hE, embO_entry] at h00
  simp [E22] at h00
  exact hX h00

theorem commUnit_pow_ne_one (k : ℕ) (hk : 1 ≤ k) : commUnit ^ k ≠ 1 := by
  intro h
  have h1 := commUnit_pow_val k
  rw [h, Units.val_one] at h1
  exact Phi_ne_one _ (Bmat_pow_entry_ne k hk) h1.symm

/-! ## Bounded powers -/

def Gm : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 4]

theorem Bmat_gram : Bmat.transpose * Gm * Bmat = Gm := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Bmat, Gm, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem Bimat_gram : Bimat.transpose * Gm * Bimat = Gm := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Bimat, Gm, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem gram_pow {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.transpose * Gm * Y = Gm) (k : ℕ) :
    (Y ^ k).transpose * Gm * Y ^ k = Gm := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul]
    calc Y.transpose * (Y ^ k).transpose * Gm * (Y ^ k * Y)
        = Y.transpose * ((Y ^ k).transpose * Gm * Y ^ k) * Y := by
          simp only [Matrix.mul_assoc]
      _ = Gm := by rw [ih, hY]

/-- The compact box of matrices with entries in `[-2, 2]`. -/
def box : Set (Matrix (Fin 2) (Fin 2) ℝ) := {Y | ∀ i j, Y i j ∈ Set.Icc (-2 : ℝ) 2}

theorem mem_box_of_gram {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.transpose * Gm * Y = Gm) :
    Y ∈ box := by
  have h := fun j => congrFun (congrFun hY j) j
  have h0 := h 0
  have h1 := h 1
  simp [Gm, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
  intro i j
  constructor <;> fin_cases i <;> fin_cases j <;> simp <;>
    nlinarith [sq_nonneg (Y 0 0 - Y 1 0), sq_nonneg (Y 0 1 - Y 1 1), sq_nonneg (Y 1 0),
      sq_nonneg (Y 1 1), sq_nonneg (Y 0 0 + 2), sq_nonneg (Y 0 0 - 2), sq_nonneg (Y 0 1 + 2),
      sq_nonneg (Y 0 1 - 2), sq_nonneg (Y 1 0 + 2), sq_nonneg (Y 1 0 - 2), sq_nonneg (Y 1 1 + 2),
      sq_nonneg (Y 1 1 - 2)]

theorem isCompact_box : IsCompact box := by
  have h : box = Set.pi Set.univ (fun _ : Fin 2 => Set.pi Set.univ (fun _ : Fin 2 =>
      Set.Icc (-2 : ℝ) 2)) := by
    ext Y; exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

local instance : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))

/-- `B` as a unit. -/
def Bunit : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨Bmat, Bimat, Bmat_mul_Bimat, Bimat_mul_Bmat⟩

theorem Bunit_pow_val (k : ℕ) : ((Bunit ^ k : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    Matrix (Fin 2) (Fin 2) ℝ) = Bmat ^ k := by
  rw [Units.val_pow_eq_pow_val]; rfl

theorem Bunit_inv_pow_val (k : ℕ) : (((Bunit ^ k)⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    Matrix (Fin 2) (Fin 2) ℝ) = Bimat ^ k := by
  rw [← inv_pow, Units.val_pow_eq_pow_val]; rfl

/-- Some powers `B^{k_n}`, `k_n ≥ 1`, tend to the identity, together with their inverses. -/
theorem exists_pow_tendsto_one : ∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
    Tendsto (fun n => Bmat ^ k n) atTop (𝓝 1) ∧ Tendsto (fun n => Bimat ^ k n) atTop (𝓝 1) := by
  have hmem : ∀ n : ℕ, (Bmat ^ n, Bimat ^ n) ∈ box ×ˢ box := fun n =>
    ⟨mem_box_of_gram (gram_pow Bmat_gram n), mem_box_of_gram (gram_pow Bimat_gram n)⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_box.prod isCompact_box).tendsto_subseq hmem
  have hL : Tendsto (fun n => Bmat ^ φ n) atTop (𝓝 a.1) := (continuous_fst.tendsto a).comp hlim
  have hL' : Tendsto (fun n => Bimat ^ φ n) atTop (𝓝 a.2) := (continuous_snd.tendsto a).comp hlim
  have hprod : a.1 * a.2 = 1 := by
    have h1 := hL.mul hL'
    have h2 : (fun n => Bmat ^ φ n * Bimat ^ φ n) = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      funext n
      rw [← Bunit_pow_val, ← Bunit_inv_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have hprod' : a.2 * a.1 = 1 := by
    have h1 := hL'.mul hL
    have h2 : (fun n => Bimat ^ φ n * Bmat ^ φ n) = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      funext n
      rw [← Bunit_pow_val, ← Bunit_inv_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have hlt : ∀ n, φ n < φ (n + 1) := fun n => hφ (Nat.lt_succ_self n)
  refine ⟨fun n => φ (n + 1) - φ n, fun n => by have := hlt n; show 1 ≤ φ (n + 1) - φ n; omega, ?_, ?_⟩
  · have hs : (fun n => Bmat ^ (φ (n + 1) - φ n)) =
        fun n => Bmat ^ φ (n + 1) * Bimat ^ φ n := by
      funext n
      have hle := (hlt n).le
      rw [← Bunit_pow_val, ← Bunit_pow_val, ← Bunit_inv_pow_val, ← Units.val_mul]
      congr 1
      rw [← pow_sub_mul_pow Bunit hle, mul_assoc, mul_inv_cancel, mul_one]
    rw [hs, ← hprod]
    exact ((tendsto_add_atTop_iff_nat 1).mpr hL).mul hL'
  · have hs : (fun n => Bimat ^ (φ (n + 1) - φ n)) =
        fun n => Bimat ^ φ (n + 1) * Bmat ^ φ n := by
      funext n
      have hle := (hlt n).le
      rw [← Bunit_pow_val, ← Bunit_inv_pow_val, ← Bunit_inv_pow_val, ← Units.val_mul]
      congr 1
      rw [← inv_pow, ← inv_pow, ← pow_sub_mul_pow Bunit⁻¹ hle, mul_assoc,
        inv_pow Bunit (φ n), inv_mul_cancel, mul_one]
    rw [hs, ← hprod']
    exact ((tendsto_add_atTop_iff_nat 1).mpr hL').mul hL

/-! ## Continuity and convergence in the general linear group -/

local instance : IsTopologicalAddGroup Octonion :=
  inferInstanceAs (IsTopologicalAddGroup (Quaternion ℝ × Quaternion ℝ))
local instance : ContinuousSMul ℝ Octonion :=
  inferInstanceAs (ContinuousSMul ℝ (Quaternion ℝ × Quaternion ℝ))
local instance : T2Space Octonion := inferInstanceAs (T2Space (Quaternion ℝ × Quaternion ℝ))
local instance : IsTopologicalAddGroup Albert :=
  inferInstanceAs (IsTopologicalAddGroup ((Fin 3 → ℝ) × (Fin 3 → Octonion)))
local instance : ContinuousSMul ℝ Albert :=
  inferInstanceAs (ContinuousSMul ℝ ((Fin 3 → ℝ) × (Fin 3 → Octonion)))
local instance : T2Space Albert := inferInstanceAs (T2Space ((Fin 3 → ℝ) × (Fin 3 → Octonion)))

theorem matCtoO_cplx (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matCtoO (cplx M) = fun i j => octonionScalar (M i j) := rfl

theorem continuous_scalarMatrix :
    Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ => fun i j => octonionScalar (M i j)) :=
  continuous_pi fun i => continuous_pi fun j =>
    NativeAnalysis.continuous_octonionScalar.comp (continuous_id.matrix_elem i j)

theorem continuous_psiR_apply (z : Albert) :
    Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ => psiR M z) := by
  have h : (fun M : Matrix (Fin 3) (Fin 3) ℝ => psiR M z) = fun M =>
      albertCoordinates (octonionMatrixMul (octonionMatrixMul
        (fun i j => octonionScalar (M i j)) (albertMatrix z))
        (fun i j => octonionScalar (M.transpose i j))) := by
    funext M
    change psiFun (cplx M) z = _
    rw [psiFun, congr3, cplx_conjTranspose, matCtoO_cplx, matCtoO_cplx]
  rw [h]
  have hT : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ =>
      fun i j => octonionScalar (M.transpose i j)) :=
    continuous_scalarMatrix.comp continuous_id.matrix_transpose
  have h1 : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ =>
      octonionMatrixMul (fun i j => octonionScalar (M i j)) (albertMatrix z)) :=
    by
      have hc := continuous_scalarMatrix.prodMk (continuous_const (y := albertMatrix z))
      have := NativeAnalysis.continuous_octonionMatrixMul.comp hc
      exact this
  have h2 : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ =>
      octonionMatrixMul (octonionMatrixMul (fun i j => octonionScalar (M i j)) (albertMatrix z))
        (fun i j => octonionScalar (M.transpose i j))) :=
    by
      have hc := h1.prodMk hT
      have := NativeAnalysis.continuous_octonionMatrixMul.comp hc
      exact this
  have := NativeAnalysis.continuous_albertCoordinates.comp h2
  exact this

theorem continuous_ext3Fun : Continuous ext3Fun := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ext3Fun] <;> first
    | exact continuous_const
    | exact continuous_id.matrix_elem _ _

theorem continuous_embO : Continuous (fun X => embO X) :=
  (continuous_const.matrix_mul continuous_ext3Fun).matrix_mul continuous_const

theorem continuous_coordinateEquiv : Continuous (Native.coordinateEquiv : Albert → Glennie.Albert) :=
  LinearMap.continuous_of_finiteDimensional Native.coordinateEquiv.toLinearMap

theorem continuous_Phi_apply (v : Glennie.Albert) :
    Continuous (fun X : Matrix (Fin 2) (Fin 2) ℝ => Phi X v) := by
  have h : (fun X : Matrix (Fin 2) (Fin 2) ℝ => Phi X v) =
      fun X => Native.coordinateEquiv (psiR (embO X) (Native.coordinateEquiv.symm v)) := rfl
  rw [h]
  exact continuous_coordinateEquiv.comp
    ((continuous_psiR_apply _).comp continuous_embO)

theorem continuous_Phi_clm : Continuous (fun X : Matrix (Fin 2) (Fin 2) ℝ =>
    Module.End.toContinuousLinearMap (𝕜 := ℝ) Glennie.Albert (Phi X)) :=
  continuous_clm_apply.mpr fun v => continuous_Phi_apply v

/-- Some nontrivial powers of the commutator tend to the identity in the general linear group. -/
theorem exists_commUnit_pow_tendsto : ∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
    Tendsto (fun n => commUnit ^ k n) atTop (@nhds _ endUnitTopology 1) := by
  obtain ⟨k, hk, hB, hBi⟩ := exists_pow_tendsto_one
  refine ⟨k, hk, ?_⟩
  let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) Glennie.Albert
  rw [@nhds_induced, tendsto_comap_iff]
  rw [Units.isEmbedding_embedProduct.tendsto_nhds_iff]
  have h1 : Tendsto (fun n => e (Phi (Bmat ^ k n))) atTop (𝓝 (e (Phi 1))) :=
    (continuous_Phi_clm.tendsto 1).comp hB
  have h2 : Tendsto (fun n => e (Phi (Bimat ^ k n))) atTop (𝓝 (e (Phi 1))) :=
    (continuous_Phi_clm.tendsto 1).comp hBi
  rw [map_one, map_one] at h1 h2
  have hv : ∀ n, ((endUnitToContinuous (commUnit ^ k n) : (Glennie.Albert →L[ℝ] Glennie.Albert)ˣ) :
      Glennie.Albert →L[ℝ] Glennie.Albert) = e (Phi (Bmat ^ k n)) := fun n => by
    rw [← commUnit_pow_val]; rfl
  have hi : ∀ n, (((endUnitToContinuous (commUnit ^ k n))⁻¹ :
      (Glennie.Albert →L[ℝ] Glennie.Albert)ˣ) : Glennie.Albert →L[ℝ] Glennie.Albert) =
      e (Phi (Bimat ^ k n)) := fun n => by
    rw [← commUnit_pow_inv_val, ← map_inv]; rfl
  simp only [Function.comp_def, Units.embedProduct_apply, map_one]
  refine Tendsto.prodMk_nhds ?_ ?_
  · simp only [hv]; exact h1
  · simp only [hi]; exact (MulOpposite.continuous_op.tendsto _).comp h2

end FiniteMemory.Twelve.Psi
