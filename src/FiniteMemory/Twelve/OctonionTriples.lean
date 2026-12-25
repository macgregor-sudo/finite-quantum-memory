module

public import FiniteMemory.Twelve.Defs
public import OctonionGeometry
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Octonion identities for Lemma 6.7.

* `LinTriple`: linear related triples `(A, B, C)` with `A(x) B(m) = C(xm)`, their composition and
  inverse; the Moufang triples `tauTriple u = (l_u, r_u, l_u r_u)` and
  `sigmaTriple s = (l_s r_s, l_{s̄}, l_s)` for unit `u`, `s`.
* `cplx n z = Re z + Im z · n`, the embedding `ℂ → 𝕆` along an imaginary unit `n`, and cube roots of
  unit octonions through it.
* `exists_triple_normalize`: for units `h`, `w` there is a triple with `A h = 1` and `C w = 1`.
* `finrank_ker_assoc_le`: for imaginary `a ≠ 0` and `x ∉ ℝ + ℝa`, the kernel of `m ↦ [a, x, m]` has
  real dimension at most `4`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve

open AlbertSequential

/-! ## Linear related triples -/

/-- A linear related triple: `A(x) B(m) = C(xm)` (no norm condition). -/
structure LinTriple where
  A : Octonion ≃ₗ[ℝ] Octonion
  B : Octonion ≃ₗ[ℝ] Octonion
  C : Octonion ≃ₗ[ℝ] Octonion
  product : ∀ x y, octonionMul (A x) (B y) = C (octonionMul x y)

namespace LinTriple

/-- First `h`, then `g`. -/
def comp (g h : LinTriple) : LinTriple where
  A := h.A.trans g.A
  B := h.B.trans g.B
  C := h.C.trans g.C
  product x y := by
    simp only [LinearEquiv.trans_apply]
    rw [g.product, h.product]

def symm (g : LinTriple) : LinTriple where
  A := g.A.symm
  B := g.B.symm
  C := g.C.symm
  product x y := by
    apply g.C.injective
    rw [LinearEquiv.apply_symm_apply, ← g.product, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

end LinTriple

/-- Left multiplication by a unit. -/
def leftMulEquiv (u : Octonion) (hu : octNormSq u = 1) : Octonion ≃ₗ[ℝ] Octonion where
  toFun := octonionMul u
  invFun := octonionMul (octonionConj u)
  left_inv x := by
    show octonionMul (octonionConj u) (octonionMul u x) = x
    rw [octMul_conj_left_cancel, hu, one_smul]
  right_inv x := by
    show octonionMul u (octonionMul (octonionConj u) x) = x
    rw [octMul_left_conj_cancel, hu, one_smul]
  map_add' := octonionMul_add_right u
  map_smul' r x := octonionMul_smul_right r u x

/-- Right multiplication by a unit. -/
def rightMulEquiv (u : Octonion) (hu : octNormSq u = 1) : Octonion ≃ₗ[ℝ] Octonion where
  toFun x := octonionMul x u
  invFun x := octonionMul x (octonionConj u)
  left_inv x := by
    show octonionMul (octonionMul x u) (octonionConj u) = x
    rw [octMul_conj_right_cancel, hu, one_smul]
  right_inv x := by
    show octonionMul (octonionMul x (octonionConj u)) u = x
    rw [octMul_right_conj_cancel, hu, one_smul]
  map_add' x y := octonionMul_add_left x y u
  map_smul' r x := octonionMul_smul_left r x u

@[simp] theorem leftMulEquiv_apply (u : Octonion) (hu : octNormSq u = 1) (x : Octonion) :
    leftMulEquiv u hu x = octonionMul u x := rfl

@[simp] theorem rightMulEquiv_apply (u : Octonion) (hu : octNormSq u = 1) (x : Octonion) :
    rightMulEquiv u hu x = octonionMul x u := rfl

/-- `τ_u = (l_u, r_u, l_u r_u)`, from the middle Moufang identity `(ux)(yu) = (u(xy))u`. -/
def tauTriple (u : Octonion) (hu : octNormSq u = 1) : LinTriple where
  A := leftMulEquiv u hu
  B := rightMulEquiv u hu
  C := (leftMulEquiv u hu).trans (rightMulEquiv u hu)
  product x y := octMul_moufang_middle u x y

@[simp] theorem tauTriple_A (u : Octonion) (hu : octNormSq u = 1) (x : Octonion) :
    (tauTriple u hu).A x = octonionMul u x := rfl

@[simp] theorem tauTriple_C (u : Octonion) (hu : octNormSq u = 1) (x : Octonion) :
    (tauTriple u hu).C x = octonionMul (octonionMul u x) u := rfl

/-- `σ_s = (l_s r_s, l_{s̄}, l_s)`, from the left Moufang identity. -/
def sigmaTriple (s : Octonion) (hs : octNormSq s = 1) : LinTriple where
  A := (leftMulEquiv s hs).trans (rightMulEquiv s hs)
  B := leftMulEquiv (octonionConj s) (by rw [octNormSq_conj, hs])
  C := leftMulEquiv s hs
  product x y := by
    show octonionMul (octonionMul (octonionMul s x) s) (octonionMul (octonionConj s) y) =
      octonionMul s (octonionMul x y)
    rw [← octMul_moufang_left, octMul_left_conj_cancel, hs, one_smul]

@[simp] theorem sigmaTriple_A (s : Octonion) (hs : octNormSq s = 1) (x : Octonion) :
    (sigmaTriple s hs).A x = octonionMul (octonionMul s x) s := rfl

@[simp] theorem sigmaTriple_C (s : Octonion) (hs : octNormSq s = 1) (x : Octonion) :
    (sigmaTriple s hs).C x = octonionMul s x := rfl

/-! ## Copies of `ℂ` in `𝕆` and cube roots -/

/-- `z ↦ Re z + (Im z) n`. -/
def cplx (n : Octonion) (z : ℂ) : Octonion := z.re • octOne + z.im • n

theorem cplx_mul {n : Octonion} (hn : octonionReal n = 0) (hn1 : octNormSq n = 1) (z w : ℂ) :
    octonionMul (cplx n z) (cplx n w) = cplx n (z * w) := by
  have hnn : octonionMul n n = (-1 : ℝ) • octOne := by rw [octonionMul_imag_sq hn, hn1]
  simp only [cplx, octonionMul_add_left, octonionMul_add_right, octonionMul_smul_left,
    octonionMul_smul_right, octonionMul_one_left, octonionMul_one_right, hnn, Complex.mul_re,
    Complex.mul_im]
  module

theorem cplx_one (n : Octonion) : cplx n 1 = octOne := by
  simp [cplx]

theorem octonionReal_octI : octonionReal octI = 0 := rfl

theorem octNormSq_octI : octNormSq octI = 1 := by
  rw [octNormSq_eq_coords]
  simp [octI]

theorem octNormSq_cplx {n : Octonion} (hn : octonionReal n = 0) (hn1 : octNormSq n = 1) (z : ℂ) :
    octNormSq (cplx n z) = Complex.normSq z := by
  have hdot : octDot octOne n = 0 := by
    rw [octDot_comm]; unfold octDot
    rw [octonionConj_one, octonionMul_one_right, hn]
  simp only [cplx, octNormSq_add, octNormSq_smul, octNormSq_one, hn1, octDot_smul_left,
    octDot_smul_right, hdot, Complex.normSq_apply]
  ring

/-- Every octonion lies in a copy `ℝ + ℝn` of the complex numbers, `n` an imaginary unit. -/
theorem exists_cplx_rep (w : Octonion) :
    ∃ n : Octonion, ∃ z : ℂ, octonionReal n = 0 ∧ octNormSq n = 1 ∧ w = cplx n z := by
  have hw := oct_eq_scalar_add_octIm w
  rw [octonionScalar_eq_smul] at hw
  by_cases him : octIm w = 0
  · refine ⟨octI, ⟨octonionReal w, 0⟩, octonionReal_octI, octNormSq_octI, ?_⟩
    conv_lhs => rw [hw, him]
    simp [cplx, octOne]
  · have hpos : 0 < octNormSq (octIm w) := lt_of_le_of_ne (octNormSq_nonneg _)
      (fun h => him ((octNormSq_eq_zero _).mp h.symm))
    set r := Real.sqrt (octNormSq (octIm w)) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : r ^ 2 = octNormSq (octIm w) := Real.sq_sqrt hpos.le
    refine ⟨r⁻¹ • octIm w, ⟨octonionReal w, r⟩, ?_, ?_, ?_⟩
    · rw [octonionReal_smul, octonionReal_octIm, mul_zero]
    · rw [octNormSq_smul, ← hr2]; field_simp
    · conv_lhs => rw [hw]
      simp only [cplx, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; rfl

/-- Cube roots of unit octonions inside a copy `ℝ + ℝn` of `ℂ`. -/
theorem exists_cube_data (w : Octonion) (hw : octNormSq w = 1) :
    ∃ n : Octonion, ∃ ξ : ℂ, octonionReal n = 0 ∧ octNormSq n = 1 ∧ Complex.normSq ξ = 1 ∧
      cplx n (ξ ^ 3) = w := by
  obtain ⟨n, ζ, hn, hn1, rfl⟩ := exists_cplx_rep w
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq ζ (by norm_num : 0 < 3)
  refine ⟨n, ξ, hn, hn1, ?_, by rw [hξ]⟩
  have h1 : Complex.normSq ζ = 1 := by rw [← octNormSq_cplx hn hn1]; exact hw
  have h2 : Complex.normSq ξ ^ 3 = 1 := by rw [← map_pow, hξ, h1]
  exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg ξ) (by norm_num)).mp h2

/-- For units `h`, `w` some linear related triple has `A h = 1` and `C w = 1`. -/
theorem exists_triple_normalize (h w : Octonion) (hh : octNormSq h = 1) (hw : octNormSq w = 1) :
    ∃ T : LinTriple, T.A h = octOne ∧ T.C w = octOne := by
  have hch : octNormSq (octonionConj h) = 1 := by rw [octNormSq_conj, hh]
  set τ := tauTriple (octonionConj h) hch
  have hτA : τ.A h = octOne := by
    rw [tauTriple_A, octMul_conj_self, hh]; rfl
  set w' := τ.C w with hw'
  have hw'1 : octNormSq w' = 1 := by
    rw [hw', tauTriple_C, octNormSq_mul, octNormSq_mul, hch, hw]; norm_num
  obtain ⟨n, ξ, hn, hn1, hξ, hξw⟩ := exists_cube_data w' hw'1
  have hcs : (starRingEnd ℂ) ξ * ξ = 1 := by
    rw [mul_comm, Complex.mul_conj, hξ]; simp
  have hs : octNormSq (cplx n ((starRingEnd ℂ) ξ)) = 1 := by
    rw [octNormSq_cplx hn hn1, Complex.normSq_conj, hξ]
  have ht : octNormSq (cplx n (ξ ^ 2)) = 1 := by
    rw [octNormSq_cplx hn hn1, map_pow, hξ, one_pow]
  set S := (sigmaTriple _ hs).comp (tauTriple _ ht)
  have hSA : S.A octOne = octOne := by
    show (sigmaTriple _ hs).A ((tauTriple _ ht).A octOne) = octOne
    rw [tauTriple_A, sigmaTriple_A, octonionMul_one_right, cplx_mul hn hn1, cplx_mul hn hn1,
      ← cplx_one n]
    congr 1
    linear_combination ((starRingEnd ℂ) ξ * ξ + 1) * hcs
  have hSC : S.C octOne = w' := by
    show (sigmaTriple _ hs).C ((tauTriple _ ht).C octOne) = w'
    rw [tauTriple_C, sigmaTriple_C, octonionMul_one_right, cplx_mul hn hn1, cplx_mul hn hn1,
      ← hξw]
    congr 1
    linear_combination ξ ^ 3 * hcs
  refine ⟨S.symm.comp τ, ?_, ?_⟩
  · show S.A.symm (τ.A h) = octOne
    rw [hτA, LinearEquiv.symm_apply_eq, hSA]
  · show S.C.symm (τ.C w) = octOne
    rw [← hw', LinearEquiv.symm_apply_eq, hSC]

/-! ## The kernel of an associator -/

/-- `m ↦ [a, x, m]`. -/
def assocLin (a x : Octonion) : Octonion →ₗ[ℝ] Octonion where
  toFun m := octAssociator a x m
  map_add' := octAssociator_add_right a x
  map_smul' r m := octAssociator_smul_right r a x m

@[simp] theorem assocLin_apply (a x m : Octonion) : assocLin a x m = octAssociator a x m := rfl

/-- The real span of `1` and `a`. -/
abbrev cSpan (a : Octonion) : Submodule ℝ Octonion := Submodule.span ℝ (Set.range ![octOne, a])

theorem mem_cSpan (a : Octonion) (r s : ℝ) : r • octOne + s • a ∈ cSpan a :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

theorem finrank_cSpan_le (a : Octonion) : Module.finrank ℝ (cSpan a) ≤ 2 := by
  have h := finrank_range_le_card (R := ℝ) ![octOne, a]
  rw [Fintype.card_fin] at h
  exact h

theorem octDot_one_left (m : Octonion) : octDot octOne m = octonionReal m := by
  unfold octDot; rw [octonionMul_one_left, octonionReal_conj]

/-- For imaginary `a ≠ 0` and `x ∉ ℝ + ℝa`, `dim ker [a, x, ·] ≤ 4`. -/
theorem finrank_ker_assoc_le (a x : Octonion) (ha0 : octonionReal a = 0) (ha : a ≠ 0)
    (hx : x ∉ cSpan a) : Module.finrank ℝ (LinearMap.ker (assocLin a x)) ≤ 4 := by
  have hNa : octNormSq a ≠ 0 := fun h => ha ((octNormSq_eq_zero a).mp h)
  set c := octDot a x / octNormSq a
  set x₀ := octIm x - c • a with hx₀
  have hxre : octonionReal x₀ = 0 := by
    rw [hx₀, octonionReal_sub, octonionReal_smul, octonionReal_octIm, ha0]; ring
  have hdota1 : octDot a octOne = 0 := by rw [octDot_comm, octDot_one_left, ha0]
  have hax₀ : octDot a x₀ = 0 := by
    have him : octIm x = x - octonionReal x • octOne := by
      rw [octIm, octonionScalar_eq_smul]; rfl
    rw [hx₀, octDot_sub_right, octDot_smul_right, him, octDot_sub_right, octDot_smul_right,
      hdota1, octDot_self]
    simp only [c]; field_simp; ring
  have hxdecomp : x = octonionReal x • octOne + c • a + x₀ := by
    rw [hx₀, octIm, octonionScalar_eq_smul]; simp only [octOne]; abel
  have hx₀ne : x₀ ≠ 0 := by
    intro h0
    apply hx
    rw [hxdecomp, h0, add_zero]
    exact mem_cSpan a _ _
  have hassoc : ∀ m, octAssociator a x m = octAssociator a x₀ m := by
    intro m
    rw [hxdecomp, octAssociator_add_mid, octAssociator_add_mid, octAssociator_smul_mid,
      octAssociator_smul_mid, octAssociator_self_left]
    simp only [octOne, octAssociator_scalar_mid]
    simp
  let φ : Octonion →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun m => ![octDot octOne m, octDot a m, octDot x₀ m, octDot (octonionMul a x₀) m]
      map_add' := fun m m' => by
        funext i; fin_cases i <;> simp [octDot_add_right]
      map_smul' := fun r m => by
        funext i; fin_cases i <;> simp [octDot_smul_right] }
  have hinj : Function.Injective (φ.comp (LinearMap.ker (assocLin a x)).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨m, hm⟩ hφ
    have hm' : octAssociator a x₀ m = 0 := by
      rw [← hassoc]; simpa using hm
    have h0 := congrFun hφ 0
    have h1 := congrFun hφ 1
    have h2 := congrFun hφ 2
    have h3 := congrFun hφ 3
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, φ, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.zero_apply] at h0 h1 h2 h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h0 h1 h2 h3
    rw [octDot_one_left] at h0
    have hcancel := octonionMul_ortho_imag_left_cancel ha0 hxre h0 hax₀ h1 h2 h3
    have h2m : octAssociator a x₀ m = (2 : ℝ) • octonionMul (octonionMul a x₀) m := by
      unfold octAssociator
      rw [show octonionMul a (octonionMul x₀ m) = -octonionMul (octonionMul a x₀) m by
        rw [hcancel, neg_neg]]
      module
    rw [h2m] at hm'
    have hz : octonionMul (octonionMul a x₀) m = 0 := by
      rcases smul_eq_zero.mp hm' with h | h
      · norm_num at h
      · exact h
    have hN := congrArg octNormSq hz
    rw [octNormSq_mul, octNormSq_mul, (octNormSq_eq_zero 0).mpr rfl] at hN
    have hx0N : octNormSq x₀ ≠ 0 := fun h => hx₀ne ((octNormSq_eq_zero _).mp h)
    have hmN : octNormSq m = 0 := by
      rcases mul_eq_zero.mp hN with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hNa
        · exact absurd h' hx0N
      · exact h
    exact Subtype.ext ((octNormSq_eq_zero m).mp hmN)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

end FiniteMemory.Twelve
