module

public import FiniteMemory.Twelve.Rows.OctonionGamma
public import Mathlib

/-!
Fact (♠) of step 6 of the proof of Theorem 6.9: at `𝐧 = (t, m) ∈ S⁸`
(`t² + |m|² = 1`), with `q = (qU t m, qB t m)` the atom whose `𝐧_q` is `(t, m)`, the vectors

  `c_{i s} = (k ↦ (β_q D(e_k))_{i s}) ∈ ℂ¹⁶`  (`e_k` the coordinate basis of `ℝ¹⁶ = 𝕆²`)

are the columns of the row forms `ξ_y`, `y` the `i`-th row of `β_q`, where `ξ_y` has `s`-th column
`k ↦ ∑_a y_a D(e_k)_{a s}`. (The paper has `β_q^{1/2}` in place of `β_q`; the span is the same.)
Moreover:

* `spade_mem`: each `c_{i s}` is killed by `(1, 𝐧) · −` (here `realVec t m`);
* `spade_dim`: they span a complex space of dimension at least `4`;
* `spade_dim_real`: for real data, at least `8`.

The kernel of `w ↦ β_q D w` is `ker T_q` (psd of `β_q` and equation (6.7)), which has
real dimension `8` because `T_q` is onto `𝕆`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.RowsSpade

open FiniteMemory.Twelve FiniteMemory.Twelve.Spinor FiniteMemory.Twelve.RowsOct AlbertSequential
open Module
open scoped Matrix ComplexOrder

/-! ### Coordinates on `ℝ¹⁶ = 𝕆²` -/

theorem finrank_chart : Module.finrank ℝ ChartSpace = 16 := by
  simp [ChartSpace, Module.finrank_prod, Quaternion.finrank_eq_four]

def quatOf (a b c d : ℝ) : Quaternion ℝ := ⟨a, b, c, d⟩

/-- The inverse of `pairCoord ∘ toOctPair`. -/
def pairOf (x : Fin 16 → ℝ) : ChartSpace :=
  ((quatOf (x 0) (x 1) (x 2) (x 3), quatOf (x 4) (x 5) (x 6) (x 7)),
   (quatOf (x 8) (x 9) (x 10) (x 11), quatOf (x 12) (x 13) (x 14) (x 15)))

/-- Coordinates of a chart point. -/
def pc (w : ChartSpace) : Fin 16 → ℝ := pairCoord (toOctPair w)

theorem pc_pairOf (x : Fin 16 → ℝ) : pc (pairOf x) = x := by
  funext k
  fin_cases k <;> rfl

theorem pairOf_pc (w : ChartSpace) : pairOf (pc w) = w := by
  rfl

def pairOfL : (Fin 16 → ℝ) →ₗ[ℝ] ChartSpace where
  toFun := pairOf
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pcL : ChartSpace →ₗ[ℝ] (Fin 16 → ℝ) where
  toFun := pc
  map_add' w w' := by
    funext k; fin_cases k <;> rfl
  map_smul' r w := by
    funext k; fin_cases k <;> rfl

/-- Coordinate basis of the chart. -/
def ebas (k : Fin 16) : ChartSpace := pairOf (fun j => if k = j then 1 else 0)

theorem D_expand {m j : ℕ} (D : ChartSpace →ₗ[ℝ] Matrix (Fin m) (Fin j) ℂ) (w : ChartSpace) :
    D w = ∑ k, pc w k • D (ebas k) := by
  conv_lhs => rw [← pairOf_pc w]
  change D (pairOfL (pc w)) = _
  rw [LinearMap.pi_apply_eq_sum_univ pairOfL (pc w), map_sum]
  simp only [map_smul]
  rfl

/-! ### Positive semidefinite factors -/

theorem psd_mul_eq_zero {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    {β : Matrix n n ℂ} (hβ : β.PosSemidef) {X : Matrix n p ℂ}
    (h : ((β * X * Xᴴ).trace).re = 0) : β * X = 0 := by
  have hY : (Xᴴ * β * X).PosSemidef := hβ.conjTranspose_mul_mul_same X
  have htr : (Xᴴ * β * X).trace = (β * X * Xᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h0 : (Xᴴ * β * X).trace = 0 := by
    have hnn := hY.trace_nonneg
    apply Complex.ext
    · rw [htr]; simpa using h
    · simpa using ((Complex.nonneg_iff.mp hnn).2).symm
  have hY0 := hY.trace_eq_zero_iff.mp h0
  ext i s
  let x : n → ℂ := fun l => X l s
  have hx : star x ⬝ᵥ β *ᵥ x = 0 := by
    have := congrFun (congrFun hY0 s) s
    simp only [Matrix.zero_apply] at this
    rw [← this]
    simp only [x, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have := congrFun (hβ.dotProduct_mulVec_zero_iff.mp hx) i
  simpa [x, Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

theorem denom_pos' {u : Octonion} {b : ℝ} (h : u ≠ 0 ∨ b ≠ 0) : 0 < octNormSq u + b ^ 2 := by
  rcases h with h | h
  · have h1 : octNormSq u ≠ 0 := fun h0 => h ((octNormSq_eq_zero u).mp h0)
    have := octNormSq_nonneg u
    have := sq_nonneg b
    exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (octNormSq_nonneg u) (Ne.symm h1)) (sq_nonneg b)
  · exact add_pos_of_nonneg_of_pos (octNormSq_nonneg u) (by positivity)

/-- The kernel of `w ↦ β_q D w` is `ker T_q`. -/
theorem betaD_eq_zero_iff (H : HessianData) {u : Octonion} {b : ℝ} (hub : u ≠ 0 ∨ b ≠ 0)
    (w : ChartSpace) : H.β u b * H.D w = 0 ↔ Tq u b (toOctPair w) = 0 := by
  have hid := H.identity u b hub w
  have hN := denom_pos' hub
  constructor
  · intro h0
    rw [h0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re] at hid
    have : octNormSq (Tq u b (toOctPair w)) = 0 := by
      have := hid.symm
      rw [div_eq_zero_iff] at this
      rcases this with h | h
      · exact h
      · exact absurd h hN.ne'
    exact (octNormSq_eq_zero _).mp this
  · intro hT
    apply psd_mul_eq_zero (H.β_psd u b)
    rw [hid, hT]
    have : octNormSq (0 : Octonion) = 0 := (octNormSq_eq_zero 0).mpr rfl
    rw [this, zero_div]

/-! ### The vectors `c_{i s}` -/

variable (H : HessianData) (t : ℝ) (m : Octonion)

/-- `c_{i s} = (k ↦ (β_q D(e_k))_{i s})`. -/
def cvec (p : Fin H.m × Fin H.j) : Spinor :=
  fun k => (H.β (qU t m) (qB t m) * H.D (ebas k)) p.1 p.2

theorem betaD_apply (w : ChartSpace) (p : Fin H.m × Fin H.j) :
    (H.β (qU t m) (qB t m) * H.D w) p.1 p.2 = ∑ k, (pc w k : ℂ) * cvec H t m p k := by
  rw [D_expand H.D w, Matrix.mul_sum]
  simp only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply, Complex.real_smul]
  rfl

/-- `w ↦ β_q D w`, entrywise. -/
def Phi : ChartSpace →ₗ[ℝ] (Fin H.m × Fin H.j → ℂ) where
  toFun w := fun p => (H.β (qU t m) (qB t m) * H.D w) p.1 p.2
  map_add' w w' := by
    funext p; simp only [map_add, Matrix.mul_add, Matrix.add_apply, Pi.add_apply]
  map_smul' r w := by
    funext p
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

def toOctPairL' : ChartSpace →ₗ[ℝ] Octonion × Octonion where
  toFun := toOctPair
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem qU_qB_ne' : qU t m ≠ 0 ∨ qB t m ≠ 0 := qU_qB_ne t m

theorem ker_Phi : LinearMap.ker (Phi H t m) =
    LinearMap.ker ((TqL (qU t m) (qB t m)).comp toOctPairL') := by
  ext w
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  change (fun p : Fin H.m × Fin H.j => (H.β (qU t m) (qB t m) * H.D w) p.1 p.2) = 0 ↔
    Tq (qU t m) (qB t m) (toOctPair w) = 0
  rw [← betaD_eq_zero_iff H (qU_qB_ne t m) w]
  constructor
  · intro h; ext i s; exact congrFun h (i, s)
  · intro h; funext p; rw [h]; rfl

theorem finrank_range_Phi : finrank ℝ (LinearMap.range (Phi H t m)) = 8 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Phi H t m)
  have h2 := LinearMap.finrank_range_add_finrank_ker ((TqL (qU t m) (qB t m)).comp toOctPairL')
  have hr : LinearMap.range ((TqL (qU t m) (qB t m)).comp toOctPairL') = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro o
    obtain ⟨z, hz⟩ := Tq_surj t m o
    exact ⟨z, hz⟩
  rw [hr, finrank_top, finrank_oct, finrank_chart] at h2
  rw [ker_Phi, finrank_chart] at h
  omega

/-- (♠), membership: every `c_{i s}` is killed by `(1, 𝐧)`. -/
theorem spade_mem (M : HalfSpinModel) (hM : M.MatchesGamma) (h : t ^ 2 + octNormSq m = 1)
    (p : Fin H.m × Fin H.j) : M.act (realVec t m) (cvec H t m p) = 0 := by
  -- the real-part lemma
  have kill : ∀ f : Fin 16 → ℝ,
      (∀ z' : Octonion × Octonion, Tq (qU t m) (qB t m) z' = 0 → dot16 f (pairCoord z') = 0) →
      M.act (realVec t m) (fun k => (f k : ℂ)) = 0 := by
    intro f hf
    set A : Octonion × Octonion := toOctPair (pairOf f)
    have hA : pairCoord A = f := pc_pairOf f
    have ho := orth_gamma t m h A (by rw [hA]; exact hf)
    have := hM t m A
    rw [hA] at this ho
    rw [this]
    funext k
    have hk := congrFun ho k
    simp only [Pi.add_apply, Pi.zero_apply] at hk
    simp only [hA] at *
    rw [hk]; simp
  have hsum : ∀ z' : Octonion × Octonion, Tq (qU t m) (qB t m) z' = 0 →
      ∑ k, (pairCoord z' k : ℂ) * cvec H t m p k = 0 := by
    intro z' hz
    have h0 := (betaD_eq_zero_iff H (qU_qB_ne t m) (show ChartSpace from z')).mpr hz
    have := betaD_apply H t m (show ChartSpace from z') p
    rw [h0] at this
    exact this.symm
  have hre := kill (fun k => (cvec H t m p k).re) (by
    intro z' hz
    have := congrArg Complex.re (hsum z' hz)
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at this
    simp only [dot16]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have him := kill (fun k => (cvec H t m p k).im) (by
    intro z' hz
    have := congrArg Complex.im (hsum z' hz)
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im] at this
    simp only [dot16]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have hdec : cvec H t m p = (fun k => ((cvec H t m p k).re : ℂ)) +
      Complex.I • (fun k => ((cvec H t m p k).im : ℂ)) := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]; exact (Complex.re_add_im _).symm
  rw [hdec, map_add, map_smul, hre, him, smul_zero, add_zero]

/-! ### Dimension counts -/

/-- `ℝ`-independent real vectors stay `ℂ`-independent: the complex span of real vectors has
complex dimension at least the real dimension of their real span. -/
theorem real_span_bound {P : Type*} (r : P → Fin 16 → ℝ) :
    finrank ℝ (Submodule.span ℝ (Set.range r)) ≤
      finrank ℂ (Submodule.span ℂ (Set.range (fun p k => (r p k : ℂ)))) := by
  set S := Submodule.span ℂ (Set.range (fun p k => (r p k : ℂ)))
  let B := Module.finBasis ℝ (Submodule.span ℝ (Set.range r))
  let v : Fin (finrank ℝ (Submodule.span ℝ (Set.range r))) → Fin 16 → ℝ := fun i => (B i : _)
  have hv : LinearIndependent ℝ v :=
    B.linearIndependent.map' (Submodule.span ℝ (Set.range r)).subtype (Submodule.ker_subtype _)
  have hv' : LinearIndependent ℂ (fun i => algebraMap ℝ ℂ ∘ v i) :=
    linearIndependent_algebraMap_comp_iff.mpr hv
  have hmem : ∀ x ∈ Submodule.span ℝ (Set.range r), (fun k => (x k : ℂ)) ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact Submodule.subset_span ⟨p, rfl⟩
    | zero => convert S.zero_mem using 1
    | add x y _ _ hx hy =>
      convert S.add_mem hx hy using 1; funext k; simp
    | smul a x _ hx =>
      have := S.smul_mem (a : ℂ) hx
      convert this using 1
      funext k; simp
  have hle : Submodule.span ℂ (Set.range (fun i => algebraMap ℝ ℂ ∘ v i)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem _ (B i).2
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hv', Fintype.card_fin] at this
  exact this

/-- (♠), dimension, complex case. -/
theorem spade_dim :
    4 ≤ finrank ℂ (Submodule.span ℂ (Set.range (cvec H t m))) := by
  let A : Matrix (Fin H.m × Fin H.j) (Fin 16) ℂ := Matrix.of (cvec H t m)
  let E := A.mulVecLin
  have hPhi : ∀ w, Phi H t m w = E.restrictScalars ℝ (fun k => (pc w k : ℂ)) := by
    intro w; funext p
    change (H.β (qU t m) (qB t m) * H.D w) p.1 p.2 = _
    rw [betaD_apply]
    simp only [LinearMap.restrictScalars_apply, E, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, A, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hle : LinearMap.range (Phi H t m) ≤ (LinearMap.range E).restrictScalars ℝ := by
    rintro _ ⟨w, rfl⟩
    rw [hPhi]; exact ⟨_, rfl⟩
  have h1 := Submodule.finrank_mono hle
  rw [finrank_range_Phi] at h1
  have h2 : finrank ℝ ((LinearMap.range E).restrictScalars ℝ) =
      2 * finrank ℂ (LinearMap.range E) := finrank_real_of_complex _
  have h3 : finrank ℂ (LinearMap.range E) =
      finrank ℂ (Submodule.span ℂ (Set.range (cvec H t m))) :=
    Matrix.rank_eq_finrank_span_row A
  omega

theorem cvec_im_zero (hr : H.IsReal) (p : Fin H.m × Fin H.j) (k : Fin 16) :
    (cvec H t m p k).im = 0 := by
  simp only [cvec, Matrix.mul_apply, Complex.im_sum, Complex.mul_im, hr.1, hr.2, mul_zero,
    zero_mul, add_zero, Finset.sum_const_zero]

/-- (♠), dimension, real case. -/
theorem spade_dim_real (hr : H.IsReal) :
    8 ≤ finrank ℂ (Submodule.span ℂ (Set.range (cvec H t m))) := by
  let rr : Fin H.m × Fin H.j → Fin 16 → ℝ := fun p k => (cvec H t m p k).re
  have hc : (fun p k => (rr p k : ℂ)) = cvec H t m := by
    funext p k
    apply Complex.ext
    · simp [rr]
    · simp [rr, cvec_im_zero H t m hr p k]
  let Ar : Matrix (Fin H.m × Fin H.j) (Fin 16) ℝ := Matrix.of rr
  let G : ChartSpace →ₗ[ℝ] (Fin H.m × Fin H.j → ℝ) := Ar.mulVecLin.comp pcL
  have hG : ∀ w, Phi H t m w = fun p => ((G w p : ℝ) : ℂ) := by
    intro w; funext p
    change (H.β (qU t m) (qB t m) * H.D w) p.1 p.2 = _
    rw [betaD_apply]
    simp only [G, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Ar,
      Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    congr 1
    rw [← congrFun (congrFun hc p) k]
  have hker : LinearMap.ker G = LinearMap.ker (Phi H t m) := by
    ext w
    simp only [LinearMap.mem_ker]
    rw [hG]
    constructor
    · intro h0; funext p; simp [h0]
    · intro h0; funext p
      have := congrFun h0 p
      simpa using this
  have hG8 : finrank ℝ (LinearMap.range G) = 8 := by
    have h := LinearMap.finrank_range_add_finrank_ker G
    have h' := LinearMap.finrank_range_add_finrank_ker (Phi H t m)
    rw [hker] at h
    rw [finrank_range_Phi] at h'
    omega
  have hle : LinearMap.range G ≤ LinearMap.range Ar.mulVecLin := by
    rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩
  have h1 := Submodule.finrank_mono hle
  have h2 : finrank ℝ (LinearMap.range Ar.mulVecLin) =
      finrank ℝ (Submodule.span ℝ (Set.range rr)) := Matrix.rank_eq_finrank_span_row Ar
  have h3 := real_span_bound rr
  rw [hc] at h3
  have h4 : 8 ≤ finrank ℝ (Submodule.span ℝ (Set.range rr)) := by omega
  exact h4.trans h3

end FiniteMemory.Twelve.RowsSpade
