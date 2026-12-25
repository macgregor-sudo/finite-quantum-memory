module

public import FiniteMemory.Twelve.DualFactors
public import FiniteMemory.Twelve.AtomChart
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Matrix.Normed

/-!
Step 3 of the proof of Theorem 6.9 (Hessian): from a regular point of a factored lift, the data
`HessianData` (the derivative `D = dZ · L` with `L Lᴴ = C(p)`, for instance `L = C(p)^{1/2}`,
and the blocks `β_q`), with identity (6.7), `‖β_q^{1/2} D w‖² = |T_q w|² / (|u|² + b²)`. The
identity is obtained as a limit of second difference quotients along rays `t ↦ t w` at the base
atom `E₁₁`, which only needs `Z` differentiable at the origin.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.HessianAux

open FiniteMemory.Twelve
open Matrix
open scoped Matrix ComplexOrder

theorem graph_eq {a c : ℕ} (Z : Matrix (Fin c) (Fin a) ℂ) (C : Matrix (Fin a) (Fin a) ℂ) :
    graphMatrix Z C = fromRows (1 : Matrix (Fin a) (Fin a) ℂ) Z * C *
      (fromRows (1 : Matrix (Fin a) (Fin a) ℂ) Z)ᴴ := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul, fromRows_mul_fromCols]
  simp [graphMatrix]

theorem mul_fromRows_one {p a c : Type*} [Fintype a] [Fintype c] [DecidableEq a]
    (R : Matrix p (a ⊕ c) ℂ) (Z : Matrix c a ℂ) :
    R * fromRows (1 : Matrix a a ℂ) Z = R.toCols₁ + R.toCols₂ * Z := by
  conv_lhs => rw [← fromCols_toCols R]
  rw [fromCols_mul_fromRows, Matrix.mul_one]

theorem toBlocks₂₂_conjTranspose_mul {p a c : Type*} [Fintype p]
    (R : Matrix p (a ⊕ c) ℂ) : (Rᴴ * R).toBlocks₂₂ = R.toCols₂ᴴ * R.toCols₂ := by
  ext i i'
  simp [toBlocks₂₂, toCols₂, Matrix.mul_apply]

theorem trace_transport {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Fin k ≃ ι)
    (B U : Matrix (Fin k) (Fin k) ℂ) (G : Matrix ι ι ℂ) :
    (B * (U * G.submatrix e e * Uᴴ)).trace = ((Uᴴ * B * U).submatrix e.symm e.symm * G).trace := by
  have h1 : (B * (U * G.submatrix e e * Uᴴ)).trace = (Uᴴ * B * U * G.submatrix e e).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  rw [h1]
  have h2 : Uᴴ * B * U = ((Uᴴ * B * U).submatrix e.symm e.symm).submatrix e e := by
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  generalize (Uᴴ * B * U).submatrix e.symm e.symm = M at h2 ⊢
  rw [h2, submatrix_mul_equiv _ _ e e e]
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp e (fun i => (M * G) i i)

theorem trace_cyclic_gram {p ι a : Type*} [Fintype p] [Fintype ι] [Fintype a]
    (R : Matrix p ι ℂ) (K : Matrix ι a ℂ) (C : Matrix a a ℂ) :
    (Rᴴ * R * (K * C * Kᴴ)).trace = ((R * K) * C * (R * K)ᴴ).trace := by
  rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- If `C` is positive definite and `Re tr(Y C Yᴴ) = 0` then `Y = 0`. -/
theorem eq_zero_of_trace {p a : Type*} [Fintype p] [Fintype a] [DecidableEq p]
    {C : Matrix a a ℂ} (hC : C.PosDef) {Y : Matrix p a ℂ}
    (h : ((Y * C * Yᴴ).trace).re = 0) : Y = 0 := by
  have hpsd : (Y * C * Yᴴ).PosSemidef := hC.posSemidef.mul_mul_conjTranspose_same Y
  have htr : (Y * C * Yᴴ).trace = 0 := by
    have hnn := hpsd.trace_nonneg
    apply Complex.ext
    · simpa using h
    · simpa using ((Complex.nonneg_iff.mp hnn).2).symm
  have h0 := hpsd.trace_eq_zero_iff.mp htr
  have hcol : ∀ v : p → ℂ, Yᴴ *ᵥ v = 0 := by
    intro v
    by_contra hne
    have hpos := hC.dotProduct_mulVec_pos hne
    have : star (Yᴴ *ᵥ v) ⬝ᵥ C *ᵥ (Yᴴ *ᵥ v) = star v ⬝ᵥ (Y * C * Yᴴ) *ᵥ v := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
        mulVec_mulVec]
    rw [this, h0, zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  have hYh : Yᴴ = 0 := by
    ext i l
    have := congrFun (hcol (Pi.single l 1)) i
    simpa [mulVec_single] using this
  simpa using congrArg conjTranspose hYh

open Filter Topology

theorem rescale_trace {pp a c : Type*} [Fintype pp] [Fintype a] [Fintype c]
    (R2 : Matrix pp c ℂ) (Y : Matrix c a ℂ) (C : Matrix a a ℂ) (s : ℝ) :
    ((R2 * (s • Y)) * C * (R2 * (s • Y))ᴴ).trace.re =
      s ^ 2 * ((R2 * Y) * C * (R2 * Y)ᴴ).trace.re := by
  rw [Matrix.mul_smul, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, trace_smul, Complex.smul_re, sq, smul_eq_mul]

theorem continuous_quad {pp a c : Type*} [Fintype pp] [Fintype a] [Fintype c]
    (R2 : Matrix pp c ℂ) :
    Continuous fun x : Matrix c a ℂ × Matrix a a ℂ =>
      ((R2 * x.1) * x.2 * (R2 * x.1)ᴴ).trace.re := by
  have h1 : Continuous fun x : Matrix c a ℂ × Matrix a a ℂ => R2 * x.1 :=
    continuous_const.matrix_mul continuous_fst
  exact Complex.continuous_re.comp
    (((h1.matrix_mul continuous_snd).matrix_mul h1.matrix_conjTranspose).matrix_trace)

theorem entry_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c : Type*} [Fintype a] [Fintype c]
    (Z : E → Matrix c a ℂ) (A : E →L[ℝ] Matrix c a ℂ) (hZ : HasFDerivAt Z A 0) (i : c) (l : a) :
    HasFDerivAt (fun z => Z z i l)
      (((ContinuousLinearMap.proj l : (a → ℂ) →L[ℝ] ℂ).comp
        (ContinuousLinearMap.proj i : (c → a → ℂ) →L[ℝ] (a → ℂ))).comp A) 0 := by
  set g : Matrix c a ℂ →L[ℝ] ℂ := (ContinuousLinearMap.proj l : (a → ℂ) →L[ℝ] ℂ).comp
    (ContinuousLinearMap.proj i : (c → a → ℂ) →L[ℝ] (a → ℂ))
  exact .of_isLittleOTVS (g.isBigOTVS_comp.trans_isLittleOTVS hZ.isLittleOTVS)

/-- Comparison of second-order terms: if `Re tr((R₂ Z) C (R₂ Z)ᴴ) = Q/ρ` near `0`, with `Z(0) = 0`
differentiable at `0`, `C` continuous at `0`, `Q` quadratically homogeneous and `ρ → 1` along
rays, then the quadratic form of the derivative is `Q`. -/
theorem quad_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {pp a c : Type*} [Fintype pp] [Fintype a] [Fintype c]
    (Z : E → Matrix c a ℂ) (C : E → Matrix a a ℂ) (A : E →L[ℝ] Matrix c a ℂ)
    (hZ : HasFDerivAt Z A 0) (hZ0 : Z 0 = 0) (hC : ContinuousAt C 0) (R2 : Matrix pp c ℂ)
    (Q ρ : E → ℝ) (hQ : ∀ (t : ℝ) w, Q (t • w) = t ^ 2 * Q w)
    (hρ : ∀ w, Tendsto (fun t : ℝ => ρ (t • w)) (𝓝 0) (𝓝 1))
    (h : ∀ᶠ z in 𝓝 (0 : E), ((R2 * Z z) * C z * (R2 * Z z)ᴴ).trace.re = Q z / ρ z) (w : E) :
    ((R2 * A w) * C 0 * (R2 * A w)ᴴ).trace.re = Q w := by
  have hline : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => t • w := by fun_prop
    exact hc.tendsto' 0 0 (zero_smul ℝ w)
  -- the slope of `Z` along the ray, entry by entry
  have hl : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) w
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • Z (t • w)) (𝓝[≠] 0) (𝓝 (A w)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun l => ?_
    have hd : HasFDerivAt (fun z => Z z i l)
        (((ContinuousLinearMap.proj l : (a → ℂ) →L[ℝ] ℂ).comp
          (ContinuousLinearMap.proj i : (c → a → ℂ) →L[ℝ] (a → ℂ))).comp A) ((0 : ℝ) • w) := by
      simpa using entry_hasFDerivAt Z A hZ i l
    have hder := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hd hl
    have := HasDerivAt.tendsto_slope_zero hder
    simp only [Function.comp_def, zero_add, zero_smul, hZ0, Matrix.zero_apply, sub_zero] at this
    exact this
  have hCl : Tendsto (fun t : ℝ => C (t • w)) (𝓝[≠] 0) (𝓝 (C 0)) := by
    have : Tendsto (fun t : ℝ => C (t • w)) (𝓝 0) (𝓝 (C 0)) := hC.tendsto.comp hline
    exact this.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun t : ℝ => ((R2 * (t⁻¹ • Z (t • w))) * C (t • w) *
      (R2 * (t⁻¹ • Z (t • w)))ᴴ).trace.re) (𝓝[≠] 0)
      (𝓝 (((R2 * A w) * C 0 * (R2 * A w)ᴴ).trace.re)) := by
    have hpair : Tendsto (fun t : ℝ => (t⁻¹ • Z (t • w), C (t • w))) (𝓝[≠] 0) (𝓝 (A w, C 0)) :=
      hslope.prodMk_nhds hCl
    have h2 := ((continuous_quad (a := a) R2).tendsto (A w, C 0)).comp hpair
    simp only [Function.comp_def] at h2
    exact h2
  have hlim2 : Tendsto (fun t : ℝ => Q w / ρ (t • w)) (𝓝[≠] 0) (𝓝 (Q w)) := by
    have hr : Tendsto (fun t : ℝ => ρ (t • w)) (𝓝[≠] 0) (𝓝 1) :=
      (hρ w).mono_left nhdsWithin_le_nhds
    have := Filter.Tendsto.div (tendsto_const_nhds (x := Q w) (f := 𝓝[≠] (0 : ℝ))) hr one_ne_zero
    rw [div_one] at this
    exact this
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((R2 * (t⁻¹ • Z (t • w))) * C (t • w) *
      (R2 * (t⁻¹ • Z (t • w)))ᴴ).trace.re = Q w / ρ (t • w) := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((R2 * Z (t • w)) * C (t • w) * (R2 * Z (t • w))ᴴ).trace.re =
        Q (t • w) / ρ (t • w) := (hline.eventually h).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with t ht htne
    rw [rescale_trace, ht, hQ]
    have htne' : t ≠ 0 := htne
    field_simp
  exact tendsto_nhds_unique (hlim1.congr' hev) hlim2

open AlbertSequential

/-- The chart denominator `ρ(z) = 1 + |x|² + |y|²`. -/
def rho (z : ChartSpace) : ℝ := 1 + octNormSq (toOct z.1) + octNormSq (toOct z.2)

theorem rho_smul (t : ℝ) (w : ChartSpace) :
    rho (t • w) = 1 + t ^ 2 * (octNormSq (toOct w.1) + octNormSq (toOct w.2)) := by
  have h1 : toOct (t • w).1 = t • toOct w.1 := rfl
  have h2 : toOct (t • w).2 = t • toOct w.2 := rfl
  rw [rho, h1, h2, AlbertSequential.octNormSq_smul, AlbertSequential.octNormSq_smul]
  ring

theorem rho_tendsto (w : ChartSpace) :
    Tendsto (fun t : ℝ => rho (t • w)) (𝓝 0) (𝓝 1) := by
  have hc : Continuous fun t : ℝ =>
      1 + t ^ 2 * (octNormSq (toOct w.1) + octNormSq (toOct w.2)) := by fun_prop
  have := hc.tendsto 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero] at this
  exact this.congr fun t => (rho_smul t w).symm

/-- The block `M_q = (Uᴴ B_q U)` reindexed along `e`. -/
def blockM {k : ℕ} {F : FactoredLift k} (R : RegularPoint F) (q : AlbertSequential.Albert) :
    Matrix (Fin R.j ⊕ Fin R.m) (Fin R.j ⊕ Fin R.m) ℂ :=
  (R.Uᴴ * F.dual q * R.U).submatrix R.e.symm R.e.symm

theorem blockM_psd {k : ℕ} {F : FactoredLift k} (R : RegularPoint F) {q : AlbertSequential.Albert}
    (hq : AlbertSequential.IsAtom q) : (blockM R q).PosSemidef := by
  have h := (F.dual_psd q hq).conjTranspose_mul_mul_same R.U
  exact h.submatrix R.e.symm

/-- Second-order identity at the base atom, for a factorization `M_q = Rᴴ R`. -/
theorem block_identity {k : ℕ} {F : FactoredLift k} (R : RegularPoint F) {u : Octonion} {b : ℝ}
    (h : u ≠ 0 ∨ b ≠ 0) :
    ∃ R2 : Matrix (Fin R.j ⊕ Fin R.m) (Fin R.m) ℂ, (blockM R (orthAtom u b)).toBlocks₂₂ = R2ᴴ * R2 ∧
      ∀ w, ((R2 * R.D w) * R.C 0 * (R2 * R.D w)ᴴ).trace.re =
        octNormSq (Tq u b (toOctPair w)) / (octNormSq u + b ^ 2) := by
  have hq := orthAtom_isAtom h
  obtain ⟨Rm, hRm⟩ := FactorsAux.psd_factor (blockM_psd R hq)
  set N := octNormSq u + b ^ 2
  set Q : ChartSpace → ℝ := fun z => octNormSq (Tq u b (toOctPair z)) / N
  -- the trace product along the section, in terms of `Rm`
  have hsec : ∀ᶠ z in 𝓝 (0 : ChartSpace),
      ((Rm.toCols₁ + Rm.toCols₂ * R.Z z) * R.C z * (Rm.toCols₁ + Rm.toCols₂ * R.Z z)ᴴ).trace.re =
        Q z / rho z := by
    filter_upwards [R.section_mem] with z ⟨X, hX, hproj⟩
    have hp := F.dual_pairing _ hq X
    rw [hproj, pairing_orthAtom_atomChart, hX, trace_transport] at hp
    change ((blockM R (orthAtom u b)) * graphMatrix (R.Z z) (R.C z)).trace.re = _ at hp
    rw [hRm, graph_eq, trace_cyclic_gram, mul_fromRows_one] at hp
    rw [hp, div_div]
    rfl
  -- at the base atom the trace product vanishes, so the `P`-columns of `Rm` vanish
  have h0 : Rm.toCols₁ = 0 := by
    have := hsec.self_of_nhds
    rw [R.Z_zero, Matrix.mul_zero, add_zero] at this
    refine eq_zero_of_trace R.C_posDef ?_
    rw [this]
    have hz : Tq u b (toOctPair 0) = 0 := tq_zero u b
    have h00 : octNormSq (0 : Octonion) = 0 := (octNormSq_eq_zero 0).mpr rfl
    simp only [Q, hz, h00, zero_div]
  refine ⟨Rm.toCols₂, by rw [hRm, toBlocks₂₂_conjTranspose_mul], fun w => ?_⟩
  have hsec' : ∀ᶠ z in 𝓝 (0 : ChartSpace),
      ((Rm.toCols₂ * R.Z z) * R.C z * (Rm.toCols₂ * R.Z z)ᴴ).trace.re = Q z / rho z := by
    filter_upwards [hsec] with z hz
    rwa [h0, zero_add] at hz
  have hQ : ∀ (t : ℝ) w, Q (t • w) = t ^ 2 * Q w := by
    intro t w
    simp only [Q, toOctPair] at *
    have := tq_smul u b t w
    simp only [toOctPair] at this
    rw [this, AlbertSequential.octNormSq_smul, mul_div_assoc]
  exact quad_limit R.Z R.C R.D R.Z_deriv R.Z_zero R.C_cont Rm.toCols₂ Q rho hQ rho_tendsto hsec' w

/-- The Hessian data built from a regular point and any `L` with `L Lᴴ = C(0)`. -/
def hessianData {k : ℕ} {F : FactoredLift k} (R : RegularPoint F)
    (L : Matrix (Fin R.j) (Fin R.j) ℂ) (hL : L * Lᴴ = R.C 0) : HessianData where
  j := R.j
  m := R.m
  one_le_j := R.one_le_j
  D := { toFun := fun w => R.D w * L
         map_add' := fun x y => by simp [Matrix.add_mul]
         map_smul' := fun r x => by simp [Matrix.smul_mul] }
  β := fun u b => by
    classical
    exact if u ≠ 0 ∨ b ≠ 0 then (blockM R (orthAtom u b)).toBlocks₂₂ else 0
  β_psd := fun u b => by
    classical
    split_ifs with h
    · exact (blockM_psd R (orthAtom_isAtom h)).submatrix Sum.inr
    · exact PosSemidef.zero
  identity := by
    intro u b h w
    obtain ⟨R2, hb, hw⟩ := block_identity R h
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    simp only [h, ↓reduceIte]
    rw [hb, ← hw w, ← hL]
    have : R2ᴴ * R2 * (R.D w * L) * (R.D w * L)ᴴ = R2ᴴ * R2 * (R.D w * (L * Lᴴ) * (R.D w)ᴴ) := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [this, trace_cyclic_gram]

theorem hessianData_j {k : ℕ} {F : FactoredLift k} (R : RegularPoint F)
    (L : Matrix (Fin R.j) (Fin R.j) ℂ) (hL : L * Lᴴ = R.C 0) :
    (hessianData R L hL).j = R.j ∧ (hessianData R L hL).j + (hessianData R L hL).m = k := by
  refine ⟨rfl, ?_⟩
  have := Fintype.card_congr R.e
  simp only [Fintype.card_fin, Fintype.card_sum] at this
  exact this.symm

/-! ### Real entries -/

theorem im_mul_eq_zero {p q r : Type*} [Fintype q] {A : Matrix p q ℂ} {B : Matrix q r ℂ}
    (hA : ∀ i j, (A i j).im = 0) (hB : ∀ i j, (B i j).im = 0) :
    ∀ i j, ((A * B) i j).im = 0 := by
  intro i j
  rw [Matrix.mul_apply, Complex.im_sum]
  exact Finset.sum_eq_zero fun l _ => by rw [Complex.mul_im, hA, hB]; ring

theorem im_conjTranspose_eq_zero {p q : Type*} {A : Matrix p q ℂ}
    (hA : ∀ i j, (A i j).im = 0) : ∀ i j, (Aᴴ i j).im = 0 := by
  intro i j
  simp [conjTranspose_apply, hA j i]

/-- The derivative of a map with real entries has real entries. -/
theorem deriv_im_eq_zero {k : ℕ} {F : FactoredLift k} (R : RegularPoint F)
    (hZ : ∀ z i j, (R.Z z i j).im = 0) (w : ChartSpace) : ∀ i j, (R.D w i j).im = 0 := by
  intro i l
  have hd := entry_hasFDerivAt R.Z R.D R.Z_deriv i l
  have hi := Complex.imCLM.hasFDerivAt.comp (0 : ChartSpace) hd
  have hfun : (Complex.imCLM ∘ fun z => R.Z z i l) = fun _ => (0 : ℝ) := by
    funext z
    simp [hZ z i l]
  rw [hfun] at hi
  have hu := hi.unique (hasFDerivAt_const (0 : ℝ) (0 : ChartSpace))
  have := congrArg (fun T => T w) hu
  simp at this
  exact this

end FiniteMemory.Twelve.HessianAux

namespace FiniteMemory.Twelve

open Matrix HessianAux
open scoped ComplexOrder

/-- Step 3 (complex case). -/
theorem hessianStatement : HessianStatement := by
  intro k F R
  obtain ⟨B, hB⟩ := FactorsAux.psd_factor R.C_posDef.posSemidef
  refine ⟨hessianData R Bᴴ (by rw [conjTranspose_conjTranspose, hB]), hessianData_j R _ _⟩

/-- Step 3 (real case): for a real lift and a real section, the data are real. -/
theorem realHessianStatement : RealHessianStatement := by
  intro k F R hF hR
  obtain ⟨hU, hZ, hC⟩ := hR
  set Cr : Matrix (Fin R.j) (Fin R.j) ℝ := (R.C 0).map Complex.re
  have hCr : ofRealM Cr = R.C 0 := by
    ext i j
    apply Complex.ext
    · simp [ofRealM, Cr]
    · simp [ofRealM, Cr, hC 0 i j]
  have hpsd : Cr.PosSemidef := posSemidef_of_ofRealM (by rw [hCr]; exact R.C_posDef.posSemidef)
  obtain ⟨Br, hBr⟩ := FactorsAux.psd_factor hpsd
  have hL : ofRealM Brᴴ * (ofRealM Brᴴ)ᴴ = R.C 0 := by
    rw [ofRealM_conjTranspose, ← hCr, hBr, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose]
    exact (Matrix.map_mul (f := Complex.ofRealHom)).symm
  refine ⟨hessianData R (ofRealM Brᴴ) hL, ⟨?_, ?_⟩, hessianData_j R _ hL⟩
  · intro w
    exact im_mul_eq_zero (deriv_im_eq_zero R hZ w) (fun i j => Complex.ofReal_im _)
  · intro u b i j
    classical
    show ((ite _ _ _ : Matrix (Fin R.m) (Fin R.m) ℂ) i j).im = 0
    split_ifs with h
    · exact im_mul_eq_zero (im_mul_eq_zero (im_conjTranspose_eq_zero hU)
        (hF.2 _ (orthAtom_isAtom h))) hU _ _
    · exact Complex.zero_im

end FiniteMemory.Twelve
