module

public import FiniteMemory.Tools.ProperConeGeometry
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
public import Mathlib.LinearAlgebra.Eigenspace.Zero

@[expose] public section
noncomputable section

open scoped BigOperators Matrix
open Set Metric Filter Topology

namespace ProperCone

open FiniteMemory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : ProperCone ℝ E)

/-- Normalize the positive map `T + 1` on a compact affine base and apply
Brouwer. The shift permits a genuine zero eigenvalue in dimension one. -/
theorem exists_interior_eigenvector [Nontrivial E] (hpt : ConePointed C) (hint : (interior (C : Set E)).Nonempty)
    (T : Module.End ℝ E) (hT : MapsTo T C C) (hirr : ConeIrreducible C T)
    (f : StrongDual ℝ E) (hf : ∀ x ∈ C, 0 ≤ f x) (hfp : ∀ x ∈ C, x ≠ 0 → 0 < f x) :
    ∃ (x : E) (r : ℝ), x ∈ interior (C : Set E) ∧ f x = 1 ∧ 0 ≤ r ∧ T x = r • x := by
  let B := {x : E | x ∈ C ∧ f x = 1}
  obtain ⟨u, hu⟩ := hint
  have huC : u ∈ C := interior_subset hu
  have hu0 : u ≠ 0 := by
    intro hz
    exact C.zero_notMem_interior hpt (hz ▸ hu)
  have hfu := hfp u huC hu0
  have hB : IsCompact B := C.isCompact_base f hfp ⟨u, huC, hu0⟩
  have hne : B.Nonempty := by
    refine ⟨(f u)⁻¹ • u, C.smul_mem huC (inv_nonneg.mpr hfu.le), ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hfu.ne']
  have hconv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    refine ⟨C.add_mem (C.smul_mem hx.1 ha) (C.smul_mem hy.1 hb), ?_⟩
    simp only [map_add, map_smul, hx.2, hy.2, smul_eq_mul, mul_one, hab]
  let Φ (x : E) := (1 + f (T x))⁻¹ • (T x + x)
  have hden {x : E} (hx : x ∈ B) : 0 < 1 + f (T x) := by linarith only [hf _ (hT hx.1)]
  have hc : ContinuousOn Φ B := by
    unfold Φ
    have hc₁ : Continuous (fun x : E => 1 + f (T x)) :=
      continuous_const.add (f.continuous.comp T.continuous_of_finiteDimensional)
    exact (hc₁.continuousOn.inv₀ (fun _ hx => (hden hx).ne')).smul
      (T.continuous_of_finiteDimensional.add continuous_id).continuousOn
  have hΦ : MapsTo Φ B B := by
    intro x hx
    refine ⟨C.smul_mem (C.add_mem (hT hx.1) hx.1) (inv_nonneg.mpr (hden hx).le), ?_⟩
    change f ((1 + f (T x))⁻¹ • (T x + x)) = 1
    rw [map_smul, smul_eq_mul, map_add, hx.2, add_comm (f (T x)) 1, inv_mul_cancel₀ (hden hx).ne']
  obtain ⟨x, hx, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn hB hconv hne hc hΦ
  let r := f (T x)
  have hr : 0 ≤ r := hf _ (hT hx.1)
  have hzero : x ≠ 0 := by
    intro hz
    have h := hx.2
    rw [hz, map_zero] at h
    exact zero_ne_one h
  have he : T x = r • x := by
    have h : T x + x = (1+r) • x := calc
      _ = (1+r) • Φ x := by
        change _ = (1+r) • (1+r)⁻¹ • (T x + x)
        rw [smul_smul, mul_inv_cancel₀ (hden hx).ne', one_smul]
      _ = _ := congrArg ((1+r) • ·) hfix
    rw [add_smul, one_smul, add_comm x] at h
    exact add_right_cancel h
  exact ⟨x, r, C.eigenvector_interior hpt ⟨u, hu⟩ T hT hirr hx.1 hzero hr he, hx.2, hr, he⟩

/-- Every cone element is controlled in norm by its strictly positive base
functional, with one uniform constant. -/
theorem exists_cone_norm_le {f : StrongDual ℝ E} (hfp : ∀ y ∈ C, y ≠ 0 → 0 < f y)
    (hC₀ : ∃ x ∈ C, x ≠ 0) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ C, ‖y‖ ≤ B*f y := by
  obtain ⟨b, hb⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp (C.isCompact_base f hfp hC₀).isBounded
  refine ⟨max b 0, le_max_right _ _, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · simp [hy0]
  have hfy := hfp y hy hy0
  have h : (f y)⁻¹ • y ∈ {x : E | x ∈ C ∧ f x = 1} := by
    refine ⟨C.smul_mem hy (inv_nonneg.mpr hfy.le), ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hfy.ne']
  have hh := hb h
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfy.le), ← div_eq_inv_mul] at hh
  exact ((div_le_iff₀ hfy).mp hh).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfy.le)

omit [FiniteDimensional ℝ E] in
private theorem interior_ball_plus_minus {x : E} (hx : x ∈ interior (C : Set E)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : E, ‖y‖ ≤ ε → x+y ∈ C ∧ x-y ∈ C := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨δ/2, by positivity, fun y hy => ⟨hb ?_, hb ?_⟩⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    linarith only [hδ, hy]
  · have he : x-y-x = -y := by abel
    rw [mem_ball, dist_eq_norm, he, norm_neg]
    linarith only [hδ, hy]

/-- A positive operator with an interior eigenvector of eigenvalue `r ≥ 0`
has powers bounded by a fixed constant times `r^n`. -/
theorem powers_bound_from_interior_eigenvector (T : Module.End ℝ E) (hT : MapsTo T C C)
    (f : StrongDual ℝ E) (hf : ∀ y ∈ C, 0 ≤ f y) (hfp : ∀ y ∈ C, y ≠ 0 → 0 < f y)
    {x : E} (hx : x ∈ interior (C : Set E)) (hfx : f x = 1)
    {r : ℝ} (hr : 0 ≤ r) (he : T x = r • x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n y, ‖(T^n) y‖ ≤ B*r^n*‖y‖ := by
  have hx0 : x ≠ 0 := by intro h; rw [h, map_zero] at hfx; exact zero_ne_one hfx
  obtain ⟨b, hb, hnorm⟩ := C.exists_cone_norm_le hfp ⟨x, interior_subset hx, hx0⟩
  obtain ⟨ε, hε, hεB⟩ := C.interior_ball_plus_minus hx
  let B := (2*b+‖x‖)/ε
  have hB : 0 ≤ B := div_nonneg (add_nonneg (mul_nonneg (by norm_num) hb) (norm_nonneg _)) hε.le
  have hpow_mem (n : ℕ) : MapsTo (T^n : Module.End ℝ E) C C := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro y hy
      rw [pow_succ', mul_apply_eq_comp]
      exact hT (ih hy)
  have hxpow (n : ℕ) : (T^n) x = r^n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]
  refine ⟨B, hB, fun n y => ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  have hyN := norm_pos_iff.mpr hy
  let t := ε / ‖y‖
  have ht : 0 < t := div_pos hε hyN
  have hty : ‖t • y‖ ≤ ε := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact (div_mul_cancel₀ ε hyN.ne').le
  obtain ⟨hplus, hminus⟩ := hεB (t • y) hty
  let A := (T^n) y
  have hPos : r^n • x + t • A ∈ C := by
    have h := hpow_mem n hplus
    rwa [map_add, map_smul, hxpow] at h
  have hNeg : r^n • x - t • A ∈ C := by
    have h := hpow_mem n hminus
    rwa [map_sub, map_smul, hxpow] at h
  have ht₁ : f (r^n • x + t • A) ≤ 2*r^n := by
    have h := hf _ hNeg
    simp only [map_sub, map_smul, hfx, smul_eq_mul, mul_one] at h
    simp only [map_add, map_smul, hfx, smul_eq_mul, mul_one]
    linarith only [h]
  have ht₂ : ‖r^n • x + t • A‖ ≤ b*(2*r^n) :=
    (hnorm _ hPos).trans (mul_le_mul_of_nonneg_left ht₁ hb)
  have hh : t*‖A‖ ≤ (2*b+‖x‖)*r^n := by
    have h := norm_sub_le (r^n • x + t • A) (r^n • x)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
      norm_smul, Real.norm_of_nonneg (pow_nonneg hr _)] at h
    linarith only [h, ht₂]
  change ‖A‖ ≤ B*r^n*‖y‖
  change (ε / ‖y‖) * ‖A‖ ≤ (2*b+‖x‖)*r^n at hh
  have hY := (div_le_iff₀ hyN).mp (show (ε*‖A‖)/‖y‖ ≤ (2*b+‖x‖)*r^n by
    simpa only [div_mul_eq_mul_div] using hh)
  have hX : ‖A‖ * ε ≤ (2*b+‖x‖)*r^n*‖y‖ := by rwa [mul_comm ‖A‖ ε]
  apply (le_div_iff₀ hε).mpr at hX
  simpa only [B, div_mul_eq_mul_div] using hX

/-- Irreducibility leaves only one real eigendirection at an interior
positive eigenvector. A second direction would give a boundary eigenvector. -/
theorem exists_smul_of_eigenvector [Nontrivial E]
    (hpt : ConePointed C) (hint : (interior (C : Set E)).Nonempty)
    (T : Module.End ℝ E) (hT : MapsTo T C C) (hirr : ConeIrreducible C T)
    (f : StrongDual ℝ E) (hfp : ∀ z ∈ C, z ≠ 0 → 0 < f z)
    {x y : E} (hx : x ∈ interior (C : Set E)) (hfx : f x = 1)
    {r : ℝ} (hr : 0 ≤ r) (he : T x = r • x) (hy : T y = r • y) : ∃ a : ℝ, y = a • x := by
  let d := y - f y • x
  by_cases hd : d = 0
  · exact ⟨f y, sub_eq_zero.mp hd⟩
  have hdf : f d = 0 := by
    simp only [d, map_sub, map_smul, hfx, smul_eq_mul, mul_one, sub_self]
  have hde : T d = r • d := by
    simp only [d, map_sub, map_smul, hy, he, smul_sub, smul_smul]
    rw [mul_comm (f y) r]
  let line (t : ℝ) := x + t • d
  have hc : Continuous line := by unfold line; fun_prop
  have hfline (t : ℝ) : f (line t) = 1 := by simp [line, hfx, hdf]
  have hx0 : x ≠ 0 := by intro h; rw [h, map_zero] at hfx; exact zero_ne_one hfx
  let B := {z : E | z ∈ C ∧ f z = 1}
  have hB : IsCompact B := C.isCompact_base f hfp ⟨x, interior_subset hx, hx0⟩
  obtain ⟨b, hb⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hB.isBounded
  let S := line ⁻¹' B
  have hS : IsCompact S := by
    refine (isCompact_closedBall (0 : ℝ) ((b+‖x‖)/‖d‖)).of_isClosed_subset (hB.isClosed.preimage hc) ?_
    intro t ht
    have htB := hb (show line t ∈ B from ht)
    rw [mem_closedBall, dist_zero_right] at htB ⊢
    apply (le_div_iff₀ (norm_pos_iff.mpr hd)).mpr
    have h := norm_sub_le (line t) x
    rw [show line t-x = t • d by simp [line], norm_smul] at h
    linarith only [h, htB]
  have hne : S.Nonempty := by
    refine ⟨0, ?_⟩
    change line 0 ∈ B
    rw [show line 0 = x by simp [line]]
    exact ⟨interior_subset hx, hfx⟩
  obtain ⟨t₀, ht₀, hmax⟩ := hS.exists_isMaxOn hne continuous_id.continuousOn
  have htcone : line t₀ ∈ C := (show line t₀ ∈ B from ht₀).1
  have htne : line t₀ ≠ 0 := by
    intro hz
    have h := hfline t₀
    rw [hz, map_zero] at h
    exact zero_ne_one h
  have hte : T (line t₀) = r • line t₀ := by
    simp only [line, map_add, map_smul, he, hde, smul_add, smul_smul]
    rw [mul_comm t₀ r]
  have hint' := C.eigenvector_interior hpt hint T hT hirr htcone htne hr hte
  have hopen : IsOpen (line ⁻¹' interior (C : Set E)) := isOpen_interior.preimage hc
  obtain ⟨ε, hε, hBε⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hint')
  have htε : t₀ + ε/2 ∈ ball t₀ ε := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    linarith only [hε]
  have hMore : t₀+ε/2 ∈ S := ⟨interior_subset (hBε htε), hfline _⟩
  have hle := (isMaxOn_iff.mp hmax) _ hMore
  change t₀ + ε/2 ≤ t₀ at hle
  linarith only [hε, hle]

/-- At an interior eigenvector the positive normalized shifted map is power
bounded, which rules out any nonzero generalized eigenvector in a Jordan
chain of length two. -/
theorem eigenvector_of_second_order (T : Module.End ℝ E) (hT : MapsTo T C C)
    (f : StrongDual ℝ E) (hf : ∀ z ∈ C, 0 ≤ f z) (hfp : ∀ z ∈ C, z ≠ 0 → 0 < f z)
    {x : E} (hx : x ∈ interior (C : Set E)) (hfx : f x = 1)
    {r : ℝ} (hr : 0 ≤ r) (he : T x = r • x)
    (y : E) (hy : (T - r • 1) ((T - r • 1) y) = 0) : (T - r • 1) y = 0 := by
  let L : Module.End ℝ E := (1+r)⁻¹ • (T+1)
  have hc : 0 < 1+r := by linarith only [hr]
  have hL : MapsTo L C C := by
    intro z hz
    change (1+r)⁻¹ • (T z+z) ∈ C
    exact C.smul_mem (C.add_mem (hT hz) hz) (inv_nonneg.mpr hc.le)
  have hfix {z : E} (hz : T z = r • z) : L z = (1 : ℝ) • z := by
    change (1+r)⁻¹ • (T z+z) = _
    rw [hz, show r • z + z = (1+r) • z by rw [add_smul, one_smul, add_comm],
      smul_smul, inv_mul_cancel₀ hc.ne']
  obtain ⟨B, hB, hBound⟩ := C.powers_bound_from_interior_eigenvector L hL f hf hfp hx hfx zero_le_one (hfix he)
  let z := (T - r • 1) y
  have hze : T z = r • z := sub_eq_zero.mp hy
  let d := (1+r)⁻¹ • z
  have hLd : L d = d := by
    change L ((1+r)⁻¹ • z) = _
    rw [map_smul, hfix hze, one_smul]
  have hLy : L y = y+d := by
    have h : (1+r) • y + z = T y+y := by
      change (1+r) • y + (T y-r • y) = T y+y
      rw [add_smul, one_smul]
      abel
    change (1+r)⁻¹ • (T y+y) = _
    rw [← h, smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hPow (n : ℕ) : (L^n) y = y+(n : ℝ) • d := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, hLy, hLd,
        Nat.cast_succ, add_smul, one_smul]
      abel
  by_contra hz
  have hd : d ≠ 0 := smul_ne_zero (inv_ne_zero hc.ne') hz
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  obtain ⟨n, hn⟩ := exists_nat_gt ((B*‖y‖+‖y‖)/‖d‖)
  have hn' := (div_lt_iff₀ hdn).mp hn
  have hnB := hBound n y
  rw [hPow, one_pow, mul_one] at hnB
  have hh := norm_sub_le (y+(n : ℝ) • d) y
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hh
  linarith only [hh, hnB, hn']

/-- Algebraic simplicity follows from geometric uniqueness and the absence of
nontrivial generalized chains. -/
theorem rootMultiplicity_charpoly_eq_one [Nontrivial E]
    (hpt : ConePointed C) (hint : (interior (C : Set E)).Nonempty)
    (T : Module.End ℝ E) (hT : MapsTo T C C) (hirr : ConeIrreducible C T)
    (f : StrongDual ℝ E) (hf : ∀ z ∈ C, 0 ≤ f z) (hfp : ∀ z ∈ C, z ≠ 0 → 0 < f z)
    {x : E} (hx : x ∈ interior (C : Set E)) (hfx : f x = 1)
    {r : ℝ} (hr : 0 ≤ r) (he : T x = r • x) : T.charpoly.rootMultiplicity r = 1 := by
  let D : Module.End ℝ E := T - r • 1
  have hgen (n : ℕ) (z : E) (hz : (D^n) z = 0) : D z = 0 := by
    induction n generalizing z with
    | zero =>
      have h : z = 0 := hz
      rw [h, map_zero]
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp] at hz
      exact C.eigenvector_of_second_order T hT f hf hfp hx hfx hr he z (ih (D z) hz)
  have hspan : T.maxGenEigenspace r = ℝ ∙ x := by
    refine le_antisymm (fun z hz => ?_) ?_
    · obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hz
      have h := hgen n z hn
      have hz' : T z = r • z := sub_eq_zero.mp h
      obtain ⟨a, rfl⟩ := C.exists_smul_of_eigenvector hpt hint T hT hirr f hfp hx hfx hr he hz'
      exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self x)
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr he)
  have hx0 : x ≠ 0 := by intro hz; rw [hz, map_zero] at hfx; exact zero_ne_one hfx
  rw [← LinearMap.finrank_maxGenEigenspace_eq, hspan, finrank_span_singleton hx0]

private theorem complex_eigenvalue_le_of_powers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (T : Module.End ℝ E) {r B : ℝ} (hr : 0 ≤ r)
    (hPow : ∀ n y, ‖(T^n) y‖ ≤ B*r^n*‖y‖) (μ : ℂ) (z : ι → ℂ)
    (hz : z ≠ 0) (he : ((LinearMap.toMatrix b b T).map Complex.ofReal) *ᵥ z = μ • z) : ‖μ‖ ≤ r := by
  let A := LinearMap.toMatrix b b T
  let Ac := A.map Complex.ofReal
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  have hi' : z i ≠ 0 := hi
  let g : StrongDual ℝ E := LinearMap.toContinuousLinearMap (b.coord i)
  let yR := b.equivFun.symm (fun i => (z i).re)
  let yI := b.equivFun.symm (fun i => (z i).im)
  have hRy : ⇑(b.repr yR) = fun i => (z i).re := b.equivFun.apply_symm_apply _
  have hIy : ⇑(b.repr yI) = fun i => (z i).im := b.equivFun.apply_symm_apply _
  have hA (n : ℕ) : Ac^n = (LinearMap.toMatrix b b (T^n)).map Complex.ofReal := by
    have hp : A^n = LinearMap.toMatrix b b (T^n) := (map_pow (LinearMap.toMatrixAlgEquiv b) T n).symm
    calc
      Ac^n = (A^n).map Complex.ofReal := (Matrix.map_pow A Complex.ofRealHom n).symm
      _ = _ := congrArg (fun M : Matrix ι ι ℝ => M.map Complex.ofReal) hp
  have hR (n : ℕ) : ((Ac^n *ᵥ z) i).re = g ((T^n) yR) := by
    rw [hA]
    have h := congrFun (LinearMap.toMatrix_mulVec_repr b b (T^n) yR) i
    rw [hRy] at h
    change _ = (b.repr ((T^n) yR)) i
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h
  have hI (n : ℕ) : ((Ac^n *ᵥ z) i).im = g ((T^n) yI) := by
    rw [hA]
    have h := congrFun (LinearMap.toMatrix_mulVec_repr b b (T^n) yI) i
    rw [hIy] at h
    change _ = (b.repr ((T^n) yI)) i
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using h
  have hg (n : ℕ) (y : E) : ‖g ((T^n) y)‖ ≤ ‖g‖*(B*r^n*‖y‖) :=
    (g.le_opNorm ((T^n) y)).trans (mul_le_mul_of_nonneg_left (hPow n y) (norm_nonneg _))
  let M := ‖g‖*B*(‖yR‖+‖yI‖)
  have hBound (n : ℕ) : ‖(Ac^n *ᵥ z) i‖ ≤ M*r^n := calc
    _ ≤ ‖((Ac^n *ᵥ z) i).re‖ + ‖((Ac^n *ᵥ z) i).im‖ := by
      simpa only [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im ((Ac^n *ᵥ z) i)
    _ ≤ ‖g‖*(B*r^n*‖yR‖) + ‖g‖*(B*r^n*‖yI‖) := by
      rw [hR, hI]
      exact add_le_add (hg _ _) (hg _ _)
    _ = _ := by dsimp only [M]; ring
  have hZ (n : ℕ) : Ac^n *ᵥ z = μ^n • z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        show Ac *ᵥ z = μ • z from he, smul_smul, pow_succ]
  have hEst (n : ℕ) : ‖μ‖^n * ‖z i‖ ≤ M*r^n := by
    have h := hBound n
    rw [hZ, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow] at h
    exact h
  have hip := norm_pos_iff.mpr hi'
  by_cases hr0 : r = 0
  · subst r
    have h := hEst 1
    simp only [pow_one, mul_zero] at h
    exact nonpos_of_mul_nonpos_left h hip
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  by_contra! hh
  have hμr : 1 < ‖μ‖/r := (one_lt_div hrp).mpr hh
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M/‖z i‖) hμr
  have hle : (‖μ‖/r)^n ≤ M/‖z i‖ := by
    apply (le_div_iff₀ hip).mpr
    rw [div_pow, div_mul_eq_mul_div]
    exact (div_le_iff₀ (pow_pos hrp _)).mpr (hEst n)
  exact (not_lt_of_ge hle) hn

/-- Vandergraft's finite-dimensional theorem. For a closed convex pointed
cone with nonempty interior and a positive operator with no invariant
nonzero proper face, the complex spectral radius is a simple
real eigenvalue and has an interior eigenvector. -/
theorem vandergraft_perron [Nontrivial E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (hpt : ConePointed C)
    (hint : (interior (C : Set E)).Nonempty) (T : Module.End ℝ E)
    (hT : MapsTo T C C) (hirr : ConeIrreducible C T) :
    ∃ (r : ℝ) (x : E), 0 ≤ r ∧
      spectralRadius ℂ ((LinearMap.toMatrix b b T).map Complex.ofReal) = ENNReal.ofReal r ∧
      x ∈ interior (C : Set E) ∧ x ≠ 0 ∧ T x = r • x ∧ T.charpoly.rootMultiplicity r = 1 ∧
      ((LinearMap.toMatrix b b T).map Complex.ofReal).charpoly.rootMultiplicity (r : ℂ) = 1 := by
  obtain ⟨f, hf, hfp⟩ := C.exists_strictlyPositive_dual hpt
  obtain ⟨x, r, hx, hfx, hr, he⟩ := C.exists_interior_eigenvector hpt hint T hT hirr f hf hfp
  have hx0 : x ≠ 0 := by intro hz; rw [hz, map_zero] at hfx; exact zero_ne_one hfx
  obtain ⟨B, _, hPow⟩ := C.powers_bound_from_interior_eigenvector T hT f hf hfp hx hfx hr he
  have hv0 : (⇑(b.repr x) : ι → ℝ) ≠ 0 := by
    intro h
    apply hx0
    apply b.equivFun.injective
    rw [b.equivFun_apply, h, map_zero]
  have hev : LinearMap.toMatrix b b T *ᵥ ⇑(b.repr x) = r • ⇑(b.repr x) := by
    rw [LinearMap.toMatrix_mulVec_repr b b, he, map_smul]
    rfl
  have hS := C.rootMultiplicity_charpoly_eq_one hpt hint T hT hirr f hf hfp hx hfx hr he
  have hC : ((LinearMap.toMatrix b b T).map Complex.ofReal).charpoly.rootMultiplicity (r : ℂ) = 1 := by
    have h := Matrix.charpoly_map (LinearMap.toMatrix b b T) Complex.ofRealHom
    change ((LinearMap.toMatrix b b T).map Complex.ofReal).charpoly = _ at h
    rw [h, LinearMap.charpoly_toMatrix]
    exact (Polynomial.eq_rootMultiplicity_map (f := Complex.ofRealHom) (p := T.charpoly)
      Complex.ofReal_injective r).symm.trans hS
  exact ⟨r, x, hr, Matrix.spectralRadius_eq_of_mulVec_eq_smul_of_forall_norm_le hv0 hev
    (complex_eigenvalue_le_of_powers b T hr hPow), hx, hx0, he, hS, hC⟩

end ProperCone
