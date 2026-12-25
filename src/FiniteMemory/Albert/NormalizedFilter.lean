module

public import FiniteMemory.Albert.Cubic
public import FiniteMemory.Albert.Menus
public import FiniteMemory.Jordan.NativeSlots
public import FiniteMemory.Jordan.ConeGroup

/-! Normalized exponentials for the Lüders maps of unsharp tests. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Jordan FiniteMemory.Tools
open scoped BigOperators

/-- Left multiplication by the scaled traceless part of an atom. -/
def centeredMultiplication (p : Albert) (t : ℝ) : Module.End ℝ Glennie.Albert :=
  Native.data.product.product (t • (Native.coordinateEquiv p - (1 / 3 : ℝ) • Native.data.unit))

theorem centeredMultiplication_coneGroup {p : Albert} (hp : IsAtom p) (t : ℝ) :
    expEndUnit (centeredMultiplication p t) ∈ Native.data.coneGroup := by
  apply Native.data.exp_multiplication_mem_coneGroup Native.isSimple
  have hu : Native.data.trace Native.data.unit = (3 : ℝ) :=
    Native.data.trace_unit_eq_frame_size Native.standardFrame
  rw [map_smul, map_sub, map_smul, Native.map_trace, hu, hp.2]
  norm_num

private theorem exp_scalar_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (t : ℝ) :
    expEnd (t • (1 : Module.End ℝ E)) = Real.exp t • (1 : Module.End ℝ E) := by
  ext x
  have hx : (t • (1 : Module.End ℝ E)) x = t • x := by simp
  rw [expEnd_apply_eigenvector _ x t hx]
  rfl

private theorem frame_ratio_exponential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : EuclideanJordanData E} (F : J.Frame 3) (o : Fin 3)
    (r : ℝ) (hr : 0 < r) :
    J.product.quadraticRepresentation (J.unit + (r-1) • F.atom o) =
      Real.exp (2*Real.log r/3) • expEnd
        (J.product.product ((2*Real.log r) • (F.atom o - (1 / 3 : ℝ) • J.unit))) := by
  classical
  let a (i : Fin 3) : ℝ := if i=o then Real.log r else 0
  have ha : F.diagonal a = Real.log r • F.atom o := by
    have h (i : Fin 3) : a i • F.atom i = if i=o then Real.log r • F.atom o else 0 := by
      by_cases hi : i=o <;> simp [a, hi]
    simp only [EuclideanJordanData.Frame.diagonal, h, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have haExp : F.diagonal (fun i => Real.exp (a i)) = J.unit + (r-1) • F.atom o := by
    have h (i : Fin 3) : Real.exp (a i) • F.atom i =
        F.atom i + if i=o then (r-1) • F.atom o else 0 := by
      by_cases hi : i=o
      · subst i
        simp only [a, ↓reduceIte, Real.exp_log hr]
        module
      · simp [a, hi]
    simp only [EuclideanJordanData.Frame.diagonal, h, Finset.sum_add_distrib,
      F.sum_eq_unit, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let L := J.product.product
  have hUnit : L J.unit = (1 : Module.End ℝ E) := by
    ext x
    exact J.product.unit_left x
  have hdecomp : (2 : ℝ) • L (F.diagonal a) =
      L ((2*Real.log r) • (F.atom o - (1 / 3 : ℝ) • J.unit)) +
        (2*Real.log r/3 : ℝ) • (1 : Module.End ℝ E) := by
    rw [ha]
    simp only [map_smul, map_sub, hUnit]
    module
  have hcomm : Commute
      (L ((2*Real.log r) • (F.atom o - (1 / 3 : ℝ) • J.unit)))
      ((2*Real.log r/3 : ℝ) • (1 : Module.End ℝ E)) := by
    apply Commute.smul_right
    exact Commute.one_right _
  rw [← haExp, ← F.exp_twice_multiplication_diagonal a]
  change expEnd ((2 : ℝ) • L (F.diagonal a)) = _
  rw [hdecomp, expEnd_add_of_commute hcomm, exp_scalar_identity, mul_smul_comm, mul_one]

private theorem atom_cubic_ratio (F : NativeJordanFrame) (o : Fin 3) (r : ℝ) :
    albertCubicNorm (albertUnit + (r-1) • F.atom o) = r := by
  classical
  let c (i : Fin 3) : ℝ := if i=o then r else 1
  have hsum : (∑ i, c i • F.atom i) = albertUnit + (r-1) • F.atom o := by
    have h (i : Fin 3) : c i • F.atom i = F.atom i + if i=o then (r-1) • F.atom o else 0 := by
      by_cases hi : i=o
      · subst i
        simp only [c, ↓reduceIte]
        module
      · simp [c, hi]
    simp only [h, Finset.sum_add_distrib, F.sum_unit, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [← hsum, cubicNorm_frame_diagonal, Fin.prod_univ_three]
  fin_cases o <;> norm_num [c]

private theorem positive_ratio_scalar (β r : ℝ) (hβ : 0 < β) (hr : 0 < r) :
    β^2 * Real.exp (2*Real.log r/3) = Real.rpow (β^3*r) (2/3) := by
  have hpos : 0 < β^3*r := by positivity
  have hx := Real.rpow_def_of_pos hpos (2/3 : ℝ)
  change Real.rpow (β^3*r) (2/3) = _ at hx
  rw [hx, Real.log_mul (pow_ne_zero _ hβ.ne') hr.ne', Real.log_pow]
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num]
  have h : (3*Real.log β + Real.log r)*(2/3) = 2*Real.log β + 2*Real.log r/3 := by ring
  have hβ' : Real.exp (2*Real.log β) = β^2 := by
    calc
      _ = Real.exp ((2 : ℕ) * Real.log β) := by norm_num
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hβ]
  rw [h, Real.exp_add, hβ']

/-- A positive eigenvalue ratio writes the Lüders map of the outcome element as a centered
one-parameter exponential. -/
theorem quadratic_ratio_exponential (F : NativeJordanFrame) (o : Fin 3)
    (β r : ℝ) (hr : 0 < r) (x : Albert) :
    let c := β • (albertUnit + (r-1) • F.atom o)
    Native.coordinateEquiv (quadraticMap c x) =
      (β^2 * Real.exp (2*Real.log r/3)) •
        expEnd (centeredMultiplication (F.atom o) (2*Real.log r)) (Native.coordinateEquiv x) := by
  dsimp only
  rw [quadraticMap_smul_left, map_smul, Native.map_quadratic, map_add, map_smul, Native.map_unit]
  have h := frame_ratio_exponential (Native.frame F) o r hr
  change Native.data.product.quadraticRepresentation
      (Native.data.unit + (r-1) • Native.coordinateEquiv (F.atom o)) =
      Real.exp (2*Real.log r/3) • expEnd (centeredMultiplication (F.atom o) (2*Real.log r)) at h
  rw [h, LinearMap.smul_apply, smul_smul]

/-- A Lüders map with positive ratio on one atom is a centered exponential scaled by the
two-thirds power of the outcome element's cubic norm. -/
theorem quadratic_positive_ratio_exponential (F : NativeJordanFrame) (o : Fin 3)
    (β r : ℝ) (hβ : 0 < β) (hr : 0 < r) (x : Albert) :
    let c := β • (albertUnit + (r-1) • F.atom o)
    Native.coordinateEquiv (quadraticMap c x) =
      Real.rpow (albertCubicNorm c) (2/3) •
        expEnd (centeredMultiplication (F.atom o) (2*Real.log r)) (Native.coordinateEquiv x) := by
  dsimp only
  rw [quadratic_ratio_exponential F o β r hr x, cubicNorm_smul,
    atom_cubic_ratio, positive_ratio_scalar β r hβ hr]

private theorem native_frame_through_atom (p : Albert) (hp : IsAtom p) :
    ∃ F : NativeJordanFrame, F.atom 0 = p := by
  obtain ⟨g,hg⟩ := atom_to_diagAtom0 p hp
  refine ⟨g.symm.mapFrame diagonalFrame, ?_⟩
  change g.linearEquiv.symm (diagAtom 0) = p
  rw [← hg, LinearEquiv.symm_apply_apply]

/-- The map of the outcome "yes" is the positive norm scale times the centered exponential. -/
theorem binaryFilter_yes_exponential (p : Albert) (hp : IsAtom p) (r : ℝ) (hr : 1 < r)
    (x : Albert) :
    Native.coordinateEquiv (binaryFilter r p true x) =
      Real.rpow (albertCubicNorm (binaryOutcomeElement r p true)) (2/3) •
        expEnd (centeredMultiplication p (2*Real.log r)) (Native.coordinateEquiv x) := by
  obtain ⟨F,hF⟩ := native_frame_through_atom p hp
  have hβ : 0 < (Real.sqrt (1+r^2))⁻¹ := by positivity
  have h := quadratic_positive_ratio_exponential F 0 ((Real.sqrt (1+r^2))⁻¹) r
    hβ (by linarith) x
  dsimp only at h
  rw [hF] at h
  exact h

theorem centeredMultiplication_neg (p : Albert) (t : ℝ) :
    centeredMultiplication p (-t) = -centeredMultiplication p t := by
  simp only [centeredMultiplication, neg_smul, map_neg]

/-- The map of the outcome "no" uses the inverse of exactly the same centered exponential. -/
theorem binaryFilter_no_exponential (p : Albert) (hp : IsAtom p) (r : ℝ) (hr : 1 < r)
    (x : Albert) :
    Native.coordinateEquiv (binaryFilter r p false x) =
      Real.rpow (albertCubicNorm (binaryOutcomeElement r p false)) (2/3) •
        ((expEndUnit (centeredMultiplication p (2*Real.log r)))⁻¹ : (Module.End ℝ Glennie.Albert)ˣ).val
          (Native.coordinateEquiv x) := by
  obtain ⟨F,hF⟩ := native_frame_through_atom p hp
  have hr' : 0 < r := by linarith
  let β := (Real.sqrt (1+r^2))⁻¹ * r
  have hβ : 0 < β := mul_pos (by positivity) hr'
  have hC : binaryOutcomeElement r p false = β • (albertUnit + (r⁻¹-1) • p) := by
    unfold β
    simp only [binaryOutcomeElement, Bool.false_eq_true, ↓reduceIte, ← smul_smul]
    congr 1
    rw [smul_add, smul_smul, mul_sub, mul_inv_cancel₀ hr'.ne']
    module
  have h := quadratic_positive_ratio_exponential F 0 β r⁻¹ hβ (inv_pos.mpr hr') x
  dsimp only at h
  rw [hF, ← hC, Real.log_inv, mul_neg, centeredMultiplication_neg,
    ← coe_expEndUnit, expEndUnit_neg] at h
  exact h

/-- At a sharpness strictly between 0 and 1 a complete-frame outcome has a centered exponential with
scale
parameter `log (frameHigh η / frameLow η)` and scalar factor given by the two-thirds
power of the outcome element's cubic norm. -/
theorem frameFilter_exponential (F : NativeJordanFrame) (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1)
    (o : Fin 3) (x : Albert) :
    Native.coordinateEquiv (frameFilter F η o x) =
      Real.rpow (albertCubicNorm (frameOutcomeElement η (F.atom o))) (2/3) •
        expEnd (centeredMultiplication (F.atom o) (Real.log (frameHigh η / frameLow η)))
          (Native.coordinateEquiv x) := by
  have hA : 0 < frameHigh η := by unfold frameHigh; positivity
  have hB : 0 < frameLow η := by unfold frameLow; linarith
  let α := Real.sqrt (frameHigh η)
  let β := Real.sqrt (frameLow η)
  have hα : 0 < α := Real.sqrt_pos.mpr hA
  have hβ : 0 < β := Real.sqrt_pos.mpr hB
  have hr : 0 < α/β := div_pos hα hβ
  have hC : frameOutcomeElement η (F.atom o) =
      β • (albertUnit + (α/β-1) • F.atom o) := by
    change β • (albertUnit - F.atom o) + α • F.atom o = _
    rw [smul_add, smul_smul, show β*(α/β-1) = α-β by field_simp]
    module
  have hlog : 2 * Real.log (α/β) = Real.log (frameHigh η / frameLow η) := by
    rw [← show Real.log ((α/β)^2) = (2 : ℝ) * Real.log (α/β) by
      simp [Real.log_pow]]
    rw [div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  have h := quadratic_positive_ratio_exponential F o β (α/β) hβ hr x
  dsimp only at h
  rw [← hC, hlog] at h
  exact h

private theorem centeredMultiplication_eq_shift (p : Albert) (t : ℝ) :
    centeredMultiplication p t =
      t • (Native.data.product.product (Native.coordinateEquiv p) -
        (1/3 : ℝ) • (1 : Module.End ℝ Glennie.Albert)) := by
  have hu : Native.data.product.product Native.data.unit = (1 : Module.End ℝ Glennie.Albert) := by
    apply LinearMap.ext
    intro x
    exact Native.data.product.unit_left x
  simp only [centeredMultiplication, map_smul, map_sub, hu]

theorem frame_centers_commute (F : NativeJordanFrame) (i j : Fin 3) (s t : ℝ) :
    Commute (centeredMultiplication (F.atom i) s) (centeredMultiplication (F.atom j) t) := by
  let f := Native.frame F
  let Li := Native.data.product.product (f.atom i)
  let Lj := Native.data.product.product (f.atom j)
  let A := (1/3 : ℝ) • (1 : Module.End ℝ Glennie.Albert)
  have h : Commute Li Lj := by
    by_cases hEq : i=j
    · subst j
      exact Commute.refl _
    · exact Native.data.product.frameMultipliers_commute _ _ (f.isAtom i).1 (f.orthogonal i j hEq)
  have hi : Commute Li A := (Commute.one_right Li).smul_right _
  have hj : Commute A Lj := (Commute.one_left Lj).smul_left _
  rw [centeredMultiplication_eq_shift, centeredMultiplication_eq_shift]
  change Commute (s • (Li-A)) (t • (Lj-A))
  exact ((h.sub_right hi).sub_left (hj.sub_right (Commute.refl A))).smul_left s |>.smul_right t

/-- The exponentials of the three centered frame outcomes multiply to the identity at
every common scale, including the logarithmic contrast of the unsharp frame test. -/
theorem frame_center_exponentials_cycle (F : NativeJordanFrame) (t : ℝ) :
    expEndUnit (centeredMultiplication (F.atom 0) t) *
      expEndUnit (centeredMultiplication (F.atom 1) t) *
      expEndUnit (centeredMultiplication (F.atom 2) t) = 1 := by
  let D (i : Fin 3) := centeredMultiplication (F.atom i) t
  change expEndUnit (D 0) * expEndUnit (D 1) * expEndUnit (D 2) = 1
  have hs : D 0 + D 1 + D 2 = 0 := by
    have hF : Native.coordinateEquiv (F.atom 0) + Native.coordinateEquiv (F.atom 1) +
        Native.coordinateEquiv (F.atom 2) = Native.data.unit := by
      rw [← map_add, ← map_add, ← Fin.sum_univ_three, F.sum_unit, Native.map_unit]
    dsimp only [D, centeredMultiplication]
    rw [← map_add, ← map_add]
    have h : t • (Native.coordinateEquiv (F.atom 0) - (1/3 : ℝ) • Native.data.unit) +
        t • (Native.coordinateEquiv (F.atom 1) - (1/3 : ℝ) • Native.data.unit) +
        t • (Native.coordinateEquiv (F.atom 2) - (1/3 : ℝ) • Native.data.unit) = 0 := by
      rw [← hF]
      module
    rw [h, map_zero]
  have h01 : Commute (D 0) (D 1) := frame_centers_commute F 0 1 t t
  have h02 : Commute (D 0) (D 2) := frame_centers_commute F 0 2 t t
  have h12 : Commute (D 1) (D 2) := frame_centers_commute F 1 2 t t
  rw [← expEndUnit_add_of_commute h01, ← expEndUnit_add_of_commute (h02.add_left h12),
    hs, expEndUnit_zero]

theorem cubicNorm_atom_split (p : Albert) (hp : IsAtom p) (α β : ℝ) :
    albertCubicNorm (α • p + β • (albertUnit-p)) = α*β^2 := by
  obtain ⟨F,hF⟩ := native_frame_through_atom p hp
  let d : Fin 3 → ℝ := ![α,β,β]
  have h : (∑ i, d i • F.atom i) = α • p + β • (albertUnit-p) := by
    rw [Fin.sum_univ_three]
    change α • F.atom 0 + β • F.atom 1 + β • F.atom 2 = _
    have hs := F.sum_unit
    rw [Fin.sum_univ_three] at hs
    rw [← hs, ← hF]
    module
  rw [← h, cubicNorm_frame_diagonal, Fin.prod_univ_three]
  change α*β*β = α*β^2
  ring

theorem binaryOutcome_cubic_pos (p : Albert) (hp : IsAtom p) (r : ℝ) (hr : 1 < r) (o : Bool) :
    0 < albertCubicNorm (binaryOutcomeElement r p o) := by
  have hr' : 0 < r := by linarith
  rw [binaryOutcomeElement_eq_split, cubicNorm_atom_split p hp]
  cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity

theorem frameOutcome_cubic_pos (F : NativeJordanFrame) (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1)
    (o : Fin 3) : 0 < albertCubicNorm (frameOutcomeElement η (F.atom o)) := by
  have hA : 0 < frameHigh η := by unfold frameHigh; positivity
  have hB : 0 < frameLow η := by unfold frameLow; linarith
  have he : frameOutcomeElement η (F.atom o) =
      Real.sqrt (frameHigh η) • F.atom o + Real.sqrt (frameLow η) • (albertUnit-F.atom o) :=
    add_comm _ _
  rw [he, cubicNorm_atom_split _ (F.atoms o)]
  positivity

end FiniteMemory.Albert
