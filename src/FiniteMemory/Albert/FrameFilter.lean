module

public import FiniteMemory.Albert.NineLetter
public import FiniteMemory.Albert.BinaryFilter

/-! Lüders maps of frame tests in the shared Peirce decomposition into diagonal and off-diagonal
spaces. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Jordan
open scoped BigOperators

def frameHigh (η : ℝ) : ℝ := (1 + 2*η)/3
def frameLow (η : ℝ) : ℝ := (1 - η)/3

theorem frameHigh_nonneg (η : ℝ) (h : 0 ≤ η) : 0 ≤ frameHigh η := by
  unfold frameHigh
  positivity

theorem frameLow_nonneg (η : ℝ) (h : η ≤ 1) : 0 ≤ frameLow η := by
  unfold frameLow
  linarith

def frameFilter (F : NativeJordanFrame) (η : ℝ) (o : Fin 3) : Module.End ℝ Albert :=
  quadraticMapLinear (frameOutcomeElement η (F.atom o))

def nativeFrameSlot (F : NativeJordanFrame) (i j : Fin 3) : Submodule ℝ Albert :=
  ((Native.frame F).slot i j).comap Native.coordinateEquiv.toLinearMap

def frameCoefficient (η : ℝ) (o i : Fin 3) : ℝ :=
  if i = o then Real.sqrt (frameHigh η) else Real.sqrt (frameLow η)

private theorem frameCoefficients_sum (F : NativeJordanFrame) (η : ℝ) (o : Fin 3) :
    (Native.frame F).diagonal (frameCoefficient η o) =
      Native.coordinateEquiv (frameOutcomeElement η (F.atom o)) := by
  classical
  let a := Real.sqrt (frameHigh η)
  let b := Real.sqrt (frameLow η)
  let f := Native.frame F
  have h (i : Fin 3) : frameCoefficient η o i = b + if i = o then a-b else 0 := by
    by_cases hi : i = o <;> simp [frameCoefficient, hi, a, b]
  change (∑ i, frameCoefficient η o i • f.atom i) =
    Native.coordinateEquiv (b • (albertUnit - F.atom o) + a • F.atom o)
  simp only [h, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, f.sum_eq_unit]
  have hselect (i : Fin 3) :
      (if i = o then a - b else (0 : ℝ)) • f.atom i =
        if i = o then (a - b) • f.atom o else 0 := by
    by_cases hi : i=o <;> simp [hi]
  simp only [hselect, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_add, map_sub, map_smul,
    Native.map_unit]
  change b • Native.data.unit + (a-b) • Native.coordinateEquiv (F.atom o) = _
  module

private def liftedFrameFilter (F : NativeJordanFrame) (η : ℝ) (o : Fin 3) :
    Module.End ℝ Glennie.Albert :=
  Native.data.product.quadraticRepresentation ((Native.frame F).diagonal (frameCoefficient η o))

private theorem frameFilter_transport (F : NativeJordanFrame) (η : ℝ) (o : Fin 3) (x : Albert) :
    Native.coordinateEquiv (frameFilter F η o x) =
      liftedFrameFilter F η o (Native.coordinateEquiv x) := by
  rw [frameFilter, quadraticMapLinear_apply, Native.map_quadratic,
    ← frameCoefficients_sum, liftedFrameFilter]

/-- The coefficient on the full diagonal line through the selected or unselected atom. -/
theorem frameFilter_atom (F : NativeJordanFrame) (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (o i : Fin 3) (c : ℝ) :
    frameFilter F η o (c • F.atom i) =
      (if i = o then frameHigh η else frameLow η) • (c • F.atom i) := by
  let a := Real.sqrt (frameHigh η)
  let b := Real.sqrt (frameLow η)
  have he : frameOutcomeElement η (F.atom o) = a • F.atom o + b • (albertUnit - F.atom o) :=
    add_comm _ _
  rw [frameFilter, quadraticMapLinear_apply, he]
  by_cases hi : i = o
  · subst i
    have h : jordanMul (F.atom o) (c • F.atom o) = (1 : ℝ) • (c • F.atom o) := by
      rw [jordanMul_smul_right, (F.atoms o).1, one_smul]
    rw [quadratic_split_eigen _ (F.atoms o).1 _ a b 1 h, ite_eq_left rfl]
    congr 1
    calc
      _ = a^2 := by ring
      _ = _ := Real.sq_sqrt (frameHigh_nonneg η hη₀)
  · have h : jordanMul (F.atom o) (c • F.atom i) = (0 : ℝ) • (c • F.atom i) := by
      rw [jordanMul_smul_right, F.orthogonal o i (Ne.symm hi), smul_zero, zero_smul]
    rw [quadratic_split_eigen _ (F.atoms o).1 _ a b 0 h, ite_eq_right hi]
    congr 1
    calc
      _ = b^2 := by ring
      _ = _ := Real.sq_sqrt (frameLow_nonneg η hη₁)

/-- An off-diagonal Peirce space meeting the chosen atom receives the geometric mean coefficient. -/
theorem frameFilter_slot (F : NativeJordanFrame) (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (o i j : Fin 3) (hij : i ≠ j) (x : Albert) (hx : x ∈ nativeFrameSlot F i j) :
    frameFilter F η o x =
      (if i = o ∨ j = o then Real.sqrt (frameHigh η * frameLow η) else frameLow η) • x := by
  apply Native.coordinateEquiv.injective
  rw [frameFilter_transport, map_smul]
  have hx' : Native.coordinateEquiv x ∈ (Native.frame F).slot i j := hx
  have h := (Native.frame F).quadratic_diagonal_slot (frameCoefficient η o) hij hx'
  change liftedFrameFilter F η o (Native.coordinateEquiv x) =
    (frameCoefficient η o i * frameCoefficient η o j) • Native.coordinateEquiv x at h
  rw [h]
  congr 1
  rcases eq_or_ne i o with hi | hi
  · subst o
    simp [frameCoefficient, hij.symm, Real.sqrt_mul (frameHigh_nonneg η hη₀)]
  · rcases eq_or_ne j o with hj | hj
    · subst o
      simp [frameCoefficient, hij, Real.sqrt_mul (frameHigh_nonneg η hη₀), mul_comm]
    · simp [frameCoefficient, hi, hj, Real.mul_self_sqrt (frameLow_nonneg η hη₁)]

private theorem three_frame_coefficients (η : ℝ) (i : Fin 3) :
    frameCoefficient η 2 i * frameCoefficient η 1 i * frameCoefficient η 0 i =
      Real.sqrt (frameHigh η) * (Real.sqrt (frameLow η))^2 := by
  fin_cases i <;> norm_num [frameCoefficient] <;> ring

private theorem abstract_frame_cycle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : EuclideanJordanData E} (f : J.Frame 3)
    (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    let q (o : Fin 3) := J.product.quadraticRepresentation (f.diagonal (frameCoefficient η o))
    q 0 * q 1 * q 2 = (frameHigh η * (frameLow η)^2 : ℝ) • (1 : Module.End ℝ E) := by
  let q (o : Fin 3) := J.product.quadraticRepresentation (f.diagonal (frameCoefficient η o))
  let s := frameHigh η * (frameLow η)^2
  change q 0 * q 1 * q 2 = s • (1 : Module.End ℝ E)
  have hcoeff (i j : Fin 3) :
      (frameCoefficient η 2 i * frameCoefficient η 2 j) *
      (frameCoefficient η 1 i * frameCoefficient η 1 j) *
      (frameCoefficient η 0 i * frameCoefficient η 0 j) = s := by
    calc
      _ = (frameCoefficient η 2 i * frameCoefficient η 1 i * frameCoefficient η 0 i) *
          (frameCoefficient η 2 j * frameCoefficient η 1 j * frameCoefficient η 0 j) := by ring
      _ = s := by
        rw [three_frame_coefficients, three_frame_coefficients,
          Real.sq_sqrt (frameLow_nonneg η hη₁)]
        unfold s
        rw [show
          Real.sqrt (frameHigh η) * frameLow η * (Real.sqrt (frameHigh η) * frameLow η) =
          (Real.sqrt (frameHigh η))^2 * (frameLow η)^2 by ring,
          Real.sq_sqrt (frameHigh_nonneg η hη₀)]
  apply f.linear_ext
  · intro i
    change q 0 (q 1 (q 2 (f.atom i))) = s • f.atom i
    have h (o : Fin 3) : q o (f.atom i) = (frameCoefficient η o i)^2 • f.atom i :=
      f.quadratic_diagonal_atom (frameCoefficient η o) i
    simp only [h, map_smul, smul_smul]
    congr 1
    simpa only [pow_two] using hcoeff i i
  · intro i j hij x hx
    change q 0 (q 1 (q 2 x)) = s • x
    have h (o : Fin 3) : q o x = (frameCoefficient η o i * frameCoefficient η o j) • x :=
      f.quadratic_diagonal_slot (frameCoefficient η o) hij.ne hx
    simp only [h, map_smul, smul_smul]
    rw [hcoeff]

/-- The ordered three outcomes of one complete frame multiply to a scalar update. -/
theorem frameFilter_cycle (F : NativeJordanFrame) (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    frameFilter F η 0 * frameFilter F η 1 * frameFilter F η 2 =
      (frameHigh η * (frameLow η)^2 : ℝ) • (1 : Module.End ℝ Albert) := by
  have hq : liftedFrameFilter F η 0 * liftedFrameFilter F η 1 * liftedFrameFilter F η 2 =
      (frameHigh η * (frameLow η)^2 : ℝ) • (1 : Module.End ℝ Glennie.Albert) :=
    abstract_frame_cycle (Native.frame F) η hη₀ hη₁
  ext x
  apply Native.coordinateEquiv.injective
  change Native.coordinateEquiv (frameFilter F η 0 (frameFilter F η 1 (frameFilter F η 2 x))) =
    Native.coordinateEquiv ((frameHigh η * (frameLow η)^2 : ℝ) • x)
  simp only [frameFilter_transport, map_smul]
  have he :
      (liftedFrameFilter F η 0 * liftedFrameFilter F η 1 * liftedFrameFilter F η 2)
        (Native.coordinateEquiv x) =
      ((frameHigh η * (frameLow η)^2 : ℝ) • (1 : Module.End ℝ Glennie.Albert))
        (Native.coordinateEquiv x) := by rw [hq]
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self] at he
  exact he

theorem frameOutcome_square (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (p : Albert) (hp : IsAtom p) :
    jordanMul (frameOutcomeElement η p) (frameOutcomeElement η p) =
      η • p + frameLow η • albertUnit := by
  have he : frameOutcomeElement η p =
      Real.sqrt (frameHigh η) • p + Real.sqrt (frameLow η) • (albertUnit - p) :=
    add_comm _ _
  rw [he, split_idempotent_square p hp.1,
    Real.sq_sqrt (frameHigh_nonneg η hη₀), Real.sq_sqrt (frameLow_nonneg η hη₁)]
  unfold frameHigh frameLow
  module

theorem frameOutcome_square_sum (F : NativeJordanFrame) (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    (∑ o : Fin 3, jordanMul (frameOutcomeElement η (F.atom o))
      (frameOutcomeElement η (F.atom o))) = albertUnit := by
  have h (o : Fin 3) := frameOutcome_square η hη₀ hη₁ (F.atom o) (F.atoms o)
  simp only [h, Finset.sum_add_distrib, ← Finset.smul_sum, F.sum_unit]
  rw [Fin.sum_univ_three]
  unfold frameLow
  module

theorem frameFilter_trace_sum (F : NativeJordanFrame) (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (x : Albert) : (∑ o : Fin 3, albertTrace (frameFilter F η o x)) = albertTrace x := by
  simp only [frameFilter, quadraticMapLinear_apply, albertTrace_quadraticMap,
    tracePairing_comm _ x]
  change (∑ o : Fin 3, nativePairingFunctional x
    (jordanMul (frameOutcomeElement η (F.atom o)) (frameOutcomeElement η (F.atom o)))) = _
  rw [← map_sum, frameOutcome_square_sum F η hη₀ hη₁]
  exact tracePairing_unit_right x

theorem frameFilter_unit_sum (F : NativeJordanFrame) (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    (∑ o : Fin 3, frameFilter F η o albertUnit) = albertUnit := by
  simp only [frameFilter, quadraticMapLinear_apply, quadraticMap_unit_argument]
  exact frameOutcome_square_sum F η hη₀ hη₁

theorem nineLetterMap_eq_frameFilter (i j : Fin 3) :
    nineLetterMap (i,j) = (1 / 3 : ℝ) • frameFilter (rationalFrames i) (1 / 2) j := by
  ext x
  exact nineLetterMap_matches_outcome (i,j) x

private theorem nineLetter_reverse_cycle (i : Fin 3) :
    wordMap nineLetterMap [(i,2), (i,1), (i,0)] =
      (1 / 1458 : ℝ) • (1 : Module.End ℝ Albert) := by
  simp only [wordMap_cons, wordMap_nil, one_mul, nineLetterMap_eq_frameFilter,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [frameFilter_cycle _ _ (by norm_num) (by norm_num), smul_smul]
  norm_num [frameHigh, frameLow]

theorem nineLetterWord_trace_adjoint (w : List NineLetter) (x y : Albert) :
    tracePairing (wordMap nineLetterMap w x) y = tracePairing x (wordMap nineLetterMap w.reverse y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
    simp only [wordMap_cons, mul_apply_eq_comp, List.reverse_cons, wordMap_append, wordMap_nil, one_apply_eq_self]
    rw [ih, nineLetterMap_self_adjoint]

/-- Apply the three outcomes of one setting in the order 0, 1, 2. -/
theorem nineLetter_cycle (i : Fin 3) :
    wordMap nineLetterMap [(i,0), (i,1), (i,2)] =
      (1 / 1458 : ℝ) • (1 : Module.End ℝ Albert) := by
  ext x
  let A := wordMap nineLetterMap [(i,0), (i,1), (i,2)] x
  let B := (1 / 1458 : ℝ) • x
  change A = B
  have h (y : Albert) : tracePairing A y = tracePairing B y := by
    change tracePairing (wordMap nineLetterMap [(i,0), (i,1), (i,2)] x) y =
      tracePairing ((1 / 1458 : ℝ) • x) y
    rw [nineLetterWord_trace_adjoint]
    change tracePairing x (wordMap nineLetterMap [(i,2), (i,1), (i,0)] y) = _
    rw [nineLetter_reverse_cycle, LinearMap.smul_apply, one_apply_eq_self,
      tracePairing_smul_left, tracePairing_smul_right]
  have hz : tracePairing (A-B) (A-B) = 0 := by
    rw [tracePairing_sub_left, h, sub_self]
  exact sub_eq_zero.mp ((tracePairing_self_eq_zero _).mp hz)

theorem nineLetter_cycle_six (i : Fin 3) :
    wordMap nineLetterMap ([(i,0), (i,1), (i,2)] ++ [(i,0), (i,1), (i,2)]) =
      (1 / 2125764 : ℝ) • (1 : Module.End ℝ Albert) := by
  rw [wordMap_append, nineLetter_cycle, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
  norm_num

end FiniteMemory.Albert
