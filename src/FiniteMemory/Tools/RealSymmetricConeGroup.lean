/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Capacity.SharpFamilies
public import FiniteMemory.Stationary.ConnectedRealization
public import FiniteMemory.Tools.MatrixSelfAdjointCentralizer
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Baire.LocallyCompactRegular

@[expose] public section

noncomputable section

open Module NormedSpace Topology FiniteMemory.Jordan FiniteMemory.Tools
open scoped Matrix.Norms.L2Operator MatrixGroups Nat

namespace FiniteMemory.HermitianMatrixCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℝ n)

local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "SL" => Matrix.SpecialLinearGroup (Fin n) ℝ
local notation "H" => selfAdjoint.submodule ℝ M

def pullSymmetric (T : M →ₗ[ℝ] M) (hT : ∀ X ∈ H, T X ∈ H) : End ℝ E :=
  C.coordinates.symm.toLinearMap.comp
    (((T.comp (H).subtype).codRestrict H (fun X => hT X X.property)).comp C.coordinates.toLinearMap)

private theorem pullSymmetric_apply (T : M →ₗ[ℝ] M) (hT : ∀ X ∈ H, T X ∈ H) (x : E) :
    C.matrixCoordinates (C.pullSymmetric T hT x) = T (C.matrixCoordinates x) := by
  change (C.coordinates (C.coordinates.symm ⟨T (C.matrixCoordinates x), _⟩) : M) = _
  rw [C.coordinates.apply_symm_apply]

theorem congruence_mem_symmetric (B X : M) (hX : X ∈ H) : congruenceLinear B X ∈ H := by
  change star (B * X * star B) = B * X * star B
  change star X = X at hX
  rw [star_mul, star_star, star_mul, hX, mul_assoc]

def realCongruence (B : M) : End ℝ E :=
  C.pullSymmetric (congruenceLinear B) (congruence_mem_symmetric B)

private theorem realCongruence_apply (B : M) (x : E) :
    C.matrixCoordinates (C.realCongruence B x) = B * C.matrixCoordinates x * star B :=
  C.pullSymmetric_apply _ _ _

def realCongruenceMonoidHom : M →* End ℝ E where
  toFun := C.realCongruence
  map_one' := by
    ext x
    apply C.matrixCoordinates_injective
    simp only [realCongruence_apply, star_one, one_mul, mul_one, one_apply_eq_self]
  map_mul' B D := by
    ext x
    apply C.matrixCoordinates_injective
    simp only [realCongruence_apply, mul_apply_eq_comp, star_mul, mul_assoc]

/-- The determinant-one real congruence action on the Jordan algebra. -/
def realCongruenceSL : SL →* (End ℝ E)ˣ :=
  (Units.map C.realCongruenceMonoidHom).comp Matrix.SpecialLinearGroup.toGL

theorem realCongruenceSL_apply (B : SL) (x : E) :
    C.matrixCoordinates ((C.realCongruenceSL B).val x) =
      (B : M) * C.matrixCoordinates x * (B : M).transpose :=
  C.realCongruence_apply _ _

theorem congruenceTangent_mem_symmetric (B X : M) (hX : X ∈ H) :
    congruenceTangent B X ∈ H := by
  change star (B * X + X * star B) = B * X + X * star B
  change star X = X at hX
  rw [star_add, star_mul, star_mul, star_star, hX, add_comm]

/-- The linear infinitesimal action `X ↦ B X + X Bᵀ`. -/
def realConeTangent (B : M) : End ℝ E :=
  C.pullSymmetric (congruenceTangent B) (congruenceTangent_mem_symmetric B)

theorem realConeTangent_apply (B : M) (x : E) :
    C.matrixCoordinates (C.realConeTangent B x) =
      B * C.matrixCoordinates x + C.matrixCoordinates x * star B :=
  C.pullSymmetric_apply _ _ _

private theorem realEmbedding_map (x : E) :
    C.realEmbedding.map x = (C.matrixCoordinates x).map Complex.ofReal := rfl

theorem realMatrixCoordinateTrace (hJ : J.IsSimple) (hn : 0 < n) (x : E) :
    (C.matrixCoordinates x).trace = J.trace x := by
  have ht := EuclideanJordanData.embedding_trace C.realEmbedding hJ x
  rw [C.realEmbedding_map, C.rank_eq_matrixSize, div_self (Nat.cast_ne_zero.mpr hn.ne'), one_mul] at ht
  change (((C.matrixCoordinates x).map Complex.ofReal).trace).re = _ at ht
  simpa [Matrix.trace, Complex.re_sum] using ht

private theorem realPart_congruence (B : ComplexMatrix n) (X : M) :
    (congruenceTangent B (X.map Complex.ofReal)).map Complex.re =
      congruenceTangent (B.map Complex.re) X := by
  ext i j
  simp only [congruenceTangent_apply, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
    Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, Matrix.star_apply, Complex.star_def, Complex.conj_re, star_trivial]

/-- Every element of the reduced structure Lie algebra has a traceless real matrix congruence
lift. -/
theorem exists_traceless_real_congruence_lift (hJ : J.IsSimple) (hn : 0 < n)
    (Z : End ℝ E) (hZ : Z ∈ J.reducedStructureLie) :
    ∃ B : M, B.trace = 0 ∧ C.realConeTangent B = Z := by
  obtain ⟨A, hA⟩ := EuclideanJordanData.exists_infinitesimal_congruence_lift C.realEmbedding Z hZ
  let B := A.map Complex.re
  have hB (x : E) : congruenceTangent B (C.matrixCoordinates x) = C.matrixCoordinates (Z x) := by
    have h := hA x
    rw [C.realEmbedding_map, C.realEmbedding_map] at h
    have he := congrArg (fun D : ComplexMatrix n => D.map Complex.re) h
    rw [realPart_congruence] at he
    simpa [B, Matrix.map_map, Function.comp_def] using he
  obtain ⟨D, y, hD, hy, hZeq⟩ := J.mem_reducedStructureLie.mp hZ
  have hu : B + star B = C.matrixCoordinates y := by
    have h := hB J.unit
    rw [congruenceTangent_apply, show C.matrixCoordinates J.unit = 1 from C.unit,
      mul_one, one_mul, hZeq, LinearMap.add_apply, J.derivation_unit hD, zero_add,
      J.product.commutative y J.unit, J.product.unit_left] at h
    exact h
  have hTrace : B.trace + B.trace = 0 := by
    have h := congrArg Matrix.trace hu
    rw [Matrix.trace_add, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, star_trivial,
      C.realMatrixCoordinateTrace hJ hn, hy] at h
    exact h
  refine ⟨B, by linarith, ?_⟩
  apply LinearMap.ext
  intro x
  apply C.matrixCoordinates_injective
  rw [C.realConeTangent_apply, ← congruenceTangent_apply, hB]

/-- A traceless real matrix acts infinitesimally in the reduced structure Lie algebra. -/
theorem realConeTangent_mem_reduced (hJ : J.IsSimple) (hn : 0 < n) (B : M) (hB : B.trace = 0) :
    C.realConeTangent B ∈ J.reducedStructureLie := by
  let y := C.coordinates.symm ⟨B + star B, by
    change star (B + star B) = B + star B
    rw [star_add, star_star, add_comm]⟩
  have hy : C.matrixCoordinates y = B + star B :=
    congrArg Subtype.val (C.coordinates.apply_symm_apply _)
  have hytrace : J.trace y = 0 := by
    rw [← C.realMatrixCoordinateTrace hJ hn, hy, Matrix.trace_add, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose, hB, star_zero, add_zero]
  let S := (1 / 2 : ℝ) • C.matrixCoordinates y
  let K := B - S
  have hK : star K = -K := by
    simp only [K, S, hy, star_sub, star_smul, star_trivial, star_add, star_star]
    module
  let D := C.realConeTangent K
  have hD (x : E) : C.matrixCoordinates (D x) =
      K * C.matrixCoordinates x - C.matrixCoordinates x * K := by
    rw [C.realConeTangent_apply, hK, mul_neg, sub_eq_add_neg]
  have hProd (x z : E) : C.matrixCoordinates (J.product.product x z) =
      (1 / 2 : ℝ) • (C.matrixCoordinates x * C.matrixCoordinates z +
        C.matrixCoordinates z * C.matrixCoordinates x) := C.product x z
  have hDer : J.IsDerivation D := by
    intro x z
    apply C.matrixCoordinates_injective
    rw [map_add, hD, hProd x z, hProd (D x) z, hProd x (D z), hD x, hD z]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, sub_mul, mul_sub, Matrix.mul_assoc]
    module
  refine J.mem_reducedStructureLie.mpr ⟨D, y, hDer, hytrace, ?_⟩
  apply LinearMap.ext
  intro x
  apply C.matrixCoordinates_injective
  rw [C.realConeTangent_apply, LinearMap.add_apply, map_add, hD, hProd, hy]
  simp only [K, S, hy, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, add_mul, mul_add, smul_add]
  module

theorem realCone_exp_congruence (B : M) (hB : B.trace = 0) :
    C.realCongruenceSL ⟨exp B, by rw [Matrix.det_exp, hB, exp_zero]⟩ =
      expEndUnit (C.realConeTangent B) := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  apply C.matrixCoordinates_injective
  let W : SL := ⟨exp B, by rw [Matrix.det_exp, hB, exp_zero]⟩
  change C.matrixCoordinates ((C.realCongruenceSL W).val x) = _
  rw [C.realCongruenceSL_apply W, coe_expEndUnit]
  change exp B * C.matrixCoordinates x * star (exp B) = _
  have h := expEnd_intertwines C.matrixCoordinates (C.realConeTangent B) (congruenceTangent B)
    (fun y => (C.realConeTangent_apply B y).symm) x
  rw [expEnd_congruenceTangent] at h
  exact h

theorem coneGroup_le_realCongruenceSL_range (hJ : J.IsSimple) (hn : 0 < n) :
    J.coneGroup ≤ C.realCongruenceSL.range := by
  let : Nontrivial E := ⟨J.unit, 0, hJ.1⟩
  rw [← J.expGeneratedGroup_eq_coneGroup hJ]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨Z, hZ, rfl⟩
  obtain ⟨B, hB, rfl⟩ := C.exists_traceless_real_congruence_lift hJ hn Z hZ
  exact ⟨⟨exp B, by rw [Matrix.det_exp, hB, exp_zero]⟩, C.realCone_exp_congruence B hB⟩

private theorem matrix_exp_sq_zero (B : M) (hB : B ^ 2 = 0) : exp B = 1 + B := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  change (∑' k : ℕ, (k !⁻¹ : ℝ) • B ^ k) = _
  rw [tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  · intro k hk
    have ht : 2 ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    rw [← Nat.add_sub_of_le ht, pow_add, hB, zero_mul, smul_zero]

private theorem signedSwap_expression {i j : Fin n} (hij : i ≠ j) {a : ℝ} (ha : a ≠ 0) :
    ((1 : M) + Matrix.single i j a) * (1 + Matrix.single j i (-a⁻¹)) *
        (1 + Matrix.single i j a) =
      1 - Matrix.single i i 1 - Matrix.single j j 1 +
        Matrix.single i j a + Matrix.single j i (-a⁻¹) := by
  simp [add_mul, mul_add, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]
  simp only [← Matrix.single_neg]
  abel

private theorem diag2n_transvections {i j : Fin n} (hij : i ≠ j) {a : ℝ} (ha : a ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n hij a ha =
      Matrix.SpecialLinearGroup.transvection hij a *
      Matrix.SpecialLinearGroup.transvection hij.symm (-a⁻¹) *
      Matrix.SpecialLinearGroup.transvection hij a *
      (Matrix.SpecialLinearGroup.transvection hij (-1) *
       Matrix.SpecialLinearGroup.transvection hij.symm 1 *
       Matrix.SpecialLinearGroup.transvection hij (-1)) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2n_coe,
    Matrix.SpecialLinearGroup.transvection_coe]
  rw [signedSwap_expression hij ha]
  have hs := signedSwap_expression hij (a := (-1 : ℝ)) (by norm_num)
  rw [inv_neg, inv_one, neg_neg] at hs
  rw [hs]
  have he : (1 : M) - Matrix.single i i 1 - Matrix.single j j 1 +
      Matrix.single i i a + Matrix.single j j a⁻¹ =
        Matrix.diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) := by
    ext r s
    by_cases hrs : r = s
    · subst s
      by_cases hi : r = i
      · subst r
        simp [Matrix.single, hij.symm]
      · by_cases hj : r = j
        · subst r
          simp [Matrix.single, hij, hij.symm]
        · simp [Matrix.single, hi, hj, Ne.symm hi, Ne.symm hj]
    · have hOff (k : Fin n) : ¬(k = r ∧ k = s) := fun h => hrs (h.1.symm.trans h.2)
      simp [Matrix.single, Matrix.diagonal, hrs, hOff]
  rw [← he]
  simp [add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
  abel

/-- Real determinant-one congruences belong to the connected determinant-one group `G`
of cone automorphisms. -/
theorem realCongruenceSL_range_le_coneGroup (hJ : J.IsSimple) (hn : 2 ≤ n) :
    C.realCongruenceSL.range ≤ J.coneGroup := by
  rintro _ ⟨V, rfl⟩
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let P (W : SL) : Prop := C.realCongruenceSL W ∈ J.coneGroup
  have htrans (i j : Fin n) (hij : i ≠ j) (a : ℝ) :
      P (Matrix.SpecialLinearGroup.transvection hij a) := by
    let B : M := Matrix.single i j a
    have hB : B.trace = 0 := Matrix.trace_single_eq_of_ne i j a hij
    have hs : B ^ 2 = 0 := by
      change (Matrix.single i j a : M) ^ 2 = 0
      rw [pow_two, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
    have hW : Matrix.SpecialLinearGroup.transvection hij a =
        (⟨exp B, by rw [Matrix.det_exp, hB, exp_zero]⟩ : SL) := by
      apply Subtype.ext
      change ((Matrix.SpecialLinearGroup.transvection hij a : SL) : M) = exp B
      rw [Matrix.SpecialLinearGroup.transvection_coe, matrix_exp_sq_zero B hs]
    change C.realCongruenceSL _ ∈ J.coneGroup
    rw [hW, C.realCone_exp_congruence B hB]
    exact J.exp_reducedStructureLie_mem_coneGroup hJ (C.realConeTangent_mem_reduced hJ (by omega) B hB)
  have hm (V W : SL) (hV : P V) (hW : P W) : P (V * W) := by
    change C.realCongruenceSL (V * W) ∈ J.coneGroup
    rw [map_mul]
    exact J.coneGroup.mul_mem hV hW
  apply Matrix.SpecialLinearGroup.diagonal_transvection_induction' P V _ htrans hm
  intro i j hij a ha
  rw [diag2n_transvections hij ha]
  refine hm _ _ (hm _ _ (hm _ _ ?_ ?_) ?_) (hm _ _ (hm _ _ ?_ ?_) ?_) <;>
    exact htrans _ _ _ _

theorem realCongruenceSL_range_eq_coneGroup (hJ : J.IsSimple) (hn : 2 ≤ n) :
    C.realCongruenceSL.range = J.coneGroup :=
  le_antisymm (C.realCongruenceSL_range_le_coneGroup hJ hn)
    (C.coneGroup_le_realCongruenceSL_range hJ (by omega))

private theorem realCongruenceSL_center_of_kernel (V : SL) (hV : C.realCongruenceSL V = 1) :
    V ∈ Subgroup.center SL := by
  have hfix (x : E) : (V : M) * C.matrixCoordinates x * star (V : M) = C.matrixCoordinates x := by
    change (V : M) * C.matrixCoordinates x * (V : M).transpose = C.matrixCoordinates x
    rw [← C.realCongruenceSL_apply V x, hV, Units.val_one, one_apply_eq_self]
  have hVt : (V : M) * star (V : M) = 1 := by
    have h := hfix J.unit
    simpa only [show C.matrixCoordinates J.unit = 1 from C.unit, mul_one] using h
  have hVt' : star (V : M) * (V : M) = 1 := mul_eq_one_comm.mp hVt
  have hComm (X : M) (hX : star X = X) : Commute (V : M) X := by
    have h := hfix (C.coordinates.symm ⟨X, hX⟩)
    change (V : M) * (C.coordinates (C.coordinates.symm ⟨X, hX⟩) : M) * star (V : M) =
      (C.coordinates (C.coordinates.symm ⟨X, hX⟩) : M) at h
    rw [C.coordinates.apply_symm_apply] at h
    have h' := congrArg (fun D : M => D * (V : M)) h
    change (V : M) * X = X * (V : M)
    simpa only [mul_assoc, hVt', mul_one] using h'
  obtain ⟨a, hA⟩ := mem_range_scalar_of_commutes_selfAdjoint (V : M) hComm
  apply Subgroup.mem_center_iff.mpr
  intro W
  apply Subtype.ext
  simpa only [Matrix.SpecialLinearGroup.coe_mul, ← hA] using
    (Matrix.scalar_commute (n := Fin n) a (Commute.all a) (W : M)).symm.eq

private theorem realSL_center_eq_one_or_neg_one (hn : 0 < n) {V : SL} (hV : V ∈ Subgroup.center SL) :
    (V : M) = 1 ∨ (V : M) = -1 := by
  obtain ⟨z, hz, hV⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hV
  have hz' : |z| = 1 := by
    have h := congrArg abs hz
    rw [abs_pow, abs_one, Fintype.card_fin] at h
    exact (pow_left_inj₀ (abs_nonneg _) zero_le_one hn.ne').mp (h.trans (one_pow n).symm)
  have hz'' : z = 1 ∨ z = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hz'
  rcases hz'' with h | h
  · left
    rw [← hV, h, map_one]
  · right
    rw [← hV, h, map_neg, map_one]

/-- The projective kernel of the real action is precisely the sign scalars in SL. -/
theorem mem_realCongruenceSL_ker_iff (hn : 0 < n) (V : SL) :
    V ∈ C.realCongruenceSL.ker ↔ (V : M) = 1 ∨ (V : M) = -1 := by
  constructor
  · exact fun h => realSL_center_eq_one_or_neg_one hn (C.realCongruenceSL_center_of_kernel V h)
  · rintro (h | h)
    all_goals
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      apply LinearMap.ext
      intro x
      apply C.matrixCoordinates_injective
      rw [C.realCongruenceSL_apply, h]
      simp

theorem realCongruenceSL_ker (hn : 0 < n) : C.realCongruenceSL.ker = Subgroup.center SL := by
  ext V
  exact ⟨C.realCongruenceSL_center_of_kernel V, fun h =>
    (C.mem_realCongruenceSL_ker_iff hn V).mpr (realSL_center_eq_one_or_neg_one hn h)⟩

/-- The connected determinant-one group of the real symmetric-matrix cone is
the real special linear group modulo those of its two sign scalars with determinant one. -/
def realConeGroupEquivPSL (hJ : J.IsSimple) (hn : 2 ≤ n) :
    Matrix.ProjectiveSpecialLinearGroup (Fin n) ℝ ≃* J.coneGroup :=
  (QuotientGroup.quotientMulEquivOfEq (C.realCongruenceSL_ker (by omega)).symm).trans
    ((QuotientGroup.quotientKerEquivRange C.realCongruenceSL).trans
      (MulEquiv.subgroupCongr (C.realCongruenceSL_range_eq_coneGroup hJ hn)))

local instance realCongruenceEndTopology : TopologicalSpace (End ℝ E)ˣ := endUnitTopology
local instance realCongruenceEndTopologicalGroup : IsTopologicalGroup (End ℝ E)ˣ :=
  isTopologicalGroup_induced (endUnitToContinuous (V := E))

private theorem continuous_realCongruence_eval (x : E) :
    Continuous (fun B : M => C.realCongruence B x) := by
  have hB : Continuous (fun B : M => B * C.matrixCoordinates x * star B) := by fun_prop
  have hT (B : M) : B * C.matrixCoordinates x * star B ∈ H :=
    congruence_mem_symmetric B _ (C.coordinates x).property
  exact C.coordinates.symm.toLinearMap.continuous_of_finiteDimensional.comp (hB.subtype_mk hT)

private theorem continuous_realCongruence_operator :
    Continuous (fun B : M => (End.toContinuousLinearMap (𝕜 := ℝ) E) (C.realCongruence B)) := by
  let b := Module.finBasis ℝ E
  let f : (Fin (finrank ℝ E) → E) →ₗ[ℝ] E →L[ℝ] E :=
    (End.toContinuousLinearMap (𝕜 := ℝ) E).toLinearEquiv.toLinearMap.comp (b.constr ℝ).toLinearMap
  have hc : Continuous (fun B : M => fun i => C.realCongruence B (b i)) :=
    continuous_pi fun i => C.continuous_realCongruence_eval (b i)
  convert f.continuous_of_finiteDimensional.comp hc using 1
  funext B
  apply (End.toContinuousLinearMap (𝕜 := ℝ) E).injective.eq_iff.mpr
  apply b.ext
  intro i
  exact (b.constr_basis ℝ (fun i => C.realCongruence B (b i)) i).symm

private theorem continuous_realCongruenceSL : Continuous C.realCongruenceSL := by
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  refine ⟨C.continuous_realCongruence_operator.comp continuous_subtype_val, ?_⟩
  change Continuous (fun B : SL =>
    (End.toContinuousLinearMap (𝕜 := ℝ) E) (C.realCongruence (↑(B⁻¹) : M)))
  exact C.continuous_realCongruence_operator.comp (continuous_subtype_val.comp continuous_inv)

theorem realConeGroupEquivPSL_isContinuousOpen (hJ : J.IsSimple) (hn : 2 ≤ n) :
    Continuous (C.realConeGroupEquivPSL hJ hn) ∧ IsOpenMap (C.realConeGroupEquivPSL hJ hn) := by
  let G := (End ℝ E)ˣ
  let e : G ≃ₜ (E →L[ℝ] E)ˣ :=
    (endUnitToContinuous (V := E)).toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩
  let : T2Space G := e.isEmbedding.t2Space
  let : LocallyCompactSpace G := e.locallyCompactSpace_iff.mpr inferInstance
  let : LocallyCompactSpace J.coneGroup := J.coneGroup_isClosed.locallyCompactSpace
  let : SigmaCompactSpace SL :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin n) (R := ℝ)).sigmaCompactSpace
  let q := QuotientGroup.mk' (Subgroup.center SL)
  let f := C.realConeGroupEquivPSL hJ hn
  have hq : IsQuotientMap q := QuotientGroup.isQuotientMap_mk _
  have hval (B : SL) : (f (q B) : G) = C.realCongruenceSL B := by
    change ((C.realConeGroupEquivPSL hJ hn) (QuotientGroup.mk B) : G) = _
    unfold realConeGroupEquivPSL
    rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  have hf : Continuous (f.toMonoidHom.comp q) := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact C.continuous_realCongruenceSL.congr (fun B => (hval B).symm)
  have ho := (f.toMonoidHom.comp q).isOpenMap_of_sigmaCompact (f.surjective.comp hq.surjective) hf
  refine ⟨hq.continuous_iff.mpr hf, fun s hs => ?_⟩
  have he : (f.toMonoidHom.comp q) '' (q ⁻¹' s) = f '' s := by
    change (f ∘ q) '' (q ⁻¹' s) = _
    rw [Set.image_comp, hq.surjective.image_preimage]
  rw [← he]
  exact ho _ (hs.preimage hq.continuous)

/-- Congruence identifies the real special linear group modulo sign scalars with
the connected determinant-one group `G` of cone automorphisms as topological groups. -/
def realConeGroupContinuousEquivPSL (hJ : J.IsSimple) (hn : 2 ≤ n) :
    Matrix.ProjectiveSpecialLinearGroup (Fin n) ℝ ≃ₜ* J.coneGroup := by
  let e := C.realConeGroupEquivPSL hJ hn
  obtain ⟨hc, ho⟩ := realConeGroupEquivPSL_isContinuousOpen C hJ hn
  exact ⟨e, hc, (e.toEquiv.toHomeomorphOfContinuousOpen hc ho).continuous_symm⟩

end FiniteMemory.HermitianMatrixCoordinates
