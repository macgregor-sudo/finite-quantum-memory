/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Jordan.ConeGroup
public import FiniteMemory.Jordan.OrderUnit
public import FiniteMemory.Stationary.JordanGauge

/-! Square-complete binary tests and their centered cone actions. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open FiniteMemory.Tools Module
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

/-- Outcome elements of the unsharp binary test of an atom. -/
def binaryTestOutcome (c : E) (q : ℝ) (o : Bool) : E :=
  (Real.sqrt (1 + q ^ 2))⁻¹ •
    if o then J.unit + (q - 1) • c else q • J.unit - (q - 1) • c

/-- The trace-centered cone action for the outcome `true`. -/
def binaryTestUnit (c : E) (q : ℝ) : (End ℝ E)ˣ :=
  expEndUnit ((2 * Real.log q) • J.product.product (c - (J.rank : ℝ)⁻¹ • J.unit))

private theorem binaryNormalizer_sq (q : ℝ) :
    ((Real.sqrt (1 + q ^ 2))⁻¹) ^ 2 = (1 + q ^ 2)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]

private theorem square_atom_split {c : E} (hc : J.IsIdempotent c) (a b : ℝ) :
    J.product.product (a • c + b • (J.unit - c)) (a • c + b • (J.unit - c)) =
      a ^ 2 • c + b ^ 2 • (J.unit - c) := by
  have hc0 : J.product.product c (J.unit - c) = 0 := J.product_complement hc
  have h0c : J.product.product (J.unit - c) c = 0 := (J.product.commutative _ _).trans hc0
  have h00 : J.product.product (J.unit - c) (J.unit - c) = J.unit - c := J.idempotent_complement hc
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hc, hc0, h0c, h00, smul_zero, add_zero, zero_add, smul_smul, pow_two]

theorem binaryTestOutcome_complete {c : E} (hc : J.IsAtom c) (q : ℝ) :
    ∑ o : Bool,
      J.product.product (J.binaryTestOutcome c q o) (J.binaryTestOutcome c q o) = J.unit := by
  have ht : J.unit + (q - 1) • c = q • c + (1 : ℝ) • (J.unit - c) := by module
  have hf : q • J.unit - (q - 1) • c = (1 : ℝ) • c + q • (J.unit - c) := by module
  simp only [Fintype.sum_bool, binaryTestOutcome, Bool.false_eq_true, ite_true, ite_false,
    ht, hf, map_smul, LinearMap.smul_apply, smul_smul, ← pow_two, binaryNormalizer_sq]
  rw [J.square_atom_split hc.1 q 1, J.square_atom_split hc.1 1 q]
  simp only [one_pow, one_smul, ← smul_add]
  have hsum : q ^ 2 • c + (J.unit - c) + (c + q ^ 2 • (J.unit - c)) =
      (1 + q ^ 2) • J.unit := by module
  rw [hsum, smul_smul, inv_mul_cancel₀ (by positivity : 1 + q ^ 2 ≠ 0), one_smul]

/-- The centered action is in the determinant-one identity component of the cone automorphism group. -/
theorem binaryTestUnit_mem_coneGroup (hJ : J.IsSimple) {c : E} (hc : J.IsAtom c) (q : ℝ) :
    J.binaryTestUnit c q ∈ J.coneGroup := by
  have hr : (J.rank : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (J.rank_pos_of_simple hJ).ne'
  rw [binaryTestUnit, ← map_smul]
  apply J.exp_multiplication_mem_coneGroup hJ
  simp only [map_smul, map_sub, J.trace_atom hc, J.trace_unit, smul_eq_mul,
    inv_mul_cancel₀ hr, sub_self, mul_zero]

private theorem expEnd_smul_one (a : ℝ) :
    expEnd (a • (1 : End ℝ E)) = Real.exp a • (1 : End ℝ E) := by
  ext x
  have hx : (a • (1 : End ℝ E)) x = a • x := by simp
  rw [FiniteMemory.Jordan.expEnd_apply_eigenvector _ x a hx]
  simp

private theorem quadratic_smul (a : ℝ) (x : E) :
    J.product.quadraticRepresentation (a • x) = a ^ 2 • J.product.quadraticRepresentation x := by
  ext y
  simp only [J.product.quadraticRepresentation_apply, map_smul, LinearMap.smul_apply,
    smul_smul, smul_sub, pow_two]
  module

private theorem quadratic_atom_exponential {c : E} (hc : J.IsAtom c) (t : ℝ) :
    J.product.quadraticRepresentation (J.unit + (Real.exp t - 1) • c) =
      Real.exp (2 * t / (J.rank : ℝ)) •
        expEnd ((2 * t) • J.product.product (c - (J.rank : ℝ)⁻¹ • J.unit)) := by
  obtain ⟨n, F, a, ha⟩ := J.spectral_resolution c
  change c = F.diagonal a at ha
  have hsq : F.diagonal (fun i => a i ^ 2) = F.diagonal a := by
    rw [← F.diagonal_square, ← ha]
    exact hc.1
  have h01 (i : Fin n) : a i = 0 ∨ a i = 1 := by
    have h := congrArg (fun x => J.product.product x (F.atom i)) hsq
    simp only [F.mul_diagonal_atom] at h
    have h' : a i ^ 2 = a i := smul_left_injective ℝ (F.isAtom i).2.1 h
    have hz : a i * (a i - 1) = 0 := by nlinarith
    exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
  have hd : F.diagonal (fun i => t * a i) = t • c := by
    simp only [ha, Frame.diagonal, Finset.smul_sum, smul_smul]
  have hspec (i : Fin n) : Real.exp (t * a i) = 1 + (Real.exp t - 1) * a i := by
    rcases h01 i with h | h <;> simp [h]
  have hdiag : F.diagonal (fun i => Real.exp (t * a i)) =
      J.unit + (Real.exp t - 1) • c := by
    rw [ha]
    simp only [Frame.diagonal, hspec, add_smul, one_smul, ← smul_smul,
      Finset.sum_add_distrib, F.sum_eq_unit, ← Finset.smul_sum]
  have hu : J.product.product J.unit = (1 : End ℝ E) := by
    ext x
    exact J.product.unit_left x
  let X := (2 * t) • J.product.product (c - (J.rank : ℝ)⁻¹ • J.unit)
  let s := 2 * t / (J.rank : ℝ)
  have hsplit : (2 : ℝ) • J.product.product (t • c) = X + s • (1 : End ℝ E) := by
    simp only [X, s, map_smul, map_sub, hu, div_eq_mul_inv]
    module
  have hcomm : Commute X (s • (1 : End ℝ E)) := (Commute.one_right X).smul_right s
  rw [← hdiag, ← F.exp_twice_multiplication_diagonal (fun i => t * a i),
    hd, hsplit, expEnd_add_of_commute hcomm, expEnd_smul_one, mul_smul_comm, mul_one]

/-- The map of the outcome `true` is its positive scalar times the centered action. -/
theorem quadratic_binaryTestOutcome_true (_hJ : J.IsSimple) {c : E} (hc : J.IsAtom c)
    {q : ℝ} (hq : 1 < q) :
    J.product.quadraticRepresentation (J.binaryTestOutcome c q true) =
      (Real.rpow q (2 / (J.rank : ℝ)) / (1 + q ^ 2)) • (J.binaryTestUnit c q).val := by
  have hpos : 0 < q := lt_trans zero_lt_one hq
  have hExp : Real.exp (2 * Real.log q / (J.rank : ℝ)) =
      Real.rpow q (2 / (J.rank : ℝ)) := by
    change _ = q ^ (2 / (J.rank : ℝ))
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    ring
  have ht : J.unit + (q - 1) • c = J.unit + (Real.exp (Real.log q) - 1) • c := by
    rw [Real.exp_log hpos]
  simp only [binaryTestOutcome, ite_true, J.quadratic_smul, binaryNormalizer_sq,
    binaryTestUnit, coe_expEndUnit]
  rw [ht, J.quadratic_atom_exponential hc, hExp, smul_smul]
  congr 1
  ring

/-- The map of the outcome `false` is its positive scalar times the inverse centered action. -/
theorem quadratic_binaryTestOutcome_false (_hJ : J.IsSimple) {c : E} (hc : J.IsAtom c)
    {q : ℝ} (hq : 1 < q) :
    J.product.quadraticRepresentation (J.binaryTestOutcome c q false) =
      (Real.rpow q (2 - 2 / (J.rank : ℝ)) / (1 + q ^ 2)) • (J.binaryTestUnit c q).inv := by
  have hpos : 0 < q := lt_trans zero_lt_one hq
  have hFalse : q • J.unit - (q - 1) • c =
      q • (J.unit + (Real.exp (-Real.log q) - 1) • c) := by
    rw [Real.exp_neg, Real.exp_log hpos, smul_add, smul_smul, mul_sub, mul_inv_cancel₀ hpos.ne']
    module
  have hArg :
      (2 * (-Real.log q)) • J.product.product (c - (J.rank : ℝ)⁻¹ • J.unit) =
        -((2 * Real.log q) • J.product.product (c - (J.rank : ℝ)⁻¹ • J.unit)) := by
    rw [mul_neg, neg_smul]
  have hScale : q ^ 2 * Real.exp (2 * (-Real.log q) / (J.rank : ℝ)) =
      Real.rpow q (2 - 2 / (J.rank : ℝ)) := by
    change _ = q ^ (2 - 2 / (J.rank : ℝ))
    rw [Real.rpow_sub hpos, Real.rpow_two]
    simp only [Real.rpow_def_of_pos hpos, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  simp only [binaryTestOutcome, Bool.false_eq_true, ite_false, hFalse, J.quadratic_smul,
    binaryNormalizer_sq]
  rw [J.quadratic_atom_exponential hc, hArg, ← coe_expEndUnit, expEndUnit_neg,
    smul_smul, smul_smul, mul_assoc, hScale]
  change _ = _ • (↑(J.binaryTestUnit c q)⁻¹ : End ℝ E)
  congr 1
  ring

end FiniteMemory.Jordan.EuclideanJordanData
