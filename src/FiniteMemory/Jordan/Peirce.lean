module

public import FiniteMemory.Jordan.Basic

/-! The action of frame multiplications and of quadratic representations on
the individual Peirce spaces. The coefficient in the product of two elements of one off-diagonal
Peirce space uses the trace form. -/

@[expose] public section
noncomputable section

open AlbertSequential
open scoped BigOperators

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)

local notation "L" => J.product.product

def slot (i j : Fin n) : Submodule ℝ E :=
  J.product.frameJointSpace F.atom (UnitalJordanProduct.frameOffDiagonalPattern i j)

theorem slot_comm (i j : Fin n) : F.slot i j = F.slot j i :=
  congrArg (J.product.frameJointSpace F.atom) (UnitalJordanProduct.frameOffDiagonalPattern_comm i j)

theorem mul_atom_slot_left {i j : Fin n} {x : E} (hx : x ∈ F.slot i j) :
    L (F.atom i) x = (1 / 2 : ℝ) • x := by
  simpa only [UnitalJordanProduct.frameOffDiagonalPattern, true_or, ite_true] using
    (J.product.mem_frameJointSpace F.atom _).mp hx i

theorem mul_atom_slot_right {i j : Fin n} {x : E} (hx : x ∈ F.slot i j) :
    L (F.atom j) x = (1 / 2 : ℝ) • x :=
  F.mul_atom_slot_left (F.slot_comm i j ▸ hx)

theorem mul_atom_slot_other {i j k : Fin n} {x : E}
    (hx : x ∈ F.slot i j) (hki : k ≠ i) (hkj : k ≠ j) :
    L (F.atom k) x = 0 := by
  simpa only [UnitalJordanProduct.frameOffDiagonalPattern, hki, hkj, or_false, ite_false,
    zero_smul] using (J.product.mem_frameJointSpace F.atom _).mp hx k

theorem mem_slot_iff {i j : Fin n} (hij : i ≠ j) {x : E} :
    x ∈ F.slot i j ↔ x ∈ J.peirceSpace (F.atom i) (1 / 2) ∧
      x ∈ J.peirceSpace (F.atom j) (1 / 2) := by
  constructor
  · intro hx
    exact ⟨J.mem_peirceSpace.mpr (F.mul_atom_slot_left hx),
      J.mem_peirceSpace.mpr (F.mul_atom_slot_right hx)⟩
  · rintro ⟨hi, hj⟩
    have hi' := J.mem_peirceSpace.mp hi
    have hj' := J.mem_peirceSpace.mp hj
    have hs : L (F.atom i + F.atom j) (F.atom i + F.atom j) = F.atom i + F.atom j := by
      simp only [map_add, LinearMap.add_apply, (F.isAtom i).1, (F.isAtom j).1,
        F.orthogonal i j hij, F.orthogonal j i hij.symm, add_zero, zero_add]
    have hsx : L (F.atom i + F.atom j) x = x := by
      rw [map_add, LinearMap.add_apply, hi', hj']
      module
    apply (J.product.mem_frameJointSpace F.atom _).mpr
    intro k
    by_cases hki : k = i
    · subst k
      simpa [UnitalJordanProduct.frameOffDiagonalPattern] using hi'
    by_cases hkj : k = j
    · subst k
      simpa [UnitalJordanProduct.frameOffDiagonalPattern] using hj'
    have hks : L (F.atom k) (F.atom i + F.atom j) = 0 := by
      simp [F.orthogonal k i hki, F.orthogonal k j hkj]
    have hk := J.product.cross_corner_product_zero (F.atom k) (F.atom i + F.atom j)
      (F.atom k) x (F.isAtom k).1 hs hks (F.isAtom k).1 hsx
    simpa [UnitalJordanProduct.frameOffDiagonalPattern, hki, hkj] using hk

theorem slot_nonzero (hJ : J.IsSimple) {i j : Fin n} (hij : i ≠ j) :
    F.slot i j ≠ ⊥ :=
  J.product.frameOffDiagonal_ne_bot_of_simple F.atom F.isAtom F.orthogonal F.sum_eq_unit
    J.associative_inner hJ i j hij

theorem product_same_slot {i j : Fin n} (hij : i ≠ j) {x y : E}
    (hx : x ∈ F.slot i j) (hy : y ∈ F.slot i j) :
    L x y = (J.traceForm x y / 2) • (F.atom i + F.atom j) := by
  simpa only [traceForm, J.trace_eq_formal] using
    J.product.frameOffDiagonal_product_eq_trace_diag J.formallyReal F.atom (F.isAtom i)
      (F.isAtom j) (F.orthogonal i j hij) hx hy

theorem product_shared_slot {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x y : E} (hx : x ∈ F.slot i j) (hy : y ∈ F.slot j k) :
    L x y ∈ F.slot i k :=
  J.product.frameOffDiagonal_product_mem_of_shared F.atom (fun l => (F.isAtom l).1)
    F.sum_eq_unit hij hik hjk hx hy

theorem product_disjoint_slots {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hsep : ∀ r, ¬ ((r = i ∨ r = j) ∧ (r = k ∨ r = l))) {x y : E}
    (hx : x ∈ F.slot i j) (hy : y ∈ F.slot k l) :
    L x y = 0 :=
  J.product.frameOffDiagonal_product_eq_zero_of_disjoint F.atom (fun r => (F.isAtom r).1)
    F.sum_eq_unit hij hkl hsep hx hy

theorem trace_slot {i j : Fin n} {x : E} (hx : x ∈ F.slot i j) : J.trace x = 0 := by
  have h := J.traceForm_associative (F.atom i) (F.atom i) x
  have hi := F.mul_atom_slot_left hx
  simp only [traceForm, (F.isAtom i).1, hi, map_smul, smul_eq_mul, smul_smul] at h
  linarith

theorem exists_normalized_slot (hJ : J.IsSimple) {i j : Fin n} (hij : i ≠ j) :
    ∃ z ∈ F.slot i j, L z z = F.atom i + F.atom j := by
  obtain ⟨x, hx, hx0⟩ := (F.slot i j).ne_bot_iff.mp (F.slot_nonzero hJ hij)
  let a := Real.sqrt (J.traceForm x x / 2)
  have ha : 0 < a := Real.sqrt_pos.2 (half_pos (J.traceForm_self_pos hx0))
  have hasq : a * a = J.traceForm x x / 2 :=
    Real.mul_self_sqrt (half_pos (J.traceForm_self_pos hx0)).le
  refine ⟨a⁻¹ • x, (F.slot i j).smul_mem _ hx, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_smul, F.product_same_slot hij hx hx, ← hasq]
  rw [show a⁻¹ * (a⁻¹ * (a * a)) = 1 by field_simp, one_smul]

def diagonal (a : Fin n → ℝ) : E := ∑ i, a i • F.atom i

theorem trace_diagonal (a : Fin n → ℝ) : J.trace (F.diagonal a) = ∑ i, a i := by
  simp [diagonal, map_sum, map_smul, J.trace_atom (F.isAtom _)]

theorem diagonal_one : F.diagonal (fun _ => 1) = J.unit := by
  simpa only [diagonal, one_smul] using F.sum_eq_unit

theorem diagonal_square (a : Fin n → ℝ) :
    L (F.diagonal a) (F.diagonal a) = F.diagonal (fun i => a i ^ 2) :=
  J.product.square_of_orthogonal_expansion F.atom a (fun i => (F.isAtom i).1) F.orthogonal

theorem mul_diagonal_atom (a : Fin n → ℝ) (i : Fin n) :
    L (F.diagonal a) (F.atom i) = a i • F.atom i := by
  simp only [diagonal, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [F.orthogonal j i hji, smul_zero])
    (fun hi => (hi (Finset.mem_univ i)).elim), (F.isAtom i).1]

theorem mul_diagonal_slot (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) {x : E}
    (hx : x ∈ F.slot i j) : L (F.diagonal a) x = ((a i + a j) / 2) • x := by
  classical
  have hterm (k : Fin n) : a k • L (F.atom k) x =
      (if k = i then (a i / 2) • x else 0) + (if k = j then (a j / 2) • x else 0) := by
    by_cases hki : k = i
    · subst k
      simp [hij, F.mul_atom_slot_left hx, smul_smul, div_eq_mul_inv]
    by_cases hkj : k = j
    · subst k
      simp [hij.symm, F.mul_atom_slot_right hx, smul_smul, div_eq_mul_inv]
    simp [hki, hkj, F.mul_atom_slot_other hx hki hkj]
  simp only [diagonal, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  module

theorem quadratic_diagonal_atom (a : Fin n → ℝ) (i : Fin n) :
    J.product.quadraticRepresentation (F.diagonal a) (F.atom i) = (a i ^ 2) • F.atom i := by
  rw [J.product.quadraticRepresentation_apply, F.diagonal_square, F.mul_diagonal_atom,
    F.mul_diagonal_atom, map_smul, F.mul_diagonal_atom, smul_smul]
  module

theorem quadratic_diagonal_slot (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) {x : E}
    (hx : x ∈ F.slot i j) :
    J.product.quadraticRepresentation (F.diagonal a) x = (a i * a j) • x := by
  rw [J.product.quadraticRepresentation_apply, F.diagonal_square, F.mul_diagonal_slot _ hij hx,
    F.mul_diagonal_slot _ hij hx, map_smul, F.mul_diagonal_slot _ hij hx, smul_smul]
  module

theorem linear_ext {M : Type*} [AddCommGroup M] [Module ℝ M] {f g : E →ₗ[ℝ] M}
    (hd : ∀ i, f (F.atom i) = g (F.atom i))
    (he : ∀ i j, i < j → ∀ x ∈ F.slot i j, f x = g x) : f = g :=
  J.product.framePeirce_linear_ext F.atom F.isAtom F.orthogonal F.sum_eq_unit J.associative_inner hd he

/-- A frame whose distinct pairs all have a nonzero Peirce space certifies simplicity. -/
theorem simple_of_slots (hunit : J.unit ≠ 0) (hslot : ∀ i j, i ≠ j → F.slot i j ≠ ⊥) :
    J.IsSimple := by
  classical
  refine ⟨hunit, fun I hI => ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x, hx, hx0⟩ := I.ne_bot_iff.mp hbot
  let y := L x x
  have hy : y ∈ I := hI x hx x
  have hsum : ∑ k, J.traceForm (F.atom k) y = J.trace y := by
    simp only [traceForm, ← map_sum, ← LinearMap.sum_apply, F.sum_eq_unit, J.product.unit_left]
  obtain ⟨i, hi⟩ : ∃ i, J.traceForm (F.atom i) y ≠ 0 := by
    by_contra! h
    have ht : 0 < J.trace y := J.traceForm_self_pos hx0
    simp only [h, Finset.sum_const_zero] at hsum
    exact ht.ne' hsum.symm
  have hci : F.atom i ∈ I := by
    have hQ : J.product.quadraticRepresentation (F.atom i) y ∈ I := by
      rw [J.product.quadraticRepresentation_apply]
      exact I.sub_mem (I.smul_mem 2 (hI _ (hI _ hy _) _)) (hI _ hy _)
    rw [J.atom_compression (F.isAtom i)] at hQ
    simpa only [smul_smul, inv_mul_cancel₀ hi, one_smul] using
      I.smul_mem (J.traceForm (F.atom i) y)⁻¹ hQ
  have hall : ∀ j, F.atom j ∈ I := by
    intro j
    by_cases hij : i = j
    · exact hij ▸ hci
    obtain ⟨z, hz, hz0⟩ := (F.slot i j).ne_bot_iff.mp (hslot i j hij)
    have hhalf : (1 / 2 : ℝ) • z ∈ I := by
      rw [← F.mul_atom_slot_left hz, J.product.commutative]
      exact hI _ hci z
    have hzI : z ∈ I := by
      have h := I.smul_mem (2 : ℝ) hhalf
      norm_num [smul_smul] at h
      exact h
    have hz2 := hI _ hzI z
    rw [F.product_same_slot hij hz hz] at hz2
    have hpos := half_pos (J.traceForm_self_pos hz0)
    have hsum' : F.atom i + F.atom j ∈ I := by
      simpa only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] using
        I.smul_mem (J.traceForm z z / 2)⁻¹ hz2
    exact (add_sub_cancel_left (F.atom i) (F.atom j)) ▸ I.sub_mem hsum' hci
  have hslotI (i j : Fin n) : F.slot i j ≤ I := by
    intro z hz
    have hhalf : (1 / 2 : ℝ) • z ∈ I := by
      rw [← F.mul_atom_slot_left hz, J.product.commutative]
      exact hI _ (hall i) z
    have hz' := I.smul_mem (2 : ℝ) hhalf
    norm_num [smul_smul] at hz'
    exact hz'
  apply top_unique
  rw [← J.product.framePeirce_spanning F.atom F.isAtom F.orthogonal F.sum_eq_unit J.associative_inner]
  refine sup_le (iSup_le fun i => Submodule.span_le.mpr ?_)
    (iSup_le fun ij => hslotI ij.val.1 ij.val.2)
  simpa using hall i

end FiniteMemory.Jordan.EuclideanJordanData.Frame
