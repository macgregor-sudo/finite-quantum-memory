module

public import FiniteMemory.Jordan.FrameRoots
public import FiniteMemory.Jordan.RepresentationCandidate
public import FiniteMemory.Jordan.SlotWeights

/-! The half-weight bound (`SpectralUpperBound`) forces a discrete spectrum on each operator
`H_a` with `a = e_i - e_j`, for an action of the reduced structure Lie algebra. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "L" => J.product.product

def diagonalElement (a : Fin n → ℝ) (ha : ∑ i, a i = 0) : J.reducedStructureLie :=
  ⟨(2 : ℝ) • L (F.diagonal a), J.reducedStructureLie.smul_mem 2
    (J.multiplication_mem_reducedStructureLie ((F.trace_diagonal a).trans ha))⟩

def differenceElement (i j : Fin n) : J.reducedStructureLie :=
  ⟨(2 : ℝ) • L (F.difference i j), J.reducedStructureLie.smul_mem 2
    (J.multiplication_mem_reducedStructureLie (by
      rw [difference, map_sub, J.trace_atom (F.isAtom i), J.trace_atom (F.isAtom j), sub_self]))⟩

def raiseElement {i j : Fin n} {z : E} (hz : z ∈ F.slot i j) : J.reducedStructureLie :=
  ⟨F.raise i j z, F.raise_mem_reducedStructureLie hz⟩

theorem differenceElement_reverse (i j : Fin n) :
    F.differenceElement j i = -F.differenceElement i j := by
  apply Subtype.ext
  change (2 : ℝ) • L (F.difference j i) = -((2 : ℝ) • L (F.difference i j))
  simp only [difference, map_sub]
  module

theorem differenceElement_self (i : Fin n) : F.differenceElement i i = 0 := by
  apply Subtype.ext
  change (2 : ℝ) • L (F.difference i i) = 0
  rw [difference, sub_self, map_zero, smul_zero]

def differenceCoefficients (i j k : Fin n) : ℝ :=
  (if k = i then 1 else 0) - if k = j then 1 else 0

theorem differenceCoefficients_sum (i j : Fin n) :
    ∑ k, differenceCoefficients i j k = 0 := by
  simp [differenceCoefficients, Finset.sum_sub_distrib]

theorem differenceCoefficients_upper (i j k : Fin n) : differenceCoefficients i j k ≤ 1 := by
  have hi : (if k = i then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
  have hj : 0 ≤ (if k = j then (1 : ℝ) else 0) := by split <;> norm_num
  unfold differenceCoefficients
  linarith

theorem diagonalElement_differenceCoefficients (i j : Fin n) :
    F.diagonalElement (differenceCoefficients i j) (differenceCoefficients_sum i j) =
      F.differenceElement i j := by
  apply Subtype.ext
  change (2 : ℝ) • L (F.diagonal (differenceCoefficients i j)) = (2 : ℝ) • L (F.difference i j)
  congr 2
  simp only [diagonal, difference, differenceCoefficients, sub_smul, Finset.sum_sub_distrib,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The half-weight bound is imposed on `H_a` for every real traceless `a`, that is, on the whole
closed split Cartan, so it applies in either order to every pair of frame atoms. -/
def SpectralUpperBound (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) : Prop :=
  ∀ (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (m : ℝ), (∀ i, a i ≤ m) →
    ∀ μ, (s (F.diagonalElement a ha)).HasEigenvalue μ → μ.re ≤ m

theorem eigenvalue_difference_bounds (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (hs : F.SpectralUpperBound s) (i j : Fin n) (μ : ℂ)
    (hμ : (s (F.differenceElement i j)).HasEigenvalue μ) : -1 ≤ μ.re ∧ μ.re ≤ 1 := by
  have hu (k l : Fin n) (z : ℂ) (hz : (s (F.differenceElement k l)).HasEigenvalue z) : z.re ≤ 1 := by
    apply hs (differenceCoefficients k l) (differenceCoefficients_sum k l) 1
      (differenceCoefficients_upper k l) z
    rwa [F.diagonalElement_differenceCoefficients]
  have hminus : (s (F.differenceElement j i)).HasEigenvalue (-μ) := by
    obtain ⟨v, hv, hv0⟩ := ((s (F.differenceElement i j)).eigenspace μ).ne_bot_iff.mp hμ
    refine (((s (F.differenceElement j i)).eigenspace (-μ)).ne_bot_iff).mpr
      ⟨v, End.mem_eigenspace_iff.mpr ?_, hv0⟩
    rw [F.differenceElement_reverse, map_neg, LinearMap.neg_apply,
      End.mem_eigenspace_iff.mp hv, neg_smul]
  have hlow := hu j i (-μ) hminus
  rw [Complex.neg_re] at hlow
  exact ⟨by linarith, hu i j μ hμ⟩

theorem differenceElement_cube [FiniteDimensional ℂ V]
    (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (hs : F.SpectralUpperBound s) (i j : Fin n) :
    (s (F.differenceElement i j)) ^ 3 = s (F.differenceElement i j) := by
  by_cases hij : i = j
  · subst j
    rw [F.differenceElement_self, map_zero]
    simp
  obtain ⟨z, hz, hz2⟩ := F.exists_normalized_slot hJ hij
  have hzw : z ∈ F.slot j i := F.slot_comm i j ▸ hz
  let H := F.differenceElement i j
  let P := F.raiseElement hz
  let Q := F.raiseElement hzw
  obtain ⟨hP, hQ, hPQ⟩ := F.slot_sl2 hij hz hz2
  have hp : ⁅H, P⁆ = (2 : ℝ) • P := Subtype.ext hP
  have hq : ⁅H, Q⁆ = (-2 : ℝ) • Q := Subtype.ext hQ
  have hpq : ⁅P, Q⁆ = H := Subtype.ext hPQ
  have hp' : s H * s P - s P * s H = (2 : ℂ) • s P := by
    change ⁅s H, s P⁆ = (2 : ℝ) • s P
    rw [← s.map_lie, hp, map_smul]
  have hq' : s H * s Q - s Q * s H = (-2 : ℂ) • s Q := by
    rw [neg_smul]
    change ⁅s H, s Q⁆ = -((2 : ℝ) • s Q)
    rw [← neg_smul, ← s.map_lie, hq, map_smul]
  have hpq' : s H = s P * s Q - s Q * s P := by
    change s H = ⁅s P, s Q⁆
    rw [← s.map_lie, hpq]
  exact slotDiagonal_cube_eq_self (s H) (s P) (s Q)
    (by rw [← hp']; abel) (by rw [← hq']; abel) hpq'
    (fun μ hμ => F.eigenvalue_difference_bounds s hs i j μ hμ)

theorem differenceElement_lie_raise {i j : Fin n} (hij : i ≠ j) {z : E} (hz : z ∈ F.slot i j) :
    ⁅F.differenceElement i j, F.raiseElement hz⁆ = (2 : ℝ) • F.raiseElement hz := by
  apply Subtype.ext
  change ⁅(2 : ℝ) • L (F.difference i j), F.raise i j z⁆ = (2 : ℝ) • F.raise i j z
  have h := F.raise_bracket_diagonal (differenceCoefficients i j) hij hz
  have hd : F.diagonal (differenceCoefficients i j) = F.difference i j := by
    simp only [diagonal, difference, differenceCoefficients, sub_smul, Finset.sum_sub_distrib,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hd] at h
  simpa only [differenceCoefficients, hij, hij.symm, ite_true, ite_false, sub_zero, zero_sub,
    sub_neg_eq_add, one_add_one_eq_two] using h

theorem representationCandidate_atoms_sub (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (i j : Fin n) : J.representationCandidate hJ s (F.atom i) -
      J.representationCandidate hJ s (F.atom j) = s (F.differenceElement i j) := by
  have htrace : J.trace (F.difference i j) = 0 := by
    rw [difference, map_sub, J.trace_atom (F.isAtom i), J.trace_atom (F.isAtom j), sub_self]
  rw [← map_sub]
  change J.representationCandidate hJ s (F.difference i j) = _
  rw [J.representationCandidate_traceless hJ s htrace, ← map_smul]
  rfl

theorem representationCandidate_atoms_sum (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) :
    ∑ i, J.representationCandidate hJ s (F.atom i) = 1 := by
  rw [← map_sum, F.sum_eq_unit, J.representationCandidate_unit]

theorem representationCandidate_diagonalElement (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    s (F.diagonalElement a ha) = ∑ i, a i • J.representationCandidate hJ s (F.atom i) := by
  simp only [← map_smul, ← map_sum]
  change s (F.diagonalElement a ha) = J.representationCandidate hJ s (F.diagonal a)
  rw [J.representationCandidate_traceless hJ s ((F.trace_diagonal a).trans ha), ← map_smul]
  rfl

theorem commute_diagonal_multiplications (a b : Fin n → ℝ) :
    Commute (L (F.diagonal a)) (L (F.diagonal b)) := by
  apply F.linear_ext
  · intro i
    simp only [mul_apply_eq_comp, F.mul_diagonal_atom, map_smul, smul_smul]
    rw [mul_comm]
  · intro i j hij z hz
    simp only [mul_apply_eq_comp, F.mul_diagonal_slot _ hij.ne hz, map_smul, smul_smul]
    rw [mul_comm]

theorem differenceElements_commute (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (i j k l : Fin n) : Commute (s (F.differenceElement i j)) (s (F.differenceElement k l)) := by
  have hc : ⁅F.differenceElement i j, F.differenceElement k l⁆ = 0 := by
    apply Subtype.ext
    change ⁅(2 : ℝ) • L (F.difference i j), (2 : ℝ) • L (F.difference k l)⁆ = 0
    by_cases hij : i = j
    · subst j
      simp [difference]
    by_cases hkl : k = l
    · subst l
      simp [difference]
    rw [← F.diagonal_difference hij, ← F.diagonal_difference hkl, smul_lie, lie_smul, Ring.lie_def,
      (F.commute_diagonal_multiplications _ _).eq, sub_self, smul_zero, smul_zero]
  apply sub_eq_zero.mp
  change ⁅s (F.differenceElement i j), s (F.differenceElement k l)⁆ = 0
  rw [← s.map_lie, hc, map_zero]

end FiniteMemory.Jordan.EuclideanJordanData.Frame
