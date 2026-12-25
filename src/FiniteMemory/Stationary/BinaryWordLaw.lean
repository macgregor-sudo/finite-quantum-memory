/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.UnsharpBinaryFilters
public import FiniteMemory.Stationary.SpanningAtomDensity
public import FiniteMemory.Stationary.JordanMenus
public import FiniteMemory.Albert.DenseMinimal

/-! Sequential unsharp binary measurements started from the maximally mixed state, the identity
element divided by the rank. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open FiniteMemory.Tools Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {m : ℕ} (c : Fin m → E) (q : ℝ) (weight : Fin m → ℝ)

def binaryTestLetter (a : Fin m × Bool) : End ℝ E :=
  weight a.1 • J.product.quadraticRepresentation (J.binaryTestOutcome (c a.1) q a.2)

private theorem binaryTestWord_maps_cone (hweight : ∀ s, 0 < weight s)
    (w : List (Fin m × Bool)) {x : E} (hx : x ∈ J.cone) :
    wordMap (J.binaryTestLetter c q weight) w x ∈ J.cone := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih =>
    apply ih
    exact J.product.nonnegative_smul_mem_squareCone _ (J.quadratic_mem_cone _ hx)
      _ (hweight a.1).le

/-- Word probabilities of the recorded settings and outcomes, starting at the normalized identity
element. -/
def binaryTestLaw (hJ : J.IsSimple) (hweight : ∀ s, 0 < weight s) : WordLaw (Fin m × Bool) where
  weight w := J.trace (wordMap (J.binaryTestLetter c q weight) w ((J.rank : ℝ)⁻¹ • J.unit))
  nonneg w := by
    exact J.trace_nonnegative_of_cone
      (binaryTestWord_maps_cone J c q weight hweight w (J.tracial_start_mem_states hJ).1)
  empty := (J.tracial_start_mem_states hJ).2

def binaryTestModel (hJ : J.IsSimple) (hweight : ∀ s, 0 < weight s) :
    LinearModel (J.binaryTestLaw c q weight hJ hweight) E where
  letter := J.binaryTestLetter c q weight
  start := (J.rank : ℝ)⁻¹ • J.unit
  readout := J.trace
  eval _ := rfl

private theorem sum_binaryTestLetter_unit (hc : ∀ s, J.IsAtom (c s))
    (hsum : ∑ s, weight s = 1) :
    (∑ a : Fin m × Bool, J.binaryTestLetter c q weight a J.unit) = J.unit := by
  rw [Fintype.sum_prod_type]
  simp only [binaryTestLetter, LinearMap.smul_apply, J.product.quadraticRepresentation_unit,
    ← Finset.smul_sum, J.binaryTestOutcome_complete (hc _), ← Finset.sum_smul, hsum, one_smul]

private theorem trace_binaryTestLetter (a : Fin m × Bool) (x : E) :
    J.trace (J.binaryTestLetter c q weight a x) =
      J.traceForm (J.binaryTestLetter c q weight a J.unit) x := by
  simp only [binaryTestLetter, LinearMap.smul_apply, J.product.quadraticRepresentation_unit,
    map_smul, J.trace_quadratic_left]
  simp only [traceForm, map_smul, LinearMap.smul_apply]

private theorem binaryTestLetter_true (hJ : J.IsSimple) (hc : ∀ s, J.IsAtom (c s))
    (hq : 1 < q) (s : Fin m) :
    J.binaryTestLetter c q weight (s, true) =
      (weight s * (Real.rpow q (2 / (J.rank : ℝ)) / (1 + q ^ 2))) • (J.binaryTestUnit (c s) q).val := by
  rw [binaryTestLetter, J.quadratic_binaryTestOutcome_true hJ (hc s) hq, smul_smul]

private theorem binaryTestLetter_false (hJ : J.IsSimple) (hc : ∀ s, J.IsAtom (c s))
    (hq : 1 < q) (s : Fin m) :
    J.binaryTestLetter c q weight (s, false) =
      (weight s * (Real.rpow q (2 - 2 / (J.rank : ℝ)) / (1 + q ^ 2))) •
        (J.binaryTestUnit (c s) q).inv := by
  rw [binaryTestLetter, J.quadratic_binaryTestOutcome_false hJ (hc s) hq, smul_smul]

private theorem binaryTestLetter_scale_pos (hq : 1 < q) {s : Fin m} (hs : 0 < weight s) (x : ℝ) :
    0 < weight s * (Real.rpow q x / (1 + q ^ 2)) := by
  have hq' : 0 < q := zero_lt_one.trans hq
  exact mul_pos hs (div_pos (Real.rpow_pos_of_pos hq' _) (by positivity))

private theorem mem_closedWordSemigroup_of_letter_smul {A : Type*} {p : WordLaw A}
    (L : LinearModel p E) (a : A) {r : ℝ} (hr : 0 < r) {T : End ℝ E}
    (h : L.letter a = r • T) : T ∈ L.closedWordSemigroup := by
  have hmem := L.smul_wordMap_mem_closedWordSemigroup [a] (inv_pos.mpr hr)
  simpa [LinearModel.wordMap, h, smul_smul, hr.ne'] using hmem

theorem binaryTestModel_dense (hJ : J.IsSimple) (b : Basis ι ℝ E) (hc : ∀ s, J.IsAtom (c s))
    (hspan : Submodule.span ℝ (Set.range c) = ⊤) (hq : 1 < q) (hweight : ∀ s, 0 < weight s) :
    (J.binaryTestModel c q weight hJ hweight).DenseWordUnitsIn b J.coneGroup := by
  let L := J.binaryTestModel c q weight hJ hweight
  apply J.coneGroup_le_relativeZariskiSubgroup_of_spanning_trace_one hJ b c hspan
    (fun s => J.trace_atom (hc s)) (2 * Real.log q)
    (ne_of_gt (mul_pos (by norm_num) (Real.log_pos hq))) (L.wordUnits ⊓ J.coneGroup)
  intro s
  change J.binaryTestUnit (c s) q ∈ L.wordUnits ⊓ J.coneGroup
  refine ⟨⟨?_, ?_⟩, J.binaryTestUnit_mem_coneGroup hJ (hc s) q⟩
  · exact mem_closedWordSemigroup_of_letter_smul L (s, true)
      (binaryTestLetter_scale_pos q weight hq (hweight s) _)
      (J.binaryTestLetter_true c q weight hJ hc hq s)
  · exact mem_closedWordSemigroup_of_letter_smul L (s, false)
      (binaryTestLetter_scale_pos q weight hq (hweight s) _)
      (J.binaryTestLetter_false c q weight hJ hc hq s)

theorem binaryTestModel_letters (hJ : J.IsSimple) (hc : ∀ s, J.IsAtom (c s))
    (hq : 1 < q) (hweight : ∀ s, 0 < weight s) (a : Fin m × Bool) :
    ∃ (r : ℝ) (g : (End ℝ E)ˣ),
      0 < r ∧ g ∈ J.coneGroup ∧ (J.binaryTestModel c q weight hJ hweight).letter a = r • g.val := by
  rcases a with ⟨s, o⟩
  have hg := J.binaryTestUnit_mem_coneGroup hJ (hc s) q
  cases o
  · exact ⟨_, (J.binaryTestUnit (c s) q)⁻¹,
      binaryTestLetter_scale_pos q weight hq (hweight s) _, J.coneGroup.inv_mem hg,
      J.binaryTestLetter_false c q weight hJ hc hq s⟩
  · exact ⟨_, J.binaryTestUnit (c s) q,
      binaryTestLetter_scale_pos q weight hq (hweight s) _, hg,
      J.binaryTestLetter_true c q weight hJ hc hq s⟩

theorem binaryTestLaw_normalized_stationary (hJ : J.IsSimple) (hc : ∀ s, J.IsAtom (c s))
    (hsum : ∑ s, weight s = 1) (hweight : ∀ s, 0 < weight s)
    (hmin : (J.binaryTestModel c q weight hJ hweight).Minimal) :
    (J.binaryTestLaw c q weight hJ hweight).Normalized ∧
      (J.binaryTestLaw c q weight hJ hweight).Stationary := by
  let L := J.binaryTestModel c q weight hJ hweight
  have hu := J.sum_binaryTestLetter_unit c q weight hc hsum
  refine ⟨(L.normalized_iff hmin.1).mpr ?_, (L.stationary_iff hmin.2).mpr ?_⟩
  · ext x
    change (∑ a : Fin m × Bool, J.trace.comp (J.binaryTestLetter c q weight a)) x = J.trace x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, J.trace_binaryTestLetter c q weight]
    change (∑ a : Fin m × Bool, J.trace (J.product.product (J.binaryTestLetter c q weight a J.unit) x)) = _
    rw [← map_sum]
    simp only [← LinearMap.sum_apply, ← map_sum, hu, J.product.unit_left]
  · change (∑ a : Fin m × Bool, J.binaryTestLetter c q weight a ((J.rank : ℝ)⁻¹ • J.unit)) =
      (J.rank : ℝ)⁻¹ • J.unit
    simp only [map_smul, ← Finset.smul_sum, hu]

end FiniteMemory.Jordan.EuclideanJordanData
