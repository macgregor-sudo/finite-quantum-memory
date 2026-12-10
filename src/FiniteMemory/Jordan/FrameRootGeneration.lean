module

public import FiniteMemory.Jordan.SpectralInvariant
public import FiniteMemory.Jordan.NativeInnerDerivations
public import FiniteMemory.Jordan.RestrictedRootSpaces
public import Mathlib.Algebra.Lie.Ideal

/-! The two orientations of the Peirce root operators generate the reduced
structure Lie algebra of a simple Euclidean Jordan algebra. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)

local notation "L" => J.product.product
local notation "𝔤" => J.reducedStructureLie

theorem centeredMultiplication_mem_of_contains_roots (hJ : J.IsSimple) (H : LieSubalgebra ℝ 𝔤)
    (hH : ∀ i j : Fin n, i ≠ j → ∀ z : E, ∀ hz : z ∈ F.slot i j, F.raiseElement hz ∈ H)
    (x : E) : J.centeredMultiplication hJ x ∈ H := by
  have hdiff (i j : Fin n) : F.differenceElement i j ∈ H := by
    by_cases hij : i = j
    · subst j
      rw [F.differenceElement_self]
      exact H.zero_mem
    obtain ⟨z, hz, hzsq⟩ := F.exists_normalized_slot hJ hij
    have hz' : z ∈ F.slot j i := F.slot_comm _ _ ▸ hz
    have he : ⁅F.raiseElement hz, F.raiseElement hz'⁆ = F.differenceElement i j :=
      Subtype.ext (F.slot_sl2 hij hz hzsq).2.2
    rw [← he]
    exact H.lie_mem (hH i j hij z hz) (hH j i (Ne.symm hij) z hz')
  let W := H.toSubmodule.comap (J.centeredMultiplication hJ)
  have hTop : (⊤ : Submodule ℝ E) ≤ W := by
    rw [← J.product.framePeirce_spanning F.atom F.isAtom F.orthogonal F.sum_eq_unit J.associative_inner]
    refine sup_le (iSup_le ?_) (iSup_le ?_)
    · intro i
      apply Submodule.span_le.mpr
      rintro _ rfl
      change J.centeredMultiplication hJ (F.atom i) ∈ H
      let a (j : Fin n) : ℝ := (if j = i then 1 else 0) - J.unitCoefficient (F.atom i)
      have hd : F.diagonal a = J.traceZeroPart (F.atom i) := by
        simp only [a, diagonal, J.traceZeroPart_apply, sub_smul, Finset.sum_sub_distrib,
          ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          ← Finset.smul_sum, F.sum_eq_unit]
      have ha : ∑ j, a j = 0 := by rw [← F.trace_diagonal, hd, J.trace_traceZeroPart hJ]
      have he : J.centeredMultiplication hJ (F.atom i) = (1 / 2 : ℝ) • F.diagonalElement a ha := by
        apply Subtype.ext
        change L (J.traceZeroPart (F.atom i)) = (1 / 2 : ℝ) • ((2 : ℝ) • L (F.diagonal a))
        rw [hd]
        module
      rw [he, F.diagonalElement_eq_sum_difference a ha i]
      exact H.smul_mem _ (H.toSubmodule.sum_mem fun j _ => H.smul_mem _ (hdiff j i))
    · intro ij z hz
      change J.centeredMultiplication hJ z ∈ H
      have hz' : z ∈ F.slot ij.val.2 ij.val.1 := F.slot_comm _ _ ▸ hz
      have he : J.centeredMultiplication hJ z = (1 / 2 : ℝ) • (F.raiseElement hz + F.raiseElement hz') := by
        apply Subtype.ext
        change L (J.traceZeroPart z) = (1 / 2 : ℝ) • (F.raise ij.val.1 ij.val.2 z + F.raise ij.val.2 ij.val.1 z)
        rw [J.traceZeroPart_of_trace_zero (F.trace_slot hz), F.raise_reverse ij.val.1 ij.val.2 z]
        unfold raise
        module
      rw [he]
      exact H.smul_mem _ (H.add_mem (hH _ _ ij.property.ne z hz) (hH _ _ ij.property.ne.symm z hz'))
  exact hTop Submodule.mem_top

theorem eq_top_of_contains_roots (hJ : J.IsSimple) (H : LieSubalgebra ℝ 𝔤)
    (hH : ∀ i j : Fin n, i ≠ j → ∀ z : E, ∀ hz : z ∈ F.slot i j, F.raiseElement hz ∈ H) : H = ⊤ := by
  let H₀ := H.map J.reducedStructureLie.incl
  have hcenter (x : E) : J.centeredMultiplication hJ x ∈ H :=
    F.centeredMultiplication_mem_of_contains_roots hJ H hH x
  have hZ (x : E) : L (J.traceZeroPart x) ∈ H₀ := ⟨J.centeredMultiplication hJ x, hcenter x, rfl⟩
  have hcomm (x y : E) : ⁅L x, L y⁆ ∈ H₀ := by
    have hu : L J.unit = (1 : End ℝ E) := by ext z; exact J.product.unit_left z
    have he (x : E) : L x = L (J.traceZeroPart x) + J.unitCoefficient x • (1 : End ℝ E) := by
      rw [J.traceZeroPart_apply, map_sub, map_smul, hu, sub_add_cancel]
    rw [he x, he y, add_lie, lie_add, lie_add, lie_smul, smul_lie, smul_lie, lie_smul]
    simp only [Ring.lie_def, mul_one, one_mul, sub_self, smul_zero, add_zero]
    exact H₀.lie_mem (hZ x) (hZ y)
  have hder := J.derivations_le_of_contains_inner hJ H₀ hcomm
  refine top_unique fun Z _ => ?_
  obtain ⟨D, x, hD, hx, hsum⟩ := J.mem_reducedStructureLie.mp Z.property
  let D₀ : 𝔤 := ⟨D, J.derivation_mem_reducedStructureLie hD⟩
  have he : Z = D₀ + J.centeredMultiplication hJ x := by
    apply Subtype.ext
    change Z.val = D + L (J.traceZeroPart x)
    rw [hsum, J.traceZeroPart_of_trace_zero hx]
  have hD₀ : D₀ ∈ H := by
    obtain ⟨A, hA, he⟩ := hder hD
    have ha : A = D₀ := Subtype.ext he
    rwa [ha] at hA
  rw [he]
  exact H.add_mem hD₀ (hcenter x)

theorem eq_top_of_contains_rootSubmodules (hJ : J.IsSimple) (H : LieSubalgebra ℝ 𝔤)
    (hH : ∀ p : OrderedFramePair n, F.orderedRootSubmodule p ≤ H.toSubmodule) : H = ⊤ := by
  exact F.eq_top_of_contains_roots hJ H fun i j hij _ hz => hH ⟨(i, j), hij⟩ (F.raiseElement_mem_range hz)

theorem differenceElement_mem_of_raiseSlot_mem (I : LieIdeal ℝ 𝔤) {i j : Fin n} (hij : i ≠ j)
    {z : F.slot i j} (hz0 : z.val ≠ 0) (hm : F.raiseSlot z ∈ I) :
    F.differenceElement i j ∈ I := by
  let a := Real.sqrt (J.traceForm z.val z.val / 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (half_pos (J.traceForm_self_pos hz0))
  have hs : a * a = J.traceForm z.val z.val / 2 :=
    Real.mul_self_sqrt (half_pos (J.traceForm_self_pos hz0)).le
  let w : F.slot i j := a⁻¹ • z
  have hw : F.raiseSlot w ∈ I := by
    change F.raiseSlot (a⁻¹ • z) ∈ I
    rw [map_smul]
    exact I.toSubmodule.smul_mem _ hm
  have hwsq : L w.val w.val = F.atom i + F.atom j := by
    change L (a⁻¹ • z.val) (a⁻¹ • z.val) = _
    simp only [map_smul, LinearMap.smul_apply, smul_smul,
      F.product_same_slot hij z.property z.property, ← hs]
    rw [show a⁻¹ * (a⁻¹ * (a * a)) = 1 by field_simp, one_smul]
  have hwOpp : w.val ∈ F.slot j i := F.slot_comm _ _ ▸ w.property
  have hbr : ⁅F.raiseSlot w, F.raiseElement hwOpp⁆ = F.differenceElement i j :=
    Subtype.ext (F.slot_sl2 hij w.property hwsq).2.2
  rw [← hbr, ← lie_skew, ← neg_lie]
  exact I.lie_mem hw

end FiniteMemory.Jordan.EuclideanJordanData.Frame
