/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Capacity.SpinEmbedding
public import FiniteMemory.Jordan.SpinLower

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open AlbertSequential Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)

theorem traceless_dim_ge_two_of_rankTwo (hJ : J.IsSimple) (hr : J.rank = 2) : 2 ≤ finrank ℝ J.traceless := by
  obtain ⟨F₀⟩ := Classical.choose_spec J.exists_frame
  let F : J.Frame 2 := hr ▸ F₀
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨z, hz, hz0⟩ := (F.slot 0 1).ne_bot_iff.mp (F.slot_nonzero hJ h01)
  let m := F.atom 0 - F.atom 1
  have hm0 : m ≠ 0 := by
    intro h
    have he : F.atom 0 = F.atom 1 := sub_eq_zero.mp h
    have hc := F.orthogonal 0 1 h01
    rw [← he, (F.isAtom 0).1] at hc
    exact (F.isAtom 0).2.1 hc
  let a : J.traceless := ⟨m, by
    change J.trace (F.atom 0 - F.atom 1) = 0
    rw [map_sub, J.trace_atom (F.isAtom 0), J.trace_atom (F.isAtom 1), sub_self]⟩
  let b : J.traceless := ⟨z, F.trace_slot hz⟩
  have hab : inner ℝ a b = 0 := by
    change inner ℝ m z = 0
    rw [J.inner_eq_unitScale_traceForm hJ]
    have ht : J.traceForm m z = 0 := by
      change J.traceBilinForm (F.atom 0 - F.atom 1) z = 0
      rw [map_sub, LinearMap.sub_apply, traceBilinForm_apply, traceBilinForm_apply, traceForm, traceForm,
        F.mul_atom_slot_left hz, F.mul_atom_slot_right hz, sub_self]
    rw [ht, mul_zero]
  have ha0 : a ≠ 0 := fun h => hm0 (congrArg Subtype.val h)
  have hb0 : b ≠ 0 := fun h => hz0 (congrArg Subtype.val h)
  have hLI : LinearIndependent ℝ (![a, b] : Fin 2 → J.traceless) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first | exact (hij rfl).elim | exact hab | exact (real_inner_comm a b).trans hab
  simpa using hLI.fintype_card_le_finrank

/-- Coordinates for the canonical rank-two spin factor, using the source Hilbert space on
the traceless part after rescaling by the norm of the Jordan unit. -/
def spinFactorCoordinates_of_rankTwo (hJ : J.IsSimple) (hr : J.rank = 2) :
    SpinFactorCoordinates J.product J.traceless := by
  let α := inner ℝ J.unit J.unit
  let c := Real.sqrt α
  let t := J.unitCoefficient
  have hα : 0 < α := real_inner_self_pos.mpr hJ.1
  have hc : 0 < c := Real.sqrt_pos.mpr hα
  have ht : t J.unit = 1 := inv_mul_cancel₀ (J.trace_unit_ne_zero hJ)
  have htu (u : J.traceless) : t u = 0 := by
    rw [J.unitCoefficient_apply, show J.trace (u : E) = 0 from u.property, mul_zero]
  let C : E ≃ₗ[ℝ] ℝ × J.traceless := {
    toFun x := (t x, ⟨c⁻¹ • J.traceZeroPart x, by
      change J.trace (c⁻¹ • J.traceZeroPart x) = 0
      rw [map_smul, J.trace_traceZeroPart hJ, smul_zero]⟩)
    invFun p := p.1 • J.unit + c • p.2.val
    left_inv x := by
      change t x • J.unit + c • (c⁻¹ • J.traceZeroPart x) = x
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, J.traceZeroPart_apply]
      abel
    right_inv p := by
      have hs : t (p.1 • J.unit + c • p.2.val) = p.1 := by
        rw [map_add, map_smul, map_smul, ht, htu, smul_zero, add_zero, smul_eq_mul, mul_one]
      apply Prod.ext hs
      apply Subtype.ext
      change c⁻¹ • J.traceZeroPart (p.1 • J.unit + c • p.2.val) = p.2.val
      rw [J.traceZeroPart_apply, hs, show p.1 • J.unit + c • p.2.val - p.1 • J.unit = c • p.2.val by abel,
        smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    map_add' x y := by
      apply Prod.ext (map_add t x y)
      apply Subtype.ext
      change c⁻¹ • J.traceZeroPart (x + y) = c⁻¹ • J.traceZeroPart x + c⁻¹ • J.traceZeroPart y
      rw [map_add, smul_add]
    map_smul' r x := by
      apply Prod.ext (map_smul t r x)
      apply Subtype.ext
      change c⁻¹ • J.traceZeroPart (r • x) = r • (c⁻¹ • J.traceZeroPart x)
      rw [map_smul, smul_comm] }
  have hinv (r : ℝ) (w : J.traceless) : C.symm (r, w) = r • J.unit + c • w.val := rfl
  have hprod (u v : J.traceless) : J.product.product (c • u.val) (c • v.val) = inner ℝ u v • J.unit := by
    have htrace (w : J.traceless) : J.trace (c • w.val) = 0 := by
      rw [map_smul, show J.trace w.val = 0 from w.property, smul_zero]
    have hh := J.inner_eq_unitScale_traceForm hJ (c • u.val) (c • v.val)
    rw [J.trace_unit, hr, Nat.cast_ofNat, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at hh
    have hcc : c * c = α := Real.mul_self_sqrt hα.le
    rw [hcc] at hh
    have hscale : J.traceForm (c • u.val) (c • v.val) / 2 = inner ℝ u v := by
      apply mul_left_cancel₀ hα.ne'
      change α * (J.traceForm (c • u.val) (c • v.val) / 2) = α * inner ℝ u.val v.val
      rw [hh]
      ring
    rw [rankTwo_traceless_product hr (htrace u) (htrace v), hscale]
  have hright (x : E) : J.product.product x J.unit = x :=
    (J.product.commutative x J.unit).trans (J.product.unit_left x)
  refine ⟨C, ?_, fun x y => ?_⟩
  · apply C.symm.injective
    rw [C.symm_apply_apply, hinv, one_smul]
    change J.unit = J.unit + c • (0 : E)
    rw [smul_zero, add_zero]
  · let a := (C x).1
    let b := (C y).1
    let u := (C x).2
    let v := (C y).2
    have hx : x = a • J.unit + c • u.val := (C.symm_apply_apply x).symm
    have hy : y = b • J.unit + c • v.val := (C.symm_apply_apply y).symm
    apply C.symm.injective
    rw [C.symm_apply_apply, hinv]
    change J.product.product x y = (a * b + inner ℝ u v) • J.unit + c • (a • v.val + b • u.val)
    calc
      _ = J.product.product (a • J.unit + c • u.val) (b • J.unit + c • v.val) :=
        congrArg₂ (fun x y => J.product.product x y) hx hy
      _ = a • (b • J.unit + c • v.val) + (b • (c • u.val) + inner ℝ u v • J.unit) := by
        calc
          _ = a • J.product.product J.unit (b • J.unit + c • v.val) +
              J.product.product (c • u.val) (b • J.unit + c • v.val) := by
            rw [J.product.product.map_add, LinearMap.add_apply, J.product.product.map_smul, LinearMap.smul_apply]
          _ = _ := by
            rw [J.product.unit_left, (J.product.product (c • u.val)).map_add,
              (J.product.product (c • u.val)).map_smul, hright, hprod]
      _ = _ := by
        module

/-- Least complex dimension of the faithful Jordan representations by Hermitian matrices of a
simple rank-two algebra. This is the dimension of the Clifford system of least size. -/
theorem isLeast_spin_embedding_dim (hJ : J.IsSimple) (hr : J.rank = 2) :
    IsLeast {d : ℕ | Nonempty (FaithfulHermitianJordanEmbedding J.product d)}
      (2 ^ ((finrank ℝ E - 1) / 2)) := by
  refine ⟨?_, fun _ ⟨e⟩ => spin_embedding_dim_lower e hJ hr⟩
  change Nonempty (FaithfulHermitianJordanEmbedding J.product (2 ^ ((finrank ℝ E - 1) / 2)))
  have ht := J.finrank_traceless_add_one hJ
  have he : finrank ℝ J.traceless = finrank ℝ E - 1 := by omega
  simpa only [he] using (J.spinFactorCoordinates_of_rankTwo hJ hr).exists_sharpEmbedding
    (J.traceless_dim_ge_two_of_rankTwo hJ hr)

end FiniteMemory.Jordan.EuclideanJordanData
