/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Capacity.SpinRankTwo
public import FiniteMemory.Jordan.OrderUnit
public import FiniteMemory.Jordan.RankTwoWitness
public import FiniteMemory.Jordan.RegularTrace

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open AlbertSequential Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)

theorem trace_quadratic_eq_peirceOne_dim {q : E} (hq : J.IsIdempotent q) :
    LinearMap.trace ℝ E (J.product.quadraticRepresentation q) = finrank ℝ (J.product.peirceOne q) := by
  apply LinearMap.IsProj.trace
  refine ⟨fun x => J.product.quadraticRepresentation_mem_peirceOne q x hq, ?_⟩
  intro x hx
  have h := (J.product.mem_peirceOne q x).mp hx
  simp only [J.product.quadraticRepresentation_apply, hq, h, two_smul, add_sub_cancel_right]

theorem twice_multiplication_eq_quadratic_complement {q : E} (hq : J.IsIdempotent q) :
    (2 : ℝ) • J.product.product q = 1 + J.product.quadraticRepresentation q -
      J.product.quadraticRepresentation (J.unit - q) := by
  have hcomp (x : E) : J.product.product (J.unit - q) x = x - J.product.product q x := by
    rw [map_sub, LinearMap.sub_apply, J.product.unit_left]
  apply LinearMap.ext
  intro x
  change (2 : ℝ) • J.product.product q x = x + J.product.quadraticRepresentation q x -
    J.product.quadraticRepresentation (J.unit - q) x
  rw [J.product.quadraticRepresentation_apply q, J.product.quadraticRepresentation_apply (J.unit - q),
    hq, J.idempotent_complement hq]
  rw [hcomp (J.product.product (J.unit - q) x), hcomp x, map_sub]
  module

theorem trace_quadratic_of_atom {q : E} (hq : J.IsAtom q) :
    LinearMap.trace ℝ E (J.product.quadraticRepresentation q) = 1 := by
  have h : J.product.quadraticRepresentation q = (J.traceBilinForm q).smulRight q := by
    apply LinearMap.ext
    intro x
    exact J.atom_compression hq x
  rw [h, LinearMap.trace_smulRight, traceBilinForm_apply, traceForm, hq.1, J.trace_atom hq]

end FiniteMemory.Jordan.EuclideanJordanData

namespace FiniteMemory.Jordan.Native

open AlbertSequential Module

theorem capacity_eq_three : data.capacity = 3 := data.capacity_eq_rank.trans rank_eq_three

theorem rankTwoCorner_dim : finrank ℝ (data.product.peirceOne cornerUnit) = 10 := by
  have hDim : finrank ℝ Glennie.Albert = 27 := by rw [← coordinateEquiv.finrank_eq, native_finrank]
  have hq : data.unit - cornerUnit = standardFrame.atom 2 := by
    rw [← standardFrame.sum_eq_unit, cornerUnit, Fin.sum_univ_three]
    abel
  have htrq : data.trace cornerUnit = 2 := by
    rw [cornerUnit, map_add, data.trace_atom (standardFrame.isAtom 0), data.trace_atom (standardFrame.isAtom 1)]
    norm_num
  have hReg := data.regularTrace_eq_rank_scaled_trace isSimple cornerUnit
  rw [hDim, rank_eq_three, htrq] at hReg
  norm_num at hReg
  change data.product.regularTrace cornerUnit = 18 at hReg
  have h := congrArg (LinearMap.trace ℝ Glennie.Albert)
    (data.twice_multiplication_eq_quadratic_complement cornerUnit_idempotent)
  rw [map_smul, smul_eq_mul, map_sub, map_add, LinearMap.trace_one, hq,
    data.trace_quadratic_eq_peirceOne_dim cornerUnit_idempotent,
    data.trace_quadratic_of_atom (standardFrame.isAtom 2), hDim] at h
  change (2 : ℝ) * data.product.regularTrace cornerUnit = _ at h
  rw [hReg] at h
  norm_num at h
  have h' : (finrank ℝ (data.product.peirceOne cornerUnit) : ℝ) = 10 := by linarith only [h]
  exact_mod_cast h'

/-- The octonionic rank-two Peirce corner has least faithful Hermitian size sixteen. -/
theorem rankTwoCorner_isLeast_embedding_dim :
    IsLeast {d : ℕ | Nonempty (FaithfulHermitianJordanEmbedding rankTwoCorner.product d)} 16 := by
  have h := rankTwoCorner.isLeast_spin_embedding_dim rankTwoCorner_simple rankTwoCorner_rank
  rw [rankTwoCorner_dim] at h
  exact h

theorem rankTwoCorner_capacity_eq_two : rankTwoCorner.capacity = 2 :=
  rankTwoCorner.capacity_eq_rank.trans rankTwoCorner_rank

end FiniteMemory.Jordan.Native
