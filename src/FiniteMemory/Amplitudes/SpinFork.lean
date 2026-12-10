module

public import FiniteMemory.Amplitudes.SpinDominance

@[expose] public section

namespace FiniteMemory.Amplitudes
open TauCeti
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

theorem typeD_boost_repr (n : ℕ) (hn : 4 ≤ n) (k : Fin n) :
    (TypeDStd.typeDSimpleCorootBasis (K := ℂ) n hn).repr
      (typeDDiagonalCartanBasis (K := ℂ) (⟨0,by omega⟩ : Fin n)) k =
      if k.val + 2 < n then 1 else 1/2 := by
  have hj : (⟨0,by omega⟩ : Fin n) ≤ k := Nat.zero_le _
  rw [TypeDStd.typeDSimpleCorootBasis_repr_apply]
  simp [coe_typeDDiagonalCartanBasis_apply, typeDDiagonalMatrix_apply, Pi.single_apply,
    Finset.sum_ite_eq',hj]
  split_ifs <;> norm_num <;> omega

theorem typeD_unique_dominant_half (n : ℕ) (hn : 4 ≤ n)
    (μ : Module.Dual ℂ (typeDDiagonalCartan ℂ (Fin n))) :
    letI := TypeDStd.isKilling_typeD (K := ℂ) n hn
    let b := TypeDStd.lieBasis (K := ℂ) n hn
    letI := b.isCartanSubalgebra
    letI := b.isTriangularizable
    IsDominantIntegral b.base μ →
      μ (typeDDiagonalCartanBasis (K := ℂ) (⟨0,by omega⟩ : Fin n)) = 1/2 →
      ∃ k : Fin n, (k.val = n-2 ∨ k.val = n-1) ∧ μ = b.cartanBasis.dualBasis k := by
  let _ := TypeDStd.isKilling_typeD (K := ℂ) n hn
  intro b
  let _ := b.isCartanSubalgebra
  let _ := b.isTriangularizable
  intro hμ ht
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice (b.isDominantIntegral_base_iff.mp hμ)
  let c := TypeDStd.typeDSimpleCorootBasis (K := ℂ) n hn
  let H := typeDDiagonalCartanBasis (K := ℂ) (⟨0,by omega⟩ : Fin n)
  have hc (i : Fin n) : c i = b.h' i := by
    apply Subtype.ext
    exact (TypeDStd.coe_typeDSimpleCorootBasis_apply n hn i).trans (TypeDStd.lieBasis_h n hn i).symm
  let fork := Finset.univ.filter (fun i : Fin n => ¬ i.val + 2 < n)
  have hcoeff (i : Fin n) :
      (2:ℂ) * c.repr H i = ((if i ∈ fork then 1 else 2 : ℕ) : ℂ) := by
    rw [typeD_boost_repr]; simp [fork]; split_ifs <;> norm_num <;> omega
  have he := congrArg μ (c.sum_repr H)
  simp only [map_sum,map_smul,smul_eq_mul,hc,ha] at he
  have eqn : (∑ i, (((if i ∈ fork then 1 else 2 : ℕ) : ℂ) * ↑(a i))) = 1 := by
    simp_rw [← hcoeff, mul_assoc]
    rw [← Finset.mul_sum,he]
    change 2 * μ _ = 1
    rw [ht]; norm_num
  obtain ⟨j,hj,hh⟩ := spinLabel_of_twiceBoost_one fork a (by exact_mod_cast eqn)
  refine ⟨j,?_,b.cartanBasis.ext fun i => ?_⟩
  · have := (Finset.mem_filter.mp hj).2
    omega
  · conv_lhs => rw [b.cartanBasis_apply,ha,hh]
    by_cases hi : i = j <;> simp [*,Ne.symm]

end
end FiniteMemory.Amplitudes
