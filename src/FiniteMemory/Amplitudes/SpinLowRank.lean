module

public import FiniteMemory.Amplitudes.SpinExtremal

@[expose] public section
namespace FiniteMemory.Amplitudes
open TauCeti Module
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-- Simple coroots in the split orthogonal Cartan, including D₂ and D₃.
The final coroot is the sum, the others are consecutive differences. -/
def forkCoroot (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    typeDDiagonalCartan ℂ (Fin n) :=
  typeDDiagonalEquiv (if h : i.val + 1 < n then
    Pi.single i 1 - Pi.single ⟨i.val+1,h⟩ 1
    else Pi.single ⟨n-2,by omega⟩ 1 + Pi.single ⟨n-1,by omega⟩ 1)

theorem low_fork_boost (n : ℕ) (hn : n = 2 ∨ n = 3) :
    ∑ i : Fin n, (if i.val + 2 < n then (2:ℂ) else 1) • forkCoroot n (by omega) i =
      (2:ℂ) • typeDDiagonalCartanBasis (K := ℂ) (⟨0,by omega⟩ : Fin n) := by
  have projection (i : Fin n) : typeDDiagonalCartanBasis (K := ℂ) i =
      typeDDiagonalEquiv (Pi.single i 1) := by apply Subtype.ext; simp
  rw [projection]
  apply (typeDDiagonalEquiv (K := ℂ) (ι := Fin n)).symm.injective
  simp only [map_sum,map_smul,forkCoroot,LinearEquiv.symm_apply_apply]
  rcases hn with rfl|rfl <;> ext j <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two,Fin.sum_univ_three,Pi.single_apply]

theorem low_fork_dominant_half (n : ℕ) (hn : n = 2 ∨ n = 3)
    (μ : Module.Dual ℂ (typeDDiagonalCartan ℂ (Fin n)))
    (hdom : ∀ i, ∃ a : ℕ, μ (forkCoroot n (by omega) i) = a)
    (hhalf : μ (typeDDiagonalCartanBasis (K := ℂ) (⟨0,by omega⟩ : Fin n)) = 1/2) :
    ∃ j : Fin n, (j.val = n-2 ∨ j.val = n-1) ∧
      ∀ i, μ (forkCoroot n (by omega) i) = if i = j then 1 else 0 := by
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice hdom
  let fork := Finset.univ.filter fun i : Fin n => ¬i.val + 2 < n
  have he := congrArg μ (low_fork_boost n hn)
  simp only [map_sum,map_smul,smul_eq_mul,ha,hhalf] at he
  have hcoef (i : Fin n) : (((if i ∈ fork then 1 else 2 : ℕ) : ℂ)) =
      (if i.val + 2 < n then (2:ℂ) else 1) := by simp [fork]; split_ifs <;> norm_num <;> omega
  have hh : ∑ i, (((if i ∈ fork then 1 else 2 : ℕ) : ℂ) * ↑(a i)) = 1 := by
    simp_rw [hcoef]
    simpa [hhalf] using he
  obtain ⟨j,hj,h⟩ := spinLabel_of_twiceBoost_one fork a (by exact_mod_cast hh)
  refine ⟨j,?_,fun i => ?_⟩
  · have := (Finset.mem_filter.mp hj).2; omega
  · rw [ha,h]; split_ifs <;> norm_num

/-- On both exterior highest vectors the absolute simple-coroot
coordinates are the last and penultimate unit vectors, including D₂ and D₃.
Here "absolute" means of the complexified Lie algebra, not restricted. -/
theorem low_fork_extremal_labels (n : ℕ) (hn : n = 2 ∨ n = 3) (i : Fin n) :
    let j : Fin n := ⟨n-1,by omega⟩
    let k : Fin n := ⟨n-2,by omega⟩
    let val (s : Finset (Fin n)) := typeDWeightEquiv (spinWeight ℂ s) (forkCoroot n (by omega) i)
    val Finset.univ = (if i = j then 1 else 0) ∧
    val (Finset.univ.erase j) = (if i = k then 1 else 0) := by
  dsimp only
  simp only [typeDWeightEquiv_apply,forkCoroot]
  rcases hn with rfl|rfl <;> fin_cases i <;>
    norm_num [Fin.sum_univ_two,Fin.sum_univ_three,spinWeight_apply,Pi.single_apply,
      typeDDiagonalMatrix_apply]

theorem halfSpin_pair_degree (n : ℕ) (hn : 2 ≤ n) :
    let P := splitEvenPolarization ℂ n
    finrank ℂ (spinPlus _ P) = 2^(n-1) ∧ finrank ℂ (spinMinus _ P) = 2^(n-1) := by
  intro P
  rw [finrank_spinPlus,finrank_spinMinus _ (splitEvenPolarization_W_ne_bot (K := ℂ) (by omega : n ≠ 0)),
    finrank_splitEvenPolarization_W]
  exact ⟨rfl,rfl⟩

end
end FiniteMemory.Amplitudes
