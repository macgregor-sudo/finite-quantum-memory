module

public import FiniteMemory.Amplitudes.SpinCartan
public import FiniteMemory.Amplitudes.SpinLabels

@[expose] public section

namespace FiniteMemory.Amplitudes
open TauCeti
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

theorem fin_difference_sum {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n+1) → A) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (Fin.last n) := by
  have h := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  rw [Finset.sum_sub_distrib]
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h)

theorem typeB_h_eq (n : ℕ) (i : Fin (n+1)) :
    (typeBLieBasis (K := ℂ) n).h' i = typeBDiagonalEquiv (typeBSimpleCorootCoordinate i) := by
  apply Subtype.ext
  exact (show (typeBLieBasis (K := ℂ) n).h i = typeBSimpleCorootGenerator i by simp).trans
    (typeBSimpleCorootGenerator_eq_diagonal i)

theorem typeB_boost_coroot_sum (n : ℕ) :
    let H := (typeBLieBasis (K := ℂ) n).h'
    (∑ i : Fin n, (2:ℂ) • H i.castSucc) + H (Fin.last n) =
      (2:ℂ) • typeBDiagonalCartanBasis (K := ℂ) (0 : Fin (n+1)) := by
  dsimp only
  simp_rw [typeB_h_eq, typeBSimpleCorootCoordinate_castSucc, typeBSimpleCorootCoordinate_last]
  have he (i : Fin (n+1)) : typeBDiagonalEquiv (K := ℂ) (Pi.single i 1) =
      typeBDiagonalCartanBasis (K := ℂ) i := by apply Subtype.ext; simp
  simp only [map_sub,he,two_smul,map_add]
  rw [Finset.sum_add_distrib,fin_difference_sum]
  abel

/-- Among all dominant integral absolute weights, only the terminal spin
highest weight restricts to one half on the Lorentz boost.
Here "absolute" means of the complexified Lie algebra, not restricted. -/
theorem typeB_unique_dominant_half (n : ℕ) (μ : Module.Dual ℂ (typeBDiagonalCartan ℂ (Fin (n+1)))) :
    let b := typeBLieBasis (K := ℂ) n
    letI := b.isCartanSubalgebra
    letI := b.isTriangularizable
    IsDominantIntegral b.base μ →
      μ (typeBDiagonalCartanBasis (K := ℂ) (0 : Fin (n+1))) = 1/2 →
      μ = b.cartanBasis.dualBasis (Fin.last n) := by
  intro b
  let _ := b.isCartanSubalgebra
  let _ := b.isTriangularizable
  intro hμ ht
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice ((b.isDominantIntegral_base_iff.mp hμ))
  have hh := congrArg μ (typeB_boost_coroot_sum n)
  change μ ((∑ i : Fin n, (2:ℂ) • b.h' i.castSucc) + b.h' (Fin.last n)) = _ at hh
  simp only [map_add,map_sum,map_smul,smul_eq_mul,ha,ht] at hh
  have hnat : 2 * (∑ i : Fin n, a i.castSucc) + a (Fin.last n) = 1 := by
    rw [← Finset.mul_sum] at hh
    norm_num at hh
    exact_mod_cast hh
  have hzero : ∑ i : Fin n, a i.castSucc = 0 := by omega
  have hlast : a (Fin.last n) = 1 := by omega
  apply b.cartanBasis.ext
  intro i
  conv_lhs => rw [b.cartanBasis_apply]
  rw [ha]
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [hlast]
  · have h := Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i)
    simp [h,Fin.castSucc_ne_last]

end
end FiniteMemory.Amplitudes
