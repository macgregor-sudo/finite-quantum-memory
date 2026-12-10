module

public import FiniteMemory.Amplitudes.EIVMarks
public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection

@[expose] public section
namespace FiniteMemory.Jordan.EIV
open TauCeti
noncomputable section
variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] {P : RootPairing ι K M N}
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

omit [Finite ι] [P.IsRootSystem] [P.IsReduced] in
/-- Every computed column comes from a root of the given based system.
No prior identification of a highest root or compact subsystem is needed. -/
theorem exists_markWalk_root (lab : b.support ≃ Fin 6) (A : Matrix (Fin 6) (Fin 6) ℤ)
    (hA : ∀ i j, b.cartanMatrix i j = A (lab i) (lab j)) (i : Fin 6) (w : List (Fin 6)) :
    ∃ r : ι, ∀ j : b.support, b.rootCoefficients r j = markWalk A i w (lab j) := by
  classical
  have refl (c : Marks) (r : ι) (hc : ∀ j : b.support, b.rootCoefficients r j = c (lab j))
      (k : Fin 6) : ∀ j : b.support, b.rootCoefficients (P.reflectionPerm (lab.symm k) r) j =
        markStep A c k (lab j) := by
    intro j
    rw [← b.coefficientReflection_rootCoefficients]
    by_cases h : j = lab.symm k
    · subst j
      simp only [RootPairing.Base.coefficientReflection,Matrix.columnReflection_apply_same,
        hc,Equiv.apply_symm_apply,markStep,Function.update_self,hA]
      congr 1
      exact lab.sum_comp (fun t => A t k * c t)
    · have he : lab j ≠ k := fun e => h ((Equiv.eq_symm_apply _).mpr e)
      simp [RootPairing.Base.coefficientReflection,Matrix.columnReflection_apply_of_ne _ _ h,
        markStep,he,hc]
  have go (c : Marks) (r : ι) (hc : ∀ j : b.support, b.rootCoefficients r j = c (lab j))
      (word : List (Fin 6)) : ∃ u : ι, ∀ j : b.support,
        b.rootCoefficients u j = word.foldl (markStep A) c (lab j) := by
    induction word generalizing c r with
    | nil => exact ⟨r,hc⟩
    | cons k t ih => exact ih _ _ (refl c r hc k)
  apply go _ (lab.symm i)
  intro j
  rw [b.rootCoefficients_coe]
  by_cases hj : lab j = i
  · obtain rfl : j = lab.symm i := (Equiv.eq_symm_apply _).mpr hj
    simp
  · have he : j ≠ lab.symm i := fun e => hj ((Equiv.eq_symm_apply _).mp e)
    simp [he,hj]

omit [Finite ι] [P.IsRootSystem] [P.IsReduced] in
theorem exists_eMarks_root (lab : b.support ≃ Fin 6)
    (hlab : ∀ i j, b.cartanMatrix i j = CartanMatrix.E 6 (lab i) (lab j)) :
    ∃ r : ι, ∀ j : b.support, b.rootCoefficients r j = eMarks (lab j) := by
  simpa only [reflected_columns.1] using
    exists_markWalk_root b lab _ hlab 5 [4,3,2,1,3,4,0,2,3,1]

omit [Finite ι] [P.IsRootSystem] [P.IsReduced] in
theorem exists_bMarks_root (lab : b.support ≃ Fin 6)
    (hlab : ∀ i j, b.cartanMatrix i j = CartanMatrix.B 6 (lab i) (lab j)) :
    ∃ r : ι, ∀ j : b.support, b.rootCoefficients r j = bMarks (lab j) := by
  simpa only [reflected_columns.2.1] using
    exists_markWalk_root b lab _ hlab 4 [5,3,4,2,3,1,2,0,1]

omit [Finite ι] [P.IsRootSystem] [P.IsReduced] in
theorem exists_cMarks_root (lab : b.support ≃ Fin 6)
    (hlab : ∀ i j, b.cartanMatrix i j = CartanMatrix.C 6 (lab i) (lab j)) :
    ∃ r : ι, ∀ j : b.support, b.rootCoefficients r j = cMarks (lab j) := by
  simpa only [reflected_columns.2.2] using
    exists_markWalk_root b lab _ hlab 5 [4,3,2,1,0]

end
end FiniteMemory.Jordan.EIV
