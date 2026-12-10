module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

namespace FiniteMemory.Amplitudes

/-- In the simple-coroot expansion of twice the first orthogonal coordinate,
the spin nodes have coefficient one and all other nodes coefficient two. -/
theorem spinLabel_of_twiceBoost_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (fork : Finset ι) (label : ι → ℕ)
    (h : ∑ i, (if i ∈ fork then 1 else 2) * label i = 1) :
    ∃ j ∈ fork, ∀ i, label i = if i = j then 1 else 0 := by
  classical
  let w (i : ι) := (if i ∈ fork then 1 else 2) * label i
  change ∑ i, w i = 1 at h
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! hn
    simp [hn] at h
  have split := Finset.sum_erase_add (s := Finset.univ) w (Finset.mem_univ j)
  have hj1 : w j = 1 := by omega
  have hz : ∑ i ∈ Finset.univ.erase j, w i = 0 := by omega
  have hm : j ∈ fork := by
    by_contra hn
    simp [w,hn] at hj1
  refine ⟨j,hm,fun i => ?_⟩
  by_cases hi : i = j
  · subst i
    simpa [w,hm] using hj1
  · have hi0 := (Finset.sum_eq_zero_iff.mp hz) i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
    by_cases hf : i ∈ fork <;> simpa [w,hf,hi] using hi0

end FiniteMemory.Amplitudes
