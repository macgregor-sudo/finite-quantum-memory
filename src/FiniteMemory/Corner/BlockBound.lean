/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.Support

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator
open Matrix

variable {d : ℕ}

private theorem exists_fixed_vector_of_psd_norm_one {X : ComplexMatrix d} (hd : 0 < d)
    (hX : X.PosSemidef) (hNorm : ‖X‖ = 1) :
    ∃ v : Fin d → ℂ, v ≠ 0 ∧ X *ᵥ v = v := by
  classical
  let H := hX.isHermitian
  let z : Fin d → ℂ := fun i => (H.eigenvalues i : ℂ)
  have hz : ‖z‖ = 1 := (norm_eq_norm_eigenvalues H).symm.trans hNorm
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ H.eigenvalues
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hn (i : Fin d) : ‖z i‖ = H.eigenvalues i := by
    exact Complex.norm_real _ |>.trans (Real.norm_of_nonneg (hX.eigenvalues_nonneg i))
  have hupper : H.eigenvalues j ≤ 1 := by
    rw [← hn, ← hz]
    exact norm_le_pi_norm z j
  have hlower : 1 ≤ H.eigenvalues j := by
    rw [← hz]
    exact (pi_norm_le_iff_of_nonneg (hX.eigenvalues_nonneg j)).mpr fun i =>
      (hn i).trans_le (hmax i (Finset.mem_univ i))
  have he := le_antisymm hupper hlower
  let v := H.eigenvectorBasis j
  refine ⟨⇑v, ?_, ?_⟩
  · intro h
    have hv : v = 0 := WithLp.ofLp_injective 2 h
    have hvn := H.eigenvectorBasis.norm_eq_one j
    change ‖v‖ = 1 at hvn
    simp [hv] at hvn
  · rw [H.mulVec_eigenvectorBasis, he, one_smul]

/-- Norm-one positive effects in a resolution of the identity require mutually independent
fixed vectors. This bounds the number of diagonal block projections after any unital
complete order embedding. -/
theorem cardinal_le_of_positive_partition_of_one {ι : Type*} [Fintype ι] (hd : 0 < d)
    (E : ι → ComplexMatrix d) (hPSD : ∀ i, (E i).PosSemidef) (hNorm : ∀ i, ‖E i‖ = 1)
    (hSum : ∑ i, E i = 1) : Fintype.card ι ≤ d := by
  classical
  choose v hvne hvfix using fun i => exists_fixed_vector_of_psd_norm_one hd (hPSD i) (hNorm i)
  have hErase (i : ι) : ∑ k ∈ Finset.univ.erase i, E k = 1 - E i :=
    eq_sub_of_add_eq ((Finset.sum_erase_add _ E (Finset.mem_univ i)).trans hSum)
  have hvzero (i j : ι) (hij : j ≠ i) : E j *ᵥ v i = 0 := by
    have hMem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
    have hRest : (1 - E i - E j).PosSemidef := by
      rw [← hErase i, show (∑ k ∈ Finset.univ.erase i, E k) - E j =
        ∑ k ∈ (Finset.univ.erase i).erase j, E k from
          sub_eq_of_eq_add (Finset.sum_erase_add _ E hMem).symm]
      exact Matrix.posSemidef_sum _ (fun a _ => hPSD a)
    apply mulVec_eq_zero_of_pos_bound (hPSD j) hRest
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hvfix i, sub_self]
  have hIndep : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    let L := (E i).mulVecLin
    have h := congrArg L ha
    rw [map_sum, map_zero] at h
    have hSingle : (∑ j, L (a j • v j)) = a i • v i := by
      rw [Finset.sum_eq_single i]
      · rw [map_smul]
        exact congrArg (a i • ·) (hvfix i)
      · intro j _ hij
        rw [map_smul]
        change a j • (E i *ᵥ v j) = 0
        rw [hvzero j i (Ne.symm hij), smul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hSingle] at h
    exact (smul_eq_zero.mp h).resolve_right (hvne i)
  simpa using hIndep.fintype_card_le_finrank

end FiniteMemory
