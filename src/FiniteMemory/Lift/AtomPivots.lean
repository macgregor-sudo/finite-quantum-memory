module

public import FiniteMemory.Lift.RankOne
public import NativeAtomSpanning

/-! Every atom is a rank-one element `xx*` with the first coordinate of `x` real, and also one with
the last coordinate real (real pivot). -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential
open AlbertSequential.NativeAnalysis

private theorem ext_albert {x y : Albert}
    (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2)
    (s0 : x.2 0 = y.2 0) (s1 : x.2 1 = y.2 1) (s2 : x.2 2 = y.2 2) : x = y := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> assumption

private theorem norm_scalar (r : ℝ) : octNormSq (octonionScalar r) = r ^ 2 := by
  rw [octonionScalar_eq_smul, ← octOne_eq_scalar, octNormSq_smul, octNormSq_one, mul_one]

private theorem norm_zero : octNormSq (0 : Octonion) = 0 := octDot_zero_left 0

theorem atom_left_real_pivot (p : Albert) (hp : IsAtom p) :
    ∃ a : ℝ, ∃ u v : Octonion, p = octDyad ![octonionScalar a, u, v] := by
  rcases eq_or_lt_of_le (isAtom_diag_nonneg hp 0) with h0 | h0
  · obtain ⟨hzero01, hzero02⟩ := isAtom_zero_row0 hp h0.symm
    have h12 := congrArg (fun x : Albert => x.1 0) (albertSharp_of_isAtom hp)
    change p.1 1 * p.1 2 - octNormSq (p.2 2) = 0 at h12
    have hos : octonionScalar 0 = (0 : Octonion) := rfl
    rcases eq_or_lt_of_le (isAtom_diag_nonneg hp 1) with h1 | h1
    · have hzero12 := (isAtom_zero_row1 hp h1.symm).2
      refine ⟨0, 0, octonionScalar (Real.sqrt (p.1 2)), ?_⟩
      apply ext_albert
      · change p.1 0 = octNormSq (octonionScalar 0)
        rw [hos, norm_zero, h0]
      · change p.1 1 = octNormSq (0 : Octonion)
        rw [norm_zero, h1]
      · change p.1 2 = octNormSq (octonionScalar (Real.sqrt (p.1 2)))
        rw [norm_scalar, Real.sq_sqrt (isAtom_diag_nonneg hp 2)]
      · change p.2 0 = octonionMul (octonionScalar 0) (octonionConj 0)
        rw [hzero01, hos, octonionMul_zero_left]
      · change p.2 1 = octonionMul (octonionScalar 0) _
        rw [hzero02, hos, octonionMul_zero_left]
      · change p.2 2 = octonionMul 0 _
        rw [hzero12, octonionMul_zero_left]
    · let s := Real.sqrt (p.1 1)
      have hs : s ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
      have hs2 : s ^ 2 = p.1 1 := Real.sq_sqrt h1.le
      refine ⟨0, octonionScalar s, s⁻¹ • octonionConj (p.2 2), ?_⟩
      apply ext_albert
      · change p.1 0 = octNormSq (octonionScalar 0)
        rw [hos, norm_zero, h0]
      · change p.1 1 = octNormSq (octonionScalar s)
        rw [norm_scalar, hs2]
      · change p.1 2 = octNormSq (s⁻¹ • octonionConj (p.2 2))
        rw [octNormSq_smul, octNormSq_conj, show octNormSq (p.2 2) = s ^ 2 * p.1 2 by
          rw [hs2]
          linarith only [h12]]
        field_simp
      · change p.2 0 = octonionMul (octonionScalar 0) _
        rw [hzero01, hos, octonionMul_zero_left]
      · change p.2 1 = octonionMul (octonionScalar 0) _
        rw [hzero02, hos, octonionMul_zero_left]
      · change p.2 2 = octonionMul (octonionScalar s) (octonionConj (s⁻¹ • octonionConj (p.2 2)))
        rw [octonionConj_smul, octonionConj_conj, octonionMul_scalar_left, smul_smul,
          mul_inv_cancel₀ hs, one_smul]
  · exact ⟨_, _, _, (isAtom_eq_octDyad hp h0).1⟩

private theorem swap02_octDyad (u v w : Octonion) :
    swap02AlbertAuto.linearEquiv (octDyad ![u, v, w]) = octDyad ![w, v, u] := by
  rw [swap02AlbertAuto_apply]
  apply ext_albert
  · rfl
  · rfl
  · rfl
  · change octonionConj (octonionMul v (octonionConj w)) = octonionMul w (octonionConj v)
    rw [octonionConj_mul, octonionConj_conj]
  · change octonionConj (octonionMul u (octonionConj w)) = octonionMul w (octonionConj u)
    rw [octonionConj_mul, octonionConj_conj]
  · change octonionConj (octonionMul u (octonionConj v)) = octonionMul v (octonionConj u)
    rw [octonionConj_mul, octonionConj_conj]

theorem atom_right_real_pivot (p : Albert) (hp : IsAtom p) :
    ∃ w v : Octonion, ∃ t : ℝ, p = octDyad ![w, v, octonionScalar t] := by
  obtain ⟨t, v, w, h⟩ := atom_left_real_pivot _ (swap02AlbertAuto.map_isAtom hp)
  exact ⟨w, v, t, swap02AlbertAuto.linearEquiv.injective (h.trans (swap02_octDyad w v _).symm)⟩

end FiniteMemory.Lift
