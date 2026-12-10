module

public import FiniteMemory.Amplitudes.CartanBasis
public import TauCeti.Algebra.Lie.Killing.Perfect

@[expose] public section
noncomputable section

open LieAlgebra LieModule Module TauCeti
namespace FiniteMemory.Amplitudes

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
variable {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
  [FiniteDimensional ℂ M]

private theorem irreducible_weight_real [LieModule.IsIrreducible ℂ L M]
    (base : (IsKilling.rootSystem H).Base) (x : H)
    (hroot : ∀ j ∈ base.support, (((IsKilling.rootSystem H).root j) x).im = 0)
    (χ : Weight ℂ H M) : (χ x).im = 0 := by
  classical
  obtain ⟨μ,v,hv,hg⟩ := exists_isHighestWeightVector_and_lieSpan_eq_top (M := M) base
  have same (ω : Weight ℂ H M) : (ω x).im = (μ x).im := by
    have hc := sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
      hv hg (chi := (ω : Dual ℂ H)) (by simpa using ω.genWeightSpace_ne_bot)
    obtain ⟨f,hf⟩ := (mem_posRootCone _ _).mp hc
    have h := congrArg (fun m : Dual ℂ H => (m x).im) hf
    simp only [LinearMap.sub_apply, Complex.sub_im, LinearMap.sum_apply, LinearMap.smul_apply,
      Complex.im_sum, Complex.im_nsmul] at h
    have hs : ∑ j ∈ base.support, f j • (((IsKilling.rootSystem H).root j) x).im = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hroot j hj, smul_zero]
    change (μ x).im - (ω x).im = _ at h
    linarith
  have ht : LinearMap.trace ℂ M (toEnd ℂ L M (x : L)) = 0 := by
    apply trace_toEnd_eq_zero_of_mem_lcs ℂ L M le_rfl
    apply derivedSeries_le_lowerCentralSeries ℂ L 1
    rw [derivedSeries_one_eq_top_of_isKilling]
    exact LieSubmodule.mem_top _
  obtain ⟨b,w,_,hw⟩ := exists_cartanBasis (L := L) (H := H) (M := M) rfl
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace] at ht
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, toEnd_apply_apply, hw, map_smul, Finsupp.smul_apply,
    b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at ht
  have hh := congrArg Complex.im ht
  simp only [Complex.im_sum, Complex.zero_im, same, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hh
  have hpos : 0 < finrank ℂ M := by
    have := LieModule.nontrivial_of_isIrreducible (R := ℂ) (L := L) (M := M)
    exact Module.finrank_pos
  rw [same]
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hpos.ne')

/-- Reality of the simple roots on a split Cartan element implies reality of *all* weights
of an arbitrary finite-dimensional representation. Root differences control imaginary parts
within an irreducible; tracelessness fixes their common value. -/
theorem weight_real_of_simpleRoots (base : (IsKilling.rootSystem H).Base) (x : H)
    (hroot : ∀ j ∈ base.support, (((IsKilling.rootSystem H).root j) x).im = 0)
    (χ : Weight ℂ H M) : (χ x).im = 0 := by
  obtain ⟨v,hv,hv0⟩ := χ.exists_ne_zero
  obtain ⟨N, hI, y, hy, he⟩ := exists_irreducible_with_weight (χ : Dual ℂ H) v hv0
    (mem_genWeightSpace_iff_forall_lie_eq_smul.mp hv)
  let := hI
  have hm : y ∈ genWeightSpace N (χ : H → ℂ) := mem_genWeightSpace_iff_forall_lie_eq_smul.mpr he
  let ω : Weight ℂ H N := ⟨χ, fun e => hy (by simpa [e] using hm)⟩
  exact irreducible_weight_real base x hroot ω

end FiniteMemory.Amplitudes
