module

public import FiniteMemory.Amplitudes.JordanHighest
public import HermitianJordanEmbedding

@[expose] public section
noncomputable section
namespace FiniteMemory.Jordan.EuclideanJordanData.Frame
open AlbertSequential FiniteMemory.Tools FiniteMemory.Amplitudes LieAlgebra LieModule Module TauCeti
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    [IsKilling ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)]
    {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)} [H.IsCartanSubalgebra]
    (base : (IsKilling.rootSystem H).Base)
    (iota : ∀ a : Fin n → ℝ, (∑ i, a i = 0) → H)

theorem faithfulEmbedding_of_firstHighest (hn : 2≤n) (hJ : J.IsSimple)
    (hiota : ∀ a ha, (iota a ha : ℂ ⊗[ℝ] J.reducedStructureLie) = 1 ⊗ₜ[ℝ] F.diagonalElement a ha)
    (hchamber : ∀ a ha, Antitone a → ∀ j ∈ base.support, 0 ≤ (((IsKilling.rootSystem H).root j) (iota a ha)).re)
    (h : HasFirstHighest s base iota (by omega)) :
    Nonempty (FaithfulHermitianJordanEmbedding J.product (finrank ℂ V)) := by
  let : LieRingModule (ℂ ⊗[ℝ] J.reducedStructureLie) V := LieRingModule.compLieHom V (complexifyLieHom s)
  let : LieModule ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) V := LieModule.compLieHom V (complexifyLieHom s)
  obtain ⟨hir,μ,v,hv,_,hμ⟩ := h
  let := hir
  have hgen : LieSubmodule.lieSpan ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) {v} = ⊤ := lieSpan_singleton_eq_top_of_ne_zero hv.ne_zero
  let i : Fin n := ⟨0,by omega⟩
  have hres (a : Fin n → ℝ) (ha : ∑ k, a k = 0) :
      s (F.diagonalElement a ha) v = (a i : ℂ) • v := by
    have he := hv.lie_eq_smul (iota a ha)
    change complexifyLieHom s (iota a ha).val v = _ at he
    simpa only [hiota,complexifyLieHom_tmul,one_smul,hμ] using he
  have upper : F.SpectralUpperBound s := by
    apply F.spectralUpperBound_of_ordered hJ (by omega)
    intro a ha horder r he
    have hh := eigenvalue_le_highest_at_chamber base (iota a ha) (hchamber a ha horder) hv hgen r (by
      rw [hiota]; change (complexifyLieHom s (1 ⊗ₜ[ℝ] F.diagonalElement a ha)).HasEigenvalue _
      simpa only [complexifyLieHom_tmul,one_smul] using he)
    simpa only [hμ,Complex.ofReal_re] using hh
  let j : Fin n := ⟨1,by omega⟩
  let a := differenceCoefficients i j
  have ha := differenceCoefficients_sum i j
  have hij : i ≠ j := fun he => Nat.zero_ne_one (congrArg Fin.val he)
  have ha1 : a i = 1 := by simp [a,differenceCoefficients,hij]
  have he : (s (F.diagonalElement a ha)).HasEigenvalue 1 := by
    apply End.hasEigenvalue_of_hasEigenvector (x := v)
    exact ⟨End.mem_eigenspace_iff.mpr (by simpa only [ha1,Complex.ofReal_one] using hres a ha),hv.ne_zero⟩
  obtain ⟨W,hi,hirW,hf,hu,hp⟩ := F.exists_irreducibleJordan_of_attainment (by omega) hJ s upper a ha one_ne_zero he
  let N : LieSubmodule ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) V := {
    toSubmodule := W
    lie_mem := by
      intro Z u hu
      change complexifyLieHom s Z u ∈ W
      induction Z using TensorProduct.inductionOn with
      | tmul z Z => rw [complexifyLieHom_tmul,LinearMap.smul_apply]; exact W.smul_mem _ (hi Z hu)
      | add X Y hx hy => rw [map_add,LinearMap.add_apply]; exact W.add_mem hx hy }
  have htop := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left (fun e => hirW.1 (congrArg LieSubmodule.toSubmodule e))
  have hdim : finrank ℂ W = finrank ℂ V := by
    rw [show W=⊤ from congrArg LieSubmodule.toSubmodule htop,finrank_top]
  rw [← hdim]
  obtain ⟨e,hadj⟩ := J.compatibleCoordinates_of_irreducibleJordan hJ s W hi hirW hf hp
  let φ := J.representationCandidate hJ (restrictAction s W hi)
  let α := (e.conjAlgEquiv ℂ).restrictScalars ℝ
  let β := LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin (finrank ℂ W)) ℂ)
  let βr := β.toAlgEquiv.restrictScalars ℝ
  let ψ := βr.toLinearMap.comp (α.toLinearMap.comp φ)
  refine ⟨⟨ψ,βr.injective.comp (α.injective.comp hf),?_,?_,?_⟩⟩
  · intro x
    have hs : (α (φ x)).IsSymmetric := by
      intro v w
      obtain ⟨v,rfl⟩ := e.surjective v
      obtain ⟨w,rfl⟩ := e.surjective w
      change inner ℂ (e (φ x (e.symm (e v)))) (e w) = inner ℂ (e v) (e (φ x (e.symm (e w))))
      rw [e.symm_apply_apply,e.symm_apply_apply]
      exact hadj x v w
    exact (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp hs |>.map β
  · change βr (α (φ J.unit)) = 1
    rw [show φ J.unit = 1 from hu,map_one,map_one]
  · intro x y
    change βr (α (φ _)) = _
    rw [show φ (J.product.product x y) = (1/2:ℝ) • (φ x * φ y + φ y * φ x) from hp x y,map_smul,map_add,map_mul,map_mul,map_smul,map_add,map_mul,map_mul]
    rfl

end FiniteMemory.Jordan.EuclideanJordanData.Frame
