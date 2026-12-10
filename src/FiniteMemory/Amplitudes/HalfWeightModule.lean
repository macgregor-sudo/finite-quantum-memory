module

public import FiniteMemory.Amplitudes.DominantBounds
public import FiniteMemory.Tools.ComplexLieAction
public import FiniteMemory.Jordan.SpectralHermitian
public import TauCeti.Algebra.Lie.Submodule.Atom

@[expose] public section
noncomputable section
namespace FiniteMemory.Jordan.EuclideanJordanData.Frame
open FiniteMemory.Tools FiniteMemory.Amplitudes LieAlgebra LieModule Module TauCeti
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
variable [IsKilling ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)] {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)} [H.IsCartanSubalgebra]
    (base : (IsKilling.rootSystem H).Base)

def HalfWeightConstituents (hn : 0<n)
    (iota : ∀ a : Fin n → ℝ, (∑ i, a i = 0) → H) : Prop :=
  let : LieRingModule (ℂ ⊗[ℝ] J.reducedStructureLie) V := LieRingModule.compLieHom V (complexifyLieHom s)
  let : LieModule ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) V := LieModule.compLieHom V (complexifyLieHom s)
  ∀ (N : LieSubmodule ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) V) [LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) N]
    (μ : Dual ℂ H) (v : N), IsHighestWeightVector base μ v →
    ∀ a ha, μ (iota a ha) = (a ⟨0,hn⟩ : ℂ)

variable (iota : ∀ a : Fin n → ℝ, (∑ i, a i = 0) → H)
    (hiota : ∀ a ha, (iota a ha : (ℂ ⊗[ℝ] J.reducedStructureLie)) = 1 ⊗ₜ[ℝ] F.diagonalElement a ha)

include hiota in
theorem orderedBound_of_halfWeightConstituents (hn : 0<n)
    (hc : ∀ a ha, Antitone a → ∀ j ∈ base.support,
        0 ≤ (((IsKilling.rootSystem H).root j) (iota a ha)).re)
    (hhalf : HalfWeightConstituents s base hn iota)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (hord : Antitone a)
    (μ : ℂ) (hμ : (s (F.diagonalElement a ha)).HasEigenvalue μ) :
    μ.re ≤ a ⟨0,hn⟩ := by
  let : LieRingModule (ℂ ⊗[ℝ] J.reducedStructureLie) V := LieRingModule.compLieHom V (complexifyLieHom s)
  let : LieModule ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) V := LieModule.compLieHom V (complexifyLieHom s)
  refine highest_bound_eigenvalue (V := V) base (iota a ha) (hc a ha hord) _ ?_ μ ?_
  · intro N hN χ z hz
    rw [hhalf N χ z hz a ha]
    exact le_rfl
  · rw [hiota]
    change ((complexifyLieHom s) (1 ⊗ₜ[ℝ] F.diagonalElement a ha)).HasEigenvalue μ
    simpa only [complexifyLieHom_tmul,one_smul] using hμ

include hiota in
theorem attainment_of_halfWeightConstituents (hn : 2≤n)
    (hhalf : HalfWeightConstituents s base (by omega) iota) :
    F.DiagonalAttainmentOnIrreducibles s := by
  let : LieRingModule (ℂ ⊗[ℝ] J.reducedStructureLie) V := LieRingModule.compLieHom V (complexifyLieHom s)
  let : LieModule ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) V := LieModule.compLieHom V (complexifyLieHom s)
  intro W hW hi hir
  let N : LieSubmodule ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) V := {
    toSubmodule := W
    lie_mem := by
      intro X v hv
      change (complexifyLieHom s X) v ∈ W
      induction X using TensorProduct.inductionOn with
      | tmul z x =>
        rw [complexifyLieHom_tmul,LinearMap.smul_apply]
        exact W.smul_mem _ (hi x hv)
      | add x y hx hy =>
        rw [map_add,LinearMap.add_apply]
        exact W.add_mem hx hy }
  have hN : _root_.IsAtom N := by
    refine ⟨fun he => hW (congrArg LieSubmodule.toSubmodule he),?_⟩
    intro P hp
    have hiP (Z : J.reducedStructureLie) (v : V) (hv : v ∈ P) : s Z v ∈ P := by
      have h := P.lie_mem (x := 1 ⊗ₜ[ℝ] Z) hv
      change complexifyLieHom s (1 ⊗ₜ[ℝ] Z) v ∈ P at h
      simpa only [complexifyLieHom_tmul,one_smul] using h
    rcases hir P.toSubmodule hp.le (fun Z _ hv => hiP Z _ hv) with hb|he
    · exact LieSubmodule.toSubmodule_injective hb
    · exact (hp.ne (LieSubmodule.toSubmodule_injective he)).elim
  let := (TauCeti.isIrreducible_iff_isAtom N).mpr hN
  obtain ⟨μ,v,hv,_⟩ := exists_isHighestWeightVector_and_lieSpan_eq_top (M := N) base
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let a := differenceCoefficients i j
  have ha := differenceCoefficients_sum i j
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have h1 : a i = 1 := by simp [a,differenceCoefficients,hij]
  have hc := hhalf N μ v hv a ha
  change μ (iota a ha) = (a i : ℂ) at hc
  rw [h1,Complex.ofReal_one] at hc
  refine ⟨a,ha,1,v.val,v.property,fun h => hv.ne_zero (Subtype.ext h),one_ne_zero,?_⟩
  have he := congrArg Subtype.val (hv.lie_eq_smul (iota a ha))
  change complexifyLieHom s (iota a ha).val v.val = μ (iota a ha) • v.val at he
  simpa only [hiota,complexifyLieHom_tmul,one_smul,hc] using he

end FiniteMemory.Jordan.EuclideanJordanData.Frame
