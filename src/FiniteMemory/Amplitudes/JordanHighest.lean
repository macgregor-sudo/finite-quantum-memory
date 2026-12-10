module

public import FiniteMemory.Amplitudes.HalfWeightJordan
public import FiniteMemory.Amplitudes.HermitianJordanCorner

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
    [IsKilling ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)]
    {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] J.reducedStructureLie)} [H.IsCartanSubalgebra]
    (base : (IsKilling.rootSystem H).Base)
    (iota : ∀ a : Fin n → ℝ, (∑ i, a i = 0) → H)

def HasFirstHighest (hn : 0<n) : Prop :=
  let f := complexifyLieHom s
  let _ : LieRingModule (ℂ ⊗[ℝ] J.reducedStructureLie) V := LieRingModule.compLieHom V f
  let _ : LieModule ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) V := LieModule.compLieHom V f
  LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) V ∧
    ∃ (μ : Dual ℂ H) (v : V), IsHighestWeightVector base μ v ∧ IsDominantIntegral base μ ∧
      ∀ a ha, μ (iota a ha) = (a ⟨0,hn⟩ : ℂ)

variable (hiota : ∀ a ha, (iota a ha : ℂ ⊗[ℝ] J.reducedStructureLie) = 1 ⊗ₜ[ℝ] F.diagonalElement a ha)
    (hchamber : ∀ a ha, Antitone a → ∀ j ∈ base.support, 0 ≤ (((IsKilling.rootSystem H).root j) (iota a ha)).re)
include hiota hchamber

theorem firstHighest_of_jordan [Nontrivial V] (hn : 0<n) (hJ : J.IsSimple) (hc : J.CompatibleHermitian s)
    (hp : J.PreservesJordanProduct (J.representationCandidate hJ s))
    (hir : ∀ W : Submodule ℂ V, J.InvariantComplexSubspace s W → W=⊥ ∨ W=⊤) :
    HasFirstHighest s base iota hn := by
  let f := complexifyLieHom s
  let : LieRingModule (ℂ ⊗[ℝ] J.reducedStructureLie) V := LieRingModule.compLieHom V f
  let : LieModule ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) V := LieModule.compLieHom V f
  have irr : LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] J.reducedStructureLie) V := by
    apply LieModule.IsIrreducible.mk
    intro W hW
    have hi : J.InvariantComplexSubspace s W.toSubmodule := by
      intro Z v hv
      have h := W.lie_mem (x := 1 ⊗ₜ[ℝ] Z) hv
      change complexifyLieHom s (1 ⊗ₜ[ℝ] Z) v ∈ W at h
      change s Z v ∈ W
      simpa only [complexifyLieHom_tmul,one_smul] using h
    rcases hir _ hi with hb|ht
    · exact False.elim (hW (LieSubmodule.toSubmodule_injective hb))
    · exact LieSubmodule.toSubmodule_injective ht
  let := irr
  obtain ⟨μ,v,hv,hgen⟩ := exists_isHighestWeightVector_and_lieSpan_eq_top (M := V) base
  have hact (a : {a : Fin n → ℝ // ∑ i, a i = 0}) :
      s (F.diagonalElement a.val a.property) v = μ (iota a.val a.property) • v := by
    have h := hv.lie_eq_smul (iota a.val a.property)
    change complexifyLieHom s (iota a.val a.property).val v = _ at h
    simpa only [hiota,complexifyLieHom_tmul,one_smul] using h
  obtain ⟨i,hi⟩ := F.jointWeight_eq_coordinate hn hJ s hc hp v hv.ne_zero _ hact
  refine ⟨irr,μ,v,hv,hv.isDominantIntegral,?_⟩
  let first : Fin n := ⟨0,hn⟩
  let a (j : Fin n) : ℝ := (if j=first then (n:ℝ) else 0)-1
  have ha : ∑ j, a j = 0 := by simp [a,Finset.sum_sub_distrib]
  have hord : Antitone a := by
    intro j k hjk
    by_cases h : k=first
    · subst k
      have hj : j=first := Fin.ext (Nat.eq_zero_of_le_zero hjk)
      simp [hj]
    · by_cases hj : j=first <;> simp [a,h,hj]
  have hj := J.injective_of_preservesJordanProduct hJ hp (J.representationCandidate_unit hJ s)
  have hev := (F.faithfulDiagonalEigenvalues hn hJ s hc hp hj a ha (a first : ℂ)).mpr ⟨first,rfl⟩
  have hbounded := eigenvalue_le_highest_at_chamber base (iota a ha) (hchamber a ha hord) hv hgen (a first : ℂ) (by
    rw [hiota]; change (complexifyLieHom s (1 ⊗ₜ[ℝ] F.diagonalElement a ha)).HasEigenvalue _
    simpa only [complexifyLieHom_tmul,one_smul] using hev)
  have hie := hi ⟨a,ha⟩
  change μ (iota a ha) = (a i : ℂ) at hie
  rw [hie] at hbounded
  have hif : i = first := by
    by_contra h
    have h' : (n:ℝ)-1 ≤ -1 := by simpa [a,h] using hbounded
    linarith [show (0:ℝ)<n from Nat.cast_pos.mpr hn]
  intro a ha
  change μ (iota a ha) = (a first : ℂ)
  rw [← hif]
  exact hi ⟨a,ha⟩

end FiniteMemory.Jordan.EuclideanJordanData.Frame
