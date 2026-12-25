module

public import FiniteMemory.Amplitudes.SpinLowHighest
public import TauCeti.Algebra.Lie.HighestWeight.Irreducible
public import TauCeti.RepresentationTheory.Spin.Polarization.Irreducible
public import TauCeti.Algebra.Lie.Orthogonal.Killing
public import TauCeti.Algebra.Lie.Solvable.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.LinearAlgebra.RootSystem.IntegralCoweight

@[expose] public section
namespace FiniteMemory.Amplitudes
open TauCeti Module LieAlgebra LieModule Orthogonal
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

theorem spin_typeD_killing (n : ℕ) (hn : 2 ≤ n) : IsKilling ℂ (typeD (Fin n) ℂ) := by
  let : HasTrivialRadical ℂ (so' (Fin n) (Fin n) ℂ) := hasTrivialRadical_so' ℂ (by simp; omega)
  let := LieAlgebra.hasTrivialRadical_of_equiv (typeDEquivSo' (Fin n) ℂ).symm
  infer_instance

variable {n : ℕ} [IsKilling ℂ (typeD (Fin n) ℂ)]
local notation "𝔥(" n ")" => typeDDiagonalCartan ℂ (Fin n)

set_option backward.isDefEq.respectTransparency false in
theorem spinHeight_root_integer_ne_zero (α : (typeDDiagonalCartan ℂ (Fin n)).root) :
    (∃ k : ℤ, (α : 𝔥(n) → ℂ) (spinHeightCartan n) = k) ∧
      (α : 𝔥(n) → ℂ) (spinHeightCartan n) ≠ 0 := by
  classical
  obtain ⟨X,hX,hne⟩ := (Submodule.ne_bot_iff _).mp
    (show (rootSpace 𝔥(n) (α : 𝔥(n) → ℂ)).toSubmodule ≠ ⊥ from
      fun eq => α.val.genWeightSpace_ne_bot' (LieSubmodule.toSubmodule_injective eq))
  have he (D : 𝔥(n)) := IsKilling.lie_eq_smul_of_mem_rootSpace
    (show X ∈ rootSpace 𝔥(n) (α : 𝔥(n) → ℂ) from hX) D
  obtain ⟨a,b,hab⟩ : ∃ a b, X.val a b ≠ 0 := by
    by_contra! hall
    exact hne (Subtype.ext (Matrix.ext hall))
  let d (i : Fin n) : ℤ := (n-1-i.val : ℕ)
  let z : Fin n ⊕ Fin n → ℤ := Sum.elim d (fun i => -d i)
  have hz (i) : typeDDiagonalValue (fun j => (spinHeight n j : ℂ)) i = (z i : ℂ) := by
    cases i <;> simp [z,d,spinHeight]
  constructor
  · refine ⟨z a - z b,?_⟩
    have eq := congrArg (fun Y : typeD (Fin n) ℂ => Y.val a b) (he (spinHeightCartan n))
    change _ = (α : 𝔥(n) → ℂ) (spinHeightCartan n) * X.val a b at eq
    rw [spinHeightCartan,typeDDiagonalEquiv_lie_apply,hz,hz] at eq
    simpa [spinHeightCartan] using ((mul_eq_mul_right_iff.mp eq).resolve_right hab).symm
  · intro h
    have eq := he (spinHeightCartan n)
    rw [h,zero_smul] at eq
    have hm := spinHeight_regular n X (by rw [← neg_zero, ← eq]; exact (lie_skew _ _).symm)
    apply (IsKilling.rootSystem 𝔥(n)).ne_zero α
    ext D
    have e := he D
    have comm := trivial_lie_zero (𝔥(n)) (𝔥(n)) D (⟨X,hm⟩ : 𝔥(n))
    have comm' : ⁅D,X⁆ = 0 := congrArg Subtype.val comm
    exact (smul_eq_zero.mp (e.symm.trans comm')).resolve_right hne

theorem exists_spinHeight_base :
    ∃ b : (IsKilling.rootSystem 𝔥(n)).Base, ∀ α ∈ posRoots (IsKilling.rootSystem 𝔥(n)) b,
      ∃ k : ℕ, 0 < k ∧ (α : 𝔥(n) → ℂ) (spinHeightCartan n) = k := by
  obtain ⟨b,hb⟩ := (IsKilling.rootSystem 𝔥(n)).exists_base_forall_exists_nat_root'_apply
    (spinHeightCartan n) (fun α => (spinHeight_root_integer_ne_zero α).1)
  refine ⟨b,fun α hα => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_root_apply_of_mem_posRoots (b := b) hb hα
  refine ⟨k,Nat.pos_of_ne_zero (fun h => (spinHeight_root_integer_ne_zero α).2 ?_),hk⟩
  simpa [h] using hk

/-- Exterior extremal line in the absolute positive base selected by the regular spin height.
Here "absolute" means of the complexified Lie algebra, not restricted. -/
theorem spinPlus_ordinary_highest (hn : 0 < n) (b : (IsKilling.rootSystem 𝔥(n)).Base)
    (hb : ∀ α ∈ posRoots (IsKilling.rootSystem 𝔥(n)) b,
      ∃ k : ℕ, 0 < k ∧ (α : 𝔥(n) → ℂ) (spinHeightCartan n) = k)
    (s : Finset (Fin n)) (hs : s = .univ ∨ s = Finset.univ.erase ⟨n-1,by omega⟩)
    (hp : Even s.card) :
    let P := splitEvenPolarization ℂ n
    let B := splitEvenBasis ℂ n
    let ρ := P.typeDSpinPlusLieRep B (splitEvenPolarization_line ℂ n)
    let := LieRingModule.compLieHom (spinPlus _ P) ρ
    let := LieModule.compLieHom (spinPlus _ P) ρ
    IsHighestWeightVector b (typeDWeightEquiv (spinWeight ℂ s))
      (⟨B.ExteriorAlgebra s,(basis_mem_spinPlus_iff P B s).mpr hp⟩ : spinPlus _ P) := by
  intro P B ρ
  let := LieRingModule.compLieHom (spinPlus _ P) ρ
  let := LieModule.compLieHom (spinPlus _ P) ρ
  apply isHighestWeightVector_of_forall_rootSpace
  · exact fun e => B.ExteriorAlgebra.ne_zero s (congrArg Subtype.val e)
  · intro D
    apply Subtype.ext
    simp only [LieRingModule.compLieHom_apply, Module.End.lie_apply, Submodule.coe_smul, ρ, P.coe_typeDSpinPlusLieRep_apply]
    exact P.typeDSpinLieRep_apply_cartan_exteriorBasis B (splitEvenPolarization_line ℂ n) D s
  · intro α hα X hX
    obtain ⟨k,hk,he⟩ := hb α hα
    apply Subtype.ext
    simp only [LieRingModule.compLieHom_apply, Module.End.lie_apply, Submodule.coe_zero, ρ, P.coe_typeDSpinPlusLieRep_apply]
    apply spin_extremal_annihilated n hn s hs X (k : ℝ) (by exact_mod_cast hk)
    have e := IsKilling.lie_eq_smul_of_mem_rootSpace hX (spinHeightCartan n)
    simpa [he] using e

/-- Exterior extremal line in the absolute positive base selected by the regular spin height. -/
theorem spinMinus_ordinary_highest (hn : 0 < n) (b : (IsKilling.rootSystem 𝔥(n)).Base)
    (hb : ∀ α ∈ posRoots (IsKilling.rootSystem 𝔥(n)) b,
      ∃ k : ℕ, 0 < k ∧ (α : 𝔥(n) → ℂ) (spinHeightCartan n) = k)
    (s : Finset (Fin n)) (hs : s = .univ ∨ s = Finset.univ.erase ⟨n-1,by omega⟩)
    (hp : Odd s.card) :
    let P := splitEvenPolarization ℂ n
    let B := splitEvenBasis ℂ n
    let ρ := P.typeDSpinMinusLieRep B (splitEvenPolarization_line ℂ n)
    let := LieRingModule.compLieHom (spinMinus _ P) ρ
    let := LieModule.compLieHom (spinMinus _ P) ρ
    IsHighestWeightVector b (typeDWeightEquiv (spinWeight ℂ s))
      (⟨B.ExteriorAlgebra s,(basis_mem_spinMinus_iff P B s).mpr hp⟩ : spinMinus _ P) := by
  intro P B ρ
  let := LieRingModule.compLieHom (spinMinus _ P) ρ
  let := LieModule.compLieHom (spinMinus _ P) ρ
  apply isHighestWeightVector_of_forall_rootSpace
  · exact fun e => B.ExteriorAlgebra.ne_zero s (congrArg Subtype.val e)
  · intro D
    apply Subtype.ext
    simp only [LieRingModule.compLieHom_apply, Module.End.lie_apply, Submodule.coe_smul, ρ, P.coe_typeDSpinMinusLieRep_apply]
    exact P.typeDSpinLieRep_apply_cartan_exteriorBasis B (splitEvenPolarization_line ℂ n) D s
  · intro α hα X hX
    obtain ⟨k,hk,he⟩ := hb α hα
    apply Subtype.ext
    simp only [LieRingModule.compLieHom_apply, Module.End.lie_apply, Submodule.coe_zero, ρ, P.coe_typeDSpinMinusLieRep_apply]
    apply spin_extremal_annihilated n hn s hs X (k : ℝ) (by exact_mod_cast hk)
    have e := IsKilling.lie_eq_smul_of_mem_rootSpace hX (spinHeightCartan n)
    simpa [he] using e

/-- Every irreducible module whose highest weight has value 1/2 on the boost is, in ranks two and
three, one of
the two exterior half-spin modules for the same orthogonal Lie algebra. -/
theorem low_ordinary_halfSpin_classification (hn : n = 2 ∨ n = 3)
    (b : (IsKilling.rootSystem 𝔥(n)).Base)
    (hb : ∀ α ∈ posRoots (IsKilling.rootSystem 𝔥(n)) b,
      ∃ k : ℕ, 0 < k ∧ (α : 𝔥(n) → ℂ) (spinHeightCartan n) = k)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (typeD (Fin n) ℂ) V] [LieModule ℂ (typeD (Fin n) ℂ) V]
    [LieModule.IsIrreducible ℂ (typeD (Fin n) ℂ) V]
    (μ : Dual ℂ 𝔥(n)) {v : V} (hv : IsHighestWeightVector b μ v)
    (hhalf : μ (typeDDiagonalCartanBasis (K := ℂ) (⟨0,by omega⟩ : Fin n)) = 1/2) :
    let P := splitEvenPolarization ℂ n
    let rp := P.typeDSpinPlusLieRep (splitEvenBasis ℂ n) (splitEvenPolarization_line ℂ n)
    let rm := P.typeDSpinMinusLieRep (splitEvenBasis ℂ n) (splitEvenPolarization_line ℂ n)
    letI := LieRingModule.compLieHom (spinPlus _ P) rp
    letI := LieModule.compLieHom (spinPlus _ P) rp
    letI := LieRingModule.compLieHom (spinMinus _ P) rm
    letI := LieModule.compLieHom (spinMinus _ P) rm
    Nonempty (V ≃ₗ⁅ℂ,typeD (Fin n) ℂ⁆ spinPlus _ P) ∨
      Nonempty (V ≃ₗ⁅ℂ,typeD (Fin n) ℂ⁆ spinMinus _ P) := by
  intro P rp rm
  let := LieRingModule.compLieHom (spinPlus _ P) rp
  let := LieModule.compLieHom (spinPlus _ P) rp
  let := LieRingModule.compLieHom (spinMinus _ P) rm
  let := LieModule.compLieHom (spinMinus _ P) rm
  let := P.isIrreducible_typeDSpinPlusLieRep (splitEvenBasis ℂ n) (splitEvenPolarization_line ℂ n)
  let := P.isIrreducible_typeDSpinMinusLieRep (splitEvenBasis ℂ n) (splitEvenPolarization_line ℂ n) (splitEvenPolarization_W_ne_bot (K := ℂ) (by omega : n ≠ 0))
  have hp (X : typeD (Fin n) ℂ) (h : ⁅(spinHeightCartan n).val,X⁆ = X) : ⁅X,v⁆ = 0 := by
    apply hv.lie_eq_zero_of_mem_positiveNilradical
    refine mem_positiveNilradical_of_mem_genWeightSpaceOf (x := spinHeightCartan n) (n := 1) ?_ (by decide) ?_
    · intro j hj
      obtain ⟨k,_,hk⟩ := hb j (support_subset_posRoots _ _ hj)
      exact ⟨k,hk⟩
    · apply (mem_genWeightSpaceOf _ _ _ _).mpr
      refine ⟨1,?_⟩
      simp only [Nat.cast_one, one_smul, pow_one, LinearMap.sub_apply, one_apply_eq_self]
      exact sub_eq_zero.mpr h
  obtain ⟨s,hs,hμ⟩ : ∃ s : Finset (Fin n),
      (s = .univ ∨ s = Finset.univ.erase ⟨n-1,by omega⟩) ∧
      μ = typeDWeightEquiv (spinWeight ℂ s) := by
    rcases low_half_highest_eq_extremal hn μ hv.ne_zero hv.lie_eq_smul hp hhalf with h|h
    · exact ⟨_, Or.inl rfl,h⟩
    · exact ⟨_, Or.inr rfl,h⟩
  subst μ
  rcases Nat.even_or_odd s.card with he|ho
  · left
    exact nonempty_lieModuleEquiv_of_isHighestWeightVector hv
      (spinPlus_ordinary_highest (by omega) b hb s hs he)
  · right
    exact nonempty_lieModuleEquiv_of_isHighestWeightVector hv
      (spinMinus_ordinary_highest (by omega) b hb s hs ho)

end
end FiniteMemory.Amplitudes
