module

public import FiniteMemory.Amplitudes.FrameAttainment

@[expose] public section
noncomputable section
open AlbertSequential FiniteMemory.Amplitudes Module
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Amplitudes

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def restrictAction (s : L →ₗ⁅ℝ⁆ End ℂ V) (W : Submodule ℂ V)
    (inv : ∀ Z, Set.MapsTo (s Z) W W) : L →ₗ⁅ℝ⁆ End ℂ W where
  toFun Z := (s Z).restrict (inv Z)
  map_add' X Y := LinearMap.ext fun v => Subtype.ext <| by
    change s (X+Y) v.val = s X v.val + s Y v.val
    rw [map_add,LinearMap.add_apply]
  map_smul' t X := LinearMap.ext fun v => Subtype.ext <| by
    change s (t • X) v.val = t • s X v.val
    rw [map_smul,LinearMap.smul_apply]
  map_lie' {X Y} := LinearMap.ext fun v => Subtype.ext <| by
    change s ⁅X,Y⁆ v.val = (s X * s Y - s Y * s X) v.val
    rw [s.map_lie,Ring.lie_def]

def IrreducibleIn (s : L →ₗ⁅ℝ⁆ End ℂ V) (W : Submodule ℂ V) : Prop :=
  W ≠ ⊥ ∧ ∀ W' : Submodule ℂ V, W' ≤ W → (∀ Z, Set.MapsTo (s Z) W' W') →
    W' = ⊥ ∨ W' = W

theorem exists_irreducibleIn (s : L →ₗ⁅ℝ⁆ End ℂ V) (N : Submodule ℂ V)
    (hn : N ≠ ⊥) (hi : ∀ Z, Set.MapsTo (s Z) N N) :
    ∃ W ≤ N, (∀ Z, Set.MapsTo (s Z) W W) ∧ IrreducibleIn s W := by
  classical
  let p (n : ℕ) := ∃ W : Submodule ℂ V, W ≤ N ∧ W ≠ ⊥ ∧
    (∀ Z, Set.MapsTo (s Z) W W) ∧ finrank ℂ W = n
  have he : ∃ n, p n := ⟨_,N,le_rfl,hn,hi,rfl⟩
  obtain ⟨W,hW,hbot,hin,hfin⟩ := Nat.find_spec he
  refine ⟨W,hW,hin,hbot,fun W' hle hwi => ?_⟩
  by_cases hz : W' = ⊥
  · exact Or.inl hz
  right
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [hfin]
  exact Nat.find_min' he ⟨W',hle.trans hW,hz,hwi,rfl⟩

end FiniteMemory.Amplitudes

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem exists_irreducibleJordan_of_attainment (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) {μ : ℂ} (hμ : μ ≠ 0)
    (he : (s (F.diagonalElement a ha)).HasEigenvalue μ) :
    ∃ (W : Submodule ℂ V) (hi : ∀ Z, Set.MapsTo (s Z) W W),
      IrreducibleIn s W ∧
      let φ := J.representationCandidate hJ (restrictAction s W hi)
      Function.Injective φ ∧ φ J.unit = 1 ∧ J.PreservesJordanProduct φ := by
  let N := F.nonzeroWeightSubmodule s
  have hN := F.nonzeroWeightSubmodule_ne_bot_of_attained s a ha ⟨0, hn⟩ hμ he
  obtain ⟨W,hW,hi,hir⟩ := exists_irreducibleIn s N hN (F.mapsTo_nonzeroWeightSubmodule hJ s hs)
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hir.1
  let sW := restrictAction s W hi
  let φ := J.representationCandidate hJ sW
  have hcoe (x : E) (v : W) : ((J.representationCandidate hJ sW x) v).val =
      J.representationCandidate hJ s x v.val := rfl
  have hmul : J.PreservesJordanProduct φ := by
    apply EuclideanJordanData.Frame.representationCandidate_preserves J F hJ
    intro i j
    ext v
    have h := F.projectors_mul_on_nonzeroWeightSubmodule hn hJ s hs i j v.val (hW v.property)
    by_cases hij : i=j
    · simpa only [hij,ite_true,mul_apply_eq_comp,hcoe] using h
    · simpa only [hij,ite_false,mul_apply_eq_comp,hcoe,LinearMap.zero_apply,Submodule.coe_zero] using h
  have hu := J.representationCandidate_unit hJ sW
  exact ⟨W,hi,hir,J.injective_of_preservesJordanProduct hJ hmul hu,hu,hmul⟩

end FiniteMemory.Jordan.EuclideanJordanData.Frame

namespace FiniteMemory.Amplitudes

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem irreducibleIn_restriction (s : L →ₗ⁅ℝ⁆ End ℂ V) (W : Submodule ℂ V)
    (hi : ∀ Z, Set.MapsTo (s Z) W W) (hir : IrreducibleIn s W)
    (Q : Submodule ℂ W) (hq : ∀ Z, Set.MapsTo (restrictAction s W hi Z) Q Q) :
    Q = ⊥ ∨ Q = ⊤ := by
  let P := Q.map W.subtype
  have hle : P ≤ W := by rintro _ ⟨v,_,rfl⟩; exact v.property
  have hin (Z) : Set.MapsTo (s Z) P P := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,hq Z hv,rfl⟩
  rcases hir.2 P hle hin with hb|ht
  · left
    apply bot_unique
    intro v hv
    have hm : v.val ∈ P := ⟨v,hv,rfl⟩
    rw [hb,Submodule.mem_bot] at hm
    exact Subtype.ext hm
  · right
    apply top_unique
    intro v _
    obtain ⟨u,hu,he⟩ := (ht.symm ▸ v.property : v.val ∈ P)
    exact (Subtype.ext he : u=v) ▸ hu

end FiniteMemory.Amplitudes
