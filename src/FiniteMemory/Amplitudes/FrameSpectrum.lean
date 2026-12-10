module

public import FiniteMemory.Jordan.SpectralInvariant
public import TauCeti.Algebra.Lie.Sl2.Spectrum

@[expose] public section
noncomputable section
open AlbertSequential Module
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {r : ℕ} (F : J.Frame r)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Native Peirce sl₂ triples make each coroot diagonalizable with integral spectrum,
even when the given Lie action is only real-linear. -/
theorem difference_spectrum (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (i j : Fin r) :
    (s (F.differenceElement i j)).IsSemisimple ∧
    ∀ μ, (s (F.differenceElement i j)).HasEigenvalue μ → ∃ z : ℤ, μ = (z : ℂ) := by
  by_cases hzero : s (F.differenceElement i j) = 0
  · rw [hzero]
    refine ⟨?_, fun μ hμ => ?_⟩
    · apply TauCeti.isSemisimple_of_iSup_eigenspace_eq_top
      exact top_unique <| (by simp : ⊤ ≤ (0 : End ℂ V).eigenspace 0).trans (le_iSup _ 0)
    · obtain ⟨x,hx,hx0⟩ := hμ.exists_hasEigenvector
      have hh := End.mem_eigenspace_iff.mp hx
      simp only [LinearMap.zero_apply, eq_comm (a := (0 : V)), smul_eq_zero, hx0, or_false] at hh
      exact ⟨0, by simpa using hh⟩
  have hij : i ≠ j := fun he => hzero (by subst j; rw [F.differenceElement_self, map_zero])
  obtain ⟨z,hz,hz2⟩ := F.exists_normalized_slot hJ hij
  have hz' : z ∈ F.slot j i := F.slot_comm i j ▸ hz
  let H := F.differenceElement i j
  let P := F.raiseElement hz
  let Q := F.raiseElement hz'
  obtain ⟨hP,hQ,hPQ⟩ := F.slot_sl2 hij hz hz2
  have htr : IsSl2Triple (s H) (s P) (s Q) := by
    constructor
    · exact hzero
    · rw [← s.map_lie, show ⁅P,Q⁆ = H from Subtype.ext hPQ]
    · rw [← s.map_lie, show ⁅H,P⁆ = (2:ℝ) • P from Subtype.ext hP, map_smul]
      simp [two_smul]
    · rw [← s.map_lie, show ⁅H,Q⁆ = (-2:ℝ) • Q from Subtype.ext hQ, map_smul, neg_smul]
      simp [two_smul]
  have hspan := TauCeti.iSup_eigenspace_toEnd_eq_top (K := ℂ) (M := V) htr
  simp only [LieModule.toEnd_module_end, LieHom.id_apply] at hspan
  refine ⟨TauCeti.isSemisimple_of_iSup_eigenspace_eq_top hspan, fun μ hm => ?_⟩
  apply TauCeti.exists_int_of_hasEigenvalue (K := ℂ) (M := V) htr
  simpa only [LieModule.toEnd_module_end, LieHom.id_apply] using hm

/-- A common eigenbasis for every traceless element `H_a` of the frame, assembled directly from
the Peirce coroot actions. Generic real semisimple Lie group theory is unnecessary. -/
theorem exists_frameWeightBasis (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (p : Fin r) {d : ℕ} (hd : finrank ℂ V = d) :
    ∃ (b : Basis (Fin d) ℂ V) (w : Fin d → Fin r → ℝ),
      ∀ a ha j, s (F.diagonalElement a ha) (b j) =
        ((∑ i, a i * w j i : ℝ) : ℂ) • b j := by
  classical
  let T (i : Fin r) := s (F.differenceElement i p)
  have hc (i j) : Commute (T i) (T j) := F.differenceElements_commute s i p j p
  let S (χ : Fin r → ℂ) := ⨅ i, (T i).maxGenEigenspace (χ i)
  have hI : DirectSum.IsInternal S := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T (fun i j =>
      End.mapsTo_maxGenEigenspace_of_comm (hc j i).eq))
    (End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute T
      (fun _ _ _ => hc _ _) (fun i => End.iSup_maxGenEigenspace_eq_top (T i)))
  let bs := hI.collectedBasis (fun χ => Module.finBasis ℂ (S χ))
  let I := (χ : Fin r → ℂ) × Fin (finrank ℂ (S χ))
  have : Finite I := Module.Finite.finite_basis bs
  let := Fintype.ofFinite I
  let e : I ≃ Fin d := Fintype.equivFinOfCardEq (by rw [← hd, finrank_eq_card_basis bs])
  let b := bs.reindex e
  have hE (j : Fin d) (i : Fin r) : T i (b j) = (e.symm j).1 i • b j := by
    have hm := hI.collectedBasis_mem (fun χ => Module.finBasis ℂ (S χ)) (e.symm j)
    have hmi := (iInf_le (fun l => (T l).maxGenEigenspace ((e.symm j).1 l)) i) hm
    rw [(F.difference_spectrum hJ s i p).1.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hmi
    simpa [b,bs] using End.mem_eigenspace_iff.mp hmi
  have hint (j : Fin d) (i : Fin r) : ∃ z : ℤ, (e.symm j).1 i = z :=
    (F.difference_spectrum hJ s i p).2 _ (End.hasEigenvalue_of_hasEigenvector
      ⟨End.mem_eigenspace_iff.mpr (hE j i), b.ne_zero j⟩)
  choose z hz using hint
  refine ⟨b, fun j i => z j i, fun a ha j => ?_⟩
  rw [F.diagonalElement_eq_sum_difference a ha p, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply]
  change ∑ i, a i • T i (b j) = _
  simp_rw [hE, hz]
  push_cast
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  change (a i : ℂ) • ((z j i : ℂ) • b j) = _
  rw [smul_smul]

end FiniteMemory.Jordan.EuclideanJordanData.Frame
