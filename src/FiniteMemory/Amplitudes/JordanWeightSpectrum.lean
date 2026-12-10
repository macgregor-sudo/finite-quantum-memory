module

public import FiniteMemory.Jordan.SpectralHermitian

@[expose] public section
noncomputable section
namespace FiniteMemory.Jordan.EuclideanJordanData.Frame
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n) (hn : 0 < n) (hJ : J.IsSimple)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hc : J.CompatibleHermitian s)
    (hm : J.PreservesJordanProduct (J.representationCandidate hJ s))
    (hinj : Function.Injective (J.representationCandidate hJ s))
include hn hc hm hinj

theorem faithfulRestrictedWeights :
    (⨆ i, F.diagonalWeightSpace s i) = ⊤ ∧ ∀ i,
      F.diagonalWeightSpace s i ≠ ⊥ ∧
      (J.representationCandidate hJ s (F.atom i)).IsSymmetricProjection ∧
      (J.representationCandidate hJ s (F.atom i)).range = F.diagonalWeightSpace s i := by
  refine ⟨F.diagonalWeightSpace_iSup_eq_top_of_jordan hn hJ s hc hm, fun i => ?_⟩
  have hh := F.representationCandidate_frameProjection_of_jordan hn hJ s hc hm i
  refine ⟨?_,hh⟩
  intro h
  rw [← hh.2, LinearMap.range_eq_bot] at h
  exact (F.isAtom i).2.1 (hinj (h.trans (map_zero _).symm))

omit hinj in
theorem jointWeight_eq_coordinate (v : V) (hv : v ≠ 0)
    (χ : {a : Fin n → ℝ // ∑ i, a i = 0} → ℂ)
    (he : ∀ a, s (F.diagonalElement a.val a.property) v = χ a • v) :
    ∃ i, ∀ a, χ a = (a.val i : ℂ) := by
  classical
  let P (i : Fin n) := J.representationCandidate hJ s (F.atom i)
  have hsum := LinearMap.congr_fun (F.representationCandidate_atoms_sum hJ s) v
  change (∑ i, P i) v = v at hsum
  rw [LinearMap.sum_apply] at hsum
  obtain ⟨i,hi⟩ : ∃ i, P i v ≠ 0 := by
    by_contra! h
    exact hv (by simpa [h] using hsum.symm)
  let a (j : Fin n) : ℝ := (if j = i then (n:ℝ) else 0) - 1
  have ha : ∑ j, a j = 0 := by simp [a,Finset.sum_sub_distrib]
  have hdiag : s (F.diagonalElement a ha) = (n : ℝ) • P i - 1 := by
    rw [F.representationCandidate_diagonalElement hJ s a ha]
    simp only [a,sub_smul,ite_smul,zero_smul,one_smul,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,P,F.representationCandidate_atoms_sum hJ s]
  let scale := χ ⟨a,ha⟩ + 1
  have hd := he ⟨a,ha⟩
  change s (F.diagonalElement a ha) v = _ at hd
  rw [hdiag,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self] at hd
  have hv' : (n:ℝ) • P i v = scale • v := by rw [show scale = χ ⟨a,ha⟩+1 from rfl,add_smul,one_smul,← hd]; abel
  have hscale : scale ≠ 0 := by
    intro h
    rw [h,zero_smul] at hv'
    exact hi ((smul_eq_zero.mp hv').resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
  have hmem : v ∈ F.diagonalWeightSpace s i := by
    apply ((F.diagonalWeightSpace s i).smul_mem_iff hscale).mp
    rw [← hv']
    apply Submodule.smul_of_tower_mem
    rw [← (F.representationCandidate_frameProjection_of_jordan hn hJ s hc hm i).2]
    exact LinearMap.mem_range_self _ _
  refine ⟨i,fun a => ?_⟩
  simp only [diagonalWeightSpace,Submodule.mem_iInf,End.mem_eigenspace_iff] at hmem
  exact (smul_left_injective ℂ hv) ((he a).symm.trans (hmem a))

theorem faithfulDiagonalEigenvalues
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (μ : ℂ) :
    (s (F.diagonalElement a ha)).HasEigenvalue μ ↔ ∃ i, (a i : ℂ) = μ := by
  let T := s (F.diagonalElement a ha)
  let d (i : Fin n) : ℂ := a i
  have hle (i : Fin n) : F.diagonalWeightSpace s i ≤ T.eigenspace (d i) :=
    iInf_le (fun c : {c : Fin n → ℝ // ∑ j, c j = 0} =>
      (s (F.diagonalElement c.val c.property)).eigenspace (c.val i)) ⟨a,ha⟩
  have hw := F.faithfulRestrictedWeights hn hJ s hc hm hinj
  constructor
  · intro hμ
    by_contra h
    have hnot : μ ∉ Set.range d := h
    have hd := T.eigenspaces_iSupIndep.disjoint_biSup hnot
    have htop : (⨆ ν ∈ Set.range d, T.eigenspace ν) = ⊤ := by
      apply top_unique
      rw [← hw.1]
      exact iSup_le fun i => (hle i).trans (le_iSup_of_le (d i) (le_iSup_of_le ⟨i,rfl⟩ le_rfl))
    rw [htop,disjoint_top] at hd
    exact hμ hd
  · rintro ⟨i,rfl⟩ h
    exact (hw.2 i).1 (bot_unique (h ▸ hle i))

theorem faithfulOrderedDiagonalHighest
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (horder : Antitone a) :
    let T := s (F.diagonalElement a ha)
    let first : Fin n := ⟨0,hn⟩
    T.HasEigenvalue (a first : ℂ) ∧ ∀ μ : ℂ, T.HasEigenvalue μ → μ.re ≤ a first := by
  let first : Fin n := ⟨0,hn⟩
  refine ⟨(F.faithfulDiagonalEigenvalues hn hJ s hc hm hinj a ha _).mpr ⟨first,rfl⟩,?_⟩
  intro μ h
  obtain ⟨i,rfl⟩ := (F.faithfulDiagonalEigenvalues hn hJ s hc hm hinj a ha μ).mp h
  exact horder (show first ≤ i from Nat.zero_le _)

end FiniteMemory.Jordan.EuclideanJordanData.Frame
