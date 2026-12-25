module

public import FiniteMemory.Albert.AtomTests
public import FiniteMemory.Albert.SubalgebraInstrument
public import FiniteMemory.Albert.FixedMenu

/-! CP realizations for unsharp binary tests of three and of four atoms. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

def binaryMenu {m : ℕ} (p : Fin m → Albert) (hp : ∀ i, IsAtom (p i))
    (r : Fin m → ℝ) (hr : ∀ i, 1 < r i) : Fin m → UnsharpSetting :=
  fun i => .binary (p i) (hp i) (r i) (hr i)

/-- Three unsharp binary tests always have a normalized CP realization of dimension three. -/
theorem three_unsharp_binary_qutrit (p : Fin 3 → Albert) (hp : ∀ i, IsAtom (p i))
    (r : Fin 3 → ℝ) (hr : ∀ i, 1 < r i)
    (π : Fin 3 → ℝ) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) :
    let F := binaryMenu p hp r hr
    ∃ T U : MenuLetter F → MatrixMap 3,
      (∀ a, U a = π a.1 • T a) ∧
      ∀ ρ (hρ : IsDensity ρ),
        (∃ C : CPRealization (conditionalMenuLaw F ρ hρ) 3,
          C.letter = T ∧ C.NormalizedForEachSetting) ∧
        (∃ C : CPRealization (recordedMenuLaw F π hπ ρ hρ) 3,
          C.letter = U ∧ C.Normalized) := by
  let F := binaryMenu p hp r hr
  obtain ⟨W,hW⟩ := three_atoms_common_complex_window p hp
  obtain ⟨T,hT,hTnorm,hreal⟩ := common_window_conditional_cp_model F W (fun j _ => hW j)
  obtain ⟨_,hweighted⟩ := weight_conditional_device F (fun ρ => (windowProj W ρ).val)
    T hT hTnorm hreal π hπ hπsum
  refine ⟨T,fun a => π a.1 • T a,fun _ => rfl,?_⟩
  intro ρ hρ
  obtain ⟨C₁,hC₁,_⟩ := hreal ρ hρ
  obtain ⟨C₂,hC₂,_,hC₂norm⟩ := hweighted ρ hρ
  refine ⟨⟨C₁,hC₁,?_⟩,⟨C₂,hC₂,hC₂norm⟩⟩
  intro j X _
  rw [hC₁, sum_apply]
  change Complex.re (Matrix.trace _) = _
  rw [Matrix.trace_sum, Complex.re_sum]
  exact hTnorm j X

/-- At zero four-point invariant the supplied unital quaternionic subalgebra gives a CP
realization of dimension six for both the conditional and the recorded function. -/
theorem four_unsharp_binary_six_of_zero_invariant (p : Fin 4 → Albert) (hp : ∀ i, IsAtom (p i))
    (hzero : fourPointInvariant p = 0) (r : Fin 4 → ℝ) (hr : ∀ i, 1 < r i)
    (π : Fin 4 → ℝ) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) :
    let F := binaryMenu p hp r hr
    ∃ T U : MenuLetter F → MatrixMap 6,
      (∀ a, U a = π a.1 • T a) ∧
      ∀ ρ (hρ : IsDensity ρ),
        (∃ C : CPRealization (conditionalMenuLaw F ρ hρ) 6,
          C.letter = T ∧ C.NormalizedForEachSetting) ∧
        (∃ C : CPRealization (recordedMenuLaw F π hπ ρ hρ) 6,
          C.letter = U ∧ C.Normalized) := by
  let F := binaryMenu p hp r hr
  obtain ⟨W,hW⟩ := (fourPointInvariant_eq_zero_iff p hp).mp hzero
  obtain ⟨T,U,_,hweight,hTnorm,_,_,hreal⟩ :=
    subalgebra_unsharp_cp_model F (symplecticQuatEmbed W) (fun j _ => hW j) π hπ hπsum
  refine ⟨T,U,hweight,?_⟩
  intro ρ hρ
  obtain ⟨⟨C₁,hC₁,_⟩,⟨C₂,hC₂,_,hC₂norm⟩⟩ := hreal ρ hρ
  refine ⟨⟨C₁,hC₁,?_⟩,⟨C₂,hC₂,hC₂norm⟩⟩
  intro j X _
  rw [hC₁, sum_apply]
  change Complex.re (Matrix.trace _) = _
  rw [Matrix.trace_sum, Complex.re_sum]
  exact hTnorm j X

/-- The four-point invariant decides finite CP realization for each of the two
fixed functions on words of four unsharp binary tests. -/
theorem four_unsharp_binary_realizable_iff (p : Fin 4 → Albert) (hp : ∀ i, IsAtom (p i))
    (r : Fin 4 → ℝ) (hr : ∀ i, 1 < r i)
    (π : Fin 4 → ℝ) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1)
    (ρ : Albert) (hρ : IsDensity ρ) :
    let F := binaryMenu p hp r hr
    ((∃ d, Nonempty (CPRealization (conditionalMenuLaw F ρ hρ) d)) ↔ fourPointInvariant p = 0) ∧
      ((∃ d, Nonempty (CPRealization (recordedMenuLaw F π hπ ρ hρ) d)) ↔
        fourPointInvariant p = 0) := by
  let F := binaryMenu p hp r hr
  have no (hn : fourPointInvariant p ≠ 0) :
      GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2) := by
    have hInv := four_atom_invariant p hp
    have hgen := hInv.2.2.mp (lt_of_le_of_ne hInv.1 (Ne.symm hn))
    intro x B hB
    exact hgen x B (fun j => hB ⟨j,show (F j).Outcome from true⟩)
  have yes (hz : fourPointInvariant p = 0) :=
    four_unsharp_binary_six_of_zero_invariant p hp hz r hr π hπ hπsum
  constructor
  · constructor
    · rintro ⟨d,C⟩
      by_contra hn
      exact conditionalMenu_no_finite_CPRealization F (no hn) ρ hρ C
    · intro hz
      obtain ⟨_,_,_,h⟩ := yes hz
      obtain ⟨⟨C,_,_⟩,_⟩ := h ρ hρ
      exact ⟨6,⟨C⟩⟩
  · constructor
    · rintro ⟨d,C⟩
      by_contra hn
      exact recordedMenu_no_finite_CPRealization F (no hn) π hπ ρ hρ C
    · intro hz
      obtain ⟨_,_,_,h⟩ := yes hz
      obtain ⟨_,⟨C,_,_⟩⟩ := h ρ hρ
      exact ⟨6,⟨C⟩⟩

end FiniteMemory.Albert
