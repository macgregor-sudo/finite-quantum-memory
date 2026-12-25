module

public import FiniteMemory.Lift.Intertwining
public import FiniteMemory.Albert.Menus
public import FiniteMemory.Albert.DenseMinimal
public import FiniteMemory.Amplitudes.AlbertExclusion

/-! Exclusion of completely positive intertwiners on the size-twelve slice. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential FiniteMemory.Albert FiniteMemory.Tools FiniteMemory.Jordan Module
open scoped Matrix.Norms.L2Operator

/-- The operator closure of the positive multiples of the word operators, which apply the letters
in the order of the word, specified directly from the letters. -/
def closedLetterMaps {A : Type*} (T : A → End ℝ Glennie.Albert) :
    Set (Glennie.Albert →L[ℝ] Glennie.Albert) :=
  closure {M | ∃ (c : ℝ) (w : List A), 0 < c ∧
    End.toContinuousLinearMap (𝕜 := ℝ) Glennie.Albert (c • wordMap T w) = M}

def letterUnits {A : Type*} (T : A → End ℝ Glennie.Albert) : Set (End ℝ Glennie.Albert)ˣ :=
  {g | End.toContinuousLinearMap (𝕜 := ℝ) Glennie.Albert g.val ∈ closedLetterMaps T ∧
    End.toContinuousLinearMap (𝕜 := ℝ) Glennie.Albert g.inv ∈ closedLetterMaps T}

private theorem closedLetterMaps_eq {A : Type*} {p : WordLaw A}
    (L : LinearModel p Glennie.Albert) :
    closedLetterMaps L.letter =
      closure ((L.rescaledWords.map (End.toContinuousLinearMap
        (𝕜 := ℝ) Glennie.Albert).toMonoidHom) : Set _) := by
  unfold closedLetterMaps
  congr 1
  ext M
  constructor
  · rintro ⟨c,w,hc,rfl⟩
    exact ⟨c • L.wordMap w,⟨c,w,hc,rfl⟩,rfl⟩
  · rintro ⟨_,⟨c,w,hc,rfl⟩,rfl⟩
    exact ⟨c,w,hc,rfl⟩

theorem letterUnits_eq_wordUnits {A : Type*} {p : WordLaw A} (L : LinearModel p Glennie.Albert) :
    letterUnits L.letter = (L.wordUnits : Set (End ℝ Glennie.Albert)ˣ) := by
  ext g
  change (End.toContinuousLinearMap (𝕜 := ℝ) Glennie.Albert g.val ∈ closedLetterMaps L.letter ∧
      End.toContinuousLinearMap (𝕜 := ℝ) Glennie.Albert g.inv ∈ closedLetterMaps L.letter) ↔
    g ∈ L.closedWordSemigroup.units
  rw [Submonoid.mem_units_iff, closedLetterMaps_eq L]
  rfl

/-- If the units of the closed word monoid that belong to the group `G` of
the Albert cone are Zariski dense in `G`, no family of completely positive maps in dimension twelve
preserves the lift slice and intertwines the letter operators. -/
theorem no_CP_twelveIntertwiners {A ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : A → End ℝ Albert) (b : Basis ι ℝ Glennie.Albert)
    (hdense : (Native.cubicStabilizerComponent : Set (End ℝ Glennie.Albert)ˣ) ⊆
      relativeZariskiClosure b
        (letterUnits ((Native.coordinateEquiv.conjAlgEquiv ℝ).toMonoidHom ∘ G) ∩
          (Native.cubicStabilizerComponent : Set (End ℝ Glennie.Albert)ˣ)))
    (Φ : A → MatrixMap 12) (hΦ : ∀ a, IsCP (Φ a))
    (hmem : ∀ a (X : twelveSlice), Φ a X.val ∈ twelveSlice)
    (hinter : ∀ a (X : twelveSlice),
      twelveProjection ⟨Φ a X.val, hmem a X⟩ = G a (twelveProjection X)) :
    False := by
  have hpositive (a : A) (x : Albert) (hx : IsPositive x) : IsPositive (G a x) :=
    positive_of_twelveIntertwiner (G a) (Φ a) (hΦ a) (hmem a) (hinter a) hx
  let p := lawFromPositiveLetters G hpositive tracialStart tracialStart_density
  let L : LinearModel p Albert :=
    { letter := G
      start := tracialStart
      readout := Native.nativeTrace
      eval := fun _ => rfl }
  let M := L.changeBasisModel Native.coordinateEquiv
  have hM : M.DenseWordUnitsIn b Native.data.coneGroup := by
    rw [Native.coneGroup_eq_cubicStabilizerComponent]
    have hletters : letterUnits M.letter =
        letterUnits ((Native.coordinateEquiv.conjAlgEquiv ℝ).toMonoidHom ∘ G) := rfl
    rw [← hletters, letterUnits_eq_wordUnits M] at hdense
    exact hdense
  obtain ⟨C⟩ := cpRealization_of_twelveIntertwiners L tracialStart_density.1
    Native.nativeTrace_apply Φ hΦ hmem hinter
  exact no_albert_CPRealization_of_minimal_dense M
    (Native.data.wordModel_minimal_of_dense Native.isSimple b M hM) b hM C

end FiniteMemory.Lift
