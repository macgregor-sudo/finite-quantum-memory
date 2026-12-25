module

public import FiniteMemory.Lift.Gauge
public import FiniteMemory.Corner.MatrixCompression
public import FiniteMemory.Corner.MatrixCP
public import FiniteMemory.Corner.Realization
public import NativeWordPositivity

/-! The exact implication from static CP intertwiners to a CP realization with one
fixed map per letter. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential AlbertSequential.NativeAnalysis
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

/-- A completely positive map preserving the slice descends to a positive map
when it intertwines the projection. -/
theorem positive_of_twelveIntertwiner (G : Module.End ℝ Albert)
    (Φ : MatrixMap 12) (hΦ : IsCP Φ)
    (hmem : ∀ X : twelveSlice, Φ X.val ∈ twelveSlice)
    (hinter : ∀ X : twelveSlice, twelveProjection ⟨Φ X.val,hmem X⟩ = G (twelveProjection X))
    {x : Albert} (hx : IsPositive x) : IsPositive (G x) := by
  have hlift : x ∈ twelveProjection '' {X : twelveSlice | X.val.PosSemidef} := by
    rw [twelveProjection_image_psd]
    exact hx
  obtain ⟨X,hX,hproj⟩ := hlift
  have hout : G x ∈ twelveProjection '' {X : twelveSlice | X.val.PosSemidef} := by
    refine ⟨⟨Φ X.val,hmem X⟩, hΦ.pos hX, ?_⟩
    rw [hinter, hproj]
  rw [twelveProjection_image_psd] at hout
  exact hout

/-- A quasi-realization on the Albert algebra with positive start and trace readout has a CP
realization if CP letter maps preserve the size-twelve slice and intertwine its projection. -/
theorem cpRealization_of_twelveIntertwiners {A : Type*} {p : WordLaw A}
    (L : LinearModel p Albert) (hstart : IsPositive L.start)
    (htrace : ∀ x, L.readout x = albertTrace x)
    (Φ : A → MatrixMap 12) (hΦ : ∀ a, IsCP (Φ a))
    (hmem : ∀ a (X : twelveSlice), Φ a X.val ∈ twelveSlice)
    (hinter : ∀ a (X : twelveSlice),
      twelveProjection ⟨Φ a X.val, hmem a X⟩ = L.letter a (twelveProjection X)) :
    Nonempty (CPRealization p 12) := by
  obtain ⟨S,T,hS,hSS,hTS⟩ := exists_twelve_trace_gauge
  have hlift : L.start ∈ twelveProjection '' {X : twelveSlice | X.val.PosSemidef} := by
    rw [twelveProjection_image_psd]
    exact hstart
  obtain ⟨X₀,hX₀,hproj⟩ := hlift
  let letter (a : A) : MatrixMap 12 :=
    (matrixCongruence S).comp ((Φ a).comp (matrixCongruence T))
  have hcp (a : A) : IsCP (letter a) := by
    have h : RectAmplifiesPositive (Φ a : ComplexMatrix 12 → ComplexMatrix 12) := hΦ a
    exact (matrixCongruence_amplifiesPositive S).comp (h.comp (matrixCongruence_amplifiesPositive T))
  have hstep (a : A) (X : twelveSlice) :
      letter a (matrixCongruence S X.val) = matrixCongruence S (Φ a X.val) := by
    change matrixCongruence S (Φ a (matrixCongruence T (matrixCongruence S X.val))) = _
    rw [← matrixCongruence_mul, hTS]
    simp
  have hre (X : twelveSlice) :
      matrixTrace (matrixCongruence S X.val) = albertTrace (twelveProjection X) := by
    unfold matrixTrace
    rw [matrixCongruence_apply, gauge_trace hS hSS,
      twelveTraceCertificate_represents_trace]
  have liftWord (w : List A) (X : twelveSlice) :
      ∃ Y : twelveSlice, wordMap letter w (matrixCongruence S X.val) = matrixCongruence S Y.val ∧
        twelveProjection Y = wordMap L.letter w (twelveProjection X) := by
    induction w generalizing X with
    | nil => exact ⟨X, rfl, rfl⟩
    | cons a w ih =>
      let X' : twelveSlice := ⟨Φ a X.val, hmem a X⟩
      obtain ⟨Y, hY, hprojY⟩ := ih X'
      refine ⟨Y, ?_, ?_⟩
      · change wordMap letter w (letter a (matrixCongruence S X.val)) = _
        rw [hstep]
        exact hY
      · change twelveProjection Y = wordMap L.letter w (L.letter a (twelveProjection X))
        rw [hprojY, show twelveProjection X' = L.letter a (twelveProjection X) from hinter a X]
  refine ⟨{
    start := matrixCongruence S X₀.val
    start_psd := hX₀.mul_mul_conjTranspose_same S
    start_trace := by rw [hre, hproj, ← htrace]; exact L.readout_start
    letter := letter
    letter_cp := hcp
    realizes := by
      intro w
      obtain ⟨Y,hY,hYproj⟩ := liftWord w X₀
      rw [hY, hre, hYproj, hproj, ← htrace]
      exact L.eval w }⟩

end FiniteMemory.Lift
