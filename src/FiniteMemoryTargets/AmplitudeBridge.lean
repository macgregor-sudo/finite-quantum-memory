module

public import FiniteMemoryTargets.Amplitude.Contains
public import FiniteMemoryTargets.Amplitude.Physical
public import FiniteMemoryTargets.ClassicalBridge
public import FiniteMemoryTargets.PublicModel
public import FiniteMemory.Amplitudes.RealizedCone

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory FiniteMemory.Tools FiniteMemory.Amplitudes FiniteMemory.Jordan Matrix Module
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

private theorem reach_eq_realized {A d} {p : WordLaw A} (C : CPRealization p d)
    (K : A → List (Mat d)) (x : Mat d) (hx : C.start = x)
    (h : ∀ a y, C.letter a y = applyK (K a) y) : reach K x = C.linearModel.reachable := by
  unfold reach LinearModel.reachable
  congr 2
  funext w
  rw [← hx,reached_word K _ h,C.linearModel_wordMap_apply,C.linearModel_start]

theorem public_amplitudes {A : Type*} [Fintype A] {N d}
    (Q : JordanSpace N) (M : Model A N) (p : List A → ℝ) (hp : models M p Q) :
    ¬ classicalLaw p ∧ ∀ (x : Mat d) (K : A → List (Mat d)), x.PosSemidef → x.trace = 1 →
    deviceLaw K x = p → ∃ (m : ℕ) (V : Rect d m), 0 < m ∧ m ≤ d ∧ V.conjTranspose * V = 1 ∧
    (∀ w, let y := reached K x w; V * (V.conjTranspose * y * V) * V.conjTranspose = y) ∧
    (∃ y ∈ reach K x, (V.conjTranspose * y * V).PosDef) ∧
    (∃ U, leastCorner M (compress K V) U) ∧ ∀ U, leastCorner M (compress K V) U →
      containsAmplitudes Q M (compress K V) (V.conjTranspose * x * V) U := by
  refine ⟨public_not_classical Q M p hp,?_⟩
  intro x K hx ht he
  let J := publicData Q
  let b := publicBasis N
  let L := nativeModelOf hp
  let C : CPRealization (lawOfModels hp) d := physicalRealization x K hx ht he
  have hs := publicData_simple Q
  let : Nontrivial (PublicHilbert N) := ⟨⟨J.unit,0,hs.1⟩⟩
  obtain ⟨n,⟨F⟩⟩ := J.exists_frame
  have hn : 2 ≤ n := by rw [J.frame_size_eq_rank F]; exact publicData_rank Q
  obtain ⟨T,hdim,hB⟩ := J.realization_contains_hermitianJordanConstituent F hn hs L
    (nativeModelOf_minimal hp) b (nativeModelOf_dense hp) C
  let V := T.isometry
  let K' := compress K V
  let x' := Vᴴ * x * V
  have hx' : T.realized.start = x' := by
    change T.realized.start = T.isometryᴴ * C.start * T.isometry
    simpa only [matrixCongruence_apply,Matrix.conjTranspose_conjTranspose] using T.start_eq
  have hact (a) (y : Mat T.dim) : T.realized.letter a y = applyK (K' a) y := by
    rw [T.letters_eq]
    change Vᴴ * (C.letter a (V*y*Vᴴ)) * (Vᴴ)ᴴ = _
    rw [Matrix.conjTranspose_conjTranspose]
    exact (applyK_compress V (K a) y).symm
  have hr := reach_eq_realized C K x rfl (fun _ _ => rfl)
  have hr' := (reach_eq_realized T.realized K' x' hx' hact).trans T.reachable_eq.symm
  have hw (w) : reached K' x' w = T.realized.wordMap w T.realized.start := by
    rw [← hx', reached_word K' _ hact]
  have hcoord : modelCoordinates L b = M := nativeModelOf_coordinates hp
  have hleast (U : Op T.dim) := leastCorner_coordinate L b T.semigroup T.realized.letter K' hact T.members_eq U
  simp only [hcoord] at hleast
  refine ⟨T.dim,V,T.realized.dim_pos,hdim,T.isometry_eq,?_,?_,?_,?_⟩
  · intro w
    have hy : reached K x w ∈ C.linearModel.reachable := hr ▸ Submodule.subset_span (Set.mem_range_self w)
    simpa only [matrixCongruence_apply,Matrix.conjTranspose_conjTranspose] using T.roundtrip _ hy
  · obtain ⟨y,hy,hpos⟩ := T.positiveDefiniteRepresentative
    exact ⟨y,hr.symm ▸ hy,by simpa only [matrixCongruence_apply,Matrix.conjTranspose_conjTranspose] using hpos⟩
  · obtain ⟨U,hf,_,hu,hmin⟩ := T.semigroup.exists_leastRank_fiber_idempotent
    exact ⟨U,(hleast U).mpr ⟨hf,hu,hmin⟩⟩
  · intro U hu
    obtain ⟨hf,hu,hmin⟩ := (hleast U).mp hu
    obtain ⟨B⟩ := T.semigroup.exists_blockCorner_of_fiber hf hu
    obtain ⟨W⟩ := hB U hf hu hmin B
    apply containsOfCorner Q M K' x' B T.semigroup hf W hr'
    · intro w
      obtain ⟨h,he⟩ := T.state_eq w
      refine ⟨⟨_,h⟩,(hw w).symm,?_⟩
      rw [he]
      refine Eq.trans ?_ (congrArg (fun m : Model A N => wordMatrix m w *ᵥ m.start) hcoord)
      rw [modelCoordinates_word]
      exact (LinearMap.toMatrix_mulVec_repr b b (L.wordMap w) L.start).symm
    · exact (J.compressed_positiveCone_sign hs b L (nativeModelOf_dense hp) T).imp And.left And.left

end FiniteMemoryTargets
