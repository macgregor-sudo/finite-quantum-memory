module

public import FiniteMemory.Albert.Menus
public import ThreeAtomAndFourPoint
public import FiniteMemory.Corner.MatrixCompression
public import FiniteMemory.Corner.MatrixCP
public import FiniteMemory.Corner.Realization

/-! Every finite set of unsharp settings in one unital subalgebra isomorphic to `Herm_3(ℂ)` has one CP realization of
dimension three. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential AlbertSequential.NativeAnalysis
open scoped Matrix BigOperators ComplexOrder Matrix.Norms.L2Operator

def hermJordan (C X : Hermitian3) : Hermitian3 :=
  ⟨(1/2 : ℝ) • ((C.val * X.val) + (X.val * C.val)), by
    rw [selfAdjoint.mem_iff, star_smul, star_add, star_mul, star_mul, star_trivial,
      C.prop, X.prop, add_comm]⟩

theorem hermJordan_embed (W : ComplexWindow) (C X : Hermitian3) :
    W.embedding (hermJordan C X) = jordanMul (W.embedding C) (W.embedding X) :=
  W.preserves_product C X (hermJordan C X) rfl

private theorem hermJordan_square (C : Hermitian3) : (hermJordan C C).val = C.val * C.val := by
  change (1/2 : ℝ) • (C.val * C.val + C.val * C.val) = _
  module

def hermCongruence (C X : Hermitian3) : Hermitian3 :=
  ⟨C.val * X.val * C.val, by
    rw [selfAdjoint.mem_iff, star_mul, star_mul, C.prop, X.prop, Matrix.mul_assoc]⟩

private theorem hermCongruence_eq_quadratic (C X : Hermitian3) :
    hermCongruence C X =
      (2 : ℝ) • hermJordan C (hermJordan C X) - hermJordan (hermJordan C C) X := by
  apply Subtype.ext
  change C.val * X.val * C.val =
    (2 : ℝ) • ((1/2 : ℝ) • ((C.val * (hermJordan C X).val) + ((hermJordan C X).val * C.val))) -
      (1/2 : ℝ) • (((hermJordan C C).val * X.val) + (X.val * (hermJordan C C).val))
  rw [hermJordan_square]
  change _ = (2 : ℝ) • ((1/2 : ℝ) •
    (C.val * ((1/2 : ℝ) • (C.val * X.val + X.val * C.val)) +
      ((1/2 : ℝ) • (C.val * X.val + X.val * C.val)) * C.val)) -
    (1/2 : ℝ) • ((C.val * C.val) * X.val + X.val * (C.val * C.val))
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  module

theorem hermCongruence_embed (W : ComplexWindow) (C X : Hermitian3) :
    W.embedding (hermCongruence C X) = quadraticMap (W.embedding C) (W.embedding X) := by
  rw [hermCongruence_eq_quadratic, map_sub, map_smul,
    hermJordan_embed, hermJordan_embed, hermJordan_embed, hermJordan_embed]
  simp [quadraticMap, two_smul]

private def endingEffect {A : Type*} (C : A → Hermitian3) : List A → Hermitian3
  | [] => 1
  | a :: w => hermCongruence (C a) (endingEffect C w)

private theorem matrix_word_effect {A : Type*} (C : A → Hermitian3)
    (w : List A) (σ : ComplexMatrix3) :
    matrixTrace (wordMap (fun a => matrixCongruence (C a).val) w σ) =
      (Matrix.trace (σ * (endingEffect C w).val)).re := by
  induction w generalizing σ with
  | nil => simp [matrixTrace, wordMap, endingEffect]
  | cons a w ih =>
    change matrixTrace (wordMap (fun a => matrixCongruence (C a).val) w
      (matrixCongruence (C a).val σ)) =
        (Matrix.trace (σ * (hermCongruence (C a) (endingEffect C w)).val)).re
    rw [ih]
    have hC : (C a).valᴴ = (C a).val := (C a).prop
    rw [matrixCongruence_apply, hC]
    change ((C a).val * σ * (C a).val * (endingEffect C w).val).trace.re =
      (σ * ((C a).val * (endingEffect C w).val * (C a).val)).trace.re
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (C a).val]
    simp only [Matrix.mul_assoc]

private theorem native_word_effect {A : Type*} (W : ComplexWindow) (C : A → Hermitian3)
    (w : List A) (ρ : Albert) :
    albertTrace (wordMap (fun a => quadraticMapLinear (W.embedding (C a))) w ρ) =
      tracePairing ρ (W.embedding (endingEffect C w)) := by
  induction w generalizing ρ with
  | nil =>
    change albertTrace ρ = tracePairing ρ (W.embedding 1)
    rw [W.unit, tracePairing_unit_right]
  | cons a w ih =>
    change albertTrace (wordMap (fun a => quadraticMapLinear (W.embedding (C a))) w
      (quadraticMap (W.embedding (C a)) ρ)) =
        tracePairing ρ (W.embedding (hermCongruence (C a) (endingEffect C w)))
    rw [ih, hermCongruence_embed, quadraticMap_self_adjoint]

theorem window_word_trace {A : Type*} (W : ComplexWindow) (C : A → Hermitian3)
    (w : List A) (ρ : Albert) :
    matrixTrace (wordMap (fun a => matrixCongruence (C a).val) w (windowProj W ρ).val) =
      albertTrace (wordMap (fun a => quadraticMapLinear (W.embedding (C a))) w ρ) := by
  rw [matrix_word_effect, windowProj_tracePairing, native_word_effect]

theorem outcome_in_subalgebra (W : NativeJordanSubalgebra) (s : UnsharpSetting)
    (o : s.Outcome) (hb : s.atom o ∈ W.carrier) : s.element o ∈ W.carrier := by
  let b := W.carrier
  have hu : albertUnit ∈ b := W.unit_mem
  cases s with
  | binary p hp r hr =>
    change p ∈ b at hb
    let o' : Bool := o
    change binaryOutcomeElement r p o' ∈ b
    rw [binaryOutcomeElement_eq_split]
    exact b.add_mem (b.smul_mem _ hb) (b.smul_mem _ (b.sub_mem hu hb))
  | frame F η hη₀ hη₁ =>
    change F.atom o ∈ b at hb
    change frameOutcomeElement η (F.atom o) ∈ b
    exact b.add_mem (b.smul_mem _ (b.sub_mem hu hb)) (b.smul_mem _ hb)

private theorem window_matrix_effect_sum {m : ℕ} (F : Fin m → UnsharpSetting) (W : ComplexWindow)
    (C : MenuLetter F → Hermitian3)
    (hC : ∀ a : MenuLetter F, W.embedding (C a) = (F a.1).element a.2) (j : Fin m) :
    (∑ o : (F j).Outcome, (C ⟨j,o⟩).val * (C ⟨j,o⟩).val) = (1 : ComplexMatrix3) := by
  have hsum : (∑ o : (F j).Outcome, hermJordan (C ⟨j,o⟩) (C ⟨j,o⟩)) = 1 := by
    apply W.injective
    rw [map_sum, W.unit]
    simp only [hermJordan_embed, hC]
    have h := (F j).unit_update_sum
    simp only [UnsharpSetting.update, quadraticMapLinear_apply, quadraticMap_unit_argument] at h
    exact h
  let incl : Hermitian3 →+ ComplexMatrix3 :=
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h := congrArg incl hsum
  rw [map_sum] at h
  simpa only [show ∀ X : Hermitian3, incl X = X.val from fun _ => rfl,
    hermJordan_square, show (↑(1 : Hermitian3) : ComplexMatrix3) = 1 from rfl] using h

/-- One CP realization of dimension three for a whole set of unsharp settings in a unital
subalgebra isomorphic to `Herm_3(ℂ)`. The initial density matrix is given by a fixed linear
projection
onto that subalgebra, for every start. -/
theorem common_window_conditional_cp_model {m : ℕ} (F : Fin m → UnsharpSetting) (W : ComplexWindow)
    (hW : ∀ j (o : (F j).Outcome), W.Contains ((F j).atom o)) :
    ∃ E : MenuLetter F → MatrixMap 3,
      (∀ a, IsCP (E a)) ∧
      (∀ j (X : ComplexMatrix3),
        (∑ o : (F j).Outcome, matrixTrace (E ⟨j,o⟩ X)) = matrixTrace X) ∧
      ∀ ρ (hρ : IsDensity ρ), ∃ C : CPRealization (conditionalMenuLaw F ρ hρ) 3,
        C.letter = E ∧ C.start = (windowProj W ρ).val := by
  classical
  have h (a : MenuLetter F) : W.Contains ((F a.1).element a.2) :=
    outcome_in_subalgebra W.toSubalgebra _ _ (hW a.1 a.2)
  choose C hC using h
  let E (a : MenuLetter F) := matrixCongruence (C a).val
  have hcp (a : MenuLetter F) : IsCP (E a) := matrixCongruence_amplifiesPositive _
  have hnorm : ∀ j (X : ComplexMatrix3),
      (∑ o : (F j).Outcome, matrixTrace (E ⟨j,o⟩ X)) = matrixTrace X := by
    intro j X
    have hs (o : (F j).Outcome) :
        (E ⟨j,o⟩ X).trace = (((C ⟨j,o⟩).val * (C ⟨j,o⟩).val) * X).trace := by
      dsimp only [E]
      rw [matrixCongruence_apply, show (C ⟨j,o⟩).valᴴ = (C ⟨j,o⟩).val from (C ⟨j,o⟩).prop,
        Matrix.trace_mul_comm ((C ⟨j,o⟩).val * X), ← Matrix.mul_assoc]
    simp only [matrixTrace, hs, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
      window_matrix_effect_sum F W C hC, one_mul]
  refine ⟨E, hcp, hnorm, ?_⟩
  intro ρ hρ
  have hσ := windowProj_isComplexDensity3 W ρ hρ
  refine ⟨{
    start := (windowProj W ρ).val
    start_psd := hσ.1
    start_trace := by rw [matrixTrace, hσ.2]; rfl
    letter := E
    letter_cp := hcp
    realizes := by
      intro w
      have heq : (fun a => quadraticMapLinear (W.embedding (C a))) = conditionalMenuLetter F := by
        funext a
        rw [hC a]
        rfl
      change matrixTrace (wordMap E w (windowProj W ρ).val) =
        Jordan.Native.nativeTrace (wordMap (conditionalMenuLetter F) w ρ)
      dsimp only [E]
      rw [window_word_trace, heq, Jordan.Native.nativeTrace_apply] }, rfl, rfl⟩

private theorem weighted_word_map {A M : Type*} [Monoid M] [MulAction ℝ M]
    [IsScalarTower ℝ M M] [SMulCommClass ℝ M M] (γ : A → ℝ) (T : A → M) (w : List A) :
    wordMap (fun a => γ a • T a) w = (w.map γ).prod • wordMap T w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [wordMap_cons, ih, List.map_cons, List.prod_cons,
      smul_mul_assoc, mul_smul_comm, smul_smul]


private theorem weighted_matrix_word_apply {A : Type*} {d : ℕ}
    (γ : A → ℝ) (T : A → MatrixMap d) (w : List A) (X : ComplexMatrix d) :
    wordMap (fun a => γ a • T a) w X = (w.map γ).prod • wordMap T w X := by
  induction w generalizing X with
  | nil => simp
  | cons a w ih =>
    simp only [wordMap_cons, mul_apply_eq_comp, smul_apply, ih, List.map_cons,
      List.prod_cons]
    have h : wordMap T w (γ a • T a X) = γ a • wordMap T w (T a X) :=
      (wordMap T w |>.restrictScalars ℝ).map_smul _ _
    rw [h, smul_smul, mul_comm]

theorem weight_conditional_device {m d : ℕ} (F : Fin m → UnsharpSetting)
    (σ : Albert → ComplexMatrix d) (T : MenuLetter F → MatrixMap d)
    (hT : ∀ a, IsCP (T a))
    (hnorm : ∀ j (X : ComplexMatrix d),
      (∑ o : (F j).Outcome, matrixTrace (T ⟨j,o⟩ X)) = matrixTrace X)
    (hreal : ∀ ρ (hρ : IsDensity ρ), ∃ C : CPRealization (conditionalMenuLaw F ρ hρ) d,
      C.letter = T ∧ C.start = σ ρ)
    (π : Fin m → ℝ) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) :
    let E (a : MenuLetter F) := π a.1 • T a
    (∀ a, IsCP (E a)) ∧
      ∀ ρ (hρ : IsDensity ρ), ∃ C : CPRealization (recordedMenuLaw F π hπ ρ hρ) d,
        C.letter = E ∧ C.start = σ ρ ∧ C.Normalized := by
  let E (a : MenuLetter F) := π a.1 • T a
  have hE (a : MenuLetter F) : IsCP (E a) := (hT a).smul (hπ a.1).le
  refine ⟨hE,?_⟩
  intro ρ hρ
  obtain ⟨C₀,hC₀,hs₀⟩ := hreal ρ hρ
  let C : CPRealization (recordedMenuLaw F π hπ ρ hρ) d :=
    { start := C₀.start
      start_psd := C₀.start_psd
      start_trace := C₀.start_trace
      letter := E
      letter_cp := hE
      realizes := by
        intro w
        let γ (a : MenuLetter F) := π a.1
        have hletter : recordedMenuLetter F π = fun a => γ a • conditionalMenuLetter F a := rfl
        have hEw : E = fun a => γ a • T a := rfl
        change matrixTrace (wordMap E w C₀.start) =
          Jordan.Native.nativeTrace (wordMap (recordedMenuLetter F π) w ρ)
        rw [hEw, weighted_matrix_word_apply, hletter, weighted_word_map]
        change matrixTrace ((w.map γ).prod • wordMap T w C₀.start) =
          Jordan.Native.nativeTrace ((w.map γ).prod • wordMap (conditionalMenuLetter F) w ρ)
        rw [map_smul]
        unfold matrixTrace
        rw [Matrix.trace_smul, Complex.smul_re]
        have hc := C₀.realizes w
        change matrixTrace (wordMap C₀.letter w C₀.start) =
          Jordan.Native.nativeTrace (wordMap (conditionalMenuLetter F) w ρ) at hc
        rw [hC₀] at hc
        change (w.map γ).prod * matrixTrace (wordMap T w C₀.start) =
          (w.map γ).prod * Jordan.Native.nativeTrace (wordMap (conditionalMenuLetter F) w ρ)
        rw [hc] }
  refine ⟨C,rfl,hs₀,?_⟩
  intro X _
  change matrixTrace ((∑ a, E a) X) = matrixTrace X
  rw [sum_apply]
  simp only [matrixTrace, Matrix.trace_sum, Complex.re_sum]
  rw [Fintype.sum_sigma]
  dsimp only [E]
  simp only [smul_apply, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
    ← Finset.mul_sum]
  change (∑ j, π j * (∑ o : (F j).Outcome, matrixTrace (T ⟨j,o⟩ X))) = matrixTrace X
  simp only [hnorm, ← Finset.sum_mul, hπsum, one_mul]

/-- The selected labels can also be recorded with any positive iid setting probabilities. -/
theorem common_window_recorded_cp_model {m : ℕ} (F : Fin m → UnsharpSetting) (W : ComplexWindow)
    (hW : ∀ j (o : (F j).Outcome), W.Contains ((F j).atom o))
    (π : Fin m → ℝ) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) :
    ∃ E : MenuLetter F → MatrixMap 3,
      (∀ a, IsCP (E a)) ∧
      ∀ ρ (hρ : IsDensity ρ), ∃ C : CPRealization (recordedMenuLaw F π hπ ρ hρ) 3,
        C.letter = E ∧ C.start = (windowProj W ρ).val ∧ C.Normalized := by
  obtain ⟨T,hT,hnorm,hreal⟩ := common_window_conditional_cp_model F W hW
  let E (a : MenuLetter F) := π a.1 • T a
  exact ⟨E, weight_conditional_device F (fun ρ => (windowProj W ρ).val) T hT hnorm hreal π hπ hπsum⟩

/-- A set of settings consisting of the two ordered frames,
with independently selected sharpnesses. -/
def twoFrameMenu (F G : NativeJordanFrame) (η : Fin 2 → ℝ)
    (hη₀ : ∀ j, 0 < η j) (hη₁ : ∀ j, η j < 1) : Fin 2 → UnsharpSetting :=
  fun j => .frame (![F,G] j) (η j) (hη₀ j) (hη₁ j)

theorem twoFrameMenu_common_window (F G : NativeJordanFrame) (η : Fin 2 → ℝ)
    (hη₀ : ∀ j, 0 < η j) (hη₁ : ∀ j, η j < 1) :
    ∃ W : ComplexWindow, ∀ j (o : (twoFrameMenu F G η hη₀ hη₁ j).Outcome),
      W.Contains ((twoFrameMenu F G η hη₀ hη₁ j).atom o) := by
  obtain ⟨W,hF,hG⟩ := two_frames_common_complex_window F G
  refine ⟨W, ?_⟩
  intro j o
  fin_cases j
  · exact hF o
  · exact hG o

/-- For two complete frames with unsharp settings and positive setting
probabilities summing to one, both functions on words have CP realizations of dimension three.
The conditional realization is normalized at each setting and the recorded one is jointly
normalized. The letter maps are fixed across starts, and the initial density matrix is the
projection of the start state. -/
theorem two_frames_unsharp_qutrit (F G : NativeJordanFrame) (η : Fin 2 → ℝ)
    (hη₀ : ∀ j, 0 < η j) (hη₁ : ∀ j, η j < 1)
    (π : Fin 2 → ℝ) (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) :
    let M := twoFrameMenu F G η hη₀ hη₁
    ∃ (W : ComplexWindow) (T U : MenuLetter M → MatrixMap 3),
      (∀ a, IsCP (T a) ∧ IsCP (U a)) ∧
      (∀ a, U a = π a.1 • T a) ∧
      (∀ j (X : ComplexMatrix3),
        (∑ o : (M j).Outcome, matrixTrace (T ⟨j,o⟩ X)) = matrixTrace X) ∧
      ∀ ρ (hρ : IsDensity ρ),
        (∃ C : CPRealization (conditionalMenuLaw M ρ hρ) 3,
          C.letter = T ∧ C.start = (windowProj W ρ).val) ∧
        (∃ C : CPRealization (recordedMenuLaw M π hπ ρ hρ) 3,
          C.letter = U ∧ C.start = (windowProj W ρ).val ∧ C.Normalized) := by
  let M := twoFrameMenu F G η hη₀ hη₁
  obtain ⟨W,hW⟩ := twoFrameMenu_common_window F G η hη₀ hη₁
  obtain ⟨T,hT,hTnorm,hTc⟩ := common_window_conditional_cp_model M W hW
  obtain ⟨hU,hUr⟩ := weight_conditional_device M (fun ρ => (windowProj W ρ).val) T hT hTnorm hTc π hπ hπsum
  exact ⟨W,T,fun a => π a.1 • T a,fun a => ⟨hT a,hU a⟩,fun _ => rfl,
    hTnorm,fun ρ hρ => ⟨hTc ρ hρ,hUr ρ hρ⟩⟩

end FiniteMemory.Albert
