module

public import FiniteMemory.Albert.Menus
public import FiniteMemory.Albert.DenseMinimal
public import FiniteMemory.Amplitudes.AlbertExclusion

/-! The fixed word semigroup of any set of settings that includes unsharp ones.
Extra letters, including ideal outcomes, may be retained. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential FiniteMemory.Jordan FiniteMemory.Tools Module

namespace UnsharpSetting

def cycleWord : (s : UnsharpSetting) → List s.Outcome
  | .binary .. => [false, true]
  | .frame .. => ([2, 1, 0] : List (Fin 3))

theorem mem_cycleWord (s : UnsharpSetting) (o : s.Outcome) : o ∈ s.cycleWord := by
  cases s with
  | binary =>
    exact (show ∀ u : Bool, u ∈ ([false,true] : List Bool) by decide) o
  | frame =>
    exact (show ∀ u : Fin 3, u ∈ ([2,1,0] : List (Fin 3)) by decide) o

theorem wordMap_cycleWord (s : UnsharpSetting) :
    ∃ c : ℝ, 0 < c ∧ wordMap s.update s.cycleWord = c • (1 : End ℝ Albert) := by
  cases s with
  | binary p hp r hr =>
    have hr₀ : 0 < r := by linarith
    refine ⟨r^2/(1+r^2)^2, by positivity, ?_⟩
    change binaryFilter r p true * (binaryFilter r p false * 1) = _
    rw [mul_one]
    exact binaryFilter_pair r p hp true
  | frame F η hη₀ hη₁ =>
    have hA : 0 < frameHigh η := by unfold frameHigh; positivity
    have hB : 0 < frameLow η := by unfold frameLow; linarith
    refine ⟨frameHigh η * (frameLow η)^2,by positivity,?_⟩
    change frameFilter F η 0 * (frameFilter F η 1 * (frameFilter F η 2 * 1)) = _
    rw [mul_one, ← mul_assoc]
    exact frameFilter_cycle F η hη₀.le hη₁.le

def contrast : (s : UnsharpSetting) → s.Outcome → ℝ
  | .binary _ _ r _, o => bif o then 2 * Real.log r else -(2 * Real.log r)
  | .frame _ η _ _, _ => Real.log (frameHigh η / frameLow η)

theorem contrast_ne_zero (s : UnsharpSetting) (o : s.Outcome) : s.contrast o ≠ 0 := by
  cases s with
  | binary p hp r hr =>
    have h : 0 < 2 * Real.log r := mul_pos (by norm_num) (Real.log_pos hr)
    cases o <;> simp [contrast, h.ne']
  | frame F η hη₀ hη₁ =>
    apply (Real.log_pos ?_).ne'
    have hB : 0 < frameLow η := by unfold frameLow; linarith
    rw [lt_div_iff₀ hB, one_mul]
    unfold frameLow frameHigh
    linarith

theorem isAtom_atom (s : UnsharpSetting) (o : s.Outcome) : IsAtom (s.atom o) := by
  cases s with
  | binary p hp => exact hp
  | frame F => exact F.atoms o

theorem cubic_element_pos (s : UnsharpSetting) (o : s.Outcome) :
    0 < albertCubicNorm (s.element o) := by
  cases s with
  | binary p hp r hr => exact binaryOutcome_cubic_pos p hp r hr o
  | frame F η hη₀ hη₁ => exact frameOutcome_cubic_pos F η hη₀ hη₁ o

theorem update_exponential (s : UnsharpSetting) (o : s.Outcome) (x : Albert) :
    Native.coordinateEquiv (s.update o x) =
      Real.rpow (albertCubicNorm (s.element o)) (2/3) •
        expEnd (centeredMultiplication (s.atom o) (s.contrast o)) (Native.coordinateEquiv x) := by
  cases s with
  | binary p hp r hr =>
    cases o
    · change Native.coordinateEquiv (binaryFilter r p false x) =
        Real.rpow (albertCubicNorm (binaryOutcomeElement r p false)) (2/3) •
          expEnd (centeredMultiplication p (-(2*Real.log r))) (Native.coordinateEquiv x)
      rw [centeredMultiplication_neg, ← coe_expEndUnit, expEndUnit_neg]
      exact binaryFilter_no_exponential p hp r hr x
    · exact binaryFilter_yes_exponential p hp r hr x
  | frame F η hη₀ hη₁ => exact frameFilter_exponential F η hη₀ hη₁ o x

end UnsharpSetting

private theorem wordMap_constant_rescale {A V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : A → End ℝ V) (c : ℝ) (w : List A) :
    wordMap (fun a => c • T a) w = c ^ w.length • wordMap T w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [wordMap_cons, ih, List.length_cons, pow_succ, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_comm c]

private theorem wordMap_setting_cycle {A : Type*} {p : WordLaw A}
    {m : ℕ} (F : Fin m → UnsharpSetting) (γ : Fin m → ℝ) (hγ : ∀ j, 0 < γ j)
    (M : LinearModel p Albert) (pick : MenuLetter F → A)
    (hpick : ∀ a, M.letter (pick a) = γ a.1 • conditionalMenuLetter F a)
    (j : Fin m) :
    let w := (F j).cycleWord.map (fun o => pick ⟨j,o⟩)
    ∃ c : ℝ, 0 < c ∧ M.wordMap w = c • (1 : End ℝ Albert) := by
  obtain ⟨c,hc,hword⟩ := (F j).wordMap_cycleWord
  let w := (F j).cycleWord
  refine ⟨γ j ^ w.length * c,mul_pos (pow_pos (hγ j) _) hc,?_⟩
  have hh (w' : List (F j).Outcome) :
      M.wordMap (w'.map fun o => pick ⟨j,o⟩) =
        wordMap (fun o => γ j • (F j).update o) w' := by
    induction w' with
    | nil => rfl
    | cons o w' ih =>
      change M.wordMap (w'.map fun u => pick ⟨j,u⟩) * M.letter (pick ⟨j,o⟩) =
        wordMap (fun u => γ j • (F j).update u) w' * (γ j • (F j).update o)
      rw [hpick, ih]
      rfl
  change M.wordMap (w.map fun o => pick ⟨j,o⟩) = _
  rw [hh, wordMap_constant_rescale, hword, smul_smul]

/-- Exact forward and inverse word witnesses for the normalized exponential
of any letter of an unsharp setting, even in the presence of extra outcomes. -/
theorem submenu_exponential_word_witnesses {A : Type*} {p : WordLaw A}
    {m : ℕ} (F : Fin m → UnsharpSetting) (γ : Fin m → ℝ) (hγ : ∀ j, 0 < γ j)
    (M : LinearModel p Albert) (pick : MenuLetter F → A)
    (hpick : ∀ a, M.letter (pick a) = γ a.1 • conditionalMenuLetter F a)
    (a : MenuLetter F) :
    let U := expEndUnit (centeredMultiplication ((F a.1).atom a.2) ((F a.1).contrast a.2))
    let N := M.changeBasisModel Native.coordinateEquiv
    U ∈ N.wordUnits ∧
      (∃ c : ℝ, 0 < c ∧ U.val = c • N.wordMap [pick a]) ∧
      (∃ (w : List A) (c : ℝ), 0 < c ∧ U.inv = c • N.wordMap w) := by
  let N := M.changeBasisModel Native.coordinateEquiv
  let w := (F a.1).cycleWord.map (fun o => pick ⟨a.1,o⟩)
  let t := (F a.1).contrast a.2
  let U := expEndUnit (centeredMultiplication ((F a.1).atom a.2) t)
  let k := γ a.1 * Real.rpow (albertCubicNorm ((F a.1).element a.2)) (2/3)
  have hk : 0 < k := mul_pos (hγ a.1) (Real.rpow_pos_of_pos ((F a.1).cubic_element_pos a.2) _)
  have hletter : N.letter (pick a) = k • U.val := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := Native.coordinateEquiv.surjective x
    change Native.coordinateEquiv (M.letter (pick a)
        (Native.coordinateEquiv.symm (Native.coordinateEquiv x))) =
      k • U.val (Native.coordinateEquiv x)
    rw [Native.coordinateEquiv.symm_apply_apply, hpick, LinearMap.smul_apply, map_smul]
    change γ a.1 • Native.coordinateEquiv ((F a.1).update a.2 x) = _
    rw [(F a.1).update_exponential a.2 x, smul_smul]
    rfl
  obtain ⟨c,hc,hcword⟩ := wordMap_setting_cycle F γ hγ M pick hpick a.1
  have hNword : N.wordMap w = c • (1 : End ℝ Glennie.Albert) := by
    rw [M.changeBasisModel_word, hcword, map_smul, map_one]
  have hm : pick a ∈ w := List.mem_map.mpr ⟨a.2,(F a.1).mem_cycleWord a.2,rfl⟩
  obtain ⟨v,v',hv⟩ := List.append_of_mem hm
  rw [hv] at hNword
  obtain ⟨g,hg,hgval,hginv⟩ := N.cyclic_word_unit v (pick a) v' hc (inv_pos.mpr hk) hNword
  have he : g = U := Units.ext (by rw [hgval, hletter, smul_smul, inv_mul_cancel₀ hk.ne', one_smul])
  subst g
  refine ⟨hg,⟨k⁻¹,inv_pos.mpr hk,?_⟩,
    ⟨v' ++ v,(k⁻¹ * c)⁻¹,inv_pos.mpr (mul_pos (inv_pos.mpr hk) hc),hginv⟩⟩
  change U.val = k⁻¹ • N.wordMap [pick a]
  rw [show N.wordMap [pick a] = N.letter (pick a) by simp [LinearModel.wordMap]]
  exact hgval

theorem submenu_exponential_mem_wordUnits {A : Type*} {p : WordLaw A}
    {m : ℕ} (F : Fin m → UnsharpSetting) (γ : Fin m → ℝ) (hγ : ∀ j, 0 < γ j)
    (M : LinearModel p Albert) (pick : MenuLetter F → A)
    (hpick : ∀ a, M.letter (pick a) = γ a.1 • conditionalMenuLetter F a)
    (a : MenuLetter F) :
    expEndUnit (centeredMultiplication ((F a.1).atom a.2) ((F a.1).contrast a.2)) ∈
      (M.changeBasisModel Native.coordinateEquiv).wordUnits :=
  (submenu_exponential_word_witnesses F γ hγ M pick hpick a).1

private def repeatCycle {A : Type*} (w : List A) (n : ℕ) : List A :=
  (List.replicate n w).flatten

private theorem repeatCycle_succ {A : Type*} (w : List A) (n : ℕ) :
    repeatCycle w (n+1) = w ++ repeatCycle w n := by
  simp [repeatCycle,List.replicate_succ]

private theorem repeatCycle_length {A : Type*} (w : List A) (n : ℕ) :
    (repeatCycle w n).length = n * w.length := by
  induction n with
  | zero => simp [repeatCycle]
  | succ n ih => rw [repeatCycle_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

private theorem wordMap_repeatCycle {A S : Type*} [Monoid S] (T : A → S) (w : List A) (n : ℕ) :
    wordMap T (repeatCycle w n) = wordMap T w ^ n := by
  induction n with
  | zero => simp [repeatCycle]
  | succ n ih => rw [repeatCycle_succ,wordMap_append,ih,pow_succ]

/-- A six-letter word from any unsharp setting that acts as a positive scalar. Inserting copies of
it is called padding. -/
theorem submenu_scalar_padding_six {A : Type*} {p : WordLaw A}
    {m : ℕ} (F : Fin m → UnsharpSetting) (γ : Fin m → ℝ) (hγ : ∀ j, 0 < γ j)
    (M : LinearModel p Albert) (pick : MenuLetter F → A)
    (hpick : ∀ a, M.letter (pick a) = γ a.1 • conditionalMenuLetter F a)
    (j : Fin m) :
    ∃ w : List A, w.length = 6 ∧ ∃ c : ℝ, 0 < c ∧ M.wordMap w = c • (1 : End ℝ Albert) := by
  let w := (F j).cycleWord.map (fun o => pick ⟨j,o⟩)
  let n := 6 / (F j).cycleWord.length
  obtain ⟨c,hc,hcw⟩ := wordMap_setting_cycle F γ hγ M pick hpick j
  refine ⟨repeatCycle w n,?_,c^n,pow_pos hc _,?_⟩
  · rw [repeatCycle_length]
    simp only [w,List.length_map,n]
    cases F j
    · change (6 : ℕ) / 2 * 2 = 6
      decide
    · change (6 : ℕ) / 3 * 3 = 6
      decide
  · change wordMap M.letter (repeatCycle w n) = c^n • 1
    rw [wordMap_repeatCycle, show wordMap M.letter w = c • 1 from hcw, smul_pow, one_pow]

/-- Both sixth powers of the normalized exponential of a letter of an unsharp setting have witnessed
positive rescalings of words of lengths divisible by six. -/
theorem submenu_exponential_pow_six_words {A : Type*} {p : WordLaw A}
    {m : ℕ} (F : Fin m → UnsharpSetting) (γ : Fin m → ℝ) (hγ : ∀ j, 0 < γ j)
    (M : LinearModel p Albert) (pick : MenuLetter F → A)
    (hpick : ∀ a, M.letter (pick a) = γ a.1 • conditionalMenuLetter F a)
    (a : MenuLetter F) :
    let U := expEndUnit (centeredMultiplication ((F a.1).atom a.2) ((F a.1).contrast a.2))
    let N := M.changeBasisModel Native.coordinateEquiv
    (∃ (w : List A) (c : ℝ), w.length = 6 ∧ 0 < c ∧ (U^6).val = c • N.wordMap w) ∧
      (∃ (w : List A) (ell : ℕ) (c : ℝ),
        w.length = 6*ell ∧ 0 < c ∧ ((U⁻¹)^6).val = c • N.wordMap w) := by
  let U := expEndUnit (centeredMultiplication ((F a.1).atom a.2) ((F a.1).contrast a.2))
  let N := M.changeBasisModel Native.coordinateEquiv
  obtain ⟨_,⟨c,hc,hU⟩,⟨w,k,hk,hUi⟩⟩ := submenu_exponential_word_witnesses F γ hγ M pick hpick a
  refine ⟨⟨repeatCycle [pick a] 6,c^6,?_,pow_pos hc _,?_⟩,
    ⟨repeatCycle w 6,w.length,k^6,repeatCycle_length w 6,pow_pos hk _,?_⟩⟩
  · rw [repeatCycle_length]
    rfl
  · change U.val^6 = c^6 • wordMap N.letter (repeatCycle [pick a] 6)
    rw [wordMap_repeatCycle, show U.val = c • wordMap N.letter [pick a] from hU, smul_pow]
  · change U.inv^6 = k^6 • wordMap N.letter (repeatCycle w 6)
    rw [wordMap_repeatCycle, show U.inv = k • wordMap N.letter w from hUi, smul_pow]

/-- Zariski density for the closed word monoid of a set of settings with a
subset of unsharp settings whose tested atoms generate the Jordan algebra. The additional letters
are unrestricted. -/
theorem submenu_denseWordUnits {A ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : WordLaw A} {m : ℕ} (b : Basis ι ℝ Glennie.Albert) (F : Fin m → UnsharpSetting)
    (γ : Fin m → ℝ) (hγ : ∀ j, 0 < γ j)
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (M : LinearModel p Albert) (pick : MenuLetter F → A)
    (hpick : ∀ a, M.letter (pick a) = γ a.1 • conditionalMenuLetter F a) :
    (M.changeBasisModel Native.coordinateEquiv).DenseWordUnitsIn b Native.data.coneGroup := by
  let R := (M.changeBasisModel Native.coordinateEquiv).wordUnits ⊓ Native.data.coneGroup
  have hR (a : MenuLetter F) :
      expEndUnit (centeredMultiplication ((F a.1).atom a.2) ((F a.1).contrast a.2)) ∈ R :=
    ⟨submenu_exponential_mem_wordUnits F γ hγ M pick hpick a,
      centeredMultiplication_coneGroup ((F a.1).isAtom_atom a.2) _⟩
  have hLie := menu_reducedLie_le_of_powers b
    (fun a : MenuLetter F => (F a.1).atom a.2) (fun a => (F a.1).isAtom_atom a.2) hgen R
    (fun a => (F a.1).contrast a.2) (fun a => (F a.1).contrast_ne_zero a.2)
    (fun _ => 1) (fun _ => one_ne_zero) (by simpa only [pow_one] using hR)
  exact Native.coneGroup_le_relativeZariskiSubgroup_of_lie b hLie

/-- No CP realization of finite dimension exists as soon as there is a
positively weighted subset of unsharp settings whose tested atoms generate the Jordan algebra. -/
theorem submenu_no_finite_CPRealization {A : Type*} {p : WordLaw A} {m d : ℕ}
    (F : Fin m → UnsharpSetting) (γ : Fin m → ℝ) (hγ : ∀ j, 0 < γ j)
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (M : LinearModel p Albert) (pick : MenuLetter F → A)
    (hpick : ∀ a, M.letter (pick a) = γ a.1 • conditionalMenuLetter F a) (C : CPRealization p d) :
    False := by
  let b := Module.finBasis ℝ Glennie.Albert
  have hD := submenu_denseWordUnits b F γ hγ hgen M pick hpick
  exact no_albert_CPRealization_of_minimal_dense _ (Native.data.wordModel_minimal_of_dense
    Native.isSimple b _ hD) b hD C


def conditionalMenuModel {m : ℕ} (F : Fin m → UnsharpSetting) (ρ : Albert) (hρ : IsDensity ρ) :
    LinearModel (conditionalMenuLaw F ρ hρ) Albert where
  letter := conditionalMenuLetter F
  start := ρ
  readout := Native.nativeTrace
  eval _ := rfl

def recordedMenuModel {m : ℕ} (F : Fin m → UnsharpSetting) (π : Fin m → ℝ)
    (hπ : ∀ j, 0 < π j) (ρ : Albert) (hρ : IsDensity ρ) :
    LinearModel (recordedMenuLaw F π hπ ρ hρ) Albert where
  letter := recordedMenuLetter F π
  start := ρ
  readout := Native.nativeTrace
  eval _ := rfl

theorem conditionalMenu_no_finite_CPRealization {m d : ℕ} (F : Fin m → UnsharpSetting)
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (ρ : Albert) (hρ : IsDensity ρ) :
    ¬ Nonempty (CPRealization (conditionalMenuLaw F ρ hρ) d) := by
  rintro ⟨C⟩
  exact submenu_no_finite_CPRealization F (fun _ => 1) (fun _ => one_pos) hgen
    (conditionalMenuModel F ρ hρ) id (fun a => (one_smul ℝ (conditionalMenuLetter F a)).symm) C

theorem recordedMenu_no_finite_CPRealization {m d : ℕ} (F : Fin m → UnsharpSetting)
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (π : Fin m → ℝ) (hπ : ∀ j, 0 < π j) (ρ : Albert) (hρ : IsDensity ρ) :
    ¬ Nonempty (CPRealization (recordedMenuLaw F π hπ ρ hρ) d) := by
  rintro ⟨C⟩
  exact submenu_no_finite_CPRealization F π hπ hgen
    (recordedMenuModel F π hπ ρ hρ) id (fun _ => rfl) C

/-- The two functions on words of the three rational frames have no CP realization of
finite dimension, at every sharpness strictly between 0 and 1, for all positive setting coefficients
and from every start state. -/
theorem rationalFrames_unsharp_no_finite_CPRealization {d : ℕ}
    (η : Fin 3 → ℝ) (hη₀ : ∀ j, 0 < η j) (hη₁ : ∀ j, η j < 1)
    (π : Fin 3 → ℝ) (hπ : ∀ j, 0 < π j) (ρ : Albert) (hρ : IsDensity ρ) :
    let F (j : Fin 3) := UnsharpSetting.frame (rationalFrames j) (η j) (hη₀ j) (hη₁ j)
    (¬ Nonempty (CPRealization (conditionalMenuLaw F ρ hρ) d)) ∧
      (¬ Nonempty (CPRealization (recordedMenuLaw F π hπ ρ hρ) d)) := by
  let F (j : Fin 3) := UnsharpSetting.frame (rationalFrames j) (η j) (hη₀ j) (hη₁ j)
  have hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2) := by
    intro x B hB
    exact rationalFrames_generate x B (fun a => hB ⟨a.1,a.2⟩)
  exact ⟨conditionalMenu_no_finite_CPRealization F hgen ρ hρ,
    recordedMenu_no_finite_CPRealization F hgen π hπ ρ hρ⟩

/-- The exclusion for Zariski-dense quasi-realizations on the Albert algebra uses the identity
component of the Albert cubic stabilizer. -/
theorem nativeModel_no_finite_CPRealization {A ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : WordLaw A} {d : ℕ} (M : LinearModel p Albert) (b : Basis ι ℝ Glennie.Albert)
    (hdense : (M.changeBasisModel Native.coordinateEquiv).DenseWordUnitsIn b
      Native.cubicStabilizerComponent) :
    ¬ Nonempty (CPRealization p d) := by
  rintro ⟨C⟩
  have h : (M.changeBasisModel Native.coordinateEquiv).DenseWordUnitsIn b Native.data.coneGroup := by
    rwa [Native.coneGroup_eq_cubicStabilizerComponent]
  exact no_albert_CPRealization_of_minimal_dense _
    (Native.data.wordModel_minimal_of_dense Native.isSimple b _ h) b h C

end FiniteMemory.Albert
