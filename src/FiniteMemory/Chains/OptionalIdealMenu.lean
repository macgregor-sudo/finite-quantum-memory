module

public import FiniteMemory.Chains.GeneralMenuSemigroup
public import FiniteMemory.Chains.SettingWeights

@[expose] public section
noncomputable section

open scoped BigOperators

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert FiniteMemory.Jordan

/-- An ideal binary or frame setting that may be included in a mixed set of settings. -/
inductive IdealSetting
  | binary (p : Albert) (atom : IsAtom p)
  | frame (F : NativeJordanFrame)

namespace IdealSetting

def Outcome : IdealSetting → Type
  | .binary .. => Bool
  | .frame .. => Fin 3

instance (s : IdealSetting) : Fintype s.Outcome := by
  cases s <;> unfold Outcome <;> infer_instance

def element : (s : IdealSetting) → s.Outcome → Albert
  | .binary p _, b => bif (show Bool from b) then p else albertUnit - p
  | .frame F, o => F.atom o

def update (s : IdealSetting) (o : s.Outcome) : Module.End ℝ Albert :=
  quadraticMapLinear (s.element o)

theorem element_idem (s : IdealSetting) (o : s.Outcome) :
    jordanMul (s.element o) (s.element o) = s.element o := by
  cases s with
  | binary p hp =>
    cases o
    · change jordanMul (albertUnit-p) (albertUnit-p) = albertUnit-p
      simp only [jordanMul_sub_left, jordanMul_sub_right, jordanMul_albertUnit_left,
        jordanMul_albertUnit_right, hp.1, sub_self, sub_zero]
    · exact hp.1
  | frame F => exact (F.atoms o).1

theorem element_sum (s : IdealSetting) : (∑ o, s.element o) = albertUnit := by
  cases s with
  | binary p hp =>
    change (∑ b : Bool, (bif b then p else albertUnit - p)) = albertUnit
    rw [Fintype.sum_bool]
    change p+(albertUnit-p) = albertUnit
    abel
  | frame F => exact F.sum_unit

theorem update_positive (s : IdealSetting) (o : s.Outcome) (x : Albert) (hx : IsPositive x) :
    IsPositive (s.update o x) := isPositive_quadraticMap _ _ hx

theorem unit_update_sum (s : IdealSetting) : (∑ o, s.update o albertUnit) = albertUnit := by
  simp only [update, quadraticMapLinear_apply, quadraticMap_unit_argument, s.element_idem, s.element_sum]

theorem trace_update_sum (s : IdealSetting) (x : Albert) :
    ∑ o, albertTrace (s.update o x) = albertTrace x := by
  simp only [update, quadraticMapLinear_apply, albertTrace_quadraticMap, s.element_idem]
  let f := tracePairingFunctional x
  have hh : (∑ o, f (s.element o)) = f albertUnit := by rw [← map_sum, s.element_sum]
  simpa only [f, tracePairingFunctional_apply, tracePairing_comm, tracePairing_unit_right] using hh

end IdealSetting

abbrev IdealMenuLetter {n : ℕ} (G : Fin n → IdealSetting) := Sigma (fun j : Fin n => (G j).Outcome)
abbrev MixedMenuLetter {m n : ℕ} (F : Fin m → UnsharpSetting) (G : Fin n → IdealSetting) :=
  Sum (MenuLetter F) (IdealMenuLetter G)

def mixedRecordedLetter {m n : ℕ} (F : Fin m → UnsharpSetting) (G : Fin n → IdealSetting)
    (γ : Fin m → ℝ) (θ : Fin n → ℝ) : MixedMenuLetter F G → Module.End ℝ Albert
  | .inl a => recordedMenuLetter F γ a
  | .inr a => θ a.1 • (G a.1).update a.2

/-- A set of settings keeps both unsharp and optional ideal outcomes with their original
setting probabilities, and has exactly the random-setting update. -/
def mixedRecordedAlbertLetterSystem {m n : ℕ}
    (F : Fin m → UnsharpSetting) (G : Fin n → IdealSetting)
    (γ : Fin m → ℝ) (θ : Fin n → ℝ) (hγ : ∀ j, 0 < γ j) (hθ : ∀ j, 0 < θ j)
    (hSum : (∑ j, γ j) + (∑ j, θ j) = 1) : AlbertLetterSystem (MixedMenuLetter F G) where
  letter := mixedRecordedLetter F G γ θ
  positive a x hx := by
    cases a with
    | inl a => exact isPositive_smul (γ a.1) _ (hγ a.1).le ((F a.1).update_positive a.2 x hx)
    | inr a => exact isPositive_smul (θ a.1) _ (hθ a.1).le ((G a.1).update_positive a.2 x hx)
  adjoint a x y := by
    cases a with
    | inl a =>
      change tracePairing (γ a.1 • quadraticMap ((F a.1).element a.2) x) y =
        tracePairing x (γ a.1 • quadraticMap ((F a.1).element a.2) y)
      rw [tracePairing_smul_left, tracePairing_smul_right, quadraticMap_self_adjoint]
    | inr a =>
      change tracePairing (θ a.1 • quadraticMap ((G a.1).element a.2) x) y =
        tracePairing x (θ a.1 • quadraticMap ((G a.1).element a.2) y)
      rw [tracePairing_smul_left, tracePairing_smul_right, quadraticMap_self_adjoint]
  trace_sum x := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
    simp only [mixedRecordedLetter, recordedMenuLetter, conditionalMenuLetter, LinearMap.smul_apply,
      albertTrace_smul, ← Finset.mul_sum, UnsharpSetting.trace_update_sum, IdealSetting.trace_update_sum,
      ← Finset.sum_mul, ← add_mul, hSum, one_mul]
  unit_sum := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
    simp only [mixedRecordedLetter, recordedMenuLetter, conditionalMenuLetter, LinearMap.smul_apply,
      ← Finset.smul_sum, UnsharpSetting.unit_update_sum, IdealSetting.unit_update_sum,
      ← Finset.sum_smul, ← add_smul, hSum, one_smul]

private theorem continuous_nonneg_smul_quadratic (t : ℝ) (ht : 0 ≤ t) (y : Albert) :
    Continuous (fun x : Albert => t • quadraticMap y x) := by
  let z := Real.sqrt t • y
  have h := continuous_quadraticMap.comp
    ((continuous_const (y := z)).prodMk (continuous_id : Continuous (id : Albert → Albert)))
  apply h.congr
  intro x
  change quadraticMap z x = t • quadraticMap y x
  dsimp only [z]
  rw [quadraticMap_smul_left, Real.sq_sqrt ht]

theorem continuous_mixedRecordedLetter {m n : ℕ}
    (F : Fin m → UnsharpSetting) (G : Fin n → IdealSetting)
    (γ : Fin m → ℝ) (θ : Fin n → ℝ) (hγ : ∀ j, 0 < γ j) (hθ : ∀ j, 0 < θ j)
    (a : MixedMenuLetter F G) : Continuous (mixedRecordedLetter F G γ θ a) := by
  cases a with
  | inl a => exact continuous_nonneg_smul_quadratic _ (hγ a.1).le _
  | inr a => exact continuous_nonneg_smul_quadratic _ (hθ a.1).le _

theorem continuous_recordedMenuLetter {m : ℕ}
    (F : Fin m → UnsharpSetting) (γ : Fin m → ℝ) (hγ : ∀ j, 0 < γ j) (a : MenuLetter F) :
    Continuous (recordedMenuLetter F γ a) :=
  continuous_nonneg_smul_quadratic _ (hγ a.1).le _

namespace AlbertLetterSystem

variable {A : Type*} [Fintype A]

def distribution (M : AlbertLetterSystem A) (ρ : AlbertDensity) (L : ℕ) : Distribution (Word A L) :=
  WordLaw.distributionAt (M.lawFrom ρ) (M.lawFrom_normalized ρ) L

theorem distribution_eq_albertDistribution (M : AlbertLetterSystem A) (ρ : AlbertDensity) (L : ℕ) :
    M.distribution ρ L = albertDistribution M.letter M.positive M.trace_sum L ρ := rfl

theorem distribution_dropLast (M : AlbertLetterSystem A) (ρ : AlbertDensity) (L : ℕ) :
    dropLast (M.distribution ρ (L+1)) = M.distribution ρ L :=
  WordLaw.distributionAt_dropLast _ _ _

end AlbertLetterSystem

/-- The setting coefficient attached to each recorded letter. -/
def mixedMenuWeight {m n : ℕ} {F : Fin m → UnsharpSetting} {G : Fin n → IdealSetting}
    (γ : Fin m → ℝ) (θ : Fin n → ℝ) : MixedMenuLetter F G → ℝ
  | .inl a => γ a.1
  | .inr a => θ a.1

/-- The marginal for a prescribed sequence of settings. -/
def mixedConditionalMenuLaw {m n : ℕ} (F : Fin m → UnsharpSetting)
    (G : Fin n → IdealSetting) (ρ : AlbertDensity) : WordLaw (MixedMenuLetter F G) :=
  lawFromPositiveLetters (mixedRecordedLetter F G (fun _ => 1) (fun _ => 1)) (by
    intro a x hx
    cases a with
    | inl a =>
      change IsPositive ((1 : ℝ) • (F a.1).update a.2 x)
      simpa only [one_smul] using (F a.1).update_positive a.2 x hx
    | inr a =>
      change IsPositive ((1 : ℝ) • (G a.1).update a.2 x)
      simpa only [one_smul] using (G a.1).update_positive a.2 x hx) ρ.val ρ.property

def mixedConditionalTable {m n : ℕ} (F : Fin m → UnsharpSetting)
    (G : Fin n → IdealSetting) (ρ : AlbertDensity) (L : ℕ) (w : Word (MixedMenuLetter F G) L) : ℝ :=
  mixedConditionalMenuLaw F G ρ (List.ofFn w)

private theorem wordMap_scaled_ofFn {A : Type*} (T : A → Module.End ℝ Albert)
    (r : A → ℝ) (L : ℕ) (w : Word A L) :
    wordMap (fun a => r a • T a) (List.ofFn w) =
      (∏ t : Fin L, r (w t)) • wordMap T (List.ofFn w) := by
  induction L with
  | zero => simp [wordMap_nil]
  | succ L ih =>
    simp only [List.ofFn_succ, wordMap_cons, ih, smul_mul_smul, Fin.prod_univ_succ]
    rw [mul_comm]

/-- Feeding the marginal for a prescribed sequence of settings independent positive setting
probabilities gives exactly
its recorded random-setting marginal, including optional ideal outcomes. -/
theorem mixedRecorded_distribution_eq_weighted {m n : ℕ} (F : Fin m → UnsharpSetting)
    (G : Fin n → IdealSetting) (γ : Fin m → ℝ) (θ : Fin n → ℝ)
    (hγ : ∀ j, 0 < γ j) (hθ : ∀ j, 0 < θ j) (hSum : (∑ j, γ j) + (∑ j, θ j) = 1)
    (ρ : AlbertDensity) (L : ℕ) :
    ((mixedRecordedAlbertLetterSystem F G γ θ hγ hθ hSum).distribution ρ L).mass =
      PositiveEndChain.weightedTable (mixedConditionalTable F G ρ L) (mixedMenuWeight γ θ) := by
  funext w
  let T := mixedRecordedLetter F G (fun _ => 1) (fun _ => 1)
  let r : MixedMenuLetter F G → ℝ := mixedMenuWeight γ θ
  have he (a : MixedMenuLetter F G) : mixedRecordedLetter F G γ θ a = r a • T a := by
    cases a with
    | inl a => simp [mixedRecordedLetter, r, T, mixedMenuWeight, recordedMenuLetter]
    | inr a => simp [mixedRecordedLetter, r, T, mixedMenuWeight]
  change Native.nativeTrace (wordMap (mixedRecordedLetter F G γ θ) (List.ofFn w) ρ.val) =
    (∏ t : Fin L, r (w t)) * Native.nativeTrace (wordMap T (List.ofFn w) ρ.val)
  rw [show mixedRecordedLetter F G γ θ = fun a => r a • T a from funext he, wordMap_scaled_ofFn,
    LinearMap.smul_apply, map_smul, smul_eq_mul]

theorem mixedConditional_chainFits_iff_recorded {m n : ℕ} (F : Fin m → UnsharpSetting)
    (G : Fin n → IdealSetting) (γ : Fin m → ℝ) (θ : Fin n → ℝ)
    (hγ : ∀ j, 0 < γ j) (hθ : ∀ j, 0 < θ j) (hSum : (∑ j, γ j) + (∑ j, θ j) = 1)
    (ρ : AlbertDensity) (L d : ℕ) :
    ChainFits (mixedConditionalTable F G ρ L) d ↔
      ChainFits ((mixedRecordedAlbertLetterSystem F G γ θ hγ hθ hSum).distribution ρ L).mass d := by
  rw [mixedRecorded_distribution_eq_weighted F G γ θ hγ hθ hSum]
  have hpos (a : MixedMenuLetter F G) : 0 < mixedMenuWeight γ θ a := by
    cases a with
    | inl a => exact hγ a.1
    | inr a => exact hθ a.1
  constructor
  · rintro ⟨D, C, hD, hC⟩
    let e := PositiveEndChain.weightedEquiv (D := D) (mixedConditionalTable F G ρ L) (mixedMenuWeight γ θ) hpos
    exact ⟨D, (e ⟨C, hC⟩).val, hD, (e ⟨C, hC⟩).property⟩
  · rintro ⟨D, C, hD, hC⟩
    let e := PositiveEndChain.weightedEquiv (D := D) (mixedConditionalTable F G ρ L) (mixedMenuWeight γ θ) hpos
    exact ⟨D, (e.symm ⟨C, hC⟩).val, hD, (e.symm ⟨C, hC⟩).property⟩

end FiniteMemory.Chains
