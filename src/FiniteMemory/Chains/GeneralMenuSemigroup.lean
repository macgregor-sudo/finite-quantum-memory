module

public import FiniteMemory.Chains.AlbertWordDynamics
public import FiniteMemory.Albert.FixedMenu

@[expose] public section
noncomputable section

open scoped BigOperators

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert FiniteMemory.Jordan FiniteMemory.Tools

/-- The exact weighted set of unsharp settings, with the original recorded settings. -/
def recordedAlbertLetterSystem {m : ℕ} (F : Fin m → UnsharpSetting) (π : Fin m → ℝ)
    (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) : AlbertLetterSystem (MenuLetter F) where
  letter := recordedMenuLetter F π
  positive a x hx := isPositive_smul (π a.1) _ (hπ a.1).le ((F a.1).update_positive a.2 x hx)
  adjoint a x y := by
    change tracePairing (π a.1 • quadraticMap ((F a.1).element a.2) x) y =
      tracePairing x (π a.1 • quadraticMap ((F a.1).element a.2) y)
    rw [tracePairing_smul_left, tracePairing_smul_right, quadraticMap_self_adjoint]
  trace_sum x := by
    rw [Fintype.sum_sigma]
    simp only [recordedMenuLetter, conditionalMenuLetter, LinearMap.smul_apply, albertTrace_smul,
      ← Finset.mul_sum, UnsharpSetting.trace_update_sum, ← Finset.sum_mul, hπsum, one_mul]
  unit_sum := by
    rw [Fintype.sum_sigma]
    simp only [recordedMenuLetter, conditionalMenuLetter, LinearMap.smul_apply, ← Finset.smul_sum,
      UnsharpSetting.unit_update_sum, ← Finset.sum_smul, hπsum, one_smul]

/-- The quasi-realization of a recorded letter system that starts at the maximally mixed state
`e/3`. -/
def AlbertLetterSystem.model {A : Type*} [Fintype A] (M : AlbertLetterSystem A) : LinearModel M.law Albert where
  letter := M.letter
  start := tracialStart
  readout := Native.nativeTrace
  eval _ := rfl

/-- A subset of unsharp settings whose tested atoms generate the Jordan algebra makes the
reachable span full even when
additional, ideal or otherwise, recorded settings are retained. -/
theorem AlbertLetterSystem.prefix_span_of_submenu {A : Type*} [Fintype A]
    (M : AlbertLetterSystem A) {m : ℕ} (F : Fin m → UnsharpSetting)
    (γ : Fin m → ℝ) (hγ : ∀ j, 0 < γ j)
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (pick : MenuLetter F → A) (hpick : ∀ a, M.letter (pick a) = γ a.1 • conditionalMenuLetter F a) :
    Submodule.span ℝ (Set.range M.prefixState) = ⊤ := by
  let L := M.model
  let b := Module.finBasis ℝ Glennie.Albert
  let e := Native.coordinateEquiv
  have hD := submenu_denseWordUnits b F γ hγ hgen L pick hpick
  have hr := (Native.data.wordModel_minimal_of_dense Native.isSimple b (L.changeBasisModel e) hD).1
  have he : (L.changeBasisModel e).reachable = L.reachable.map e.toLinearMap := by
    rw [LinearModel.reachable, LinearModel.reachable, Submodule.map_span]
    congr 1
    rw [← Set.range_comp]
    congr 1
    funext w
    rw [L.changeBasisModel_word e w]
    simp [LinearEquiv.conjAlgEquiv_apply, LinearModel.changeBasisModel]
  have hEq : L.reachable.map e.toLinearMap = ⊤ := he.symm.trans hr
  have hTop : L.reachable = ⊤ := by
    have hh := congrArg (Submodule.comap e.toLinearMap) hEq
    simpa only [Submodule.comap_map_eq_of_injective e.injective, Submodule.comap_top] using hh
  exact hTop

/-- The witnessed forward and inverse actions of words whose length is a multiple of six force the
projected units to be Zariski dense in the group `G`. -/
theorem coneGroup_le_paddedUnits_of_sixPowers {A I ι : Type*} [Fintype A] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℝ Glennie.Albert) (M : AlbertLetterSystem A)
    {r : ℕ} {D : QuotientDatum r Glennie.Albert} (S : IntertwiningSemigroup D)
    (hS : ∀ (w : List A) (ell : ℕ), w.length = 6*ell → ∀ s : ℝ, 0 < s →
      s • (hilbertFutureMapOf M.letter w).toLinearMap ∈ S.projected)
    (p : I → Albert) (hp : ∀ i, IsAtom (p i)) (hGen : GeneratesAlbert p)
    (t : I → ℝ) (ht : ∀ i, t i ≠ 0)
    (hWords : ∀ i, let U := expEndUnit (centeredMultiplication (p i) (t i)) ^ 6
      (∃ (w : List A) (ell : ℕ) (a : ℝ), w.length = 6*ell ∧ 0 < a ∧
        a • (hilbertFutureMapOf M.letter w).toLinearMap = U.val) ∧
      (∃ (w : List A) (ell : ℕ) (a : ℝ), w.length = 6*ell ∧ 0 < a ∧
        a • (hilbertFutureMapOf M.letter w).toLinearMap = U⁻¹.val)) :
    Native.data.coneGroup ≤ relativeZariskiSubgroup b (S.units ⊓ Native.data.coneGroup) := by
  let R := S.units ⊓ Native.data.coneGroup
  have hR (i : I) : expEndUnit (centeredMultiplication (p i) (t i)) ^ 6 ∈ R := by
    obtain ⟨⟨w, ell, a, hw, ha, hAct⟩, ⟨w', ell', a', hw', ha', hAct'⟩⟩ := hWords i
    have hU : (expEndUnit (centeredMultiplication (p i) (t i)) ^ 6 : AlbertEndˣ) ∈ S.units := by
      rw [IntertwiningSemigroup.units, Submonoid.mem_units_iff]
      refine ⟨?_, ?_⟩
      · rw [← hAct]
        exact hS w ell hw a ha
      · rw [← hAct']
        exact hS w' ell' hw' a' ha'
    exact ⟨hU, Native.data.coneGroup.pow_mem (centeredMultiplication_coneGroup (hp i) _) 6⟩
  exact Native.coneGroup_le_relativeZariskiSubgroup_of_lie b
    (menu_reducedLie_le_of_powers b p hp hGen R t ht (fun _ => 6) (fun _ => by decide) hR)


/-- The recurrent trace quotient and intertwining semigroup, with all padded words
and a Zariski-dense subgroup of projected units. Padding inserts copies of a six-letter word that
acts as a scalar. -/
theorem AlbertLetterSystem.exists_paddedSemigroup_of_submenu {A ι : Type*} [Fintype A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ Glennie.Albert)
    (M : AlbertLetterSystem A) {m : ℕ} (hm : 0 < m) (F : Fin m → UnsharpSetting)
    (γ : Fin m → ℝ) (hγ : ∀ j, 0 < γ j)
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (pick : MenuLetter F → A) (hpick : ∀ a, M.letter (pick a) = γ a.1 • conditionalMenuLetter F a)

    {d : ℕ} (hs : (stationaryStreamSet M.law d).Nonempty) :
    ∃ (r : ℕ) (D : QuotientDatum r Glennie.Albert) (P : IntertwiningSemigroup D),
      r ≤ d ∧ D.q D.X₀ = Native.data.unit ∧ D.u = Native.data.trace ∧
      (∀ (w : List A) (ell : ℕ), w.length = 6*ell → ∀ c : ℝ, 0 < c →
        c • (hilbertFutureMapOf M.letter w).toLinearMap ∈ P.projected) ∧
      Native.data.coneGroup ≤ relativeZariskiSubgroup b (P.units ⊓ Native.data.coneGroup) := by
  obtain ⟨w₀, hw₀, c, hc, hwScalar⟩ := submenu_scalar_padding_six F γ hγ M.model pick hpick ⟨0, hm⟩
  have hRev (w : List A) : (M.model.changeBasisModel Native.coordinateEquiv).wordMap w =
      (hilbertFutureMapOf M.letter w.reverse).toLinearMap := by
    rw [M.model.changeBasisModel_word, hilbertFutureMapOf, List.reverse_reverse]
    rfl
  obtain ⟨r, D, P, hr, hq, hu, hP⟩ := exists_recurrentSemigroup_of_albertLetters M
    (M.prefix_span_of_submenu F γ hγ hgen pick hpick) w₀ hw₀ c hc hwScalar hs
  refine ⟨r, D, P, hr, hq, hu, hP, coneGroup_le_paddedUnits_of_sixPowers b M P hP
    (fun a : MenuLetter F => (F a.1).atom a.2) (fun a => (F a.1).isAtom_atom a.2) hgen
    (fun a => (F a.1).contrast a.2) (fun a => (F a.1).contrast_ne_zero a.2) (fun a => ?_)⟩
  obtain ⟨⟨w, k, hw, hk, h⟩, ⟨v, ell, l, hv, hl, h'⟩⟩ :=
    submenu_exponential_pow_six_words F γ hγ M.model pick hpick a
  rw [hRev] at h h'
  rw [inv_pow] at h'
  refine ⟨⟨w.reverse, 1, k, ?_, hk, h.symm⟩, ⟨v.reverse, ell, l, ?_, hl, h'.symm⟩⟩
  · simpa only [List.length_reverse, Nat.mul_one] using hw
  · simpa only [List.length_reverse] using hv
/-- The six-step recurrence and spectral obstruction apply to the process from `e/3` of any
set of settings containing a positively weighted subset of unsharp settings whose tested atoms
generate the Jordan algebra. -/
theorem AlbertLetterSystem.no_stationaryStream_of_submenu {A : Type*} [Fintype A]
    (M : AlbertLetterSystem A) {m : ℕ} (hm : 0 < m) (F : Fin m → UnsharpSetting)
    (γ : Fin m → ℝ) (hγ : ∀ j, 0 < γ j)
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (pick : MenuLetter F → A) (hpick : ∀ a, M.letter (pick a) = γ a.1 • conditionalMenuLetter F a)
    (d : ℕ) : ¬ (stationaryStreamSet M.law d).Nonempty := by
  intro hs
  let b := Module.finBasis ℝ Glennie.Albert
  obtain ⟨_, _, P, _, _, _, _, hP⟩ := M.exists_paddedSemigroup_of_submenu b hm F γ hγ hgen pick hpick hs
  exact no_albert_denseSemigroup P b hP

end FiniteMemory.Chains
