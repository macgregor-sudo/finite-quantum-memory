module

public import FiniteMemory.Chains.OptionalIdealMenu
public import FiniteMemory.Chains.TracialRecovery
public import FiniteMemory.Chains.RecurrentConclusions
public import FiniteMemory.Chains.ChainPurification
public import FiniteMemory.Chains.Periodic
public import FiniteMemory.Discussion.MenuContraction

@[expose] public section
noncomputable section

open scoped BigOperators
open Filter Topology

namespace FiniteMemory.Chains

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Albert FiniteMemory.Jordan

section Strict

variable {m : ℕ} (hm : 0 < m) (F : Fin m → UnsharpSetting)
    (hGen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))

include hm hGen in
/-- A set of unsharp settings whose tested atoms generate the Jordan algebra excludes LPS in CP
form of bounded bond dimension from every state. -/
theorem strictMenu_exists_nonfitting_horizon (π : Fin m → ℝ)
    (hπ : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1) {d : ℕ} (hd : 0 < d) (ρ : AlbertDensity) :
    ∃ L, 1 ≤ L ∧ ¬ ChainFits ((recordedAlbertLetterSystem F π hπ hπsum).distribution ρ L).mass d := by
  let M := recordedAlbertLetterSystem F π hπ hπsum
  by_contra! h
  have hStrict (x : Glennie.Albert) (ht : Native.data.trace x = 0) (hx : x ≠ 0) :
      ‖M.hilbertUnread x‖ < ‖x‖ :=
    FiniteMemory.Discussion.unreadMenuHilbert_norm_lt F hGen π hπ hπsum x ht hx
  have hs := M.tracialStream_of_fits_of_strict hd hStrict ρ h
  exact M.no_stationaryStream_of_submenu hm F π hπ hGen id (fun _ => rfl) d hs

end Strict

section Mixed

variable {m n : ℕ} (hm : 0 < m) (F : Fin m → UnsharpSetting) (G : Fin n → IdealSetting)
    (hGen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2))
    (γ : Fin m → ℝ) (θ : Fin n → ℝ) (hγ : ∀ j, 0 < γ j) (hθ : ∀ j, 0 < θ j)
    (hSum : (∑ j, γ j) + (∑ j, θ j) = 1)

local notation "M₀" => mixedRecordedAlbertLetterSystem F G γ θ hγ hθ hSum

include hm hGen in
/-- The unread update of the entire recorded set of settings (setting and outcome both discarded)
is a strict contraction on the traceless space. Ideal settings are nonexpanding and the unsharp
part has positive mass. -/
theorem mixedMenu_unread_strict (x : Glennie.Albert) (ht : Native.data.trace x = 0) (hx : x ≠ 0) :
    ‖(M₀).hilbertUnread x‖ < ‖x‖ := by
  let α := ∑ j, γ j
  have hα : 0 < α := Finset.sum_pos (fun j _ => hγ j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let π (j : Fin m) := α⁻¹ * γ j
  have hπ j : 0 < π j := mul_pos (inv_pos.mpr hα) (hγ j)
  have hπsum : ∑ j, π j = 1 := by
    simp only [π, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hα.ne'
  let S := FiniteMemory.Discussion.unreadMenuHilbert F π
  let I (j : Fin n) := FiniteMemory.Discussion.liftNativeEnd (∑ o, (G j).update o)
  have hi (j : Fin n) : ‖I j x‖ ≤ ‖x‖ := by
    unfold I
    cases h : G j with
    | binary p hp =>
      change ‖FiniteMemory.Discussion.liftNativeEnd
        (∑ b : Bool, quadraticMapLinear (bif b then p else albertUnit - p)) x‖ ≤ _
      rw [Fintype.sum_bool]
      exact FiniteMemory.Discussion.idealBinaryHilbert_norm_le p hp x
    | frame H => exact FiniteMemory.Discussion.idealFrameHilbert_norm_le H x
  have hs := FiniteMemory.Discussion.unreadMenuHilbert_norm_lt F hGen π hπ hπsum x ht hx
  change ‖S x‖ < ‖x‖ at hs
  have he : (M₀).hilbertUnread x = α • S x + ∑ j, θ j • I j x := by
    obtain ⟨y, rfl⟩ := Native.coordinateEquiv.surjective x
    rw [← (M₀).hilbertUnread_transport y]
    simp only [AlbertLetterSystem.unread, LinearMap.sum_apply, Fintype.sum_sum_type, Fintype.sum_sigma,
      mixedRecordedAlbertLetterSystem, mixedRecordedLetter, recordedMenuLetter,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, map_sum, map_smul, S, I,
      FiniteMemory.Discussion.unreadMenuHilbert, FiniteMemory.Discussion.liftNativeEnd_apply, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro o _
    rw [smul_smul]
    change γ j • _ = (α * (α⁻¹ * γ j)) • _
    rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  rw [he]
  have hsum : ‖∑ j, θ j • I j x‖ ≤ (∑ j, θ j) * ‖x‖ := by
    apply (norm_sum_le Finset.univ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul, Real.norm_of_nonneg (hθ j).le]
    exact mul_le_mul_of_nonneg_left (hi j) (hθ j).le
  calc
    _ ≤ ‖α • S x‖ + ‖∑ j, θ j • I j x‖ := norm_add_le _ _
    _ ≤ α * ‖S x‖ + (∑ j, θ j) * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hα.le]
      linarith only [hsum]
    _ < ‖x‖ := by
      have h := add_lt_add_right (mul_lt_mul_of_pos_left hs hα) ((∑ j, θ j) * ‖x‖)
      have heq : α * ‖x‖ + (∑ j, θ j) * ‖x‖ = ‖x‖ := by
        rw [← add_mul, show α + ∑ j, θ j = 1 from hSum, one_mul]
      linarith only [h, heq]

include hm hGen in
/-- If for every length an LPS of bond dimension at most `d` reproduces the marginal of the full
set of settings from some fixed start, then a one-sided normalized LPS of bond dimension `d`
reproduces the process from `e/3`, with the optional outcomes retained at every position. -/
theorem mixedMenu_tracialStream_of_fits {d : ℕ} (hd : 0 < d) (ρ : AlbertDensity)
    (hfit : ∀ L, 1 ≤ L → ChainFits ((M₀).distribution ρ L).mass d) :
    (stationaryStreamSet (M₀).law d).Nonempty :=
  (M₀).tracialStream_of_fits_of_strict hd (mixedMenu_unread_strict hm F G hGen γ θ hγ hθ hSum) ρ hfit

include hm hGen in
/-- If, for one `d`, an LPS of bond dimension at most `d` reproduces the marginal of every positive
length, then some two-sided normalized LPS of the full process from `e/3` is a limit of its own
shifts by multiples of six steps, with convergent support projections. -/
theorem mixedMenu_recurrent_supportProjection_of_fits {d : ℕ} (hd : 0 < d) (ρ : AlbertDensity)
    (hfit : ∀ L, 1 ≤ L → ChainFits ((M₀).distribution ρ L).mass d) :
    ∃ R ∈ twoSidedSet (M₀).law d, ∃ (k : ℕ → ℕ)
      (J : ℕ → Rect d (R.1 0).rank) (K : Rect d (R.1 0).rank),
      StrictMono k ∧ Tendsto (fun u => (twoSidedShift^[6])^[k u] R) atTop (𝓝 R) ∧
      Tendsto (fun u => J u * (J u).conjTranspose) atTop (𝓝 (K*K.conjTranspose)) ∧
      K.conjTranspose * K = 1 ∧
      K * (K.conjTranspose * R.1 0 * K) * K.conjTranspose = R.1 0 ∧
      ∀ u, (J u).conjTranspose * J u = 1 ∧
        J u * ((J u).conjTranspose * R.1 (6*k u:ℕ) * J u) * (J u).conjTranspose = R.1 (6*k u:ℕ) :=
  exists_recurrent_supportProjection_limit (M₀).law (M₀).law_stationary
    (mixedMenu_tracialStream_of_fits hm F G hGen γ θ hγ hθ hSum hd ρ hfit)

include hm hGen in
/-- If for every length an LPS of bond dimension at most `d` reproduced the marginal of the mixed
set of settings, there would be the padded CP
semigroup and its Zariski-dense group of units on the trace quotient. Padding inserts copies of a
six-letter word that acts as a scalar. -/
theorem mixedMenu_paddedSemigroup_of_fits {d : ℕ} (hd : 0 < d) (ρ : AlbertDensity)
    (hfit : ∀ L, 1 ≤ L → ChainFits ((M₀).distribution ρ L).mass d) :
    ∃ (r : ℕ) (D : QuotientDatum r Glennie.Albert) (P : IntertwiningSemigroup D),
      r ≤ d ∧ D.q D.X₀ = Native.data.unit ∧ D.u = Native.data.trace ∧
      (∀ (w : List (MixedMenuLetter F G)) (ell : ℕ), w.length = 6*ell → ∀ c : ℝ, 0 < c →
        c • (hilbertFutureMapOf (M₀).letter w).toLinearMap ∈ P.projected) ∧
      Native.data.coneGroup ≤ Tools.relativeZariskiSubgroup (Module.finBasis ℝ Glennie.Albert)
        (P.units ⊓ Native.data.coneGroup) :=
  (M₀).exists_paddedSemigroup_of_submenu (Module.finBasis ℝ Glennie.Albert) hm F γ hγ hGen
    Sum.inl (fun _ => rfl) (mixedMenu_tracialStream_of_fits hm F G hGen γ θ hγ hθ hSum hd ρ hfit)

include hm hGen in
/-- From every start of the set of unsharp and ideal settings, some marginal has no LPS in
CP form with bond dimensions at most `d`. -/
theorem mixedMenu_exists_nonfitting_horizon {d : ℕ} (hd : 0 < d) (ρ : AlbertDensity) :
    ∃ L, 1 ≤ L ∧ ¬ ChainFits ((M₀).distribution ρ L).mass d := by
  by_contra! h
  obtain ⟨_, _, P, _, _, _, _, hP⟩ := mixedMenu_paddedSemigroup_of_fits hm F G hGen γ θ hγ hθ hSum hd ρ h
  exact no_albert_denseSemigroup P (Module.finBasis ℝ Glennie.Albert) hP

include hm in
private theorem mixedMenu_nonempty : Nonempty (MixedMenuLetter F G) := by
  let i : Fin m := ⟨0, hm⟩
  have h : Nonempty (F i).Outcome := by cases F i <;> unfold UnsharpSetting.Outcome <;> infer_instance
  obtain ⟨o⟩ := h
  exact ⟨Sum.inl ⟨i, o⟩⟩

include hm hGen in
/-- For the recorded process of the mixed set of settings, including the optional ideal settings,
a fixed positive bound on the bond dimension gives a common block length and a positive attained
total variation gap. -/
theorem mixedMenu_uniform_variation {d : ℕ} (hd : 0 < d) :
    ∃ k, 1 ≤ k ∧ (∀ ρ, ¬ ChainFits ((M₀).distribution ρ k).mass d) ∧
      ∃ δ, 0 < δ ∧ δ ≤ 1 ∧
      (∃ ρ q, ChainFits q.mass d ∧ ((M₀).distribution ρ k).totalVariation q = δ) ∧
      (∀ ρ q, ChainFits q.mass d → δ ≤ ((M₀).distribution ρ k).totalVariation q) ∧
      ∀ L ρ (q : Distribution (Word (MixedMenuLetter F G) L)), ChainFits q.mass d →
        1 - (1 - δ^2) ^ (((L/k : ℕ) : ℝ) / 2) ≤ ((M₀).distribution ρ L).totalVariation q := by
  let _ : Nonempty (MixedMenuLetter F G) := mixedMenu_nonempty hm F G
  simp only [AlbertLetterSystem.distribution_eq_albertDistribution]
  exact uniformAlbertVariationOf_chainExclusion (M₀).letter (M₀).positive (M₀).trace_sum
    (continuous_mixedRecordedLetter F G γ θ hγ hθ) hd
    (mixedMenu_exists_nonfitting_horizon hm F G hGen γ θ hγ hθ hSum hd)

private theorem no_chain_of_prefix {d k L : ℕ} (ρ : AlbertDensity) (hkL : k ≤ L)
    (hk : ¬ ChainFits ((M₀).distribution ρ k).mass d) : ¬ ChainFits ((M₀).distribution ρ L).mass d := by
  intro h
  let j : Fin (L+1) := ⟨k, Nat.lt_succ_of_le hkL⟩
  have hp := chainFits_prefix ((M₀).distribution ρ L) h j
  rw [prefixMarginal_eq_of_consistent ((M₀).distribution ρ) ((M₀).distribution_dropLast ρ)] at hp
  obtain ⟨D, C, hD, _, hC⟩ := hp
  exact hk ⟨D, C, hD, hC⟩

include hm hGen in
/-- From every start, beyond a length depending on `d`, no LPS in CP or Kraus form of bond
dimension at most `d` reproduces the marginals; for periodic LPS use the length for `d²`. Both the
recorded marginals and those for a prescribed sequence of settings
are covered. -/
theorem mixedMenu_divergence_thresholds :
    ∃ k : ℕ → ℕ, (∀ d, 0 < d → 1 ≤ k d) ∧
      ∀ (d : ℕ), 0 < d → ∀ L ρ,
        (k d ≤ L →
          ¬ ChainFits ((M₀).distribution ρ L).mass d ∧ ¬ ChainFits (mixedConditionalTable F G ρ L) d ∧
          (∀ (D : Bonds L) (O : OpenLPS (MixedMenuLetter F G) D), D.maxDim ≤ d →
            ¬ O.Reproduces ((M₀).distribution ρ L).mass ∧ ¬ O.Reproduces (mixedConditionalTable F G ρ L))) ∧
        (k (d^2) ≤ L →
          ∀ (D : Bonds L) (P : PeriodicLPS (MixedMenuLetter F G) D), D.maxDim ≤ d →
            ¬ P.Reproduces ((M₀).distribution ρ L).mass ∧ ¬ P.Reproduces (mixedConditionalTable F G ρ L)) := by
  have h (d : ℕ) (hd : 0 < d) : ∃ k, 1 ≤ k ∧ ∀ ρ, ¬ ChainFits ((M₀).distribution ρ k).mass d := by
    obtain ⟨k, hk, hn, _⟩ := mixedMenu_uniform_variation hm F G hGen γ θ hγ hθ hSum hd
    exact ⟨k, hk, hn⟩
  choose k₀ hk hN using h
  let k (d : ℕ) := if hd : 0 < d then k₀ d hd else 1
  have hkEq (d : ℕ) (hd : 0 < d) : k d = k₀ d hd := by simp [k, hd]
  have hok (d : ℕ) (hd : 0 < d) : 1 ≤ k d := by
    rw [hkEq d hd]
    exact hk d hd
  have hex (d : ℕ) (hd : 0 < d) {L : ℕ} (hL : k d ≤ L) (ρ : AlbertDensity) :
      ¬ ChainFits ((M₀).distribution ρ L).mass d := by
    apply no_chain_of_prefix F G γ θ hγ hθ hSum ρ hL
    rw [hkEq d hd]
    exact hN d hd ρ
  refine ⟨k, hok, fun d hd L ρ => ⟨?_, ?_⟩⟩
  · intro hL
    have hP := hex d hd hL ρ
    have hC := mt (mixedConditional_chainFits_iff_recorded F G γ θ hγ hθ hSum ρ L d).mp hP
    exact ⟨hP, hC, fun D O hD =>
      ⟨fun hO => hP ⟨D, O.toPositiveEndChain, hD, O.toPositiveEndChain_reproduces hO⟩,
       fun hO => hC ⟨D, O.toPositiveEndChain, hD, O.toPositiveEndChain_reproduces hO⟩⟩⟩
  · intro hL D P hD
    have hP := hex (d^2) (pow_pos hd 2) hL ρ
    have hC := mt (mixedConditional_chainFits_iff_recorded F G γ θ hγ hθ hSum ρ L (d^2)).mp hP
    exact ⟨fun hp => hP (P.chainFits_sq hD hp), fun hp => hC (P.chainFits_sq hD hp)⟩

include hm hGen in
/-- The puri-rank diverges with increasing length for every start state of the full
set of settings. -/
theorem mixedMenu_leastBond_tendsto (ρ : AlbertDensity) :
    Tendsto (fun L : ℕ => leastBond (L := L+1) (Nat.succ_pos L)
      ((M₀).distribution ρ (L+1)).mass ((M₀).distribution ρ (L+1)).nonnegative) atTop atTop := by
  apply tendsto_atTop.2
  intro d
  obtain ⟨k, _, h⟩ := mixedMenu_exists_nonfitting_horizon hm F G hGen γ θ hγ hθ hSum (Nat.succ_pos d) ρ
  refine (eventually_ge_atTop k).mono fun L hL => ?_
  have hx := no_chain_of_prefix F G γ θ hγ hθ hSum ρ (hL.trans (Nat.le_succ L)) h
  by_contra! hn
  obtain ⟨D, C, hD, hC⟩ := leastBond_fits (L := L+1) (Nat.succ_pos L)
    ((M₀).distribution ρ (L+1)).mass ((M₀).distribution ρ (L+1)).nonnegative
  exact hx ⟨D, C, hD.trans ((Nat.le_of_lt hn).trans (Nat.le_succ d)), hC⟩

include hm hGen in
/-- Total variation tends to one even with starts and LPS that depend on the length. -/
theorem mixedMenu_variation_tendsto_one {d : ℕ} (hd : 0 < d) (ρ : ℕ → AlbertDensity)
    (Q : ∀ L, Distribution (Word (MixedMenuLetter F G) L)) (hQ : ∀ L, ChainFits (Q L).mass d) :
    Tendsto (fun L => ((M₀).distribution (ρ L) L).totalVariation (Q L)) atTop (𝓝 1) := by
  obtain ⟨k, hk, _, δ, hδ, hδ1, _, _, h⟩ := mixedMenu_uniform_variation hm F G hGen γ θ hγ hθ hSum hd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (blockLowerBound_tendsto_one hk hδ hδ1)
    tendsto_const_nhds (fun L => h L (ρ L) (Q L) (hQ L))
    (fun L => ((M₀).distribution (ρ L) L).totalVariation_le_one (Q L))

end Mixed

end FiniteMemory.Chains
