module

public import FiniteMemory.Noise.DisclosureLaw
public import FiniteMemory.Chains.Operations
public import FiniteMemory.Chains.SettingWeights
public import FiniteMemory.Chains.PrefixChain
public import FiniteMemory.Chains.UniformBonds

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Noise

open Chains

variable {A B : Type*} {L : ℕ} {D : Bonds L}

theorem isRectCP_sum {I : Type*} {m n : ℕ}
    (s : Finset I) (T : I → RectCPMap m n) :
    IsRectCP (∑ i ∈ s, (T i).map) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨[], by intro X; simp⟩
  | insert i s h ih =>
    rw [Finset.sum_insert h]
    exact ((T i).add ⟨_, ih⟩).isCP

/-- A nonnegative finite mixture of rectangular CP maps preserves complete positivity. -/
noncomputable def mixCP [Fintype A] {m n : ℕ} (T : A → RectCPMap m n)
    (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) : RectCPMap m n where
  map := ∑ a, (r a : ℂ) • (T a).map
  isCP := isRectCP_sum Finset.univ (fun a => (T a).rescale (r a) (hr a))

/-- Apply the same sitewise transition kernel to the letters of a given LPS in CP form. -/
noncomputable def mixChain [Fintype A] (C : PositiveEndChain A D)
    (K : Fin L → A → B → ℝ) (hK : ∀ t a b, 0 ≤ K t a b) : PositiveEndChain B D where
  start := C.start
  start_positive := C.start_positive
  finish := C.finish
  finish_positive := C.finish_positive
  site t b := mixCP (C.site t) (fun a => K t a b) (fun a => hK t a b)

private theorem reachedLast_eq_runLinearWord (C : PositiveEndChain A D) (w : Word A L) :
    C.reachedLast w = runLinearWord (V := fun t => Square (D.dim t)) C.start
      (fun t a => (C.site t a).map) L le_rfl w := by
  have h := runLinearWord_eq_runSites (V := fun t => Square (D.dim t)) C.start
    (fun t a => (C.site t a).map) w L le_rfl
  have hw : w ∘ Fin.castLE (show L ≤ L from le_rfl) = w := by
    funext t
    exact congrArg w (Fin.ext rfl)
  rw [hw] at h
  exact h.symm

/-- The expanded word weights hold for arbitrary nonnegative mixing coefficients. -/
theorem mixChain_weight [Fintype A] (C : PositiveEndChain A D)
    (K : Fin L → A → B → ℝ) (hK : ∀ t a b, 0 ≤ K t a b) (v : Word B L) :
    (mixChain C K hK).weight v = ∑ w, wordKernel K w v * C.weight w := by
  unfold PositiveEndChain.weight
  simp_rw [reachedLast_eq_runLinearWord]
  have h := runLinearWord_mix (V := fun t => Square (D.dim t)) C.start
    (fun t a => (C.site t a).map) (fun t a b => (K t a b : ℂ)) L le_rfl v
  change (Matrix.trace (C.finish * _)).re = _
  have hmaps : (fun t b => ((mixChain C K hK).site t b).map) =
      (fun t b => ∑ a, (K t a b : ℂ) • (C.site t a).map) := rfl
  rw [hmaps, show (mixChain C K hK).start = C.start from rfl, h, Matrix.mul_sum, Matrix.trace_sum]
  change Complex.reCLM (∑ w : Word A L,
    Matrix.trace (C.finish * (_ : Square (D.dim (Fin.last L))))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hk : (∏ t : Fin L, (K (Fin.castLE (show L ≤ L from le_rfl) t) (w t) (v t) : ℂ)) =
      (wordKernel K w v : ℂ) := by
    unfold wordKernel
    change (∏ t : Fin L, Complex.ofReal (K t (w t) (v t))) =
      Complex.ofReal (∏ t : Fin L, K t (w t) (v t))
    exact (map_prod Complex.ofRealHom _ _).symm
  rw [hk]
  change ((wordKernel K w v : ℂ) * _).re = _
  simp [Complex.mul_re]

/-- The partially recorded LPS uses the same bond dimensions and end matrices. -/
theorem disclose_chainFits [Fintype A] [Fintype B] (outcome : A → B)
    (P : Distribution (Word A L)) (q : Fin L → ℝ)
    (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1) {d : ℕ} (h : ChainFits P.mass d) :
    ChainFits (disclose outcome P q h₀ h₁).mass d := by
  obtain ⟨D, C, hD, hC⟩ := h
  refine ⟨D, mixChain C (disclosureKernel outcome q)
    (disclosureKernel_nonnegative outcome q h₀ h₁), hD, ?_⟩
  intro v
  rw [mixChain_weight]
  simp_rw [show ∀ w, C.weight w = P.mass w from hC]
  rfl

private noncomputable def tagInverseKernel (q : Fin L → ℝ) :
    Fin L → DisclosureAlphabet A B → A → ℝ := by
  classical
  exact fun t b a => if b = .inl a then (q t)⁻¹ else 0

private theorem tagInverseKernel_nonnegative (q : Fin L → ℝ) (hq : ∀ t, 0 ≤ q t) :
    ∀ (t : Fin L) (b : DisclosureAlphabet A B) (a : A),
      0 ≤ tagInverseKernel q t b a := by
  classical
  intro t b a
  unfold tagInverseKernel
  split
  · exact inv_nonneg.mpr (hq t)
  · exact le_rfl

private theorem sum_tagInverseKernel [Fintype A] [Fintype B] (q : Fin L → ℝ) (w : Word A L)
    (g : Word (DisclosureAlphabet A B) L → ℝ) :
    (∑ v, wordKernel (tagInverseKernel q) v w * g v) =
      (∏ t, (q t)⁻¹) * g (Sum.inl ∘ w) := by
  classical
  rw [Finset.sum_eq_single (Sum.inl ∘ w)]
  · simp [wordKernel, tagInverseKernel]
  · intro v _ hne
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
    have ht' : v t ≠ Sum.inl (w t) := ht
    have hz : wordKernel (tagInverseKernel q) v w = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by simp [tagInverseKernel, ht'])
    rw [hz, zero_mul]
  · simp

/-- Words with every full letter recorded recover the given LPS after rescaling by the positive
recording rates. -/
theorem chainFits_of_disclose [Fintype A] [Fintype B] (outcome : A → B)
    (P : Distribution (Word A L)) (q : Fin L → ℝ)
    (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1) (hq : ∀ t, 0 < q t) {d : ℕ}
    (h : ChainFits (disclose outcome P q h₀ h₁).mass d) : ChainFits P.mass d := by
  obtain ⟨D, C, hD, hC⟩ := h
  refine ⟨D, mixChain C (tagInverseKernel q) (tagInverseKernel_nonnegative q h₀), hD, ?_⟩
  intro w
  rw [mixChain_weight, sum_tagInverseKernel, hC, disclose_tagged, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [inv_mul_cancel₀ (hq _).ne']

/-- Positive recording rates preserve exactly the set of bounds on the bond dimension. -/
theorem disclose_chainFits_iff [Fintype A] [Fintype B] (outcome : A → B)
    (P : Distribution (Word A L)) (q : Fin L → ℝ)
    (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1) (hq : ∀ t, 0 < q t) (d : ℕ) :
    ChainFits (disclose outcome P q h₀ h₁).mass d ↔ ChainFits P.mass d :=
  ⟨chainFits_of_disclose outcome P q h₀ h₁ hq, disclose_chainFits outcome P q h₀ h₁⟩

/-- The puri-rank is unchanged by strictly positive recording rates at every site. -/
theorem disclose_leastBond [Fintype A] [Fintype B] (outcome : A → B)
    (P : Distribution (Word A L)) (q : Fin L → ℝ) (hL : 1 ≤ L)
    (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1) (hq : ∀ t, 0 < q t) :
    leastBond hL (disclose outcome P q h₀ h₁).mass (disclose outcome P q h₀ h₁).nonnegative =
      leastBond hL P.mass P.nonnegative := by
  apply le_antisymm
  · exact leastBond_le_of_fits hL _ (disclose_chainFits outcome P q h₀ h₁ (leastBond_fits hL _ _))
  · exact leastBond_le_of_fits hL _ (chainFits_of_disclose outcome P q h₀ h₁ hq (leastBond_fits hL _ _))

/-- The same minimum is attained by normalized LPS in CP form. -/
theorem disclose_normalizedFits_iff [Fintype A] [Fintype B] (outcome : A → B)
    (P : Distribution (Word A L)) (q : Fin L → ℝ)
    (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1) (hq : ∀ t, 0 < q t) (d : ℕ) :
    NormalizedFits (disclose outcome P q h₀ h₁).mass d ↔ ChainFits P.mass d := by
  constructor
  · rintro ⟨D, C, hD, _, hC⟩
    exact chainFits_of_disclose outcome P q h₀ h₁ hq ⟨D, C, hD, hC⟩
  · intro h
    have hp := disclose_chainFits outcome P q h₀ h₁ h
    obtain ⟨D, C, hD, hC⟩ := hp
    obtain ⟨C', hn, hr⟩ := PositiveEndChain.exists_normalized_same_bonds C
      (disclose outcome P q h₀ h₁) hC
    exact ⟨D, C', hD, hn, hr⟩

end FiniteMemory.Noise
