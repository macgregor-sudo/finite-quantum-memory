module

public import FiniteMemory.Jordan.FrameLie

/-! A covariant bilinear Jordan defect vanishes once it vanishes on the
diagonal of a primitive frame. The individual mixed terms are separated
using the derivation that sends one atom into the chosen off-diagonal Peirce space. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)

/-- The Peirce step in the Jordan representation argument. The covariance
operators can act on any real vector space containing the defect values. -/
theorem symmetricBilinear_eq_zero_of_frame
    {M : Type*} [AddCommGroup M] [Module ℝ M] (B : E →ₗ[ℝ] E →ₗ[ℝ] M)
    (S : Fin n → Fin n → E → M →ₗ[ℝ] M)
    (hsym : ∀ x y, B x y = B y x)
    (hdiag : ∀ i j, B (F.atom i) (F.atom j) = 0)
    (hcov : ∀ i j z, z ∈ F.slot i j → ∀ x y,
      S i j z (B x y) = B (F.slotDerivation i j z x) y + B x (F.slotDerivation i j z y)) :
    B = 0 := by
  have hslotAtom {i j : Fin n} (hij : i < j) {z : E} (hz : z ∈ F.slot i j) (k : Fin n) :
      B z (F.atom k) = 0 := by
    have hleft := F.slotDerivation_left hij.ne hz
    have hfirst := hcov i j z hz (F.atom i) (F.atom i)
    simp only [hdiag, map_zero, hleft, map_smul, LinearMap.smul_apply, hsym (F.atom i) z] at hfirst
    have hi : B z (F.atom i) = 0 := by
      linear_combination (norm := module) hfirst
    have hk : ∃ a : ℝ, F.slotDerivation i j z (F.atom k) = a • z := by
      by_cases hki : k = i
      · subst k
        exact ⟨_, hleft⟩
      by_cases hkj : k = j
      · subst k
        exact ⟨_, F.slotDerivation_right hij.ne hz⟩
      exact ⟨0, by rw [F.slotDerivation_other hki hkj hz, zero_smul]⟩
    obtain ⟨a, ha⟩ := hk
    have hmixed := hcov i j z hz (F.atom i) (F.atom k)
    simp only [hdiag, map_zero, hleft, ha, map_smul, LinearMap.smul_apply,
      hsym (F.atom i) z, hi, smul_zero, add_zero] at hmixed
    linear_combination (norm := module) 2 • hmixed
  have hatom : ∀ i, B (F.atom i) = 0 := by
    intro k
    apply F.linear_ext
    · intro i
      simp only [hdiag, LinearMap.zero_apply]
    · intro i j hij x hx
      rw [hsym, hslotAtom hij hx, LinearMap.zero_apply]
  apply F.linear_ext
  · intro i
    simpa only [LinearMap.zero_apply] using hatom i
  · intro i j hij z hz
    apply LinearMap.ext
    intro y
    have h := hcov i j z hz (F.atom i) y
    simp only [hatom i, LinearMap.zero_apply, map_zero, F.slotDerivation_left hij.ne hz,
      map_smul, LinearMap.smul_apply, add_zero] at h
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
    linear_combination (norm := module) 2 • h

end FiniteMemory.Jordan.EuclideanJordanData.Frame
