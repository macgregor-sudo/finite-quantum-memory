module

public import FiniteMemory.Noise.DisclosureAlgebra
public import FiniteMemory.Chains.UniformGap

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Noise

open Chains

variable {A B E : Type*} {L : ℕ}

/-- A finite sum of products with one independent index per site. -/
theorem sum_word_products [Fintype A] {R : Type*} [CommSemiring R]
    (f : Fin L → A → R) :
    (∑ w : Word A L, ∏ t, f t (w t)) = ∏ t, ∑ a, f t a := by
  induction L with
  | zero =>
    simp only [Fin.prod_univ_zero]
    rw [Finset.univ_unique, Finset.sum_singleton]
  | succ n ih =>
    rw [sum_words_snoc]
    simp_rw [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ih]

/-- The word transition probability for independent sitewise relabeling. -/
def wordKernel (K : Fin L → A → B → ℝ) (u : Word A L) (v : Word B L) : ℝ :=
  ∏ t, K t (u t) (v t)

noncomputable def pushKernel [Fintype A] [Fintype B]
    (P : Distribution (Word A L)) (K : Fin L → A → B → ℝ)
    (hK : ∀ t a b, 0 ≤ K t a b) (hs : ∀ t a, ∑ b, K t a b = 1) :
    Distribution (Word B L) where
  mass v := ∑ u, wordKernel K u v * P.mass u
  nonnegative v := Finset.sum_nonneg fun u _ =>
    mul_nonneg (Finset.prod_nonneg fun t _ => hK t (u t) (v t)) (P.nonnegative u)
  sum_mass := by
    rw [Finset.sum_comm]
    apply Eq.trans _ P.sum_mass
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_mul, show (∑ v, wordKernel K u v) = 1 by
      rw [show (∑ v, wordKernel K u v) = ∑ v : Word B L, ∏ t, K t (u t) (v t) from rfl,
        sum_word_products]
      simp [hs], one_mul]

/-- The target alphabet retains either a full input letter or only its outcome. -/
abbrev DisclosureAlphabet (A O : Type*) := A ⊕ O

noncomputable def disclosureKernel (outcome : A → B) (q : Fin L → ℝ) :
    Fin L → A → DisclosureAlphabet A B → ℝ := by
  classical
  exact fun t a b => match b with
    | .inl a' => if a = a' then q t else 0
    | .inr o => if outcome a = o then 1 - q t else 0

@[simp] theorem disclosureKernel_tag (outcome : A → B) (q : Fin L → ℝ)
    (t : Fin L) (a a' : A) :
    disclosureKernel outcome q t a (.inl a') = (by
      classical
      exact if a = a' then q t else 0) := by
  classical
  rfl

@[simp] theorem disclosureKernel_hide (outcome : A → B) (q : Fin L → ℝ)
    (t : Fin L) (a : A) (o : B) :
    disclosureKernel outcome q t a (.inr o) = (by
      classical
      exact if outcome a = o then 1 - q t else 0) := by
  classical
  rfl

theorem disclosureKernel_nonnegative (outcome : A → B) (q : Fin L → ℝ)
    (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1) :
    ∀ t a b, 0 ≤ disclosureKernel outcome q t a b := by
  classical
  intro t a b
  cases b <;> simp only [disclosureKernel_tag, disclosureKernel_hide] <;>
    split <;> first | exact h₀ t | exact sub_nonneg.mpr (h₁ t) | exact le_rfl

theorem disclosureKernel_sum [Fintype A] [Fintype B] (outcome : A → B) (q : Fin L → ℝ)
    (t : Fin L) (a : A) : ∑ b, disclosureKernel outcome q t a b = 1 := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [disclosureKernel_tag, disclosureKernel_hide]
  simp [eq_comm]

/-- The partially recorded distribution on the common alphabet with and without setting labels. -/
noncomputable def disclose [Fintype A] [Fintype B] (outcome : A → B)
    (P : Distribution (Word A L)) (q : Fin L → ℝ)
    (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1) :
    Distribution (Word (DisclosureAlphabet A B) L) :=
  pushKernel P (disclosureKernel outcome q) (disclosureKernel_nonnegative outcome q h₀ h₁)
    (disclosureKernel_sum outcome q)

theorem disclose_tagged [Fintype A] [Fintype B] (outcome : A → B)
    (P : Distribution (Word A L)) (q : Fin L → ℝ)
    (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1) (w : Word A L) :
    (disclose outcome P q h₀ h₁).mass (Sum.inl ∘ w) = (∏ t, q t) * P.mass w := by
  classical
  change (∑ u, wordKernel (disclosureKernel outcome q) u (Sum.inl ∘ w) * P.mass u) = _
  rw [Finset.sum_eq_single w]
  · simp [wordKernel]
  · intro u _ hne
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
    have hz : wordKernel (disclosureKernel outcome q) u (Sum.inl ∘ w) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
    rw [hz, zero_mul]
  · simp

/-- Word support when no settings are recorded. -/
def FullyHidden (w : Word (DisclosureAlphabet A B) L) : Prop :=
  ∀ t, ∃ b : B, w t = .inr b

theorem disclosureKernel_zero_of_tag (outcome : A → B)
    (u : Word A L) (w : Word (DisclosureAlphabet A B) L)
    (h : ¬ FullyHidden w) : wordKernel (disclosureKernel outcome (fun _ => 0)) u w = 0 := by
  classical
  obtain ⟨t, ht⟩ := not_forall.mp h
  cases hv : w t with
  | inl a =>
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [hv])
  | inr b => exact False.elim (ht ⟨b, hv⟩)

theorem disclosureKernel_product_hidden (outcome : A → B) (q : Fin L → ℝ)
    (u : Word A L) (w : Word (DisclosureAlphabet A B) L) (h : FullyHidden w) :
    wordKernel (disclosureKernel outcome q) u w =
      (∏ t, (1 - q t)) * wordKernel (disclosureKernel outcome (fun _ => 0)) u w := by
  classical
  unfold wordKernel
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  obtain ⟨b, hb⟩ := h t
  rw [hb]
  by_cases hEq : outcome (u t) = b <;> simp [hEq]

/-- With no settings recorded, words bearing a setting label have zero probability. -/
theorem disclose_zero_of_tag [Fintype A] [Fintype B] (outcome : A → B)
    (P : Distribution (Word A L)) (w : Word (DisclosureAlphabet A B) L)
    (h : ¬ FullyHidden w) :
    (disclose outcome P (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)).mass w = 0 := by
  change (∑ u, wordKernel (disclosureKernel outcome (fun _ => 0)) u w * P.mass u) = _
  simp [disclosureKernel_zero_of_tag outcome _ w h]

theorem disclose_mass_hidden [Fintype A] [Fintype B] (outcome : A → B)
    (P : Distribution (Word A L)) (q : Fin L → ℝ)
    (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1) (w : Word (DisclosureAlphabet A B) L)
    (h : FullyHidden w) :
    (disclose outcome P q h₀ h₁).mass w =
      (∏ t, (1 - q t)) *
        (disclose outcome P (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)).mass w := by
  change (∑ u, wordKernel (disclosureKernel outcome q) u w * P.mass u) =
    _ * (∑ u, wordKernel (disclosureKernel outcome (fun _ => 0)) u w * P.mass u)
  rw [Finset.mul_sum]
  simp_rw [disclosureKernel_product_hidden outcome q _ w h, mul_assoc]

private theorem totalVariation_eq_one_sub_sum_min {X : Type*} [Fintype X]
    (P Q : Distribution X) :
    P.totalVariation Q = 1 - ∑ x, min (P.mass x) (Q.mass x) := by
  have h (x : X) : |P.mass x - Q.mass x| = P.mass x + Q.mass x - 2 * min (P.mass x) (Q.mass x) := by
    rcases le_total (P.mass x) (Q.mass x) with hx | hx
    · rw [abs_of_nonpos (sub_nonpos.mpr hx), min_eq_left hx]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hx), min_eq_right hx]
      ring
  unfold Distribution.totalVariation
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_mass, Q.sum_mass]
  ring

/-- Exact total variation between the partially recorded process and the process with no settings
recorded. -/
theorem disclose_totalVariation [Fintype A] [Fintype B] (outcome : A → B)
    (P : Distribution (Word A L)) (q : Fin L → ℝ)
    (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1) :
    (disclose outcome P q h₀ h₁).totalVariation
        (disclose outcome P (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)) =
      1 - ∏ t, (1 - q t) := by
  classical
  let Pq := disclose outcome P q h₀ h₁
  let P0 := disclose outcome P (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)
  let c := ∏ t, (1 - q t)
  change Pq.totalVariation P0 = 1 - c
  have hc : c ≤ 1 := Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (h₁ t))
    (fun t _ => sub_le_self _ (h₀ t))
  have hm (w : Word (DisclosureAlphabet A B) L) : min (Pq.mass w) (P0.mass w) = c * P0.mass w := by
    by_cases hw : FullyHidden w
    · rw [show Pq.mass w = c * P0.mass w from disclose_mass_hidden outcome P q h₀ h₁ w hw]
      exact min_eq_left (mul_le_of_le_one_left (P0.nonnegative w) hc)
    · rw [show P0.mass w = 0 from disclose_zero_of_tag outcome P w hw,
        min_eq_right (Pq.nonnegative w), mul_zero]
  rw [totalVariation_eq_one_sub_sum_min]
  simp_rw [hm, ← Finset.mul_sum, P0.sum_mass, mul_one]

end FiniteMemory.Noise
