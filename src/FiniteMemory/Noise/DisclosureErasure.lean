module

public import FiniteMemory.Noise.DisclosureLaw

@[expose] public section

open scoped BigOperators

namespace FiniteMemory.Noise

open Chains

variable {A B E : Type*} {L : ℕ}

/-- The deterministic transition that changes each letter f(a) independently of its site. -/
noncomputable def relabelKernel (f : A → B) :
    Fin L → A → B → ℝ := by
  classical
  exact fun _ a b => if f a = b then 1 else 0

theorem relabelKernel_nonnegative (f : A → B) : ∀ (t : Fin L) a b,
    0 ≤ relabelKernel f t a b := by
  classical
  intro t a b
  unfold relabelKernel
  split <;> norm_num

theorem relabelKernel_sum [Fintype B] (f : A → B) (t : Fin L) (a : A) :
    ∑ b, relabelKernel f t a b = 1 := by
  classical
  simp [relabelKernel, eq_comm]

noncomputable def relabel [Fintype A] [Fintype B] (f : A → B)
    (P : Distribution (Word A L)) : Distribution (Word B L) :=
  pushKernel P (relabelKernel f) (relabelKernel_nonnegative f) (relabelKernel_sum f)

theorem pushKernel_twice_mass [Fintype A] [Fintype B] [Fintype E]
    (P : Distribution (Word A L)) (K : Fin L → A → B → ℝ) (H : Fin L → B → E → ℝ)
    (hK : ∀ t a b, 0 ≤ K t a b) (hsK : ∀ t a, ∑ b, K t a b = 1)
    (hH : ∀ t b e, 0 ≤ H t b e) (hsH : ∀ t b, ∑ e, H t b e = 1)
    (z : Word E L) :
    (pushKernel (pushKernel P K hK hsK) H hH hsH).mass z =
      ∑ u, wordKernel (fun t a e => ∑ b, K t a b * H t b e) u z * P.mass u := by
  change (∑ v, wordKernel H v z * (∑ u, wordKernel K u v * P.mass u)) = _
  calc
    _ = ∑ v, ∑ u, (wordKernel K u v * wordKernel H v z) * P.mass u := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = ∑ u, ∑ v, (wordKernel K u v * wordKernel H v z) * P.mass u := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_mul]
      congr 1
      unfold wordKernel
      simp_rw [← Finset.prod_mul_distrib]
      exact sum_word_products (L := L) (R := ℝ) (fun t b => K t (u t) b * H t b (z t))

private theorem disclosureKernel_relabel [Fintype A] [Fintype B]
    (f : A → B) (q : Fin L → ℝ) (t : Fin L) (a : A) (o : B) :
    (∑ b : DisclosureAlphabet A B,
      disclosureKernel f q t a b * relabelKernel (Sum.elim f id) t b o) =
      relabelKernel f t a o := by
  classical
  rw [Fintype.sum_sum_type]
  change ((∑ a' : A, (if a = a' then q t else 0) * (if f a' = o then 1 else 0)) +
    ∑ o' : B, (if f a = o' then 1 - q t else 0) * (if o' = o then 1 else 0)) =
      (if f a = o then 1 else 0)
  have ht : (∑ a' : A, (if a = a' then q t else 0) * (if f a' = o then 1 else 0)) =
      q t * (if f a = o then 1 else 0) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne
      simp [Ne.symm hne]
    · simp
  have hh : (∑ o' : B, (if f a = o' then 1 - q t else 0) * (if o' = o then 1 else 0)) =
      (1 - q t) * (if f a = o then 1 else 0) := by
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro o' _ hne
      simp [Ne.symm hne]
    · simp
  rw [ht, hh, ← add_mul]
  ring

/-- The marginal over settings is the same for every schedule of recording probabilities. -/
theorem disclose_relabel [Fintype A] [Fintype B] (f : A → B) (P : Distribution (Word A L))
    (q : Fin L → ℝ) (h₀ : ∀ t, 0 ≤ q t) (h₁ : ∀ t, q t ≤ 1) :
    relabel (Sum.elim f id) (disclose f P q h₀ h₁) = relabel f P := by
  apply Distribution.ext_mass
  funext z
  unfold relabel disclose
  rw [pushKernel_twice_mass]
  simp_rw [disclosureKernel_relabel]
  rfl

end FiniteMemory.Noise
