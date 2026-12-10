module

public import FiniteMemory.Twelve.Spinor.ExteriorSymmetry
public import FiniteMemory.Twelve.Spinor.Decomposable

/-!
Fact (iii) of step 5 of the proof of Theorem 6.9 in the exterior model. If every element of `H`
has `θ = 0`, move a nonzero element to one with `s₀ ≠ 0` (`exists_sym`); on `H₀ = H ∩ {s₀ = 0}`
polarizing `θ(s + x) = 0` gives `s₀ γ_x = β_s ∧ β_x`, so `x ↦ β_x` is injective on `H₀` with image
a linear space of decomposable 2-vectors, of dimension `≤ 4` (`plucker_bound`). Hence
`dim H ≤ 5`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Spinor

open FiniteMemory.Twelve Module

def betaF (x : Spinor) : Fin 10 → ℂ := ![x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10]

def betaL : Spinor →ₗ[ℂ] (Fin 10 → ℂ) where
  toFun := betaF
  map_add' := fun a b => by funext r; fin_cases r <;> simp [betaF]
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [betaF]

theorem pl_betaF {x : Spinor} (hx : x 0 = 0) (h : xTheta x = 0) : pl (betaF x) = 0 := by
  have e5 := congrFun h 5; have e6 := congrFun h 6; have e7 := congrFun h 7
  have e8 := congrFun h 8; have e9 := congrFun h 9
  simp only [xTheta, xBF, Matrix.cons_val, Pi.zero_apply, hx] at e5 e6 e7 e8 e9
  funext k
  fin_cases k
  · show pl (betaF x) 0 = 0
    simp only [pl, betaF, Matrix.cons_val]
    linear_combination -e5
  · show pl (betaF x) 1 = 0
    simp only [pl, betaF, Matrix.cons_val]
    linear_combination -e6
  · show pl (betaF x) 2 = 0
    simp only [pl, betaF, Matrix.cons_val]
    linear_combination -e7
  · show pl (betaF x) 3 = 0
    simp only [pl, betaF, Matrix.cons_val]
    linear_combination -e8
  · show pl (betaF x) 4 = 0
    simp only [pl, betaF, Matrix.cons_val]
    linear_combination -e9

theorem polar_key (st x : Spinor) (hx0 : x 0 = 0) (hb : betaF x = 0) :
    xBF st x 5 = st 0 * x 11 / 2 ∧ xBF st x 6 = st 0 * x 12 / 2 ∧ xBF st x 7 = st 0 * x 13 / 2 ∧
      xBF st x 8 = st 0 * x 14 / 2 ∧ xBF st x 9 = st 0 * x 15 / 2 := by
  have z := fun i => congrFun hb i
  simp only [betaF, Matrix.cons_val, Pi.zero_apply] at z
  have z1 := z 0; have z2 := z 1; have z3 := z 2; have z4 := z 3; have z5 := z 4
  have z6 := z 5; have z7 := z 6; have z8 := z 7; have z9 := z 8; have z10 := z 9
  simp only [Matrix.cons_val] at z1 z2 z3 z4 z5 z6 z7 z8 z9 z10
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [xBF, hx0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10] <;> ring

theorem eq_zero_of_polar {st x : Spinor} (hs : st 0 ≠ 0) (hx0 : x 0 = 0) (hb : betaF x = 0)
    (hB : xBF st x = 0) : x = 0 := by
  obtain ⟨k11, k12, k13, k14, k15⟩ := polar_key st x hx0 hb
  simp only [hB, Pi.zero_apply] at k11 k12 k13 k14 k15
  have m11 : x 11 = 0 := (mul_eq_zero.1 (by linear_combination -2 * k11)).resolve_left hs
  have m12 : x 12 = 0 := (mul_eq_zero.1 (by linear_combination -2 * k12)).resolve_left hs
  have m13 : x 13 = 0 := (mul_eq_zero.1 (by linear_combination -2 * k13)).resolve_left hs
  have m14 : x 14 = 0 := (mul_eq_zero.1 (by linear_combination -2 * k14)).resolve_left hs
  have m15 : x 15 = 0 := (mul_eq_zero.1 (by linear_combination -2 * k15)).resolve_left hs
  have z := fun i => congrFun hb i
  simp only [betaF, Matrix.cons_val, Pi.zero_apply] at z
  funext r
  fin_cases r
  · exact hx0
  · simpa using z 0
  · simpa using z 1
  · simpa using z 2
  · simpa using z 3
  · simpa using z 4
  · simpa using z 5
  · simpa using z 6
  · simpa using z 7
  · simpa using z 8
  · simpa using z 9
  · exact m11
  · exact m12
  · exact m13
  · exact m14
  · exact m15

theorem chart_factIII (H : Submodule ℂ Spinor) (hH : ∀ s ∈ H, xTheta s = 0) {st : Spinor}
    (hst : st ∈ H) (hs : st 0 ≠ 0) : finrank ℂ H ≤ 5 := by
  have hB : ∀ x ∈ H, xBF st x = 0 := by
    intro x hx
    have e := xTheta_add st x
    rw [hH st hst, hH x hx, hH _ (H.add_mem hst hx), zero_add, zero_add] at e
    exact (smul_eq_zero.1 e.symm).resolve_left two_ne_zero
  set φ : H →ₗ[ℂ] ℂ := (LinearMap.proj 0 : Spinor →ₗ[ℂ] ℂ) ∘ₗ H.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : finrank ℂ (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ); simpa using this
  set g := betaL ∘ₗ H.subtype ∘ₗ (LinearMap.ker φ).subtype
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x, hxH⟩, hxk⟩ hgx
    have hx0 : x 0 = 0 := hxk
    have hb : betaF x = 0 := hgx
    have := eq_zero_of_polar hs hx0 hb (hB x hxH)
    subst this; rfl
  have h3 := LinearMap.finrank_range_of_inj hg
  have h4 : finrank ℂ (LinearMap.range g) ≤ 4 := by
    apply plucker_bound
    rintro _ ⟨⟨⟨x, hxH⟩, hxk⟩, rfl⟩
    exact pl_betaF hxk (hH x hxH)
  omega

/-- Fact (iii) in the exterior model: a linear space on which `θ` vanishes has dimension `≤ 5`. -/
theorem ext_factIII (H : Submodule ℂ Spinor) (hH : ∀ s ∈ H, xTheta s = 0) : finrank ℂ H ≤ 5 := by
  by_cases hb : H = ⊥
  · rw [hb, finrank_bot]; omega
  obtain ⟨s, hsH, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨g, hg⟩ := exists_sym hs0
  have hfr := (Submodule.equivMapOfInjective g.P g.Pinj H).finrank_eq
  rw [hfr]
  refine chart_factIII _ ?_ (Submodule.mem_map_of_mem hsH) hg
  rintro _ ⟨x, hx, rfl⟩
  rw [g.theta, hH x hx, map_zero]

end FiniteMemory.Twelve.Spinor
