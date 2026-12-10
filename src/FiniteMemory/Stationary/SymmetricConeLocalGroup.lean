/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.SymmetricConeOrbit

@[expose] public section

noncomputable section

namespace FiniteMemory

open Filter Module NormedSpace Tools TauCeti.Lie
open scoped Topology ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance : TopologicalSpace ((End ℝ E)ˣ) := endUnitTopology
local instance : IsTopologicalGroup ((End ℝ E)ˣ) :=
  isTopologicalGroup_induced (endUnitToContinuous (V := E))
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev op (X : End ℝ E) : E →L[ℝ] E := (End.toContinuousLinearMap (𝕜 := ℝ) E) X

private theorem expEndUnit_small (K : Subgroup (End ℝ E)ˣ)
    (hK : IsClosed (K : Set (End ℝ E)ˣ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : K in 𝓝 (1 : K),
      ∃ X ∈ endLieAlgebra K, ‖op X‖ < ε ∧ expEndUnit X = g.val := by
  let A := E →L[ℝ] E
  let u := endUnitToContinuous (V := E)
  let G := operatorGroup K
  let p := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, A)) G).toSubmodule
  let L := unitsLieAlgebraLieEquiv (R := A)
  let f (g : K) : Aˣ := u g.val
  let : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, A) Aˣ) :=
    FiniteDimensional.of_injective L.toLinearEquiv.toLinearMap L.injective
  have hf₁ : f 1 = 1 := map_one u
  obtain ⟨q, δ, _, hδ, hsep, hf⟩ := exists_complement_data_of_isClosed_subgroup
    (I := 𝓘(ℝ, A)) (isClosed_operatorGroup K hK)
  change IsLocalDiffeomorphAt 𝓘(ℝ, p × q) 𝓘(ℝ, A) ∞ (Submodule.lieExpMulLieExp p q) 0 at hf
  have hzero : hf.localInverse 1 = 0 := by
    simpa only [Submodule.lieExpMulLieExp_zero] using
      hf.localInverse_left_inv (x' := (0 : p × q)) hf.localInverse_mem_target
  have hcont : ContinuousAt (hf.localInverse ∘ f) (1 : K) := by
    have hF : Continuous f := (show Continuous u from continuous_induced_dom).comp continuous_subtype_val
    apply ContinuousAt.comp (g := hf.localInverse) (f := f) _ hF.continuousAt
    simpa only [f, Subgroup.coe_one, map_one, Submodule.lieExpMulLieExp_zero] using hf.continuousAt_localInverse
  have ht : Tendsto (hf.localInverse ∘ f) (𝓝 (1 : K)) (𝓝 (0 : p × q)) := by
    change Tendsto (hf.localInverse ∘ f) (𝓝 (1 : K)) (𝓝 (hf.localInverse (f 1))) at hcont
    rwa [hf₁, hzero] at hcont
  have ht₁ : Tendsto (fun g : K => L ((hf.localInverse (f g)).1 : p)) (𝓝 1) (𝓝 0) := by
    have hA : Continuous (fun z : p × q => L (z.1 : p)) := by
      exact (L.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional).comp
        (continuous_subtype_val.comp continuous_fst)
    simpa only [Function.comp_def, Prod.fst_zero, Submodule.coe_zero, map_zero] using
      (hA.tendsto (0 : p × q)).comp ht
  have ht₂ : Tendsto (fun g : K => ((hf.localInverse (f g)).2 : q).val) (𝓝 1) (𝓝 0) := by
    have hA : Continuous (fun z : p × q => z.2.val) := continuous_subtype_val.comp continuous_snd
    simpa only [Function.comp_def, Prod.snd_zero, Submodule.coe_zero] using (hA.tendsto (0 : p × q)).comp ht
  have hsource : ∀ᶠ g : K in 𝓝 1, f g ∈ hf.localInverse.source := by
    have hF : Continuous f := (show Continuous u from continuous_induced_dom).comp continuous_subtype_val
    have hn : hf.localInverse.source ∈ 𝓝 (1 : Aˣ) := by
      simpa only [Submodule.lieExpMulLieExp_zero] using
        hf.localInverse_open_source.mem_nhds hf.localInverse_mem_source
    exact (hF.tendsto' 1 1 hf₁).eventually (show ∀ᶠ x in 𝓝 (1 : Aˣ), x ∈ hf.localInverse.source from hn)
  filter_upwards [hsource, ht₁.eventually (Metric.ball_mem_nhds 0 hε),
    ht₂.eventually (Metric.ball_mem_nhds 0 hδ)] with g hg hsmall htrans
  let z : p × q := hf.localInverse (f g)
  let Y := z.1.val
  let Z := z.2.val
  have hprod : lieExp (I := 𝓘(ℝ, A)) Y * lieExp (I := 𝓘(ℝ, A)) Z = f g := by
    simpa only [Y, Z, z, Submodule.lieExpMulLieExp_apply] using hf.localInverse_right_inv hg
  have hY : Y ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, A)) G := z.1.property
  have hYg := lieExp_mem_of_mem_lieSubalgebraOfSubgroup (isClosed_operatorGroup K hK) hY
  have hgG : f g ∈ G := by
    change u.symm (u g.val) ∈ K
    rw [MulEquiv.symm_apply_apply]
    exact g.property
  have hZg : lieExp Z ∈ G := by simpa only [← hprod, inv_mul_cancel_left] using G.mul_mem (G.inv_mem hYg) hgG
  have hZ0 := (hsep Z z.2.property (by simpa only [Metric.mem_ball, dist_zero_right] using htrans)).mp hZg
  rw [hZ0, lieExp_zero, mul_one] at hprod
  let X := (End.toContinuousLinearMap (𝕜 := ℝ) E).symm (L Y)
  have hXop : op X = L Y := (End.toContinuousLinearMap (𝕜 := ℝ) E).apply_symm_apply _
  have hX : X ∈ endLieAlgebra K := by
    change L.symm (op X) ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, A)) G
    simpa only [hXop, LieEquiv.symm_apply_apply] using hY
  have hU : u (expEndUnit X) = lieExp Y := by
    apply Units.ext
    rw [lieExp_eq_expUnit, TauCeti.expUnit_coe]
    change exp (op X) = exp (unitsLieAlgebraEquiv Y)
    rw [hXop, unitsLieAlgebraLieEquiv_apply]
  refine ⟨X, hX, ?_, u.injective (hU.trans hprod)⟩
  simpa only [hXop, Metric.mem_ball, dist_zero_right] using hsmall

private theorem exp_injective_ball :
    ∃ r : ℝ, 0 < r ∧ Set.InjOn (exp : (E →L[ℝ] E) → E →L[ℝ] E) (Metric.ball 0 r) := by
  let L := ContinuousLinearEquiv.refl ℝ (E →L[ℝ] E)
  have hD : HasStrictFDerivAt (exp : (E →L[ℝ] E) → E →L[ℝ] E) L.toContinuousLinearMap 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
  obtain ⟨U, hU, hInjective⟩ := exists_injOn_nhds_of_strictFDerivAt_equiv exp L 0 hD
  obtain ⟨r, hr, hDball⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨r, hr, hInjective.mono hDball⟩

namespace GeometricSymmetricCone

variable {C : Set E} (S : GeometricSymmetricCone C)

include S

private theorem eventually_local_polar_orbit (e : E)
    (he : ∀ g ∈ linearSetAutomorphisms C, star g.val = (g⁻¹).val → g.val e = e)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : linearSetAutomorphisms C in 𝓝 1,
      ∃ X ∈ symmetricGenerators (lieAlgebra C), ‖op X‖ < ε ∧ expEnd X e = g.val.val e := by
  let K := linearSetAutomorphisms C
  let u := endUnitToContinuous (V := E)
  have hstarOp (X : End ℝ E) : op (star X) = star (op X) :=
    LinearMap.adjoint_toContinuousLinearMap X
  have hstar (g : (End ℝ E)ˣ) : u (star g) = star (u g) := Units.ext (hstarOp g.val)
  have hcStar : Continuous (star : (End ℝ E)ˣ → (End ℝ E)ˣ) := by
    apply continuous_induced_rng.mpr
    change Continuous fun g => u (star g)
    simp only [hstar]
    exact continuous_star.comp (show Continuous u from continuous_induced_dom)
  let f (g : K) : K := ⟨g.val * star g.val, K.mul_mem g.property (S.automorphisms_star g.property)⟩
  have hf : Continuous f := ((continuous_subtype_val : Continuous fun g : K => g.val).mul
    (hcStar.comp continuous_subtype_val)).subtype_mk _
  have hf₁ : f 1 = 1 := Subtype.ext (by simp [f])
  obtain ⟨r, hr, hExp⟩ := exp_injective_ball (E := E)
  have hloc := (hf.tendsto' (1 : K) (1 : K) hf₁).eventually
    (expEndUnit_small K S.automorphisms_closed (lt_min hr hε))
  filter_upwards [hloc] with g hg
  obtain ⟨X, hX, hnorm, hExpo⟩ := hg
  have hXX : star X = X := by
    apply (End.toContinuousLinearMap (𝕜 := ℝ) E).injective
    have hnorm' := hnorm.trans_le (min_le_left _ _)
    apply hExp
    · rw [Metric.mem_ball, dist_zero_right]
      change ‖op (star X)‖ < r
      rw [hstarOp]
      change ‖ContinuousLinearMap.adjoint (op X)‖ < r
      rwa [LinearIsometryEquiv.norm_map]
    · simpa only [Metric.mem_ball, dist_zero_right] using hnorm'
    have hEq : expEndUnit (star X) = expEndUnit X := by
      rw [expEndUnit_star, hExpo]
      change star (g.val * star g.val) = g.val * star g.val
      simp only [star_mul, star_star]
    exact congrArg (fun a : (End ℝ E)ˣ => (u a : E →L[ℝ] E)) hEq
  let Y := (1 / 2 : ℝ) • X
  have hY : Y ∈ lieAlgebra C := (lieAlgebra C).smul_mem _ hX
  have hYs : star Y = Y := by simp only [Y, star_smul, star_trivial, hXX]
  let B := expEndUnit Y
  have hB : B ∈ K := by
    simpa only [one_smul] using (mem_endLieAlgebra K S.automorphisms_closed Y).mp hY 1
  have hBs : star B = B := by rw [← expEndUnit_star, hYs]
  have hYY : Y + Y = X := by
    change (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • X = X
    rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have hB2 : B * B = g.val * star g.val := by
    rw [← expEndUnit_add_of_commute (Commute.refl Y), hYY, hExpo]
  let k := B⁻¹ * g.val
  have hk : k ∈ K := K.mul_mem (K.inv_mem hB) g.property
  have hkks : k * star k = 1 := by
    rw [show star k = star g.val * B⁻¹ by simp [k, hBs]]
    calc
      k * (star g.val * B⁻¹) = B⁻¹ * (g.val * star g.val) * B⁻¹ := by simp only [k, mul_assoc]
      _ = 1 := by rw [← hB2, ← mul_assoc B⁻¹ B B, inv_mul_cancel, one_mul, mul_inv_cancel]
  have hkorth : star k.val = k⁻¹.val := congrArg Units.val (eq_inv_of_mul_eq_one_right hkks)
  have hke := he k hk hkorth
  refine ⟨Y, ⟨hY, hYs⟩, ?_, ?_⟩
  · have hb := hnorm.trans_le (min_le_right _ _)
    have hopY : op Y = (1 / 2 : ℝ) • op X := rfl
    rw [hopY, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
    linarith [norm_nonneg (op X)]
  · rw [← coe_expEndUnit, ← show B.val (k.val e) = g.val.val e by
      rw [← mul_apply_eq_comp, ← Units.val_mul]; simp [k], hke]

/-- The full cone automorphism group supplies all Cartan evaluation directions. -/
theorem generatorEvaluation_surjective (e : E) (he : e ∈ interior C)
    (hfix : ∀ g ∈ linearSetAutomorphisms C, star g.val = (g⁻¹).val → g.val e = e) :
    Function.Surjective (generatorEvaluation (lieAlgebra C) e) := by
  let A := E →L[ℝ] E
  let Q := symmetricGenerators (lieAlgebra C)
  let l := (End.toContinuousLinearMap (𝕜 := ℝ) E).toLinearEquiv
  let P : Submodule ℝ A := Q.map l.toLinearMap
  let I : Q ≃ₗ[ℝ] P := l.submoduleMap Q
  have hinj : Function.Injective (fun X : P => X.val e) := by
    intro X Y hxy
    apply I.symm.injective
    apply S.generatorEvaluation_injective he
    change (I.symm X).val e = (I.symm Y).val e
    have hf (Z : P) : (I.symm Z).val e = Z.val e := by
      have h := congrArg Subtype.val (I.apply_symm_apply Z)
      exact congrArg (fun T : A => T e) h
    rwa [hf, hf]
  have hlocal (U : Set P) (hU : U ∈ 𝓝 (0 : P)) : (fun X : P => exp X.val e) '' U ∈ 𝓝 e := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    let V := {g : linearSetAutomorphisms C | ∃ X ∈ Q, ‖op X‖ < ε ∧ expEnd X e = g.val.val e}
    have hV : V ∈ 𝓝 (1 : linearSetAutomorphisms C) := S.eventually_local_polar_orbit e hfix hε
    apply Filter.mem_of_superset (S.orbit_image_mem_nhds he hV)
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨X, hX, hnorm, hword⟩ := hg
    refine ⟨I ⟨X, hX⟩, hball ?_, hword⟩
    rw [Metric.mem_ball, dist_zero_right]
    change ‖op X‖ < ε
    exact hnorm
  intro x
  obtain ⟨Y, hY⟩ := evaluation_surjective_of_local_exp_orbit P e hinj hlocal x
  refine ⟨I.symm Y, ?_⟩
  have h := congrArg Subtype.val (I.apply_symm_apply Y)
  exact (congrArg (fun T : A => T e) h).trans hY

end GeometricSymmetricCone

end FiniteMemory
