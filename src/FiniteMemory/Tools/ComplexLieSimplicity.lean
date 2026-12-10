module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.LinearAlgebra.Projection
public import TauCeti.LinearAlgebra.Complex.Conjugation
import Mathlib.Tactic.Module

/-! Complex simplicity of a real simple algebra and the obstruction from a commuting complex structure. -/

public section
noncomputable section

namespace FiniteMemory.LieComplexification

open LieAlgebra TauCeti
open scoped TensorProduct

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

abbrev Complexified := ℂ ⊗[ℝ] L

/-- The real copy inside the scalar extension of the Lie bracket. -/
def realInclusion : L →ₗ⁅ℝ⁆ Complexified L where
  toLinearMap := TensorProduct.mk ℝ ℂ L 1
  map_lie' := by
    intro x y
    simp [LieAlgebra.ExtendScalars.bracket_tmul]

@[simp] theorem realInclusion_apply (x : L) : realInclusion L x = 1 ⊗ₜ[ℝ] x := by
  rfl

theorem realInclusion_injective : Function.Injective (realInclusion L) := by
  intro x y h
  have h' := congrArg (realPart L) h
  simpa only [realInclusion_apply, realPart_one_tmul] using h'

private theorem conjugation_lie (x y : Complexified L) :
    tmulConj L ⁅x,y⁆ = ⁅tmulConj L x, tmulConj L y⁆ := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [add_lie, map_add, ha, hb]
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb =>
      let X : Complexified L := s ⊗ₜ[ℝ] x
      change tmulConj L ⁅X,a+b⁆ = ⁅tmulConj L X, tmulConj L (a+b)⁆
      have h₁ : ⁅X,a+b⁆ = ⁅X,a⁆ + ⁅X,b⁆ := lie_add X a b
      have h₂ : ⁅tmulConj L X, tmulConj L a + tmulConj L b⁆ =
          ⁅tmulConj L X,tmulConj L a⁆ + ⁅tmulConj L X,tmulConj L b⁆ :=
        lie_add (tmulConj L X) _ _
      rw [h₁,map_add,ha,hb,map_add,h₂]
    | tmul t y => simp [LieAlgebra.ExtendScalars.bracket_tmul, tmulConj_tmul]

/-- Conjugation permutes the complex Lie ideals of a real scalar extension. -/
def conjugateIdeal (I : LieIdeal ℂ (Complexified L)) : LieIdeal ℂ (Complexified L) where
  carrier := {z | tmulConj L z ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change tmulConj L x ∈ I at hx
    change tmulConj L y ∈ I at hy
    change tmulConj L (x+y) ∈ I
    rw [map_add]
    exact I.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change tmulConj L x ∈ I at hx
    change tmulConj L (c • x) ∈ I
    rw [map_smulₛₗ]
    exact I.smul_mem _ hx
  lie_mem := by
    intro x y hy
    change tmulConj L y ∈ I at hy
    change tmulConj L ⁅x,y⁆ ∈ I
    rw [conjugation_lie]
    exact I.lie_mem hy

@[simp] theorem mem_conjugateIdeal (I : LieIdeal ℂ (Complexified L)) (z : Complexified L) :
    z ∈ conjugateIdeal L I ↔ tmulConj L z ∈ I := by
  rfl

private def realPreimage (I : LieIdeal ℂ (Complexified L)) : LieIdeal ℝ L where
  toSubmodule := I.toSubmodule.restrictScalars ℝ |>.comap (realInclusion L).toLinearMap
  lie_mem := by
    intro x y hy
    change realInclusion L y ∈ I at hy
    change realInclusion L ⁅x,y⁆ ∈ I
    rw [(realInclusion L).map_lie]
    exact I.lie_mem hy

private theorem realPreimage_mem (I : LieIdeal ℂ (Complexified L)) (x : L) :
    x ∈ realPreimage L I ↔ realInclusion L x ∈ I := by
  rfl

private theorem smul_realInclusion (c : ℂ) (x : L) :
    c • realInclusion L x = c ⊗ₜ[ℝ] x := by
  rw [realInclusion_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem mem_of_conj_parts {I : LieIdeal ℂ (Complexified L)} {z : Complexified L}
    (hz : z ∈ I) (hc : tmulConj L z ∈ I) :
    realInclusion L (realPart L z) ∈ I ∧ realInclusion L (imaginaryPart L z) ∈ I := by
  let u := realInclusion L (realPart L z)
  let v := realInclusion L (imaginaryPart L z)
  have hu : z = u + Complex.I • v := by
    rw [show Complex.I • v = Complex.I ⊗ₜ[ℝ] imaginaryPart L z from smul_realInclusion L _ _]
    exact (one_tmul_realPart_add_I_tmul_imaginaryPart L z).symm
  have hv : tmulConj L z = u - Complex.I • v := by
    rw [show Complex.I • v = Complex.I ⊗ₜ[ℝ] imaginaryPart L z from smul_realInclusion L _ _]
    exact tmulConj_eq_one_tmul_sub_I_tmul z
  have hplus : (2 : ℂ) • u ∈ I := by
    have h := I.add_mem hz hc
    rw [hv, hu] at h
    have he : u + Complex.I • v + (u - Complex.I • v) = (2 : ℂ) • u := by module
    rwa [he] at h
  have hminus : (2 : ℂ) • (Complex.I • v) ∈ I := by
    have h := I.sub_mem hz hc
    rw [hv, hu] at h
    have he : u + Complex.I • v - (u - Complex.I • v) = (2 : ℂ) • (Complex.I • v) := by module
    rwa [he] at h
  exact ⟨(I.toSubmodule.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp hplus,
    (I.toSubmodule.smul_mem_iff Complex.I_ne_zero).mp
      ((I.toSubmodule.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp hminus)⟩

private theorem invariant_ideal_trivial [IsSimple ℝ L] (I : LieIdeal ℂ (Complexified L))
    (hi : ∀ z ∈ I, tmulConj L z ∈ I) : I = ⊥ ∨ I = ⊤ := by
  rcases IsSimple.eq_bot_or_eq_top (realPreimage L I) with h | h
  · left
    rw [LieSubmodule.eq_bot_iff]
    intro z hz
    obtain ⟨hu,hv⟩ := mem_of_conj_parts L hz (hi z hz)
    have hu' : realPart L z = 0 := by
      have hr := (realPreimage_mem L I _).mpr hu
      rw [h, LieSubmodule.mem_bot] at hr
      exact hr
    have hv' : imaginaryPart L z = 0 := by
      have hr := (realPreimage_mem L I _).mpr hv
      rw [h, LieSubmodule.mem_bot] at hr
      exact hr
    rw [← one_tmul_realPart_add_I_tmul_imaginaryPart L z, hu', hv']
    simp
  · right
    rw [eq_top_iff]
    intro z _
    have hm (x : L) : realInclusion L x ∈ I :=
      (realPreimage_mem L I x).mp (by rw [h]; trivial)
    have hz := I.add_mem (hm (realPart L z)) (I.smul_mem Complex.I (hm (imaginaryPart L z)))
    rwa [smul_realInclusion, realInclusion_apply, one_tmul_realPart_add_I_tmul_imaginaryPart] at hz

/-- A proper nonzero complex ideal of a real simple algebra complements its conjugate. -/
theorem isCompl_conjugateIdeal [IsSimple ℝ L] (I : LieIdeal ℂ (Complexified L))
    (h₀ : I ≠ ⊥) (h₁ : I ≠ ⊤) : IsCompl I (conjugateIdeal L I) := by
  have hInf : ∀ z ∈ I ⊓ conjugateIdeal L I, tmulConj L z ∈ I ⊓ conjugateIdeal L I := by
    intro z hz
    change z ∈ I ∧ tmulConj L z ∈ I at hz
    change tmulConj L z ∈ I ∧ tmulConj L (tmulConj L z) ∈ I
    rw [tmulConj_tmulConj]
    exact ⟨hz.2,hz.1⟩
  have hSup : ∀ z ∈ I ⊔ conjugateIdeal L I, tmulConj L z ∈ I ⊔ conjugateIdeal L I := by
    intro z hz
    change z ∈ I.toSubmodule ⊔ (conjugateIdeal L I).toSubmodule at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, add_comm]
    change tmulConj L y + tmulConj L x ∈ I.toSubmodule ⊔ (conjugateIdeal L I).toSubmodule
    apply Submodule.mem_sup.mpr
    refine ⟨tmulConj L y, (mem_conjugateIdeal L I y).mp hy, tmulConj L x, ?_, rfl⟩
    change tmulConj L x ∈ conjugateIdeal L I
    rw [mem_conjugateIdeal, tmulConj_tmulConj]
    exact hx
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rcases invariant_ideal_trivial L _ hInf with h | h
    · exact h.le
    · exact False.elim (h₁ (top_unique (h ▸ inf_le_left)))
  · rcases invariant_ideal_trivial L _ hSup with h | h
    · exact False.elim (h₀ (bot_unique (h ▸ le_sup_left)))
    · exact h.ge

/-- A complex structure on a real Lie algebra that commutes with its adjoint action. -/
structure CentroidComplexStructure where
  toLinearMap : L →ₗ[ℝ] L
  square (x : L) : toLinearMap (toLinearMap x) = -x
  map_lie_right (x y : L) : toLinearMap ⁅x,y⁆ = ⁅x,toLinearMap y⁆

theorem CentroidComplexStructure.map_lie_left (J : CentroidComplexStructure L) (x y : L) :
    J.toLinearMap ⁅x,y⁆ = ⁅J.toLinearMap x,y⁆ := by
  rw [← lie_skew x y, map_neg, J.map_lie_right, lie_skew]

theorem CentroidComplexStructure.double_bracket (J : CentroidComplexStructure L) (x y : L) :
    ⁅J.toLinearMap x, ⁅J.toLinearMap x,y⁆⁆ = -⁅x,⁅x,y⁆⁆ := by
  rw [← J.map_lie_left, ← J.map_lie_left, ← J.map_lie_right, J.square]

/-- A centroid complex structure restricts to any stable Lie subalgebra. -/
def CentroidComplexStructure.restrict (J : CentroidComplexStructure L)
    (S : LieSubalgebra ℝ L) (hS : ∀ x ∈ S, J.toLinearMap x ∈ S) :
    CentroidComplexStructure S where
  toLinearMap := (J.toLinearMap.comp S.toSubmodule.subtype).codRestrict S.toSubmodule
    (fun x => hS x x.2)
  square x := Subtype.ext (J.square x)
  map_lie_right x y := Subtype.ext (J.map_lie_right x y)

private def restrictedRealPart (I : LieIdeal ℂ (Complexified L)) : I →ₗ[ℝ] L :=
  (realPart L).comp (I.toSubmodule.subtype.restrictScalars ℝ)

private theorem restrictedRealPart_injective (I : LieIdeal ℂ (Complexified L))
    (h : IsCompl I (conjugateIdeal L I)) : Function.Injective (restrictedRealPart L I) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hz : realPart L (u : Complexified L) = 0 := hu
  have hc : tmulConj L (u : Complexified L) = -(u : Complexified L) := by
    apply complexification_ext
    · simp only [realPart_tmulConj, map_neg, hz, neg_zero]
    · simp only [imaginaryPart_tmulConj, map_neg]
  have hi : (u : Complexified L) ∈ I ⊓ conjugateIdeal L I := by
    change (u : Complexified L) ∈ I ∧ tmulConj L (u : Complexified L) ∈ I
    exact ⟨u.2, hc ▸ I.neg_mem u.2⟩
  rw [h.inf_eq_bot, LieSubmodule.mem_bot] at hi
  exact Subtype.ext hi

private theorem restrictedRealPart_surjective (I : LieIdeal ℂ (Complexified L))
    (h : IsCompl I (conjugateIdeal L I)) : Function.Surjective (restrictedRealPart L I) := by
  let C := conjugateIdeal L I
  let E := Submodule.prodEquivOfIsCompl I.toSubmodule C.toSubmodule
    (LieSubmodule.isCompl_toSubmodule.mpr h)
  intro x
  let z := realInclusion L x
  obtain ⟨⟨u,v⟩, huv⟩ := E.surjective z
  have hsum : (u : Complexified L) + (v : Complexified L) = z :=
    (Submodule.coe_prodEquivOfIsCompl' _ _ _ _).symm.trans huv
  have hcz : tmulConj L z = z := by simp [z, tmulConj_tmul]
  let vc : I := ⟨tmulConj L v, (mem_conjugateIdeal L I v).mp v.2⟩
  let uc : C := ⟨tmulConj L u, (mem_conjugateIdeal L I _).mpr (by simp)⟩
  have hsum' : (vc : Complexified L) + (uc : Complexified L) = z := by
    change tmulConj L (v : Complexified L) + tmulConj L (u : Complexified L) = z
    rw [← map_add, add_comm, hsum, hcz]
  have he : (u,v) = (vc,uc) := by
    apply E.injective
    rw [huv]
    exact hsum'.symm
  have hvc : (u : Complexified L) = tmulConj L (v : Complexified L) :=
    congrArg (fun q : I × C => (q.1 : Complexified L)) he
  have hreal : realPart L (u : Complexified L) = realPart L (v : Complexified L) := by
    rw [hvc, realPart_tmulConj]
  refine ⟨(2:ℂ) • u, ?_⟩
  have hx := congrArg (realPart L) hsum
  simp only [map_add, z, realInclusion_apply, realPart_one_tmul, ← hreal] at hx
  change realPart L ((2:ℂ) • (u : Complexified L)) = x
  rw [TauCeti.realPart_smul]
  norm_num [two_smul]
  exact hx

private theorem realPart_real_lie (x : L) (y : Complexified L) :
    realPart L ⁅realInclusion L x,y⁆ = ⁅x,realPart L y⁆ := by
  induction y using TensorProduct.inductionOn with
  | tmul c y =>
    rw [realInclusion_apply, LieAlgebra.ExtendScalars.bracket_tmul]
    simp [lie_smul]
  | add a b ha hb =>
    have h₁ : ⁅realInclusion L x, a+b⁆ = ⁅realInclusion L x,a⁆ + ⁅realInclusion L x,b⁆ :=
      lie_add (realInclusion L x) a b
    rw [h₁,map_add,ha,hb,map_add,lie_add]

/-- A proper nonzero ideal in the complexification transports multiplication by `i`
to an adjoint-commuting real operator squaring to minus the identity. -/
theorem centroidComplexStructure_of_properIdeal [IsSimple ℝ L]
    (I : LieIdeal ℂ (Complexified L)) (h₀ : I ≠ ⊥) (h₁ : I ≠ ⊤) :
    Nonempty (CentroidComplexStructure L) := by
  have h := isCompl_conjugateIdeal L I h₀ h₁
  let e : I ≃ₗ[ℝ] L := LinearEquiv.ofBijective (restrictedRealPart L I)
    ⟨restrictedRealPart_injective L I h, restrictedRealPart_surjective L I h⟩
  let i : I →ₗ[ℝ] I := (Complex.I • (LinearMap.id : I →ₗ[ℂ] I)).restrictScalars ℝ
  have hi (v : I) : i v = Complex.I • v := rfl
  have he (v : I) : e v = realPart L (v : Complexified L) := rfl
  refine ⟨⟨e.toLinearMap.comp (i.comp e.symm.toLinearMap), ?_, ?_⟩⟩
  · intro x
    change e (i (e.symm (e (i (e.symm x))))) = -x
    rw [LinearEquiv.symm_apply_apply, hi, hi, smul_smul, Complex.I_mul_I,
      neg_one_smul, map_neg, LinearEquiv.apply_symm_apply]
  · intro x y
    let v := e.symm y
    let w : I := ⟨⁅realInclusion L x, (v : Complexified L)⁆, I.lie_mem v.2⟩
    have hw : e w = ⁅x,y⁆ := by
      rw [he]
      change realPart L ⁅realInclusion L x,(v : Complexified L)⁆ = _
      rw [realPart_real_lie, ← he, show e v = y from e.apply_symm_apply y]
    change e (i (e.symm ⁅x,y⁆)) = ⁅x, e (i v)⁆
    rw [← hw, LinearEquiv.symm_apply_apply, hi, hi, he, he]
    change realPart L (Complex.I • ⁅realInclusion L x,(v : Complexified L)⁆) =
      ⁅x,realPart L (Complex.I • (v : Complexified L))⁆
    have hc : ⁅realInclusion L x, Complex.I • (v : Complexified L)⁆ =
        Complex.I • ⁅realInclusion L x,(v : Complexified L)⁆ :=
      lie_smul Complex.I (realInclusion L x) (v : Complexified L)
    rw [← hc, realPart_real_lie]

/-- A real simple algebra whose adjoint commutant has no complex structure is
simple after extension of scalars to `ℂ`. -/
theorem isSimple_of_no_centroidComplexStructure [IsSimple ℝ L]
    (h : ¬ Nonempty (CentroidComplexStructure L)) : IsSimple ℂ (Complexified L) where
  eq_bot_or_eq_top I := by
    by_contra hI
    push Not at hI
    exact h (centroidComplexStructure_of_properIdeal L I hI.1 hI.2)
  non_abelian := by
    intro hC
    apply IsSimple.non_abelian (R := ℝ) (L := L)
    refine ⟨fun x y => realInclusion_injective L ?_⟩
    rw [(realInclusion L).map_lie, map_zero]
    exact hC.trivial _ _

end FiniteMemory.LieComplexification
