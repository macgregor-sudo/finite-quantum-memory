/- SPDX-License-Identifier: Apache-2.0 -/

module

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Topology.Algebra.Module.Star
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TauCeti.Geometry.Lie.Exponential.Units.Compatibility

@[expose] public section

namespace FiniteMemory.Tools

open NormedSpace

variable {A V : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Congruence `x ↦ a x a*` by an element `a` of a real star algebra. -/
def congruenceLinear (a : A) : A →ₗ[ℝ] A where
  toFun x := a * x * star a
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' t x := by simp

@[simp] theorem congruenceLinear_apply (a x : A) : congruenceLinear a x = a * x * star a := rfl

@[simp] theorem congruenceLinear_one : congruenceLinear (1 : A) = 1 := by ext; simp

theorem congruenceLinear_mul (a b : A) :
    congruenceLinear (a * b) = congruenceLinear a * congruenceLinear b := by
  ext
  simp [star_mul, mul_assoc]

/-- The infinitesimal congruence `x ↦ a x + x a*` in the direction of an element `a`. -/
def congruenceTangent (a : A) : A →ₗ[ℝ] A where
  toFun x := a * x + x * star a
  map_add' x y := by simp [mul_add, add_mul]; abel
  map_smul' t x := by simp [smul_add]

@[simp] theorem congruenceTangent_apply (a x : A) :
    congruenceTangent a x = a * x + x * star a := rfl

/-- A pair of an algebra element and an operator whose congruence preserves the reachable
subspace and intertwines the quotient there. The pair need not be invertible. The ambient linear
map `Q` restricts to the quotient map. -/
def congruencePair (R : Submodule ℝ A) (Q : A →ₗ[ℝ] V)
    (z : A × (V →L[ℝ] V)) : Prop :=
  ∀ x ∈ R, congruenceLinear z.1 x ∈ R ∧ Q (congruenceLinear z.1 x) = z.2 (Q x)

theorem congruencePair_mul {R : Submodule ℝ A} {Q : A →ₗ[ℝ] V}
    {z w : A × (V →L[ℝ] V)} (hz : congruencePair R Q z) (hw : congruencePair R Q w) :
    congruencePair R Q (z * w) := by
  intro x hx
  have h := hz _ (hw x hx).1
  change congruenceLinear (z.1 * w.1) x ∈ R ∧
    Q (congruenceLinear (z.1 * w.1) x) = z.2 (w.2 (Q x))
  rw [congruenceLinear_mul, mul_apply_eq_comp, ← (hw x hx).2]
  exact h

/-- The second member of a pair of an invertible congruence matrix and an invertible operator on
`V`, the space of the quasi-realization. -/
def congruenceGraphProjection : (A × (V →L[ℝ] V))ˣ →* (V →L[ℝ] V)ˣ :=
  Units.map (RingHom.snd A (V →L[ℝ] V)).toMonoidHom

/-- The subgroup of invertible pairs whose operator lies in `G` and for which both the pair and its
inverse satisfy `congruencePair`, so the congruence maps the reachable subspace onto itself. It is closed when `G` is
(`isClosed_congruenceGraph`). -/
def congruenceGraph (R : Submodule ℝ A) (Q : A →ₗ[ℝ] V)
    (G : Subgroup (V →L[ℝ] V)ˣ) : Subgroup (A × (V →L[ℝ] V))ˣ where
  carrier := {z | congruenceGraphProjection z ∈ G ∧
    congruencePair R Q z.val ∧ congruencePair R Q z.inv}
  one_mem' := ⟨by rw [map_one]; exact G.one_mem, by simp [congruencePair],
    by simp [congruencePair]⟩
  mul_mem' hz hw := ⟨by simpa only [map_mul] using G.mul_mem hz.1 hw.1,
    congruencePair_mul hz.2.1 hw.2.1, congruencePair_mul hw.2.2 hz.2.2⟩
  inv_mem' hz := ⟨by simpa only [map_inv] using G.inv_mem hz.1, hz.2.2, hz.2.1⟩

@[simp] theorem mem_congruenceGraph (R : Submodule ℝ A) (Q : A →ₗ[ℝ] V)
    (G : Subgroup (V →L[ℝ] V)ˣ) (z : (A × (V →L[ℝ] V))ˣ) :
    z ∈ congruenceGraph R Q G ↔ congruenceGraphProjection z ∈ G ∧
      congruencePair R Q z.val ∧ congruencePair R Q z.inv := Iff.rfl

omit [NormedAlgebra ℝ A] [StarRing A] in
theorem continuous_congruenceGraphProjection :
    Continuous (congruenceGraphProjection (A := A) (V := V)) := by
  apply Units.continuous_iff.mpr
  exact ⟨continuous_snd.comp Units.continuous_val,
    continuous_snd.comp (Units.continuous_val.comp continuous_inv)⟩

variable [FiniteDimensional ℝ A] [ContinuousStar A]

omit [ContinuousStar A] in
/-- Forward intertwining by an invertible pair also gives its inverse intertwining, since the
restriction of an injective linear map to a preserved finite-dimensional subspace is onto. -/
theorem congruencePair_inv {R : Submodule ℝ A} {Q : A →ₗ[ℝ] V}
    {z : (A × (V →L[ℝ] V))ˣ} (hz : congruencePair R Q z.val) :
    congruencePair R Q z.inv := by
  have hleft (x : A) : congruenceLinear z.inv.1 (congruenceLinear z.val.1 x) = x := by
    have h : z.inv.1 * z.val.1 = 1 := congrArg Prod.fst z.inv_val
    rw [← mul_apply_eq_comp, ← congruenceLinear_mul, h, congruenceLinear_one]
    rfl
  let C : R →ₗ[ℝ] R := ((congruenceLinear z.val.1).comp R.subtype).codRestrict
    R (fun x => (hz x x.property).1)
  have hsurj : Function.Surjective C := LinearMap.surjective_of_injective (by
    intro x y h
    apply Subtype.ext
    have he := congrArg (fun X : R => congruenceLinear z.inv.1 X) h
    change congruenceLinear z.inv.1 (congruenceLinear z.val.1 x) =
      congruenceLinear z.inv.1 (congruenceLinear z.val.1 y) at he
    simpa only [hleft] using he)
  intro x hx
  obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
  have hxy : congruenceLinear z.val.1 y = x := congrArg Subtype.val hy
  have hinv : congruenceLinear z.inv.1 x = (y : A) := hxy ▸ hleft y
  refine ⟨hinv ▸ y.property, ?_⟩
  rw [hinv, ← hxy, (hz y y.property).2, ← mul_apply_eq_comp]
  have hmodel : z.inv.2 * z.val.2 = 1 := congrArg Prod.snd z.inv_val
  rw [hmodel]
  rfl

theorem isClosed_congruencePair (R : Submodule ℝ A) (Q : A →ₗ[ℝ] V) :
    IsClosed {z : A × (V →L[ℝ] V) | congruencePair R Q z} := by
  have hset : {z : A × (V →L[ℝ] V) | congruencePair R Q z} =
      ⋂ x : R, {z : A × (V →L[ℝ] V) | congruenceLinear z.1 (x : A) ∈ R ∧
        Q (congruenceLinear z.1 (x : A)) = z.2 (Q (x : A))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, congruencePair]
  rw [hset]
  apply isClosed_iInter
  intro x
  have hc : Continuous (fun z : A × (V →L[ℝ] V) => congruenceLinear z.1 (x : A)) :=
    (continuous_fst.mul continuous_const).mul (continuous_star.comp continuous_fst)
  exact (R.isClosed_of_finiteDimensional.preimage hc).inter
    (isClosed_eq (Q.continuous_of_finiteDimensional.comp hc)
      ((ContinuousLinearMap.apply ℝ V (Q x)).continuous.comp continuous_snd))

theorem isClosed_congruenceGraph (R : Submodule ℝ A) (Q : A →ₗ[ℝ] V)
    (G : Subgroup (V →L[ℝ] V)ˣ) (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ)) :
    IsClosed (congruenceGraph R Q G : Set (A × (V →L[ℝ] V))ˣ) := by
  exact (hG.preimage continuous_congruenceGraphProjection).inter
    ((isClosed_congruencePair R Q).preimage Units.continuous_val |>.inter
      ((isClosed_congruencePair R Q).preimage (Units.continuous_val.comp continuous_inv)))

section Tangent

variable [StarModule ℝ A] [FiniteDimensional ℝ V]

local instance : CompleteSpace A := FiniteDimensional.completeSpace ℝ _
local instance : CompleteSpace (V →L[ℝ] V) := FiniteDimensional.completeSpace ℝ _

theorem hasDerivAt_exp_congruence (a x : A) :
    HasDerivAt (fun t : ℝ => congruenceLinear (exp (t • a)) x) (congruenceTangent a x) 0 := by
  have hA : HasDerivAt (fun t : ℝ => exp (t • a)) a 0 := by
    simpa using (hasDerivAt_exp_smul_const a (0 : ℝ))
  have hS : HasDerivAt (fun t : ℝ => star (exp (t • a))) (star a) 0 :=
    (starL' ℝ (A := A)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hA
  change HasDerivAt ((fun t : ℝ => exp (t • a) * x) * fun t => star (exp (t • a)))
    (congruenceTangent a x) 0
  simpa [congruenceLinear_apply, congruenceTangent_apply, add_comm] using
    (hA.mul_const x).mul hS

/-- Differentiating the genuine exponential-line intertwining gives the block congruence
generator on the reachable subspace and the operator it induces on `V`. -/
theorem congruenceTangent_intertwines (R : Submodule ℝ A) (Q : A →ₗ[ℝ] V)
    (a : A) (B : V →L[ℝ] V)
    (h : ∀ t : ℝ, congruencePair R Q (exp (t • a), exp (t • B))) :
    ∀ x ∈ R, congruenceTangent a x ∈ R ∧ Q (congruenceTangent a x) = B (Q x) := by
  intro x hx
  let g (t : ℝ) := congruenceLinear (exp (t • a)) x
  have hg : HasDerivAt g (congruenceTangent a x) 0 := hasDerivAt_exp_congruence a x
  have hR : ∀ t, g t ∈ R := fun t => (h t x hx).1
  have hq : ∀ t, Q (g t) = exp (t • B) (Q x) := fun t => (h t x hx).2
  constructor
  · let P := R.subtype.leftInverse
    let L : A →L[ℝ] A := (LinearMap.id - R.subtype.comp P).toContinuousLinearMap
    have hL : HasFDerivAt L L (g 0) := L.hasFDerivAt
    have hd := HasFDerivAt.comp_hasDerivAt (f := g) 0 hL hg
    have heq : (fun t => L (g t)) = fun _ => 0 := by
      funext t
      change g t - (P (g t) : A) = 0
      exact sub_eq_zero.mpr (congrArg Subtype.val
        (LinearMap.leftInverse_apply_of_inj R.ker_subtype ⟨g t, hR t⟩)).symm
    rw [Function.comp_def, heq] at hd
    have hz : congruenceTangent a x - (P (congruenceTangent a x) : A) = 0 :=
      hd.unique (hasDerivAt_const _ _)
    rw [sub_eq_zero.mp hz]
    exact (P (congruenceTangent a x)).property
  · let L : A →L[ℝ] V := Q.toContinuousLinearMap
    have hL : HasFDerivAt L L (g 0) := L.hasFDerivAt
    have hd := HasFDerivAt.comp_hasDerivAt (f := g) 0 hL hg
    have hB : HasDerivAt (fun t : ℝ => exp (t • B)) B 0 := by
      simpa using (hasDerivAt_exp_smul_const B (0 : ℝ))
    let ev := ContinuousLinearMap.apply ℝ V (Q x)
    have hEv : HasFDerivAt ev ev (exp ((0 : ℝ) • B)) := ev.hasFDerivAt
    have hApply := hEv.comp_hasDerivAt 0 hB
    rw [Function.comp_def, show (fun t => L (g t)) = _ from funext hq] at hd
    exact hd.unique hApply

end Tangent

end FiniteMemory.Tools
