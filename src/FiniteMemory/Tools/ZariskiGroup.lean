/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Core.Word
public import FiniteMemory.Tools.EndExponential
public import FiniteMemory.Tools.RelativeZariski
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace FiniteMemory.Tools

open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def genericMatrix : Matrix ι ι (MvPolynomial (ι × ι) ℝ) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

private theorem eval_genericMatrix (T : Matrix ι ι ℝ) :
    (eval (matrixEntries T)).mapMatrix (genericMatrix (ι := ι)) = T := by
  ext i j
  simp [genericMatrix, matrixEntries]

/-- Pulling back a polynomial in the entries along a natural matrix power gives a polynomial. -/
theorem exists_eval_matrixPow (m : ℕ) (p : MvPolynomial (ι × ι) ℝ) :
    ∃ q : MvPolynomial (ι × ι) ℝ, ∀ T : Matrix ι ι ℝ,
      eval (matrixEntries T) q = eval (matrixEntries (T ^ m)) p := by
  let coord (ij : ι × ι) := (genericMatrix (ι := ι) ^ m) ij.1 ij.2
  refine ⟨aeval coord p, fun T => ?_⟩
  change aeval (matrixEntries T) (aeval coord p) = aeval (matrixEntries (T ^ m)) p
  rw [comp_aeval_apply]
  suffices h : (fun ij => aeval (matrixEntries T) (coord ij)) = matrixEntries (T ^ m) by rw [h]
  funext ij
  have ht := congrArg (fun X : Matrix ι ι ℝ => X ij.1 ij.2)
    (map_pow (eval (matrixEntries T)).mapMatrix (genericMatrix (ι := ι)) m)
  rw [eval_genericMatrix] at ht
  exact ht

/-- A uniform power condition for dense elements passes to all elements of their relative
Zariski closure. -/
theorem pow_mem_matrixZariskiClosure {R S : Set (Matrix ι ι ℝ)ˣ} {m : ℕ}
    (h : ∀ g ∈ R, g ^ m ∈ S) {g : (Matrix ι ι ℝ)ˣ} (hg : g ∈ matrixZariskiClosure R) :
    g ^ m ∈ matrixZariskiClosure S := by
  intro p hp
  obtain ⟨q, hq⟩ := exists_eval_matrixPow m p
  have hs := hg q fun u hu => (hq u).trans (by simpa only [Units.val_pow_eq_pow_val] using hp _ (h u hu))
  simpa only [hq, Units.val_pow_eq_pow_val] using hs

private theorem eval_inv_mul_det (g : (Matrix ι ι ℝ)ˣ) (i j : ι) :
    (↑g⁻¹ : Matrix ι ι ℝ) i j * (g : Matrix ι ι ℝ).det =
      eval (matrixEntries (g : Matrix ι ι ℝ)) (genericMatrix.adjugate i j) := by
  have hAdj := congrArg (fun T : Matrix ι ι ℝ => T i j)
    ((eval (matrixEntries (g : Matrix ι ι ℝ))).map_adjugate (genericMatrix (ι := ι)))
  rw [eval_genericMatrix] at hAdj
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hAdj
  rw [hAdj, Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv]
  change ((g : Matrix ι ι ℝ).det⁻¹ * (g : Matrix ι ι ℝ).adjugate i j) *
    (g : Matrix ι ι ℝ).det = _
  rw [mul_comm ((g : Matrix ι ι ℝ).det⁻¹), mul_assoc,
    inv_mul_cancel₀ (Matrix.isUnits_det_units g).ne_zero, mul_one]

set_option maxHeartbeats 400000 in
/-- A polynomial in the inverse matrix entries becomes a polynomial in the original
entries after multiplication by a power of the determinant. -/
theorem exists_eval_inv (p : MvPolynomial (ι × ι) ℝ) :
    ∃ (n : ℕ) (q : MvPolynomial (ι × ι) ℝ), ∀ g : (Matrix ι ι ℝ)ˣ,
      eval (matrixEntries (↑g⁻¹ : Matrix ι ι ℝ)) p * (g : Matrix ι ι ℝ).det ^ n =
        eval (matrixEntries (g : Matrix ι ι ℝ)) q := by
  let D := (genericMatrix (ι := ι)).det
  have hD (T : Matrix ι ι ℝ) : eval (matrixEntries T) D = T.det := by
    rw [show D = (genericMatrix (ι := ι)).det by rfl, RingHom.map_det, eval_genericMatrix]
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨n₁, q₁, h₁⟩ := ih₁
    obtain ⟨n₂, q₂, h₂⟩ := ih₂
    refine ⟨n₁ + n₂, q₁ * D ^ n₂ + q₂ * D ^ n₁, fun g => ?_⟩
    simp only [map_add, map_mul, map_pow, hD, ← h₁, ← h₂, pow_add]
    ring
  | mul_X p ij ih =>
    obtain ⟨n, q, hq⟩ := ih
    refine ⟨n + 1, q * genericMatrix.adjugate ij.1 ij.2, fun g => ?_⟩
    simp only [map_mul, eval_X, pow_succ, ← hq, ← eval_inv_mul_det, matrixEntries]
    ring

private theorem eval_unit_mul_left (g : (Matrix ι ι ℝ)ˣ) (p : MvPolynomial (ι × ι) ℝ) :
    ∃ q : MvPolynomial (ι × ι) ℝ, ∀ r : (Matrix ι ι ℝ)ˣ,
      eval (matrixEntries (r : Matrix ι ι ℝ)) q =
        eval (matrixEntries (↑(g * r) : Matrix ι ι ℝ)) p := by
  obtain ⟨q, hq⟩ := exists_eval_linear (LinearMap.mulLeft ℝ (g : Matrix ι ι ℝ)) p
  exact ⟨q, fun r => hq r⟩

private theorem eval_unit_mul_right (r : (Matrix ι ι ℝ)ˣ) (p : MvPolynomial (ι × ι) ℝ) :
    ∃ q : MvPolynomial (ι × ι) ℝ, ∀ g : (Matrix ι ι ℝ)ˣ,
      eval (matrixEntries (g : Matrix ι ι ℝ)) q =
        eval (matrixEntries (↑(g * r) : Matrix ι ι ℝ)) p := by
  obtain ⟨q, hq⟩ := exists_eval_linear (LinearMap.mulRight ℝ (r : Matrix ι ι ℝ)) p
  exact ⟨q, fun g => hq g⟩

/-- The relative Zariski closure of an invertible matrix subgroup is a subgroup. -/
def matrixZariskiSubgroup (R : Subgroup (Matrix ι ι ℝ)ˣ) : Subgroup (Matrix ι ι ℝ)ˣ where
  carrier := matrixZariskiClosure (R : Set (Matrix ι ι ℝ)ˣ)
  one_mem' := subset_matrixZariskiClosure _ R.one_mem
  mul_mem' := by
    intro g h hg hh p hp
    obtain ⟨q, hq⟩ := eval_unit_mul_left g p
    rw [← hq]
    apply hh q
    intro r hr
    rw [hq]
    obtain ⟨s, hs⟩ := eval_unit_mul_right r p
    rw [← hs]
    apply hg s
    intro z hz
    rw [hs]
    exact hp _ (R.mul_mem hz hr)
  inv_mem' := by
    intro g hg p hp
    obtain ⟨n, q, hq⟩ := exists_eval_inv p
    have hqg := hg q fun r hr => by rw [← hq, hp _ (R.inv_mem hr), zero_mul]
    rw [← hq] at hqg
    exact (mul_eq_zero.mp hqg).resolve_right (pow_ne_zero _ (Matrix.isUnits_det_units g).ne_zero)

theorem isClosed_matrixZariskiClosure (R : Set (Matrix ι ι ℝ)ˣ) :
    IsClosed (matrixZariskiClosure R) := by
  let Vanishing := {p : MvPolynomial (ι × ι) ℝ //
    ∀ r ∈ R, eval (matrixEntries (r : Matrix ι ι ℝ)) p = 0}
  have h : matrixZariskiClosure R = ⋂ p : Vanishing,
      {g : (Matrix ι ι ℝ)ˣ | eval (matrixEntries (g : Matrix ι ι ℝ)) p.val = 0} := by
    ext g
    simp [matrixZariskiClosure, Vanishing]
  have hEntries : Continuous (fun g : (Matrix ι ι ℝ)ˣ => matrixEntries (g : Matrix ι ι ℝ)) := by
    apply continuous_pi
    intro ij
    have hv : Continuous (fun g : (Matrix ι ι ℝ)ˣ => (g : Matrix ι ι ℝ)) := Units.continuous_val
    exact hv.matrix_elem ij.1 ij.2
  rw [h]
  exact isClosed_iInter fun p => isClosed_eq (p.val.continuous_eval.comp hEntries) continuous_const

section Endomorphisms

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The algebraic closure of an endomorphism subgroup inside the general linear group. -/
noncomputable def relativeZariskiSubgroup (b : Module.Basis ι ℝ V)
    (R : Subgroup (Module.End ℝ V)ˣ) : Subgroup (Module.End ℝ V)ˣ :=
  (matrixZariskiSubgroup (R.map (matrixUnit b))).comap (matrixUnit b)

@[simp] theorem coe_relativeZariskiSubgroup (b : Module.Basis ι ℝ V)
    (R : Subgroup (Module.End ℝ V)ˣ) :
    (relativeZariskiSubgroup b R : Set (Module.End ℝ V)ˣ) = relativeZariskiClosure b R := rfl

/-- A linear readout of an endomorphism applied to a fixed vector is polynomial in its entries. -/
theorem exists_eval_end_apply (b : Module.Basis ι ℝ V) (x : V) (f : Module.Dual ℝ V) :
    ∃ p : MvPolynomial (ι × ι) ℝ, ∀ r : (Module.End ℝ V)ˣ,
      eval (matrixEntries (matrixUnit b r : Matrix ι ι ℝ)) p = f ((r : Module.End ℝ V) x) := by
  let e := LinearMap.toMatrixAlgEquiv b
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ := f.comp ((LinearMap.applyₗ (R := ℝ) x).comp e.symm.toLinearMap)
  obtain ⟨p, hp⟩ := exists_eval_linearFunctional L
  refine ⟨p, fun r => (hp _).trans ?_⟩
  change f ((e.symm (e (r : Module.End ℝ V))) x) = _
  rw [AlgEquiv.symm_apply_apply]

/-- Any subspace invariant under a family is invariant under its relative Zariski closure. -/
theorem mapsTo_submodule_of_mem_relativeZariskiClosure (b : Module.Basis ι ℝ V)
    {R : Set (Module.End ℝ V)ˣ} (W : Submodule ℝ V)
    (hR : ∀ r ∈ R, Set.MapsTo (r : Module.End ℝ V) W W)
    {g : (Module.End ℝ V)ˣ} (hg : g ∈ relativeZariskiClosure b R) :
    Set.MapsTo (g : Module.End ℝ V) W W := by
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero W).mp
  change W.mkQ ((g : Module.End ℝ V) x) = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro φ
  obtain ⟨q, hq⟩ := exists_eval_end_apply b x (φ.comp W.mkQ)
  change (φ.comp W.mkQ) ((g : Module.End ℝ V) x) = 0
  rw [← hq]
  apply hg q
  rintro _ ⟨r, hr, rfl⟩
  rw [hq, LinearMap.comp_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero W).mpr (hR r hr hx), map_zero]

/-- Membership of an orbit vector in a finite union of linear subspaces survives
relative Zariski closure. -/
theorem exists_mem_submodule_of_mem_relativeZariskiClosure {κ : Type*} [Fintype κ]
    (b : Module.Basis ι ℝ V) {R : Set (Module.End ℝ V)ˣ} (x : V) (W : κ → Submodule ℝ V)
    (hR : ∀ r ∈ R, ∃ i, (r : Module.End ℝ V) x ∈ W i)
    {g : (Module.End ℝ V)ˣ} (hg : g ∈ relativeZariskiClosure b R) :
    ∃ i, (g : Module.End ℝ V) x ∈ W i := by
  classical
  by_contra! hn
  have hφ (i : κ) : ∃ φ : Module.Dual ℝ (V ⧸ W i), φ ((W i).mkQ ((g : Module.End ℝ V) x)) ≠ 0 := by
    by_contra! h
    exact hn i ((Submodule.Quotient.mk_eq_zero (W i)).mp
      ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp h))
  choose φ hφ using hφ
  choose p hp using fun i : κ => exists_eval_end_apply b x ((φ i).comp (W i).mkQ)
  have hz : eval (matrixEntries (matrixUnit b g : Matrix ι ι ℝ)) (∏ i, p i) = 0 := by
    apply hg (∏ i, p i)
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨i, hi⟩ := hR r hr
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hp, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero (W i)).mpr hi, map_zero]
  rw [map_prod] at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  exact hφ i ((hp i g).symm ▸ hi)

end Endomorphisms

section Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem continuous_matrixUnit (b : Module.Basis ι ℝ V) :
    @Continuous (Module.End ℝ V)ˣ (Matrix ι ι ℝ)ˣ (endUnitTopology (V := V)) _ (matrixUnit b) := by
  let : TopologicalSpace (Module.End ℝ V)ˣ := endUnitTopology
  let E := (Module.End.toContinuousLinearMap (𝕜 := ℝ) V).symm.trans (LinearMap.toMatrixAlgEquiv b)
  have hE : Continuous E := E.toLinearMap.continuous_of_finiteDimensional
  have hEnd : @Continuous (Module.End ℝ V)ˣ (V →L[ℝ] V)ˣ (endUnitTopology (V := V)) _
      endUnitToContinuous := continuous_induced_dom
  have hcomp := (hE.units_map E.toMonoidHom).comp hEnd
  have heq : (Units.map E.toMonoidHom) ∘ endUnitToContinuous = matrixUnit b := by
    funext g
    apply Units.ext
    change LinearMap.toMatrixAlgEquiv b ((Module.End.toContinuousLinearMap (𝕜 := ℝ) V).symm
        ((Module.End.toContinuousLinearMap (𝕜 := ℝ) V) (g : Module.End ℝ V))) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  rwa [heq] at hcomp

theorem isClosed_relativeZariskiClosure (b : Module.Basis ι ℝ V)
    (R : Set (Module.End ℝ V)ˣ) :
    @IsClosed (Module.End ℝ V)ˣ (endUnitTopology (V := V)) (relativeZariskiClosure b R) := by
  let : TopologicalSpace (Module.End ℝ V)ˣ := endUnitTopology
  exact (isClosed_matrixZariskiClosure _).preimage (continuous_matrixUnit b)

end Topology

end FiniteMemory.Tools

namespace FiniteMemory.LinearModel

open FiniteMemory.Tools

variable {A V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [DecidableEq ι] {p : WordLaw A}

/-- The units of the closed word monoid lying in `G` (elements whose inverses also lie in
the monoid) are Zariski dense in `G`. -/
def DenseWordUnitsIn (L : LinearModel p V) (b : Module.Basis ι ℝ V)
    (G : Subgroup (Module.End ℝ V)ˣ) : Prop :=
  (G : Set (Module.End ℝ V)ˣ) ⊆ relativeZariskiClosure b (L.wordUnits ⊓ G : Subgroup _)

theorem denseWordUnitsIn_iff [Fintype κ] [DecidableEq κ] (L : LinearModel p V)
    (b : Module.Basis ι ℝ V) (b' : Module.Basis κ ℝ V) (G : Subgroup (Module.End ℝ V)ˣ) :
    L.DenseWordUnitsIn b G ↔ L.DenseWordUnitsIn b' G := by
  unfold DenseWordUnitsIn
  rw [relativeZariskiClosure_eq b b']

end FiniteMemory.LinearModel
