module

public import FiniteMemory.Lift.Diagonal
public import FiniteMemory.Jordan.Native
public import Glennie.Native.Triality
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The frame-fixing triality action and the oriented plane used by the lift. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Jordan
open scoped Matrix BigOperators

/-- Orthogonal related triples whose action on the first upper off-diagonal entry rotates
the plane spanned by one and the distinguished octonion I. -/
structure PlaneTriality where
  related : Glennie.OctRelatedTriple
  realPart : ℝ
  imagPart : ℝ
  unit_norm : realPart ^ 2 + imagPart ^ 2 = 1
  map_one : related.A octOne = realPart • octOne + imagPart • octI
  map_i : related.A octI = -imagPart • octOne + realPart • octI

namespace PlaneTriality

def slot12 (g : PlaneTriality) : Octonion ≃ₗ[ℝ] Octonion := g.related.A
def slot23 (g : PlaneTriality) : Octonion ≃ₗ[ℝ] Octonion := g.related.B
def slot13 (g : PlaneTriality) : Octonion ≃ₗ[ℝ] Octonion := g.related.C

theorem slot12_one (g : PlaneTriality) :
    g.slot12 octOne = g.realPart • octOne + g.imagPart • octI := g.map_one

theorem slot12_i (g : PlaneTriality) :
    g.slot12 octI = -g.imagPart • octOne + g.realPart • octI := g.map_i

theorem slot12_dot (g : PlaneTriality) (x y : Octonion) :
    octDot (g.slot12 x) (g.slot12 y) = octDot x y := g.related.dot_A x y

theorem slot13_dot (g : PlaneTriality) (x y : Octonion) :
    octDot (g.slot13 x) (g.slot13 y) = octDot x y := g.related.dot_C x y

theorem normSq_transport (x : Octonion) : octNormSq x = Glennie.octNormSq x := by
  rw [octNormSq_eq_coords]
  simp [Glennie.octNormSq,Quaternion.normSq_def']
  ring

theorem slot13_norm (g : PlaneTriality) (x : Octonion) :
    octNormSq (g.slot13 x) = octNormSq x := by
  rw [normSq_transport,normSq_transport]
  exact g.related.norm_C x

theorem slot23_norm (g : PlaneTriality) (x : Octonion) :
    octNormSq (g.slot23 x) = octNormSq x := by
  rw [normSq_transport,normSq_transport]
  exact g.related.norm_B x

theorem slot_product (g : PlaneTriality) (x y : Octonion) :
    octonionMul (g.slot12 x) (g.slot23 y) = g.slot13 (octonionMul x y) :=
  g.related.product x y

/-- First apply h and then g in each upper off-diagonal entry. -/
def comp (g h : PlaneTriality) : PlaneTriality where
  related := g.related.comp h.related
  realPart := g.realPart * h.realPart - g.imagPart * h.imagPart
  imagPart := g.realPart * h.imagPart + g.imagPart * h.realPart
  unit_norm := by
    calc
      _ = (g.realPart^2 + g.imagPart^2) * (h.realPart^2 + h.imagPart^2) := by ring
      _ = 1 := by rw [g.unit_norm,h.unit_norm,mul_one]
  map_one := by
    change g.slot12 (h.slot12 octOne) = _
    rw [h.slot12_one,map_add,map_smul,map_smul,g.slot12_one,g.slot12_i,
      smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    module
  map_i := by
    change g.slot12 (h.slot12 octI) = _
    rw [h.slot12_i,map_add,map_smul,map_smul,g.slot12_one,g.slot12_i,
      smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    module

@[simp] theorem comp_slot12 (g h : PlaneTriality) (u : Octonion) :
    (g.comp h).slot12 u = g.slot12 (h.slot12 u) := rfl

@[simp] theorem comp_slot13 (g h : PlaneTriality) (u : Octonion) :
    (g.comp h).slot13 u = g.slot13 (h.slot13 u) := rfl

@[simp] theorem comp_slot23 (g h : PlaneTriality) (u : Octonion) :
    (g.comp h).slot23 u = g.slot23 (h.slot23 u) := rfl

end PlaneTriality

/-- This is the related-triple automorphism of the `albert-sequential-measurements`
dependency, on the same three upper off-diagonal entries as the rank-one elements `xx*` with the
last coordinate of `x` real (real pivot). -/
def planeTrialityNative (g : PlaneTriality) : NativeAlbertAutomorphism where
  linearEquiv := Native.coordinateEquiv.trans (g.related.albertEquiv.trans Native.coordinateEquiv.symm)
  preserves_product x y := by
    apply Native.coordinateEquiv.injective
    change Native.coordinateEquiv (Native.coordinateEquiv.symm
      (g.related.albertEquiv (Native.coordinateEquiv (jordanMul x y)))) =
      Native.coordinateEquiv (jordanMul _ _)
    rw [Native.coordinateEquiv.apply_symm_apply, recoveredCoordinateEquiv_jordanMul,
      g.related.albertEquiv_jordan, recoveredCoordinateEquiv_jordanMul]
    simp
  preserves_unit := by
    apply Native.coordinateEquiv.injective
    change Native.coordinateEquiv (Native.coordinateEquiv.symm
      (g.related.albertEquiv (Native.coordinateEquiv albertUnit))) = Native.coordinateEquiv albertUnit
    rw [Native.coordinateEquiv.apply_symm_apply, recoveredCoordinateEquiv_unit]
    apply Glennie.Albert.ext <;> simp [Glennie.OctRelatedTriple.albertEquiv]
  preserves_trace x := by
    rw [← recoveredCoordinateEquiv_trace, ← recoveredCoordinateEquiv_trace x]
    change Glennie.trace (Native.coordinateEquiv (Native.coordinateEquiv.symm
      (g.related.albertEquiv (Native.coordinateEquiv x)))) = _
    rw [Native.coordinateEquiv.apply_symm_apply]
    rfl

theorem planeTrialityNative_fixes_frame (g : PlaneTriality) (i : Fin 3) :
    (planeTrialityNative g).linearEquiv (diagAtom i) = diagAtom i := by
  apply Native.coordinateEquiv.injective
  change Native.coordinateEquiv (Native.coordinateEquiv.symm
      (g.related.albertEquiv (Native.coordinateEquiv (diagAtom i)))) =
    Native.coordinateEquiv (diagAtom i)
  rw [Native.coordinateEquiv.apply_symm_apply]
  have hr : Native.coordinateEquiv (diagAtom i) =
      ⟨(if 0 = i then 1 else 0), (if 1 = i then 1 else 0), (if 2 = i then 1 else 0), 0, 0, 0⟩ := rfl
  rw [hr]
  apply Glennie.Albert.ext <;> simp [Glennie.OctRelatedTriple.albertEquiv]

@[local simp] private theorem oct_neg_fst (x : Octonion) : (-x).1 = -x.1 := rfl
@[local simp] private theorem oct_neg_snd (x : Octonion) : (-x).2 = -x.2 := rfl

private theorem oct_smul_fst (r : ℝ) (x : Octonion) : (r • x).1 = r • x.1 := rfl
private theorem oct_smul_snd (r : ℝ) (x : Octonion) : (r • x).2 = r • x.2 := rfl
private theorem oct_add_fst (x y : Octonion) : (x + y).1 = x.1 + y.1 := rfl
private theorem oct_add_snd (x y : Octonion) : (x + y).2 = x.2 + y.2 := rfl

def rowCCoordinates : Octonion ≃ₗ[ℝ] (Fin 4 → ℂ) where
  toFun := rowC
  invFun z := (⟨(z 0).re,(z 0).im,(z 1).re,(z 1).im⟩,
    ⟨(z 2).re,(z 2).im,(z 3).re,-(z 3).im⟩)
  left_inv x := by
    apply Prod.ext <;> apply Quaternion.ext <;> simp [rowC]
  right_inv z := by
    funext k
    fin_cases k <;> apply Complex.ext <;> simp [rowC]
  map_add' x y := funext (rowC_add x y)
  map_smul' r x := by
    funext k
    exact (rowC_smul r x k).trans Complex.real_smul.symm

theorem rowC_mul_octI (x : Octonion) :
    rowC (octonionMul octI x) = Complex.I • rowC x := by
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [rowC, octonionMul, octI, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im]

private theorem octI_sq : octonionMul octI octI = octonionScalar (-1) := by
  exact Glennie.octMul_pure_unit_self octI rfl (by
    norm_num [Glennie.octNormSq, octI, Quaternion.normSq_def'])

private theorem octI_left_twice (x : Octonion) :
    octonionMul octI (octonionMul octI x) = -x := by
  have h : octonionMul (octonionMul octI octI) x =
      octonionMul octI (octonionMul octI x) := (Glennie.octMul_left_alternative _ _).symm
  rw [← h,octI_sq,octonionMul_scalar_left,neg_one_smul]

private theorem octI_plane_action (a b : ℝ) (y : Octonion) :
    octonionMul ((-b) • octOne + a • octI) y =
      octonionMul octI (octonionMul (a • octOne + b • octI) y) := by
  rw [octonionMul_add_left, octonionMul_smul_left, octonionMul_smul_left,
    octonionMul_add_left, octonionMul_smul_left, octonionMul_smul_left,
    octonionMul_add_right, octonionMul_smul_right, octonionMul_smul_right,
    octonionMul_one_left, octI_left_twice]
  simp [neg_smul, smul_neg, add_comm]

theorem planeTriality_C_commutes_octI (g : PlaneTriality) (x : Octonion) :
    g.related.C (octonionMul octI x) = octonionMul octI (g.related.C x) := by
  have h := g.related.product octI x
  have k := g.related.product octOne x
  change octonionMul (g.related.A octI) (g.related.B x) =
    g.related.C (octonionMul octI x) at h
  change octonionMul (g.related.A octOne) (g.related.B x) =
    g.related.C (octonionMul octOne x) at k
  rw [octonionMul_one_left] at k
  rw [← h, ← k, g.map_one, g.map_i]
  exact octI_plane_action g.realPart g.imagPart (g.related.B x)

theorem PlaneTriality.slot13_commutes_i (g : PlaneTriality) (x : Octonion) :
    g.slot13 (octonionMul octI x) = octonionMul octI (g.slot13 x) :=
  planeTriality_C_commutes_octI g x

def complexRowTransformReal (g : PlaneTriality) :
    (Fin 4 → ℂ) →ₗ[ℝ] (Fin 4 → ℂ) :=
  (rowCCoordinates.symm.trans (g.related.C.trans rowCCoordinates)).toLinearMap

private theorem complexRowTransformReal_I (g : PlaneTriality) (z : Fin 4 → ℂ) :
    complexRowTransformReal g (Complex.I • z) = Complex.I • complexRowTransformReal g z := by
  obtain ⟨x,rfl⟩ := rowCCoordinates.surjective z
  change complexRowTransformReal g (Complex.I • rowC x) = _
  rw [← rowC_mul_octI]
  change rowC (g.related.C (rowCCoordinates.symm (rowCCoordinates (octonionMul octI x)))) =
    Complex.I • rowC (g.related.C (rowCCoordinates.symm (rowCCoordinates x)))
  simp only [LinearEquiv.symm_apply_apply, planeTriality_C_commutes_octI]
  exact rowC_mul_octI (g.related.C x)

/-- The orthogonal action on the upper off-diagonal entry (1,3) descends to complex linear row
coordinates. -/
def complexRowTransform (g : PlaneTriality) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun := complexRowTransformReal g
  map_add' := (complexRowTransformReal g).map_add
  map_smul' z x := by
    let S := complexRowTransformReal g
    change S (z • x) = z • S x
    have hreal (r : ℝ) (u : Fin 4 → ℂ) :
        S ((r : ℂ) • u) = (r : ℂ) • S u := S.map_smul r u
    rw [← Complex.re_add_im z, add_smul, mul_smul, S.map_add, hreal, hreal,
      complexRowTransformReal_I, add_smul, mul_smul]

theorem complexRowTransform_rowC (g : PlaneTriality) (x : Octonion) :
    complexRowTransform g (rowC x) = rowC (g.related.C x) := by
  change rowCCoordinates (g.related.C (rowCCoordinates.symm (rowCCoordinates x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end FiniteMemory.Lift
