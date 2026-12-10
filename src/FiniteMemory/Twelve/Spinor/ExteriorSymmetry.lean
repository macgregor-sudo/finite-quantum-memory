module

public import FiniteMemory.Twelve.Spinor.Exterior

/-!
Ten symmetries of the exterior model, `g = (e_i + f_i)(e_j + f_j)` for `i < j`, acting by signed
permutations on `Δ`, `Δ'` and `ℂ¹⁰`; with them every nonzero spinor is moved to one with nonzero
`∧⁰` coordinate. The coordinate formulas are explicit, and Lean checks each
identity.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Spinor

open FiniteMemory.Twelve Module

def swP01 (s : Spinor) : Spinor :=
  ![-s 1,
    s 0,
    s 5,
    s 6,
    s 7,
    -s 2,
    -s 3,
    -s 4,
    -s 15,
    s 14,
    -s 13,
    s 12,
    -s 11,
    s 10,
    -s 9,
    s 8]
def swQ01 (y : Spinor) : Spinor :=
  ![y 1,
    -y 0,
    -y 14,
    y 13,
    -y 12,
    -y 15,
    y 9,
    y 10,
    y 11,
    -y 6,
    -y 7,
    -y 8,
    y 4,
    -y 3,
    y 2,
    y 5]
def swL01 (n : SpinVec) : SpinVec :=
  ![-n 5,
    -n 6,
    n 2,
    n 3,
    n 4,
    -n 0,
    -n 1,
    n 7,
    n 8,
    n 9]

def swPL01 : Spinor →ₗ[ℂ] Spinor where
  toFun := swP01
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swP01] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swP01]

def swLL01 : SpinVec →ₗ[ℂ] SpinVec where
  toFun := swL01
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swL01] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swL01]

theorem swP01_sq (s : Spinor) : swP01 (swP01 s) = -s := by
  funext r; fin_cases r <;> simp [swP01]
theorem swQ01_sq (y : Spinor) : swQ01 (swQ01 y) = -y := by
  funext r; fin_cases r <;> simp [swQ01]
theorem swL01_inv : Function.Involutive swLL01 := fun n => by
  funext r; fin_cases r <;> simp [swLL01, swL01]
theorem sw01_inter (n : SpinVec) (s : Spinor) :
    swQ01 (xActF n s) = xActF (swL01 n) (swP01 s) := by
  funext r; fin_cases r <;> simp [swQ01, swL01, swP01, xActF] <;> ring
theorem sw01_theta (s : Spinor) : xTheta (swP01 s) = swL01 (xTheta s) := by
  funext r; fin_cases r <;> simp [swL01, swP01, xTheta, xBF] <;> ring

def sw01 : XSym where
  P := swPL01
  Pinj := fun a b h => by
    have h' : swP01 (swP01 a) = swP01 (swP01 b) := congrArg swP01 h
    rw [swP01_sq, swP01_sq] at h'; exact neg_injective h'
  Q := swQ01
  Qinj := fun a b h => by
    have h' : swQ01 (swQ01 a) = swQ01 (swQ01 b) := congrArg swQ01 h
    rw [swQ01_sq, swQ01_sq] at h'; exact neg_injective h'
  Q0 := by funext r; fin_cases r <;> simp [swQ01]
  L := LinearEquiv.ofInvolutive swLL01 swL01_inv
  inter := sw01_inter
  theta := sw01_theta

theorem sw01_P (s : Spinor) : sw01.P s = swP01 s := rfl

def swP02 (s : Spinor) : Spinor :=
  ![-s 2,
    -s 5,
    s 0,
    s 8,
    s 9,
    s 1,
    s 15,
    -s 14,
    -s 3,
    -s 4,
    s 12,
    s 13,
    -s 10,
    -s 11,
    s 7,
    -s 6]
def swQ02 (y : Spinor) : Spinor :=
  ![y 2,
    y 14,
    -y 0,
    -y 11,
    y 10,
    -y 9,
    -y 15,
    y 12,
    y 13,
    y 5,
    -y 4,
    y 3,
    -y 7,
    -y 8,
    -y 1,
    y 6]
def swL02 (n : SpinVec) : SpinVec :=
  ![-n 5,
    n 1,
    -n 7,
    n 3,
    n 4,
    -n 0,
    n 6,
    -n 2,
    n 8,
    n 9]

def swPL02 : Spinor →ₗ[ℂ] Spinor where
  toFun := swP02
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swP02] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swP02]

def swLL02 : SpinVec →ₗ[ℂ] SpinVec where
  toFun := swL02
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swL02] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swL02]

theorem swP02_sq (s : Spinor) : swP02 (swP02 s) = -s := by
  funext r; fin_cases r <;> simp [swP02]
theorem swQ02_sq (y : Spinor) : swQ02 (swQ02 y) = -y := by
  funext r; fin_cases r <;> simp [swQ02]
theorem swL02_inv : Function.Involutive swLL02 := fun n => by
  funext r; fin_cases r <;> simp [swLL02, swL02]
theorem sw02_inter (n : SpinVec) (s : Spinor) :
    swQ02 (xActF n s) = xActF (swL02 n) (swP02 s) := by
  funext r; fin_cases r <;> simp [swQ02, swL02, swP02, xActF] <;> ring
theorem sw02_theta (s : Spinor) : xTheta (swP02 s) = swL02 (xTheta s) := by
  funext r; fin_cases r <;> simp [swL02, swP02, xTheta, xBF] <;> ring

def sw02 : XSym where
  P := swPL02
  Pinj := fun a b h => by
    have h' : swP02 (swP02 a) = swP02 (swP02 b) := congrArg swP02 h
    rw [swP02_sq, swP02_sq] at h'; exact neg_injective h'
  Q := swQ02
  Qinj := fun a b h => by
    have h' : swQ02 (swQ02 a) = swQ02 (swQ02 b) := congrArg swQ02 h
    rw [swQ02_sq, swQ02_sq] at h'; exact neg_injective h'
  Q0 := by funext r; fin_cases r <;> simp [swQ02]
  L := LinearEquiv.ofInvolutive swLL02 swL02_inv
  inter := sw02_inter
  theta := sw02_theta

theorem sw02_P (s : Spinor) : sw02.P s = swP02 s := rfl

def swP03 (s : Spinor) : Spinor :=
  ![-s 3,
    -s 6,
    -s 8,
    s 0,
    s 10,
    -s 15,
    s 1,
    s 13,
    s 2,
    -s 12,
    -s 4,
    s 14,
    s 9,
    -s 7,
    -s 11,
    s 5]
def swQ03 (y : Spinor) : Spinor :=
  ![y 3,
    -y 13,
    y 11,
    -y 0,
    -y 9,
    -y 10,
    -y 12,
    -y 15,
    y 14,
    y 4,
    y 5,
    -y 2,
    y 6,
    y 1,
    -y 8,
    y 7]
def swL03 (n : SpinVec) : SpinVec :=
  ![-n 5,
    n 1,
    n 2,
    -n 8,
    n 4,
    -n 0,
    n 6,
    n 7,
    -n 3,
    n 9]

def swPL03 : Spinor →ₗ[ℂ] Spinor where
  toFun := swP03
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swP03] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swP03]

def swLL03 : SpinVec →ₗ[ℂ] SpinVec where
  toFun := swL03
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swL03] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swL03]

theorem swP03_sq (s : Spinor) : swP03 (swP03 s) = -s := by
  funext r; fin_cases r <;> simp [swP03]
theorem swQ03_sq (y : Spinor) : swQ03 (swQ03 y) = -y := by
  funext r; fin_cases r <;> simp [swQ03]
theorem swL03_inv : Function.Involutive swLL03 := fun n => by
  funext r; fin_cases r <;> simp [swLL03, swL03]
theorem sw03_inter (n : SpinVec) (s : Spinor) :
    swQ03 (xActF n s) = xActF (swL03 n) (swP03 s) := by
  funext r; fin_cases r <;> simp [swQ03, swL03, swP03, xActF] <;> ring
theorem sw03_theta (s : Spinor) : xTheta (swP03 s) = swL03 (xTheta s) := by
  funext r; fin_cases r <;> simp [swL03, swP03, xTheta, xBF] <;> ring

def sw03 : XSym where
  P := swPL03
  Pinj := fun a b h => by
    have h' : swP03 (swP03 a) = swP03 (swP03 b) := congrArg swP03 h
    rw [swP03_sq, swP03_sq] at h'; exact neg_injective h'
  Q := swQ03
  Qinj := fun a b h => by
    have h' : swQ03 (swQ03 a) = swQ03 (swQ03 b) := congrArg swQ03 h
    rw [swQ03_sq, swQ03_sq] at h'; exact neg_injective h'
  Q0 := by funext r; fin_cases r <;> simp [swQ03]
  L := LinearEquiv.ofInvolutive swLL03 swL03_inv
  inter := sw03_inter
  theta := sw03_theta

theorem sw03_P (s : Spinor) : sw03.P s = swP03 s := rfl

def swP04 (s : Spinor) : Spinor :=
  ![-s 4,
    -s 7,
    -s 9,
    -s 10,
    s 0,
    s 14,
    -s 13,
    s 1,
    s 12,
    s 2,
    s 3,
    s 15,
    -s 8,
    s 6,
    -s 5,
    -s 11]
def swQ04 (y : Spinor) : Spinor :=
  ![y 4,
    y 12,
    -y 10,
    y 9,
    -y 0,
    -y 11,
    -y 13,
    -y 14,
    -y 15,
    -y 3,
    y 2,
    y 5,
    -y 1,
    y 6,
    y 7,
    y 8]
def swL04 (n : SpinVec) : SpinVec :=
  ![-n 5,
    n 1,
    n 2,
    n 3,
    -n 9,
    -n 0,
    n 6,
    n 7,
    n 8,
    -n 4]

def swPL04 : Spinor →ₗ[ℂ] Spinor where
  toFun := swP04
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swP04] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swP04]

def swLL04 : SpinVec →ₗ[ℂ] SpinVec where
  toFun := swL04
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swL04] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swL04]

theorem swP04_sq (s : Spinor) : swP04 (swP04 s) = -s := by
  funext r; fin_cases r <;> simp [swP04]
theorem swQ04_sq (y : Spinor) : swQ04 (swQ04 y) = -y := by
  funext r; fin_cases r <;> simp [swQ04]
theorem swL04_inv : Function.Involutive swLL04 := fun n => by
  funext r; fin_cases r <;> simp [swLL04, swL04]
theorem sw04_inter (n : SpinVec) (s : Spinor) :
    swQ04 (xActF n s) = xActF (swL04 n) (swP04 s) := by
  funext r; fin_cases r <;> simp [swQ04, swL04, swP04, xActF] <;> ring
theorem sw04_theta (s : Spinor) : xTheta (swP04 s) = swL04 (xTheta s) := by
  funext r; fin_cases r <;> simp [swL04, swP04, xTheta, xBF] <;> ring

def sw04 : XSym where
  P := swPL04
  Pinj := fun a b h => by
    have h' : swP04 (swP04 a) = swP04 (swP04 b) := congrArg swP04 h
    rw [swP04_sq, swP04_sq] at h'; exact neg_injective h'
  Q := swQ04
  Qinj := fun a b h => by
    have h' : swQ04 (swQ04 a) = swQ04 (swQ04 b) := congrArg swQ04 h
    rw [swQ04_sq, swQ04_sq] at h'; exact neg_injective h'
  Q0 := by funext r; fin_cases r <;> simp [swQ04]
  L := LinearEquiv.ofInvolutive swLL04 swL04_inv
  inter := sw04_inter
  theta := sw04_theta

theorem sw04_P (s : Spinor) : sw04.P s = swP04 s := rfl

def swP12 (s : Spinor) : Spinor :=
  ![-s 5,
    s 2,
    -s 1,
    -s 15,
    s 14,
    s 0,
    s 8,
    s 9,
    -s 6,
    -s 7,
    -s 11,
    s 10,
    s 13,
    -s 12,
    -s 4,
    s 3]
def swQ12 (y : Spinor) : Spinor :=
  ![-y 14,
    y 2,
    -y 1,
    y 8,
    -y 7,
    y 6,
    -y 5,
    y 4,
    -y 3,
    -y 15,
    y 12,
    y 13,
    -y 10,
    -y 11,
    y 0,
    y 9]
def swL12 (n : SpinVec) : SpinVec :=
  ![n 0,
    -n 6,
    -n 7,
    n 3,
    n 4,
    n 5,
    -n 1,
    -n 2,
    n 8,
    n 9]

def swPL12 : Spinor →ₗ[ℂ] Spinor where
  toFun := swP12
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swP12] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swP12]

def swLL12 : SpinVec →ₗ[ℂ] SpinVec where
  toFun := swL12
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swL12] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swL12]

theorem swP12_sq (s : Spinor) : swP12 (swP12 s) = -s := by
  funext r; fin_cases r <;> simp [swP12]
theorem swQ12_sq (y : Spinor) : swQ12 (swQ12 y) = -y := by
  funext r; fin_cases r <;> simp [swQ12]
theorem swL12_inv : Function.Involutive swLL12 := fun n => by
  funext r; fin_cases r <;> simp [swLL12, swL12]
theorem sw12_inter (n : SpinVec) (s : Spinor) :
    swQ12 (xActF n s) = xActF (swL12 n) (swP12 s) := by
  funext r; fin_cases r <;> simp [swQ12, swL12, swP12, xActF] <;> ring
theorem sw12_theta (s : Spinor) : xTheta (swP12 s) = swL12 (xTheta s) := by
  funext r; fin_cases r <;> simp [swL12, swP12, xTheta, xBF] <;> ring

def sw12 : XSym where
  P := swPL12
  Pinj := fun a b h => by
    have h' : swP12 (swP12 a) = swP12 (swP12 b) := congrArg swP12 h
    rw [swP12_sq, swP12_sq] at h'; exact neg_injective h'
  Q := swQ12
  Qinj := fun a b h => by
    have h' : swQ12 (swQ12 a) = swQ12 (swQ12 b) := congrArg swQ12 h
    rw [swQ12_sq, swQ12_sq] at h'; exact neg_injective h'
  Q0 := by funext r; fin_cases r <;> simp [swQ12]
  L := LinearEquiv.ofInvolutive swLL12 swL12_inv
  inter := sw12_inter
  theta := sw12_theta

theorem sw12_P (s : Spinor) : sw12.P s = swP12 s := rfl

def swP13 (s : Spinor) : Spinor :=
  ![-s 6,
    s 3,
    s 15,
    -s 1,
    -s 13,
    -s 8,
    s 0,
    s 10,
    s 5,
    s 11,
    -s 7,
    -s 9,
    s 14,
    s 4,
    -s 12,
    -s 2]
def swQ13 (y : Spinor) : Spinor :=
  ![y 13,
    y 3,
    -y 8,
    -y 1,
    y 6,
    y 7,
    -y 4,
    -y 5,
    y 2,
    -y 12,
    -y 15,
    y 14,
    y 9,
    -y 0,
    -y 11,
    y 10]
def swL13 (n : SpinVec) : SpinVec :=
  ![n 0,
    -n 6,
    n 2,
    -n 8,
    n 4,
    n 5,
    -n 1,
    n 7,
    -n 3,
    n 9]

def swPL13 : Spinor →ₗ[ℂ] Spinor where
  toFun := swP13
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swP13] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swP13]

def swLL13 : SpinVec →ₗ[ℂ] SpinVec where
  toFun := swL13
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swL13] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swL13]

theorem swP13_sq (s : Spinor) : swP13 (swP13 s) = -s := by
  funext r; fin_cases r <;> simp [swP13]
theorem swQ13_sq (y : Spinor) : swQ13 (swQ13 y) = -y := by
  funext r; fin_cases r <;> simp [swQ13]
theorem swL13_inv : Function.Involutive swLL13 := fun n => by
  funext r; fin_cases r <;> simp [swLL13, swL13]
theorem sw13_inter (n : SpinVec) (s : Spinor) :
    swQ13 (xActF n s) = xActF (swL13 n) (swP13 s) := by
  funext r; fin_cases r <;> simp [swQ13, swL13, swP13, xActF] <;> ring
theorem sw13_theta (s : Spinor) : xTheta (swP13 s) = swL13 (xTheta s) := by
  funext r; fin_cases r <;> simp [swL13, swP13, xTheta, xBF] <;> ring

def sw13 : XSym where
  P := swPL13
  Pinj := fun a b h => by
    have h' : swP13 (swP13 a) = swP13 (swP13 b) := congrArg swP13 h
    rw [swP13_sq, swP13_sq] at h'; exact neg_injective h'
  Q := swQ13
  Qinj := fun a b h => by
    have h' : swQ13 (swQ13 a) = swQ13 (swQ13 b) := congrArg swQ13 h
    rw [swQ13_sq, swQ13_sq] at h'; exact neg_injective h'
  Q0 := by funext r; fin_cases r <;> simp [swQ13]
  L := LinearEquiv.ofInvolutive swLL13 swL13_inv
  inter := sw13_inter
  theta := sw13_theta

theorem sw13_P (s : Spinor) : sw13.P s = swP13 s := rfl

def swP14 (s : Spinor) : Spinor :=
  ![-s 7,
    s 4,
    -s 14,
    s 13,
    -s 1,
    -s 9,
    -s 10,
    s 0,
    -s 11,
    s 5,
    s 6,
    s 8,
    s 15,
    -s 3,
    s 2,
    -s 12]
def swQ14 (y : Spinor) : Spinor :=
  ![-y 12,
    y 4,
    y 7,
    -y 6,
    -y 1,
    y 8,
    y 3,
    -y 2,
    -y 5,
    -y 13,
    -y 14,
    -y 15,
    y 0,
    y 9,
    y 10,
    y 11]
def swL14 (n : SpinVec) : SpinVec :=
  ![n 0,
    -n 6,
    n 2,
    n 3,
    -n 9,
    n 5,
    -n 1,
    n 7,
    n 8,
    -n 4]

def swPL14 : Spinor →ₗ[ℂ] Spinor where
  toFun := swP14
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swP14] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swP14]

def swLL14 : SpinVec →ₗ[ℂ] SpinVec where
  toFun := swL14
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swL14] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swL14]

theorem swP14_sq (s : Spinor) : swP14 (swP14 s) = -s := by
  funext r; fin_cases r <;> simp [swP14]
theorem swQ14_sq (y : Spinor) : swQ14 (swQ14 y) = -y := by
  funext r; fin_cases r <;> simp [swQ14]
theorem swL14_inv : Function.Involutive swLL14 := fun n => by
  funext r; fin_cases r <;> simp [swLL14, swL14]
theorem sw14_inter (n : SpinVec) (s : Spinor) :
    swQ14 (xActF n s) = xActF (swL14 n) (swP14 s) := by
  funext r; fin_cases r <;> simp [swQ14, swL14, swP14, xActF] <;> ring
theorem sw14_theta (s : Spinor) : xTheta (swP14 s) = swL14 (xTheta s) := by
  funext r; fin_cases r <;> simp [swL14, swP14, xTheta, xBF] <;> ring

def sw14 : XSym where
  P := swPL14
  Pinj := fun a b h => by
    have h' : swP14 (swP14 a) = swP14 (swP14 b) := congrArg swP14 h
    rw [swP14_sq, swP14_sq] at h'; exact neg_injective h'
  Q := swQ14
  Qinj := fun a b h => by
    have h' : swQ14 (swQ14 a) = swQ14 (swQ14 b) := congrArg swQ14 h
    rw [swQ14_sq, swQ14_sq] at h'; exact neg_injective h'
  Q0 := by funext r; fin_cases r <;> simp [swQ14]
  L := LinearEquiv.ofInvolutive swLL14 swL14_inv
  inter := sw14_inter
  theta := sw14_theta

theorem sw14_P (s : Spinor) : sw14.P s = swP14 s := rfl

def swP23 (s : Spinor) : Spinor :=
  ![-s 8,
    -s 15,
    s 3,
    -s 2,
    s 12,
    s 6,
    -s 5,
    -s 11,
    s 0,
    s 10,
    -s 9,
    s 7,
    -s 4,
    s 14,
    -s 13,
    s 1]
def swQ23 (y : Spinor) : Spinor :=
  ![-y 11,
    y 8,
    y 3,
    -y 2,
    -y 5,
    y 4,
    y 7,
    -y 6,
    -y 1,
    y 10,
    -y 9,
    y 0,
    -y 15,
    y 14,
    -y 13,
    y 12]
def swL23 (n : SpinVec) : SpinVec :=
  ![n 0,
    n 1,
    -n 7,
    -n 8,
    n 4,
    n 5,
    n 6,
    -n 2,
    -n 3,
    n 9]

def swPL23 : Spinor →ₗ[ℂ] Spinor where
  toFun := swP23
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swP23] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swP23]

def swLL23 : SpinVec →ₗ[ℂ] SpinVec where
  toFun := swL23
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swL23] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swL23]

theorem swP23_sq (s : Spinor) : swP23 (swP23 s) = -s := by
  funext r; fin_cases r <;> simp [swP23]
theorem swQ23_sq (y : Spinor) : swQ23 (swQ23 y) = -y := by
  funext r; fin_cases r <;> simp [swQ23]
theorem swL23_inv : Function.Involutive swLL23 := fun n => by
  funext r; fin_cases r <;> simp [swLL23, swL23]
theorem sw23_inter (n : SpinVec) (s : Spinor) :
    swQ23 (xActF n s) = xActF (swL23 n) (swP23 s) := by
  funext r; fin_cases r <;> simp [swQ23, swL23, swP23, xActF] <;> ring
theorem sw23_theta (s : Spinor) : xTheta (swP23 s) = swL23 (xTheta s) := by
  funext r; fin_cases r <;> simp [swL23, swP23, xTheta, xBF] <;> ring

def sw23 : XSym where
  P := swPL23
  Pinj := fun a b h => by
    have h' : swP23 (swP23 a) = swP23 (swP23 b) := congrArg swP23 h
    rw [swP23_sq, swP23_sq] at h'; exact neg_injective h'
  Q := swQ23
  Qinj := fun a b h => by
    have h' : swQ23 (swQ23 a) = swQ23 (swQ23 b) := congrArg swQ23 h
    rw [swQ23_sq, swQ23_sq] at h'; exact neg_injective h'
  Q0 := by funext r; fin_cases r <;> simp [swQ23]
  L := LinearEquiv.ofInvolutive swLL23 swL23_inv
  inter := sw23_inter
  theta := sw23_theta

theorem sw23_P (s : Spinor) : sw23.P s = swP23 s := rfl

def swP24 (s : Spinor) : Spinor :=
  ![-s 9,
    s 14,
    s 4,
    -s 12,
    -s 2,
    s 7,
    s 11,
    -s 5,
    -s 10,
    s 0,
    s 8,
    -s 6,
    s 3,
    s 15,
    -s 1,
    -s 13]
def swQ24 (y : Spinor) : Spinor :=
  ![y 10,
    -y 7,
    y 4,
    y 5,
    -y 2,
    -y 3,
    y 8,
    y 1,
    -y 6,
    y 11,
    -y 0,
    -y 9,
    -y 14,
    -y 15,
    y 12,
    y 13]
def swL24 (n : SpinVec) : SpinVec :=
  ![n 0,
    n 1,
    -n 7,
    n 3,
    -n 9,
    n 5,
    n 6,
    -n 2,
    n 8,
    -n 4]

def swPL24 : Spinor →ₗ[ℂ] Spinor where
  toFun := swP24
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swP24] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swP24]

def swLL24 : SpinVec →ₗ[ℂ] SpinVec where
  toFun := swL24
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swL24] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swL24]

theorem swP24_sq (s : Spinor) : swP24 (swP24 s) = -s := by
  funext r; fin_cases r <;> simp [swP24]
theorem swQ24_sq (y : Spinor) : swQ24 (swQ24 y) = -y := by
  funext r; fin_cases r <;> simp [swQ24]
theorem swL24_inv : Function.Involutive swLL24 := fun n => by
  funext r; fin_cases r <;> simp [swLL24, swL24]
theorem sw24_inter (n : SpinVec) (s : Spinor) :
    swQ24 (xActF n s) = xActF (swL24 n) (swP24 s) := by
  funext r; fin_cases r <;> simp [swQ24, swL24, swP24, xActF] <;> ring
theorem sw24_theta (s : Spinor) : xTheta (swP24 s) = swL24 (xTheta s) := by
  funext r; fin_cases r <;> simp [swL24, swP24, xTheta, xBF] <;> ring

def sw24 : XSym where
  P := swPL24
  Pinj := fun a b h => by
    have h' : swP24 (swP24 a) = swP24 (swP24 b) := congrArg swP24 h
    rw [swP24_sq, swP24_sq] at h'; exact neg_injective h'
  Q := swQ24
  Qinj := fun a b h => by
    have h' : swQ24 (swQ24 a) = swQ24 (swQ24 b) := congrArg swQ24 h
    rw [swQ24_sq, swQ24_sq] at h'; exact neg_injective h'
  Q0 := by funext r; fin_cases r <;> simp [swQ24]
  L := LinearEquiv.ofInvolutive swLL24 swL24_inv
  inter := sw24_inter
  theta := sw24_theta

theorem sw24_P (s : Spinor) : sw24.P s = swP24 s := rfl

def swP34 (s : Spinor) : Spinor :=
  ![-s 10,
    -s 13,
    s 12,
    s 4,
    -s 3,
    -s 11,
    s 7,
    -s 6,
    s 9,
    -s 8,
    s 0,
    s 5,
    -s 2,
    s 1,
    s 15,
    -s 14]
def swQ34 (y : Spinor) : Spinor :=
  ![-y 9,
    y 6,
    -y 5,
    y 4,
    -y 3,
    y 2,
    -y 1,
    y 8,
    -y 7,
    y 0,
    y 11,
    -y 10,
    y 13,
    -y 12,
    -y 15,
    y 14]
def swL34 (n : SpinVec) : SpinVec :=
  ![n 0,
    n 1,
    n 2,
    -n 8,
    -n 9,
    n 5,
    n 6,
    n 7,
    -n 3,
    -n 4]

def swPL34 : Spinor →ₗ[ℂ] Spinor where
  toFun := swP34
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swP34] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swP34]

def swLL34 : SpinVec →ₗ[ℂ] SpinVec where
  toFun := swL34
  map_add' := fun a b => by funext r; fin_cases r <;> simp [swL34] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [swL34]

theorem swP34_sq (s : Spinor) : swP34 (swP34 s) = -s := by
  funext r; fin_cases r <;> simp [swP34]
theorem swQ34_sq (y : Spinor) : swQ34 (swQ34 y) = -y := by
  funext r; fin_cases r <;> simp [swQ34]
theorem swL34_inv : Function.Involutive swLL34 := fun n => by
  funext r; fin_cases r <;> simp [swLL34, swL34]
theorem sw34_inter (n : SpinVec) (s : Spinor) :
    swQ34 (xActF n s) = xActF (swL34 n) (swP34 s) := by
  funext r; fin_cases r <;> simp [swQ34, swL34, swP34, xActF] <;> ring
theorem sw34_theta (s : Spinor) : xTheta (swP34 s) = swL34 (xTheta s) := by
  funext r; fin_cases r <;> simp [swL34, swP34, xTheta, xBF] <;> ring

def sw34 : XSym where
  P := swPL34
  Pinj := fun a b h => by
    have h' : swP34 (swP34 a) = swP34 (swP34 b) := congrArg swP34 h
    rw [swP34_sq, swP34_sq] at h'; exact neg_injective h'
  Q := swQ34
  Qinj := fun a b h => by
    have h' : swQ34 (swQ34 a) = swQ34 (swQ34 b) := congrArg swQ34 h
    rw [swQ34_sq, swQ34_sq] at h'; exact neg_injective h'
  Q0 := by funext r; fin_cases r <;> simp [swQ34]
  L := LinearEquiv.ofInvolutive swLL34 swL34_inv
  inter := sw34_inter
  theta := sw34_theta

theorem sw34_P (s : Spinor) : sw34.P s = swP34 s := rfl

theorem exists_sym {s : Spinor} (hs : s ≠ 0) : ∃ g : XSym, g.P s 0 ≠ 0 := by
  obtain ⟨c, hc⟩ : ∃ c, s c ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hs (funext hcon)
  fin_cases c
  · exact ⟨XSym.id, hc⟩
  · exact ⟨sw01, by simpa [sw01_P, swP01] using hc⟩
  · exact ⟨sw02, by simpa [sw02_P, swP02] using hc⟩
  · exact ⟨sw03, by simpa [sw03_P, swP03] using hc⟩
  · exact ⟨sw04, by simpa [sw04_P, swP04] using hc⟩
  · exact ⟨sw12, by simpa [sw12_P, swP12] using hc⟩
  · exact ⟨sw13, by simpa [sw13_P, swP13] using hc⟩
  · exact ⟨sw14, by simpa [sw14_P, swP14] using hc⟩
  · exact ⟨sw23, by simpa [sw23_P, swP23] using hc⟩
  · exact ⟨sw24, by simpa [sw24_P, swP24] using hc⟩
  · exact ⟨sw34, by simpa [sw34_P, swP34] using hc⟩
  · exact ⟨sw12.comp sw34, by simpa [XSym.comp_P, sw12_P, sw34_P, swP12, swP34] using hc⟩
  · exact ⟨sw02.comp sw34, by simpa [XSym.comp_P, sw02_P, sw34_P, swP02, swP34] using hc⟩
  · exact ⟨sw01.comp sw34, by simpa [XSym.comp_P, sw01_P, sw34_P, swP01, swP34] using hc⟩
  · exact ⟨sw01.comp sw24, by simpa [XSym.comp_P, sw01_P, sw24_P, swP01, swP24] using hc⟩
  · exact ⟨sw01.comp sw23, by simpa [XSym.comp_P, sw01_P, sw23_P, swP01, swP23] using hc⟩

/-- Facts (i)–(ii) core in the exterior model: for `s ≠ 0`, `θ(s) = 0` forces a five-dimensional
annihilator, and an annihilator of dimension at least two forces `θ(s) = 0`. -/
theorem core_of_ne_zero {s : Spinor} (hs : s ≠ 0) : CoreProp s := by
  obtain ⟨g, hg⟩ := exists_sym hs
  exact g.core (chart_core hg)

end FiniteMemory.Twelve.Spinor
