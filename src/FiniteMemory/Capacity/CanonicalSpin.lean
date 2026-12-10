/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Jordan.SpinFamilyGeometry
public import JordanProductTransport
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan

open AlbertSequential

variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def spinPairMul (x y : ℝ × W) : ℝ × W :=
  (x.1 * y.1 + inner ℝ x.2 y.2, x.1 • y.2 + y.1 • x.2)

def spinProductOnPair : UnitalJordanProduct (ℝ × W) where
  product := {
    toFun := fun x => {
      toFun := spinPairMul W x
      map_add' := fun y z => by
        apply Prod.ext <;> simp only [spinPairMul, Prod.fst_add, Prod.snd_add, inner_add_right, mul_add,
          smul_add, add_smul] <;> abel
      map_smul' := fun r y => by
        apply Prod.ext
        · simp only [spinPairMul, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, RingHom.id_apply,
            smul_eq_mul]
          ring
        · simp only [spinPairMul, Prod.smul_snd, Prod.smul_fst, RingHom.id_apply, smul_eq_mul, smul_add,
            smul_smul]
          module }
    map_add' := fun x y => by
      apply LinearMap.ext
      intro z
      apply Prod.ext <;> simp only [spinPairMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        Prod.fst_add, Prod.snd_add, inner_add_left, add_mul, smul_add, add_smul] <;> abel
    map_smul' := fun r x => by
      apply LinearMap.ext
      intro y
      apply Prod.ext
      · simp only [spinPairMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
          Prod.smul_snd, real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
        ring
      · simp only [spinPairMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_snd,
          Prod.smul_fst, RingHom.id_apply, smul_eq_mul, smul_add, smul_smul]
        module }
  unit := (1, 0)
  commutative x y := by
    change spinPairMul W x y = spinPairMul W y x
    apply Prod.ext
    · simp only [spinPairMul, real_inner_comm x.2 y.2, mul_comm x.1 y.1]
    · exact add_comm _ _
  unit_left x := by
    change spinPairMul W (1, 0) x = x
    simp [spinPairMul]
  jordan_identity x y := by
    change spinPairMul W (spinPairMul W x y) (spinPairMul W x x) = spinPairMul W x (spinPairMul W y (spinPairMul W x x))
    apply Prod.ext
    · simp only [spinPairMul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm y.2 x.2]
      ring
    · simp only [spinPairMul, smul_add, smul_smul, real_inner_smul_right, inner_add_right,
        real_inner_comm y.2 x.2]
      module

abbrev spinPairCoordinates : WithLp 2 (ℝ × W) ≃ₗ[ℝ] ℝ × W := WithLp.linearEquiv 2 ℝ _

variable [FiniteDimensional ℝ W]

/-- The canonical spin factor with the Hilbert product metric on the scalar and vector parts. -/
def canonicalSpinData : EuclideanJordanData (WithLp 2 (ℝ × W)) where
  product := (spinProductOnPair W).transportProduct (spinPairCoordinates W)
  associative_inner x y z := by
    simp only [WithLp.prod_inner_apply]
    change inner ℝ ((spinPairCoordinates W) (((spinProductOnPair W).transportProduct (spinPairCoordinates W)).product x y)).1
        ((spinPairCoordinates W) z).1 +
        inner ℝ ((spinPairCoordinates W) (((spinProductOnPair W).transportProduct (spinPairCoordinates W)).product x y)).2
          ((spinPairCoordinates W) z).2 =
      inner ℝ ((spinPairCoordinates W) x).1
        ((spinPairCoordinates W) (((spinProductOnPair W).transportProduct (spinPairCoordinates W)).product y z)).1 +
        inner ℝ ((spinPairCoordinates W) x).2
          ((spinPairCoordinates W) (((spinProductOnPair W).transportProduct (spinPairCoordinates W)).product y z)).2
    simp only [UnitalJordanProduct.transportProduct_apply]
    let a := spinPairCoordinates W x
    let b := spinPairCoordinates W y
    let c := spinPairCoordinates W z
    change inner ℝ (spinPairMul W a b).1 c.1 + inner ℝ (spinPairMul W a b).2 c.2 =
      inner ℝ a.1 (spinPairMul W b c).1 + inner ℝ a.2 (spinPairMul W b c).2
    simp only [spinPairMul, RCLike.inner_apply, RCLike.conj_to_real, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    ring

/-- The canonical spin coordinates have the literal product used by the sharp size theorem. -/
def canonicalSpinCoordinates : SpinFactorCoordinates (canonicalSpinData W).product W where
  coordinates := spinPairCoordinates W
  unit := (spinProductOnPair W).transportProduct_unit (spinPairCoordinates W)
  product := (spinProductOnPair W).transportProduct_apply (spinPairCoordinates W)

end FiniteMemory.Jordan
