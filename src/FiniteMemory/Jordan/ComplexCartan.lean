module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.Complex.Conjugation

/-! Complexifying a real abelian Cartan preserves its Cartan property. -/

@[expose] public section
noncomputable section

open TauCeti Module
open scoped TensorProduct

namespace FiniteMemory.Jordan

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

local notation "LC" => ℂ ⊗[ℝ] L

def complexifyLieEquiv {L' : Type*} [LieRing L'] [LieAlgebra ℝ L'] (e : L ≃ₗ⁅ℝ⁆ L') :
    (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L') := by
  let l := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) e.toLinearEquiv
  let f := LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) e.toLieHom
  have h (x : LC) : l x = f x := by
    induction x with
    | tmul c x => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  refine { l with map_lie' := ?_ }
  intro X Y
  change l ⁅X, Y⁆ = ⁅l X, l Y⁆
  rw [h, h, h, LieHom.map_lie]

theorem complex_realPart_lie (X Y : LC) :
    realPart L ⁅X, Y⁆ = ⁅realPart L X, realPart L Y⁆ - ⁅imaginaryPart L X, imaginaryPart L Y⁆ := by
  obtain ⟨a, b, rfl⟩ := exists_one_tmul_add_I_tmul X
  obtain ⟨c, d, rfl⟩ := exists_one_tmul_add_I_tmul Y
  simp [add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul, Complex.I_mul_I, sub_eq_add_neg]

theorem complex_imaginaryPart_lie (X Y : LC) :
    imaginaryPart L ⁅X, Y⁆ = ⁅realPart L X, imaginaryPart L Y⁆ + ⁅imaginaryPart L X, realPart L Y⁆ := by
  obtain ⟨a, b, rfl⟩ := exists_one_tmul_add_I_tmul X
  obtain ⟨c, d, rfl⟩ := exists_one_tmul_add_I_tmul Y
  simp [add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul, Complex.I_mul_I]

def complexifySubalgebra (H : LieSubalgebra ℝ L) : LieSubalgebra ℂ LC where
  carrier := {X | realPart L X ∈ H ∧ imaginaryPart L X ∈ H}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change realPart L (X + Y) ∈ H ∧ imaginaryPart L (X + Y) ∈ H
    rw [map_add, map_add]
    exact ⟨H.add_mem hX.1 hY.1, H.add_mem hX.2 hY.2⟩
  smul_mem' c X hX := by
    change realPart L (c • X) ∈ H ∧ imaginaryPart L (c • X) ∈ H
    rw [realPart_smul, imaginaryPart_smul]
    exact ⟨H.sub_mem (H.smul_mem _ hX.1) (H.smul_mem _ hX.2),
      H.add_mem (H.smul_mem _ hX.2) (H.smul_mem _ hX.1)⟩
  lie_mem' {X Y} hX hY := by
    change realPart L ⁅X, Y⁆ ∈ H ∧ imaginaryPart L ⁅X, Y⁆ ∈ H
    rw [complex_realPart_lie, complex_imaginaryPart_lie]
    exact ⟨H.sub_mem (H.lie_mem hX.1 hY.1) (H.lie_mem hX.2 hY.2),
      H.add_mem (H.lie_mem hX.1 hY.2) (H.lie_mem hX.2 hY.1)⟩

theorem tmul_mem_complexifySubalgebra (H : LieSubalgebra ℝ L) (c : ℂ) {x : L} (hx : x ∈ H) :
    c ⊗ₜ[ℝ] x ∈ complexifySubalgebra H := by
  change realPart L (c ⊗ₜ[ℝ] x) ∈ H ∧ imaginaryPart L (c ⊗ₜ[ℝ] x) ∈ H
  rw [realPart_tmul, imaginaryPart_tmul]
  exact ⟨H.smul_mem _ hx, H.smul_mem _ hx⟩

theorem complexifySubalgebra_toSubmodule_eq_baseChange (H : LieSubalgebra ℝ L) :
    (complexifySubalgebra H).toSubmodule = H.toSubmodule.baseChange ℂ := by
  apply le_antisymm
  · intro X hX
    obtain ⟨ha, hb⟩ := hX
    rw [← one_tmul_realPart_add_I_tmul_imaginaryPart L X]
    exact (H.toSubmodule.baseChange ℂ).add_mem (Submodule.tmul_mem_baseChange_of_mem _ ha)
      (Submodule.tmul_mem_baseChange_of_mem _ hb)
  · rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro X ⟨x, hx, rfl⟩
    exact tmul_mem_complexifySubalgebra H 1 hx

def complexifySubalgebraEquiv (H : LieSubalgebra ℝ L) : ℂ ⊗[ℝ] H ≃ₗ⁅ℂ⁆ complexifySubalgebra H := by
  let e : ℂ ⊗[ℝ] H ≃ₗ[ℂ] complexifySubalgebra H :=
    (Submodule.toBaseChange.toLinearEquiv ℂ H.toSubmodule).trans
      (LinearEquiv.ofEq _ _ (complexifySubalgebra_toSubmodule_eq_baseChange H).symm)
  have ht (c : ℂ) (X : H) : (e (c ⊗ₜ[ℝ] X)).val = c ⊗ₜ[ℝ] X.val := rfl
  have hre (X : ℂ ⊗[ℝ] H) : realPart L (e X).val = (realPart H X).val := by
    induction X with
    | tmul c X => rw [ht, realPart_tmul, realPart_tmul]; rfl
    | add X X' hX hX' =>
      rw [map_add, map_add]
      change realPart L ((e X).val + (e X').val) = (realPart H X).val + (realPart H X').val
      rw [map_add, hX, hX']
  have him (X : ℂ ⊗[ℝ] H) : imaginaryPart L (e X).val = (imaginaryPart H X).val := by
    induction X with
    | tmul c X => rw [ht, imaginaryPart_tmul, imaginaryPart_tmul]; rfl
    | add X X' hX hX' =>
      rw [map_add, map_add]
      change imaginaryPart L ((e X).val + (e X').val) = (imaginaryPart H X).val + (imaginaryPart H X').val
      rw [map_add, hX, hX']
  refine { e with map_lie' := ?_ }
  intro X Y
  apply Subtype.ext
  change (e ⁅X, Y⁆).val = ⁅(e X).val, (e Y).val⁆
  apply complexification_ext
  · rw [hre, complex_realPart_lie, complex_realPart_lie, hre, hre, him, him]
    rfl
  · rw [him, complex_imaginaryPart_lie, complex_imaginaryPart_lie, hre, hre, him, him]
    rfl

@[simp] theorem finrank_complexifySubalgebra (H : LieSubalgebra ℝ L) :
    finrank ℂ (complexifySubalgebra H) = finrank ℝ H :=
  (complexifySubalgebraEquiv H).toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange

theorem complexifySubalgebra_lie_eq_zero {H : LieSubalgebra ℝ L}
    (hComm : ∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0) {X Y : LC}
    (hX : X ∈ complexifySubalgebra H) (hY : Y ∈ complexifySubalgebra H) : ⁅X, Y⁆ = 0 := by
  obtain ⟨hx, hx'⟩ := hX
  obtain ⟨hy, hy'⟩ := hY
  apply complexification_ext
  · rw [complex_realPart_lie, map_zero, hComm _ hx _ hy, hComm _ hx' _ hy', sub_self]
  · rw [complex_imaginaryPart_lie, map_zero, hComm _ hx _ hy', hComm _ hx' _ hy, add_zero]

theorem complexifySubalgebra_isCartan (H : LieSubalgebra ℝ L) (hH : H.IsCartanSubalgebra)
    (hComm : ∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0) : (complexifySubalgebra H).IsCartanSubalgebra := by
  let Hc := complexifySubalgebra H
  let : LieModule.IsTrivial Hc Hc := ⟨fun X Y => Subtype.ext (complexifySubalgebra_lie_eq_zero hComm X.property Y.property)⟩
  refine ⟨inferInstance, le_antisymm ?_ Hc.le_normalizer⟩
  intro X hX
  have hnormal (Y : L) (hY : Y ∈ H) : ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X⁆ ∈ Hc :=
    (Hc.mem_normalizer_iff' X).mp hX _ (tmul_mem_complexifySubalgebra H 1 hY)
  have hR : realPart L X ∈ H.normalizer := by
    apply (H.mem_normalizer_iff' _).mpr
    intro Y hY
    have he : realPart L (⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X⁆) ∈ H := (hnormal Y hY).1
    simpa only [complex_realPart_lie, realPart_tmul, imaginaryPart_tmul, Complex.one_re, Complex.one_im,
      one_smul, zero_smul, zero_lie, sub_zero] using he
  have hI : imaginaryPart L X ∈ H.normalizer := by
    apply (H.mem_normalizer_iff' _).mpr
    intro Y hY
    have he : imaginaryPart L (⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X⁆) ∈ H := (hnormal Y hY).2
    simpa only [complex_imaginaryPart_lie, realPart_tmul, imaginaryPart_tmul, Complex.one_re, Complex.one_im,
      one_smul, zero_smul, zero_lie, add_zero] using he
  rw [hH.self_normalizing] at hR hI
  exact ⟨hR, hI⟩

end FiniteMemory.Jordan
