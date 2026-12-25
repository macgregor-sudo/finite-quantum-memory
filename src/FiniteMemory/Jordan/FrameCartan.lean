module

public import FiniteMemory.Jordan.FrameSplitCartan
public import FiniteMemory.Jordan.StructureSemisimple
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Order.Preorder.Finite

/-! A Cartan subalgebra containing the self-adjoint abelian subalgebra spanned by the
elements `H_a` of a Jordan frame. -/

@[expose] public section
noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)

local notation "𝔤" => J.reducedStructureLie

def reducedAdjointLinear : 𝔤 →ₗ[ℝ] 𝔤 where
  toFun := J.reducedAdjoint
  map_add' A B := Subtype.ext (J.traceAdjoint_add A.val B.val)
  map_smul' r A := Subtype.ext (J.traceAdjoint_smul r A.val)

@[simp] theorem reducedAdjointLinear_apply (Z : 𝔤) : J.reducedAdjointLinear Z = J.reducedAdjoint Z := rfl

@[simp] theorem reducedAdjoint_involutive (Z : 𝔤) : J.reducedAdjoint (J.reducedAdjoint Z) = Z :=
  Subtype.ext (J.traceAdjoint_involutive Z.val)

/-- The Cartan involution is negative trace adjunction. -/
def reducedCartanInvolution : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤 :=
  { LinearEquiv.ofInvolutive (-J.reducedAdjointLinear) (by
      intro Z
      simp only [LinearMap.neg_apply, map_neg, reducedAdjointLinear_apply, reducedAdjoint_involutive, neg_neg]) with
    map_lie' := by
      intro X Y
      change -J.reducedAdjoint ⁅X, Y⁆ = ⁅-J.reducedAdjoint X, -J.reducedAdjoint Y⁆
      rw [J.reducedAdjoint_bracket, lie_neg, neg_lie, neg_neg, ← lie_skew, neg_neg] }

@[simp] theorem reducedCartanInvolution_apply (Z : 𝔤) :
    J.reducedCartanInvolution Z = -J.reducedAdjoint Z := rfl

theorem killingForm_eq_zero_of_adjoint_eq_self_eq_neg {A D : 𝔤}
    (hA : J.reducedAdjoint A = A) (hD : J.reducedAdjoint D = -D) :
    killingForm ℝ 𝔤 A D = 0 := by
  have h := LieAlgebra.killingForm_of_equiv_apply J.reducedCartanInvolution A D
  rw [J.reducedCartanInvolution_apply, J.reducedCartanInvolution_apply, hA, hD, neg_neg,
    map_neg, LinearMap.neg_apply] at h
  linarith

namespace Frame

variable {J} {n : ℕ} (F : J.Frame n)

private def IsCommuting (H : LieSubalgebra ℝ 𝔤) : Prop :=
  ∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0

private def IsAdjointStable (H : LieSubalgebra ℝ 𝔤) : Prop :=
  ∀ X ∈ H, J.reducedAdjoint X ∈ H

omit F in
private theorem mem_normalizer_lie_eq_zero (hJ : J.IsSimple) {H : LieSubalgebra ℝ 𝔤}
    (hComm : IsCommuting H) (hAdj : IsAdjointStable H) {Z : 𝔤} (hZ : Z ∈ H.normalizer)
    {Y : 𝔤} (hY : Y ∈ H) : ⁅Y, Z⁆ = 0 := by
  let C : 𝔤 := ⁅Y, Z⁆
  have hC : C ∈ H := (H.mem_normalizer_iff' Z).mp hZ Y hY
  have hbr := congrArg (fun X : 𝔤 => X.val) (hComm _ (hAdj _ hC) Y hY)
  change ⁅J.traceAdjoint C.val, Y.val⁆ = 0 at hbr
  apply Subtype.ext
  change C.val = 0
  apply eq_zero_of_trace_adjoint_mul_self
  rw [← J.traceAdjoint_eq_adjoint_of_simple hJ]
  calc
    LinearMap.trace ℝ E (J.traceAdjoint C.val * C.val) =
        LinearMap.trace ℝ E (⁅J.traceAdjoint C.val, Y.val⁆ * Z.val) :=
      (LinearMap.trace_lie_mul_eq _ _ _).symm
    _ = 0 := by rw [hbr, zero_mul, map_zero]

omit F in
private theorem exists_extension_of_commuting_eigenvector {H : LieSubalgebra ℝ 𝔤}
    (hComm : IsCommuting H) (hAdj : IsAdjointStable H) (Z : 𝔤)
    (hC : ∀ Y ∈ H, ⁅Y, Z⁆ = 0) (s : ℝ) (hZ : J.reducedAdjoint Z = s • Z) :
    ∃ K : LieSubalgebra ℝ 𝔤, H ≤ K ∧ Z ∈ K ∧ IsCommuting K ∧ IsAdjointStable K := by
  let W : Submodule ℝ 𝔤 := H.toSubmodule ⊔ ℝ ∙ Z
  have hmem {X : 𝔤} (hX : X ∈ W) : ∃ A ∈ H, ∃ a : ℝ, A + a • Z = X := by
    obtain ⟨A, hA, B, hB, hsum⟩ := Submodule.mem_sup.mp hX
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hB
    exact ⟨A, hA, a, hsum⟩
  have hzero {X Y : 𝔤} (hX : X ∈ W) (hY : Y ∈ W) : ⁅X, Y⁆ = 0 := by
    obtain ⟨A, hA, a, rfl⟩ := hmem hX
    obtain ⟨B, hB, b, rfl⟩ := hmem hY
    have hrev : ⁅Z, B⁆ = 0 := by rw [← lie_skew, hC B hB, neg_zero]
    simp only [add_lie, lie_add, smul_lie, lie_smul, hComm _ hA _ hB, hC _ hA, hrev, lie_self,
      smul_zero, add_zero]
  let K : LieSubalgebra ℝ 𝔤 :=
    { toSubmodule := W
      lie_mem' := fun hX hY => (hzero hX hY).symm ▸ W.zero_mem }
  have hH : H.toSubmodule ≤ W := le_sup_left
  have hWZ : Z ∈ W := (show ℝ ∙ Z ≤ W from le_sup_right) (Submodule.mem_span_singleton_self Z)
  refine ⟨K, hH, hWZ, fun _ hX _ hY => hzero hX hY, ?_⟩
  intro X hX
  obtain ⟨A, hA, a, rfl⟩ := hmem hX
  change J.reducedAdjointLinear (A + a • Z) ∈ W
  rw [map_add, map_smul, reducedAdjointLinear_apply, reducedAdjointLinear_apply, hZ]
  exact W.add_mem (hH (hAdj _ hA)) (W.smul_mem a (W.smul_mem s hWZ))

/-- A Cartan subalgebra containing the span of the `H_a` has a trace-skew summand
of frame-fixed derivations. -/
theorem exists_traceAdjointStable_Cartan_containing_split (hJ : J.IsSimple) :
    ∃ H : LieSubalgebra ℝ 𝔤, H.IsCartanSubalgebra ∧ F.splitCartan ≤ H ∧
      (∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0) ∧ (∀ X ∈ H, J.reducedAdjoint X ∈ H) ∧
      ∀ Z ∈ H, ∃ A ∈ F.splitCartan, ∃ D ∈ H, J.IsDerivation D.val ∧
        (∀ i, D.val (F.atom i) = 0) ∧ J.reducedAdjoint D = -D ∧ Z = A + D := by
  classical
  let S : Set (LieSubalgebra ℝ 𝔤) := {H | F.splitCartan ≤ H ∧ IsCommuting H ∧ IsAdjointStable H}
  have hS : S.Nonempty := by
    refine ⟨F.splitCartan, le_rfl, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact F.diagonalLieMap_lie_eq_zero a b
    · intro X hX
      have he : J.reducedAdjoint X = X := Subtype.ext (F.traceAdjoint_eq_self_of_mem_splitCartan hX)
      exact he.symm ▸ hX
  have hFinite : ((fun H : LieSubalgebra ℝ 𝔤 => finrank ℝ H) '' S).Finite := by
    apply (Set.finite_Iic (finrank ℝ 𝔤)).subset
    rintro _ ⟨H, _, rfl⟩
    exact Submodule.finrank_le H.toSubmodule
  obtain ⟨H, hH, hMax⟩ := Set.Finite.exists_maximalFor' (fun H : LieSubalgebra ℝ 𝔤 => finrank ℝ H) S hFinite hS
  obtain ⟨hHs, hHc, hHa⟩ : F.splitCartan ≤ H ∧ IsCommuting H ∧ IsAdjointStable H := hH
  have hIn {Z : 𝔤} (hC : ∀ Y ∈ H, ⁅Y, Z⁆ = 0) {s : ℝ} (hZ : J.reducedAdjoint Z = s • Z) : Z ∈ H := by
    obtain ⟨K, hHK, hKZ, hKc, hKa⟩ := exists_extension_of_commuting_eigenvector hHc hHa Z hC s hZ
    have hLe : finrank ℝ K ≤ finrank ℝ H := hMax ⟨hHs.trans hHK, hKc, hKa⟩ (Submodule.finrank_mono hHK)
    have he : H.toSubmodule = K.toSubmodule := Submodule.eq_of_le_of_finrank_le hHK hLe
    change Z ∈ H.toSubmodule
    rw [he]
    exact hKZ
  have hNorm : H.normalizer = H := by
    refine le_antisymm ?_ H.le_normalizer
    intro Z hZ
    have hC (Y : 𝔤) (hY : Y ∈ H) : ⁅Y, Z⁆ = 0 := mem_normalizer_lie_eq_zero hJ hHc hHa hZ hY
    have hCa (Y : 𝔤) (hY : Y ∈ H) : ⁅Y, J.reducedAdjoint Z⁆ = 0 := by
      have he := congrArg J.reducedAdjoint (hC _ (hHa _ hY))
      change J.reducedAdjointLinear ⁅J.reducedAdjoint Y, Z⁆ = J.reducedAdjointLinear 0 at he
      rw [map_zero, reducedAdjointLinear_apply, J.reducedAdjoint_bracket, J.reducedAdjoint_involutive] at he
      rw [← lie_skew, he, neg_zero]
    have hp : Z + J.reducedAdjoint Z ∈ H := by
      apply hIn (s := 1)
      · intro Y hY; rw [lie_add, hC Y hY, hCa Y hY, add_zero]
      · change J.reducedAdjointLinear _ = _
        rw [map_add, reducedAdjointLinear_apply, reducedAdjointLinear_apply, J.reducedAdjoint_involutive,
          one_smul, add_comm]
    have hn : Z - J.reducedAdjoint Z ∈ H := by
      apply hIn (s := -1)
      · intro Y hY; rw [lie_sub, hC Y hY, hCa Y hY, sub_zero]
      · change J.reducedAdjointLinear _ = _
        rw [map_sub, reducedAdjointLinear_apply, reducedAdjointLinear_apply, J.reducedAdjoint_involutive,
          neg_one_smul, neg_sub]
    have h := H.smul_mem (1 / 2 : ℝ) (H.add_mem hp hn)
    convert h using 1
    module
  let : LieModule.IsTrivial H H := ⟨fun X Y => Subtype.ext (hHc _ X.property _ Y.property)⟩
  refine ⟨H, ⟨inferInstance, hNorm⟩, hHs, hHc, hHa, ?_⟩
  intro Z hZ
  let A : 𝔤 := (1 / 2 : ℝ) • (Z + J.reducedAdjoint Z)
  have hA : A ∈ F.splitCartan := by
    have hAdj : J.reducedAdjointLinear A = A := by
      simp only [A, map_smul, map_add, reducedAdjointLinear_apply, J.reducedAdjoint_involutive]
      rw [add_comm]
    apply F.mem_splitCartan_of_selfAdjoint_of_commutes (congrArg Subtype.val hAdj)
    intro a
    exact hHc _ (hHs ⟨a, rfl⟩) _ (H.smul_mem _ (H.add_mem hZ (hHa _ hZ)))
  have hC : Z ∈ F.restrictedWeightSpace 0 := by
    rw [F.mem_restrictedWeightSpace]
    intro a
    simpa only [LinearMap.zero_apply, zero_smul] using hHc _ (hHs ⟨a, rfl⟩) _ hZ
  obtain ⟨D, a, hD, hFix, _, he⟩ := (F.centralizesFrameDiagonal_iff Z.property).mp
    (F.mem_zeroWeightSpace_iff_centralizes.mp hC)
  let D₀ : 𝔤 := ⟨D, J.derivation_mem_reducedStructureLie hD⟩
  have hAeq : A.val = J.product.product (F.diagonal a) := by
    change (1 / 2 : ℝ) • (Z.val + J.traceAdjoint Z.val) = _
    rw [he, J.traceAdjoint_add, J.traceAdjoint_derivation hD, J.traceAdjoint_multiplication]
    module
  have hZD : Z = A + D₀ := Subtype.ext (by
    change Z.val = A.val + D
    rw [he, hAeq, add_comm])
  have hDH : D₀ ∈ H := by
    have he : D₀ = Z - A := by rw [hZD]; abel
    rw [he]
    exact H.sub_mem hZ (hHs hA)
  exact ⟨A, hA, D₀, hDH, hD, hFix, Subtype.ext (J.traceAdjoint_derivation hD), hZD⟩

end Frame
end FiniteMemory.Jordan.EuclideanJordanData
