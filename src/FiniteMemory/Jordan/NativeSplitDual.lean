module

public import FiniteMemory.Jordan.NativeCompactTypeD
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Algebra.Lie.Weights.InvariantForm
public import TauCeti.Algebra.Lie.Killing.BaseChange

/-! Let the split plane be the span of the `H_a`. Its dual is the Killing-orthogonal complement of
the span of the simple roots vanishing on it (black in the Satake diagram). -/

@[expose] public section
noncomputable section

open LieAlgebra LieAlgebra.IsKilling Module TauCeti
open scoped TensorProduct

namespace FiniteMemory.Jordan

/-- Under the Cartan Killing identification, the dual orthogonal of an annihilator is the given plane. -/
theorem invForm_orthogonal_dualAnnihilator {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [IsKilling K L] [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    (S : Submodule K H) :
    (invForm (H := H)).orthogonal S.dualAnnihilator = S.map (cartanEquivDual H).toLinearMap := by
  let e := cartanEquivDual H
  ext μ
  obtain ⟨x, rfl⟩ := e.surjective μ
  rw [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨x, (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S x).mp ?_, rfl⟩
    intro φ hφ
    simpa only [e, invForm_cartanEquivDual_right] using h φ hφ
  · rintro ⟨y, hy, he⟩ φ hφ
    have hxy : y = x := e.injective he
    subst y
    rw [invForm_cartanEquivDual_right]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ hy

namespace Native

local notation "𝔤C" => ℂ ⊗[ℝ] data.reducedStructureLie
local notation "𝔞C" => complexifySubalgebra standardFrame.splitCartan

local instance : IsKilling ℂ 𝔤C := by
  let : LieAlgebra.HasTrivialRadical ℝ data.reducedStructureLie := hasTrivialRadical_reducedStructureLie
  exact (TauCeti.isKilling_baseChange_iff ℝ ℂ data.reducedStructureLie).mpr inferInstance

/-- The split plane viewed inside a containing complex Cartan. -/
def splitPlaneInCartan (H : LieSubalgebra ℂ 𝔤C) : Submodule ℂ H :=
  (𝔞C).toSubmodule.comap H.toSubmodule.subtype

theorem finrank_splitPlaneInCartan (H : LieSubalgebra ℂ 𝔤C) (hs : 𝔞C ≤ H) :
    finrank ℂ (splitPlaneInCartan H) = 2 :=
  (Submodule.comapSubtypeEquivOfLe (show (𝔞C).toSubmodule ≤ H.toSubmodule from hs)).finrank_eq.trans
    finrank_complex_native_splitCartan

theorem dual_mem_annihilator_splitPlane_iff (H : LieSubalgebra ℂ 𝔤C) (hs : 𝔞C ≤ H) (μ : Dual ℂ H) :
    μ ∈ (splitPlaneInCartan H).dualAnnihilator ↔ ∀ a, μ (complexCartanSplitInclusion H hs a) = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h a
    apply h
    change (complexCartanSplitInclusion H hs a).val ∈ 𝔞C
    rw [complexCartanSplitInclusion_val]
    exact tmul_mem_complexifySubalgebra _ 1 ⟨a, rfl⟩
  · intro h x hx
    change x.val ∈ 𝔞C at hx
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
    have he : x = complexCartanSplitInclusion H hs a + Complex.I • complexCartanSplitInclusion H hs b := by
      apply Subtype.ext
      change x.val = (complexCartanSplitInclusion H hs a).val +
        Complex.I • (complexCartanSplitInclusion H hs b).val
      rw [complexCartanSplitInclusion_val, complexCartanSplitInclusion_val, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one, ha, hb]
      exact (one_tmul_realPart_add_I_tmul_imaginaryPart _ x.val).symm
    rw [he, map_add, map_smul, h, h, smul_zero, add_zero]

/-- Four linearly independent functionals on `H` vanishing on the split plane span its
annihilator. -/
theorem blackSpan_eq_splitPlane_annihilator (H : LieSubalgebra ℂ 𝔤C) (hs : 𝔞C ≤ H) (h6 : finrank ℂ H = 6)
    (β : Fin 4 → Dual ℂ H) (hi : LinearIndependent ℂ β)
    (hb : ∀ i a, β i (complexCartanSplitInclusion H hs a) = 0) :
    Submodule.span ℂ (Set.range β) = (splitPlaneInCartan H).dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro μ ⟨i, rfl⟩
    exact (dual_mem_annihilator_splitPlane_iff H hs (β i)).mpr (hb i)
  · have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (splitPlaneInCartan H)
    rw [finrank_splitPlaneInCartan H hs, h6] at h
    rw [finrank_span_eq_card hi, Fintype.card_fin]
    omega

/-- The Killing image of the split plane is the orthogonal complement of the span of the `β i`. -/
theorem splitDual_eq_orthogonal_blackSpan (H : LieSubalgebra ℂ 𝔤C) [H.IsCartanSubalgebra]
    (hs : 𝔞C ≤ H) (h6 : finrank ℂ H = 6) (β : Fin 4 → Dual ℂ H) (hi : LinearIndependent ℂ β)
    (hb : ∀ i a, β i (complexCartanSplitInclusion H hs a) = 0) :
    (invForm (H := H)).orthogonal (Submodule.span ℂ (Set.range β)) =
      (splitPlaneInCartan H).map (cartanEquivDual H).toLinearMap := by
  rw [blackSpan_eq_splitPlane_annihilator H hs h6 β hi hb, invForm_orthogonal_dualAnnihilator]

local notation "𝔤" => data.reducedStructureLie
local notation "𝔞" => standardFrame.splitCartan
local notation "𝔪" => frameFixedLie

private theorem split_killing_orthogonal_to_compact_tmul (c d : ℂ) (A : 𝔞) (D : 𝔪) :
    killingForm ℂ 𝔤C (c ⊗ₜ[ℝ] A.val) (d ⊗ₜ[ℝ] frameFixedInReducedLie D) = 0 := by
  have hbase : killingForm ℂ 𝔤C = (killingForm ℝ 𝔤).baseChange ℂ :=
    LieModule.traceForm_baseChange ℝ 𝔤 𝔤 ℂ
  have hA : data.reducedAdjoint A.val = A.val :=
    Subtype.ext (standardFrame.traceAdjoint_eq_self_of_mem_splitCartan A.property)
  have hD : data.reducedAdjoint (frameFixedInReducedLie D) = -frameFixedInReducedLie D := by
    apply Subtype.ext
    change data.traceAdjoint (frameFixedInReducedLie D).val = -(frameFixedInReducedLie D).val
    rw [frameFixedInReducedLie_val, data.traceAdjoint_derivation D.val.property]
  rw [hbase, LinearMap.BilinForm.baseChange_tmul, data.killingForm_eq_zero_of_adjoint_eq_self_eq_neg hA hD,
    zero_smul]

private theorem complex_cartanElement_parts_mem_centralizer (H : LieSubalgebra ℂ 𝔤C)
    [H.IsCartanSubalgebra] (hs : 𝔞C ≤ H) (Y : H) :
    realPart 𝔤 Y.val ∈ standardFrame.frameDiagonalCentralizer ∧
      imaginaryPart 𝔤 Y.val ∈ standardFrame.frameDiagonalCentralizer := by
  have h (a : SplitDiagonal 3) : ⁅(1 : ℂ) ⊗ₜ[ℝ] standardFrame.diagonalLieMap a, Y.val⁆ = 0 := by
    have h := congrArg (fun X : H => X.val) (trivial_lie_zero H H (complexCartanSplitInclusion H hs a) Y)
    rw [LieSubalgebra.coe_bracket, complexCartanSplitInclusion_val] at h
    exact h
  refine ⟨(standardFrame.mem_frameDiagonalCentralizer _).mpr ?_,
    (standardFrame.mem_frameDiagonalCentralizer _).mpr ?_⟩
  · intro a
    have hR := congrArg (realPart 𝔤) (h a)
    simpa only [complex_realPart_lie, realPart_tmul, imaginaryPart_tmul, Complex.one_re, Complex.one_im,
      one_smul, zero_smul, zero_lie, sub_zero, map_zero] using hR
  · intro a
    have hI := congrArg (imaginaryPart 𝔤) (h a)
    simpa only [complex_imaginaryPart_lie, realPart_tmul, imaginaryPart_tmul, Complex.one_re, Complex.one_im,
      one_smul, zero_smul, zero_lie, add_zero, map_zero] using hI

/-- The restriction of the Cartan Killing form to the split plane is nondegenerate. -/
theorem eq_zero_of_splitPlane_killing_orthogonal (H : LieSubalgebra ℂ 𝔤C)
    [H.IsCartanSubalgebra] (hs : 𝔞C ≤ H) {X : H} (hX : X ∈ splitPlaneInCartan H)
    (hK : ∀ Y ∈ splitPlaneInCartan H, killingForm ℂ 𝔤C X.val (Y : H).val = 0) : X = 0 := by
  apply (cartanEquivDual H).injective
  rw [map_zero]
  ext Y
  rw [cartanEquivDual_apply_apply_eq_killingForm, LinearMap.zero_apply]
  obtain ⟨hr, hi⟩ := complex_cartanElement_parts_mem_centralizer H hs Y
  obtain ⟨⟨Dr, Ar⟩, hr⟩ := frameDiagonalCentralizerEquiv.surjective ⟨realPart 𝔤 Y.val, hr⟩
  obtain ⟨⟨Di, Ai⟩, hi⟩ := frameDiagonalCentralizerEquiv.surjective ⟨imaginaryPart 𝔤 Y.val, hi⟩
  have her : (frameDiagonalCentralizerEquiv (Dr, Ar)).val = realPart 𝔤 Y.val :=
    congrArg (fun Z : standardFrame.frameDiagonalCentralizer => Z.val) hr
  have hei : (frameDiagonalCentralizerEquiv (Di, Ai)).val = imaginaryPart 𝔤 Y.val :=
    congrArg (fun Z : standardFrame.frameDiagonalCentralizer => Z.val) hi
  rw [frameDiagonalCentralizerEquiv_apply] at her hei
  let A : 𝔤C := (1 : ℂ) ⊗ₜ[ℝ] Ar.val + Complex.I ⊗ₜ[ℝ] Ai.val
  have hA : A ∈ 𝔞C := (𝔞C).add_mem
    (tmul_mem_complexifySubalgebra _ 1 Ar.property) (tmul_mem_complexifySubalgebra _ Complex.I Ai.property)
  let D : 𝔤C := (1 : ℂ) ⊗ₜ[ℝ] frameFixedInReducedLie Dr + Complex.I ⊗ₜ[ℝ] frameFixedInReducedLie Di
  have hY : Y.val = A + D := by
    rw [← one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 Y.val, ← her, ← hei]
    simp only [TensorProduct.tmul_add, A, D]
    abel
  have hDA : killingForm ℂ 𝔤C X.val D = 0 := by
    change X.val ∈ 𝔞C at hX
    obtain ⟨hXr, hXi⟩ := hX
    let Xr : 𝔞 := ⟨realPart 𝔤 X.val, hXr⟩
    let Xi : 𝔞 := ⟨imaginaryPart 𝔤 X.val, hXi⟩
    have hXsplit : X.val = (1 : ℂ) ⊗ₜ[ℝ] Xr.val + Complex.I ⊗ₜ[ℝ] Xi.val :=
      (one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 X.val).symm
    rw [hXsplit]
    simp only [D, map_add, LinearMap.add_apply, split_killing_orthogonal_to_compact_tmul, add_zero]
  rw [hY, map_add, hDA, add_zero]
  exact hK ⟨A, hs hA⟩ hA

set_option maxHeartbeats 800000 in
/-- On the Killing image that identifies the split dual in the Cartan dual, restriction is bijective. -/
def splitKillingDualRestrictEquiv (H : LieSubalgebra ℂ 𝔤C) [H.IsCartanSubalgebra]
    (hs : 𝔞C ≤ H) : ((splitPlaneInCartan H).map (cartanEquivDual H).toLinearMap) ≃ₗ[ℂ]
      Dual ℂ (splitPlaneInCartan H) := by
  let S := splitPlaneInCartan H
  let M := S.map (cartanEquivDual H).toLinearMap
  let R : M →ₗ[ℂ] Dual ℂ S :=
    { toFun := fun μ => μ.val.comp S.subtype
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hR : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro μ hμ
    obtain ⟨x, hx, he⟩ := μ.property
    change cartanEquivDual H x = μ.val at he
    have hx0 : x = 0 := eq_zero_of_splitPlane_killing_orthogonal H hs hx (by
      intro y hy
      have hb := LinearMap.congr_fun hμ ⟨y, hy⟩
      change μ.val y = 0 at hb
      rw [← he, cartanEquivDual_apply_apply_eq_killingForm] at hb
      exact hb)
    apply Subtype.ext
    calc
      μ.val = cartanEquivDual H x := he.symm
      _ = 0 := by rw [hx0, map_zero]
  apply LinearEquiv.ofInjectiveOfFinrankEq R hR
  change finrank ℂ (S.map (cartanEquivDual H).toLinearMap) = finrank ℂ (Dual ℂ S)
  exact ((cartanEquivDual H).finrank_map_eq S).trans Subspace.dual_finrank_eq.symm

/-- Restriction identifies the orthogonal complement of the span of the `β i` with the dual of the
split plane. -/
def orthogonalBlackSpanRestrictEquiv (H : LieSubalgebra ℂ 𝔤C) [H.IsCartanSubalgebra]
    (hs : 𝔞C ≤ H) (h6 : finrank ℂ H = 6) (β : Fin 4 → Dual ℂ H) (hi : LinearIndependent ℂ β)
    (hb : ∀ i a, β i (complexCartanSplitInclusion H hs a) = 0) :
    (invForm (H := H)).orthogonal (Submodule.span ℂ (Set.range β)) ≃ₗ[ℂ] Dual ℂ (splitPlaneInCartan H) :=
  (LinearEquiv.ofEq _ _ (splitDual_eq_orthogonal_blackSpan H hs h6 β hi hb)).trans
    (splitKillingDualRestrictEquiv H hs)

end Native
end FiniteMemory.Jordan
