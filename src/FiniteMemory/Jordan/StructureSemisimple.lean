module

public import FiniteMemory.Jordan.NativeInnerDerivations
public import FiniteMemory.Jordan.SimpleTraceForm
public import FiniteMemory.Jordan.SpectralHermitian
public import Mathlib.Algebra.Lie.Semisimple.Basic

/-! The reduced structure Lie algebra has trivial radical. Its center is
zero by the off-diagonal Peirce spaces, and an abelian ideal must be central by trace
adjoint reciprocity. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped InnerProductSpace BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)
local notation "L" => J.product.product
local notation "𝔤" => J.reducedStructureLie
local notation "Tr" => LinearMap.trace ℝ E

theorem reducedStructure_center_eq_zero (hJ : J.IsSimple) (Z : 𝔤)
    (hZ : ∀ A : 𝔤, ⁅Z, A⁆ = 0) : Z = 0 := by
  have hL (x : E) : ⁅Z.val, L x⁆ = 0 := by
    have hC : ⁅Z.val, L (J.traceZeroPart x)⁆ = 0 :=
      congrArg (fun A : 𝔤 => A.val) (hZ (J.centeredMultiplication hJ x))
    have hu : L J.unit = (1 : End ℝ E) := by
      ext y
      exact J.product.unit_left y
    have hx : L x = L (J.traceZeroPart x) + (J.unitCoefficient x) • (1 : End ℝ E) := by
      rw [J.traceZeroPart_apply, map_sub, map_smul, hu, sub_add_cancel]
    rw [hx, lie_add, lie_smul, hC, Ring.lie_def, mul_one, one_mul, sub_self, smul_zero, add_zero]
  have hrep : Z.val = L (Z.val J.unit) := by
    ext x
    have hx := hL x
    rw [Ring.lie_def] at hx
    have h := LinearMap.congr_fun (sub_eq_zero.mp hx) J.unit
    change Z.val (L x J.unit) = L x (Z.val J.unit) at h
    rw [J.product.commutative x J.unit, J.product.unit_left,
      J.product.commutative x (Z.val J.unit)] at h
    exact h
  have htr : J.trace (Z.val J.unit) = 0 := by
    obtain ⟨D, x, hD, hx, h⟩ := J.mem_reducedStructureLie.mp Z.property
    rw [h, LinearMap.add_apply, J.derivation_unit hD, zero_add,
      J.product.commutative x J.unit, J.product.unit_left, hx]
  obtain ⟨n, F, a, ha⟩ := J.spectral_resolution (Z.val J.unit)
  change Z.val J.unit = F.diagonal a at ha
  rw [ha, F.trace_diagonal] at htr
  have hz : Z.val = L (F.diagonal a) := hrep.trans (congrArg L ha)
  have heq (i j : Fin n) : a i = a j := by
    by_cases hij : i = j
    · exact congrArg a hij
    obtain ⟨z, hzslot, hz0⟩ := (F.slot i j).ne_bot_iff.mp (F.slot_nonzero hJ hij)
    have h := hL z
    rw [hz, Ring.lie_def] at h
    have hp := LinearMap.congr_fun (sub_eq_zero.mp h) (F.atom j)
    change L (F.diagonal a) (L z (F.atom j)) = L z (L (F.diagonal a) (F.atom j)) at hp
    have hright : L z (F.atom j) = (1 / 2 : ℝ) • z :=
      (J.product.commutative z (F.atom j)).trans (F.mul_atom_slot_right hzslot)
    simp only [hright, F.mul_diagonal_atom, map_smul, F.mul_diagonal_slot a hij hzslot, smul_smul] at hp
    have hc := smul_left_injective ℝ hz0 hp
    linarith
  have ha0 (i : Fin n) : a i = 0 := by
    have ht : (n : ℝ) * a i = 0 := by
      simpa only [heq _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] using htr
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
    exact (mul_eq_zero.mp ht).resolve_left hn
  apply Subtype.ext
  change Z.val = 0
  rw [hz]
  simp only [Frame.diagonal, ha0, zero_smul, Finset.sum_const_zero, map_zero]

theorem reducedAdjoint_bracket (X Y : 𝔤) :
    J.reducedAdjoint ⁅X, Y⁆ = ⁅J.reducedAdjoint Y, J.reducedAdjoint X⁆ := by
  apply Subtype.ext
  change J.traceAdjoint ⁅X.val, Y.val⁆ = ⁅J.traceAdjoint Y.val, J.traceAdjoint X.val⁆
  rw [Ring.lie_def, Ring.lie_def]
  change J.traceAdjointLinear (X.val * Y.val - Y.val * X.val) = _
  rw [map_sub]
  change J.traceAdjoint (X.val * Y.val) - J.traceAdjoint (Y.val * X.val) = _
  rw [J.traceAdjoint_mul, J.traceAdjoint_mul]

theorem reducedStructure_hasTrivialRadical (hJ : J.IsSimple) : LieAlgebra.HasTrivialRadical ℝ 𝔤 := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro I hI
  let := hI
  have hab {X Y : 𝔤} (hX : X ∈ I) (hY : Y ∈ I) : ⁅X, Y⁆ = 0 := by
    exact congrArg (fun X : I => X.val) (trivial_lie_zero I I ⟨X, hX⟩ ⟨Y, hY⟩)
  have ileft {X Y : 𝔤} (hX : X ∈ I) : ⁅X, Y⁆ ∈ I := by
    rw [← lie_skew, ← neg_lie]
    exact I.lie_mem hX
  have trace_adjoint_bracket_zero (A X : 𝔤)
      (hC : ⁅X, J.reducedAdjoint ⁅A, X⁆⁆ = 0) : ⁅A, X⁆ = 0 := by
    let C : 𝔤 := ⁅A, X⁆
    have hc : ⁅X.val, J.traceAdjoint C.val⁆ = 0 := congrArg (fun Z : 𝔤 => Z.val) hC
    apply Subtype.ext
    change C.val = 0
    apply eq_zero_of_trace_adjoint_mul_self
    rw [← J.traceAdjoint_eq_adjoint_of_simple hJ]
    calc
      Tr (J.traceAdjoint C.val * C.val) = Tr (⁅J.traceAdjoint C.val, A.val⁆ * X.val) :=
        (LinearMap.trace_lie_mul_eq _ _ _).symm
      _ = Tr (X.val * ⁅J.traceAdjoint C.val, A.val⁆) := LinearMap.trace_mul_comm ℝ _ _
      _ = Tr (⁅X.val, J.traceAdjoint C.val⁆ * A.val) := (LinearMap.trace_lie_mul_eq _ _ _).symm
      _ = 0 := by rw [hc, zero_mul, map_zero]
  have hboth {X : 𝔤} (hX : X ∈ I) (hXs : J.reducedAdjoint X ∈ I) : X = 0 := by
    apply J.reducedStructure_center_eq_zero hJ X
    intro A
    have h := trace_adjoint_bracket_zero A X (hab hX (by
      rw [J.reducedAdjoint_bracket]
      exact ileft hXs))
    rw [← lie_skew, h, neg_zero]
  have hc {X Y : 𝔤} (hX : X ∈ I) (hY : Y ∈ I) : ⁅X, J.reducedAdjoint Y⁆ = 0 := by
    apply hboth (ileft hX)
    rw [J.reducedAdjoint_bracket]
    have hy : J.reducedAdjoint (J.reducedAdjoint Y) = Y := Subtype.ext (J.traceAdjoint_involutive Y.val)
    rw [hy]
    exact ileft hY
  rw [LieSubmodule.eq_bot_iff]
  intro X hX
  apply J.reducedStructure_center_eq_zero hJ X
  intro A
  have h := trace_adjoint_bracket_zero A X (hc hX (I.lie_mem hX))
  rw [← lie_skew, h, neg_zero]

end FiniteMemory.Jordan.EuclideanJordanData

namespace FiniteMemory.Jordan.Native

theorem hasTrivialRadical_reducedStructureLie : LieAlgebra.HasTrivialRadical ℝ data.reducedStructureLie :=
  data.reducedStructure_hasTrivialRadical isSimple

end FiniteMemory.Jordan.Native
