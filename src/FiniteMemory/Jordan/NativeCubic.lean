module

public import FiniteMemory.Albert.Coordinates
public import FiniteMemory.Albert.Cubic
public import FiniteMemory.Jordan.ConeNormalization
public import FiniteMemory.Jordan.NativeSlots
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! The cubic norm on the Albert algebra with its trace inner product, with its quadratic
and spectral identities. -/

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Tools Module Set
open scoped BigOperators

namespace FiniteMemory.Jordan.Native

def cubicNorm (x : Glennie.Albert) : ℝ := albertCubicNorm (coordinateEquiv.symm x)

@[simp] theorem cubicNorm_coordinateEquiv (x : Albert) : cubicNorm (coordinateEquiv x) = albertCubicNorm x := by
  rw [cubicNorm, coordinateEquiv.symm_apply_apply]

@[simp] theorem cubicNorm_unit : cubicNorm data.unit = 1 := by
  rw [← map_unit, cubicNorm_coordinateEquiv, albertCubicNorm_albertUnit]

def cubicAdjugate (x : Glennie.Albert) : Glennie.Albert :=
  data.product.product x x - data.trace x • x +
    ((1 / 2 : ℝ) * ((data.trace x) ^ 2 - data.traceForm x x)) • data.unit

theorem cubicNorm_eq_trace (x : Glennie.Albert) :
    cubicNorm x = (1 / 3 : ℝ) * data.traceForm x (cubicAdjugate x) := by
  obtain ⟨y, rfl⟩ := coordinateEquiv.surjective x
  have h : cubicAdjugate (coordinateEquiv y) = coordinateEquiv (albertSharp y) := by
    rw [albertSharp_eq_jordanMul, cubicAdjugate, map_add, map_sub, map_smul, map_smul, map_product,
      map_trace, map_traceForm, map_unit]
  rw [h, map_traceForm, cubicNorm_coordinateEquiv, albertCubicNorm_eq_tracePairing]

theorem continuous_cubicNorm : Continuous cubicNorm := by
  let L : Glennie.Albert →L[ℝ] Glennie.Albert →L[ℝ] Glennie.Albert :=
    data.product.product.toContinuousBilinearMap
  let tr : Glennie.Albert →L[ℝ] ℝ := data.trace.toContinuousLinearMap
  let B : Glennie.Albert →L[ℝ] Glennie.Albert →L[ℝ] ℝ := data.traceBilinForm.toContinuousBilinearMap
  have he : cubicNorm = fun x => (1 / 3 : ℝ) * B x
      (L x x - tr x • x + ((1 / 2 : ℝ) * ((tr x) ^ 2 - B x x)) • data.unit) := by
    funext x
    exact cubicNorm_eq_trace x
  rw [he]
  fun_prop

theorem cubicNorm_quadratic (a x : Glennie.Albert) :
    cubicNorm (data.product.quadraticRepresentation a x) = cubicNorm a ^ 2 * cubicNorm x := by
  obtain ⟨b, rfl⟩ := coordinateEquiv.surjective a
  obtain ⟨y, rfl⟩ := coordinateEquiv.surjective x
  rw [← map_quadratic, cubicNorm_coordinateEquiv, cubicNorm_coordinateEquiv, cubicNorm_coordinateEquiv]
  exact FiniteMemory.Albert.cubicNorm_quadraticMap b y

private def nativeFrameOf (F : data.Frame 3) : NativeJordanFrame where
  atom i := coordinateEquiv.symm (F.atom i)
  atoms i := (atom_iff _).mp (by simpa only [coordinateEquiv.apply_symm_apply] using F.isAtom i)
  orthogonal i j hij := by
    apply coordinateEquiv.injective
    rw [map_product, coordinateEquiv.apply_symm_apply, coordinateEquiv.apply_symm_apply, map_zero]
    exact F.orthogonal i j hij
  sum_unit := by
    apply coordinateEquiv.injective
    rw [map_sum, map_unit]
    simpa only [coordinateEquiv.apply_symm_apply] using F.sum_eq_unit

theorem cubicNorm_frame_diagonal (F : data.Frame 3) (a : Fin 3 → ℝ) :
    cubicNorm (F.diagonal a) = ∏ i, a i := by
  have h : coordinateEquiv (∑ i, a i • (nativeFrameOf F).atom i) = F.diagonal a := by
    simp only [map_sum, map_smul, nativeFrameOf, coordinateEquiv.apply_symm_apply,
      EuclideanJordanData.Frame.diagonal]
  rw [← h, cubicNorm_coordinateEquiv, FiniteMemory.Albert.cubicNorm_frame_diagonal]

private theorem spectral_resolution_three (x : Glennie.Albert) :
    ∃ (F : data.Frame 3) (a : Fin 3 → ℝ), x = F.diagonal a := by
  have h := data.spectral_resolution_at_rank x
  rw [rank_eq_three] at h
  exact h

theorem cubicNorm_eq_exp_trace_of_exp_multiplication (h x : Glennie.Albert) :
    cubicNorm (expEnd (data.product.product h) x) = Real.exp (data.trace h) * cubicNorm x := by
  obtain ⟨F, a, hh⟩ := spectral_resolution_three h
  have hh' : (2 : ℝ) • F.diagonal (fun i => a i / 2) = h := by
    rw [hh, EuclideanJordanData.Frame.diagonal, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul]
    congr 1
    ring
  have hq : expEnd (data.product.product h) =
      data.product.quadraticRepresentation (F.diagonal fun i => Real.exp (a i / 2)) := by
    rw [← hh', map_smul]
    exact F.exp_twice_multiplication_diagonal (fun i => a i / 2)
  have ht : data.trace h = ∑ i, a i := by
    rw [hh, EuclideanJordanData.Frame.diagonal, map_sum]
    simp only [map_smul, smul_eq_mul, data.trace_atom (F.isAtom _), mul_one]
  rw [hq, cubicNorm_quadratic, cubicNorm_frame_diagonal, ← Real.exp_sum, ← Real.exp_nat_mul, ht]
  congr 3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem cone_inter_nonzeroCubic : data.cone ∩ {x | cubicNorm x ≠ 0} = data.interiorCone := by
  ext x
  obtain ⟨F, a, hx⟩ := spectral_resolution_three x
  rw [hx]
  change (F.diagonal a ∈ data.cone ∧ cubicNorm (F.diagonal a) ≠ 0) ↔ F.diagonal a ∈ data.interiorCone
  rw [EuclideanJordanData.Frame.diagonal_mem_cone_iff,
    cubicNorm_frame_diagonal, EuclideanJordanData.Frame.diagonal_mem_interiorCone_iff]
  constructor
  · rintro ⟨ha, hprod⟩ i
    exact lt_of_le_of_ne (ha i) fun hz => hprod (Finset.prod_eq_zero (Finset.mem_univ i) hz.symm)
  · intro ha
    exact ⟨fun i => (ha i).le, Finset.prod_ne_zero_iff.mpr fun i _ => (ha i).ne'⟩

end FiniteMemory.Jordan.Native
