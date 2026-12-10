module

public import FiniteMemory.Jordan.TraceAdjoint
public import FiniteMemory.Jordan.RegularTrace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! For a simple Euclidean Jordan algebra, every associative Euclidean form
is a positive scalar multiple of its canonical trace form. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped InnerProductSpace BigOperators

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)

local notation "L" => J.product.product

private theorem frame_inner_atom_eq {n : ℕ} (F : J.Frame n) (hJ : J.IsSimple) (i j : Fin n) :
    ⟪J.unit, F.atom i⟫_ℝ = ⟪J.unit, F.atom j⟫_ℝ := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨z, hz, hzsq⟩ := F.exists_normalized_slot hJ hij
  have horth : ⟪F.atom i, F.atom j⟫_ℝ = 0 := by
    rw [← J.product.unit_left (F.atom i), J.associative_inner, F.orthogonal i j hij, inner_zero_right]
  have hself (k : Fin n) : ⟪J.unit, F.atom k⟫_ℝ = ⟪F.atom k, F.atom k⟫_ℝ := by
    have h := J.associative_inner J.unit (F.atom k) (F.atom k)
    rw [J.product.unit_left, (F.isAtom k).1] at h
    exact h.symm
  have hi := J.associative_inner (F.atom i) z z
  have hj := J.associative_inner (F.atom j) z z
  have horth' : ⟪F.atom j, F.atom i⟫_ℝ = 0 := (real_inner_comm _ _).trans horth
  rw [F.mul_atom_slot_left hz, hzsq, real_inner_smul_left, inner_add_right, horth, add_zero] at hi
  rw [F.mul_atom_slot_right hz, hzsq, real_inner_smul_left, inner_add_right,
    horth', zero_add] at hj
  rw [hself i, hself j, ← hi, ← hj]

theorem inner_eq_unitScale_traceForm (hJ : J.IsSimple) (x y : E) :
    ⟪x, y⟫_ℝ = (⟪J.unit, J.unit⟫_ℝ / J.trace J.unit) * J.traceForm x y := by
  let t : E →ₗ[ℝ] ℝ := (innerSL ℝ J.unit).toLinearMap
  have ht (z : E) : t z = ⟪J.unit, z⟫_ℝ := rfl
  have hcov : ⟪x, y⟫_ℝ = t (L x y) := by
    rw [ht, ← J.associative_inner, J.product.unit_left]
  rw [hcov]
  obtain ⟨n, F, a, ha₀⟩ := J.spectral_resolution (L x y)
  change L x y = F.diagonal a at ha₀
  have hn : 0 < n := Frame.size_pos_of_nonzero_unit J F hJ.1
  let i : Fin n := ⟨0, hn⟩
  have hc (k : Fin n) : t (F.atom k) = t (F.atom i) := J.frame_inner_atom_eq F hJ k i
  have htUnit : ⟪J.unit, J.unit⟫_ℝ = (n : ℝ) * t (F.atom i) := by
    rw [← ht, ← F.sum_eq_unit, map_sum]
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [traceForm, ha₀, F.trace_diagonal, J.trace_unit_eq_frame_size F, htUnit,
    show ((n : ℝ) * t (F.atom i)) / n = t (F.atom i) by field_simp]
  simp only [Frame.diagonal, map_sum, map_smul, smul_eq_mul, hc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem traceAdjoint_eq_adjoint_of_simple (hJ : J.IsSimple) (T : End ℝ E) :
    J.traceAdjoint T = T.adjoint := by
  apply J.traceAdjoint_eq_of_pairing
  intro x y
  have h : ⟪T.adjoint x, y⟫_ℝ = ⟪x, T y⟫_ℝ := T.adjoint_inner_left y x
  rw [J.inner_eq_unitScale_traceForm hJ (T.adjoint x) y,
    J.inner_eq_unitScale_traceForm hJ x (T y)] at h
  have ht : J.trace J.unit ≠ 0 := by
    rw [← J.traceForm_unit]
    exact (J.traceForm_self_pos hJ.1).ne'
  have he : ⟪J.unit, J.unit⟫_ℝ ≠ 0 := fun h => hJ.1 (inner_self_eq_zero.mp h)
  exact mul_left_cancel₀ (div_ne_zero he ht) h

end FiniteMemory.Jordan.EuclideanJordanData
