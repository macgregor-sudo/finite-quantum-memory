/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.MatrixCP
public import FiniteMemory.Jordan.TraceCone
public import HermitianJordanEmbedding

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open AlbertSequential
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J : EuclideanJordanData E} {d : ℕ}
  (ι : FaithfulHermitianJordanEmbedding J.product d)

theorem embedding_trace_product (x y : E) :
    matrixTrace (ι.map (J.product.product x y)) = ι.traceForm x y := by
  rw [ι.jordan]
  simp only [matrixTrace, FaithfulHermitianJordanEmbedding.traceForm, Matrix.trace_smul,
    Matrix.trace_add, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Matrix.trace_mul_comm (ι.map y) (ι.map x)]
  ring

theorem embedding_frame_trace_eq (hJ : J.IsSimple) {n : ℕ} (F : J.Frame n) (i j : Fin n) :
    matrixTrace (ι.map (F.atom i)) = matrixTrace (ι.map (F.atom j)) := by
  by_cases hij : i = j
  · subst j
    rfl
  obtain ⟨z, hz, hzsq⟩ := F.exists_normalized_slot hJ hij
  have horth : ι.traceForm (F.atom i) (F.atom j) = 0 := by
    rw [← embedding_trace_product ι, F.orthogonal i j hij, map_zero]
    simp [matrixTrace]
  have horth' : ι.traceForm (F.atom j) (F.atom i) = 0 :=
    (ι.traceForm_symm _ _).trans horth
  have hi := ι.traceForm_associative (F.atom i) z z
  rw [F.mul_atom_slot_left hz, ι.traceForm_smul_left, hzsq, ι.traceForm_symm (F.atom i),
    ι.traceForm_add_left, horth', add_zero] at hi
  have hj := ι.traceForm_associative (F.atom j) z z
  rw [F.mul_atom_slot_right hz, ι.traceForm_smul_left, hzsq, ι.traceForm_symm (F.atom j),
    ι.traceForm_add_left, horth, zero_add] at hj
  rw [← embedding_trace_product ι, ← embedding_trace_product ι, (F.isAtom i).1] at hi
  rw [← embedding_trace_product ι, ← embedding_trace_product ι, (F.isAtom j).1] at hj
  exact hi.symm.trans hj

theorem embedding_frame_trace (hJ : J.IsSimple) (F : J.Frame J.rank) (i : Fin J.rank) :
    matrixTrace (ι.map (F.atom i)) = (d : ℝ) / J.rank := by
  let tr : E →ₗ[ℝ] ℝ := (matrixTraceLinear d).comp ι.map
  have hatom : ∀ j, tr (F.atom j) = tr (F.atom i) := fun j => embedding_frame_trace_eq ι hJ F j i
  have h : (∑ j, tr (F.atom j)) = (d : ℝ) := by
    rw [← map_sum, F.sum_eq_unit]
    change matrixTrace (ι.map J.unit) = _
    rw [ι.unit]
    simp [matrixTrace]
  have hr : (J.rank : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  apply (eq_div_iff hr).mpr
  simp only [hatom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  change (J.rank : ℝ) * matrixTrace (ι.map (F.atom i)) = d at h
  simpa only [mul_comm] using h

theorem embedding_trace (hJ : J.IsSimple) (x : E) :
    matrixTrace (ι.map x) = ((d : ℝ) / J.rank) * J.trace x := by
  obtain ⟨F, a, hx⟩ := J.spectral_resolution_at_rank x
  change x = F.diagonal a at hx
  let tr : E →ₗ[ℝ] ℝ := (matrixTraceLinear d).comp ι.map
  change tr x = _
  rw [hx, F.trace_diagonal, Frame.diagonal, map_sum, Finset.mul_sum]
  simp only [map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change a i * matrixTrace (ι.map (F.atom i)) = _
  rw [embedding_frame_trace ι hJ F i, mul_comm]

theorem embedding_gram (hJ : J.IsSimple) (x y : E) :
    matrixTrace (ι.map x * ι.map y) = ((d : ℝ) / J.rank) * J.traceForm x y :=
  (embedding_trace_product ι x y).symm.trans (embedding_trace ι hJ _)

theorem embedding_posSemidef {x : E} (hx : x ∈ J.cone) : (ι.map x).PosSemidef := by
  obtain ⟨a, rfl⟩ := hx
  rw [ι.map_square]
  have h := Matrix.posSemidef_conjTranspose_mul_self (ι.map a)
  rw [show (ι.map a).conjTranspose = ι.map a from ι.hermitian a] at h
  exact h

theorem embedding_posDef {x : E} (hx : x ∈ J.interiorCone) : (ι.map x).PosDef := by
  have hx' : x ∈ interior J.cone := hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx')
  let ε := r / (2 * (‖J.unit‖ + 1))
  have hε : 0 < ε := div_pos hr (by positivity)
  have hε' : ε * ‖J.unit‖ < r := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖J.unit‖ + 1))]
    nlinarith [norm_nonneg J.unit]
  have hshift : x - ε • J.unit ∈ J.cone := hball (by
    have hd : dist (x - ε • J.unit) x = ‖ε • J.unit‖ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    rw [Metric.mem_ball, hd, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact hε')
  have h := embedding_posSemidef ι hshift
  rw [map_sub, map_smul, ι.unit] at h
  have hp : (ε • (1 : ComplexMatrix d)).PosDef := by
    rw [show ε • (1 : ComplexMatrix d) = Matrix.diagonal (fun _ : Fin d => (ε : ℂ)) by
      ext i j
      by_cases hij : i = j <;> simp [hij]]
    exact Matrix.PosDef.diagonal fun _ => Complex.pos_iff.mpr ⟨hε, rfl⟩
  simpa only [add_comm (ε • (1 : ComplexMatrix d)), sub_add_cancel] using hp.add_posSemidef h

end FiniteMemory.Jordan.EuclideanJordanData
