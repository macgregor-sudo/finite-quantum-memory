module

public import FiniteMemory.Jordan.CliffordLower
public import FiniteMemory.Jordan.SimpleTraceForm
public import FiniteMemory.Jordan.StructureDimensions
public import FiniteMemory.Capacity.EmbeddingBound

/-! The Clifford lower bound for the least size on rank-two Euclidean Jordan
algebras, derived from their trace-free multiplication. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped InnerProductSpace BigOperators

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E}

local notation "L" => J.product.product

theorem embedding_dim_lower_of_clifford {d m : ℕ} (e : FaithfulHermitianJordanEmbedding J.product d)
    (hJ : J.IsSimple) (x : Fin m → E) (hs : ∀ i, L (x i) (x i) = J.unit)
    (ho : ∀ i j, i ≠ j → L (x i) (x j) = 0) : 2 ^ (m / 2) ≤ d := by
  have hd : 0 < d := embedding_dim_pos e hJ
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let X (i : Fin m) := (e.map (x i)).toLin'
  have hX (i : Fin m) : X i * X i = 1 := by
    change Matrix.toLinAlgEquiv' (e.map (x i)) * Matrix.toLinAlgEquiv' (e.map (x i)) = 1
    rw [← map_mul, ← e.map_square, hs, e.unit, map_one]
  have hanti (i j : Fin m) (hij : i ≠ j) : X i * X j = -(X j * X i) := by
    have hh := e.jordan (x i) (x j)
    rw [ho i j hij, map_zero] at hh
    have hz := (smul_eq_zero.mp hh.symm).resolve_left (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have he := eq_neg_of_add_eq_zero_left hz
    change Matrix.toLinAlgEquiv' (e.map (x i)) * Matrix.toLinAlgEquiv' (e.map (x j)) = _
    rw [← map_mul, he, map_neg, map_mul]
    rfl
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    spin_finrank_lower_bound X hX hanti

private theorem rankTwo_traceless_square (hr : J.rank = 2) {x : E} (hx : J.trace x = 0) :
    L x x = (J.traceForm x x / 2) • J.unit := by
  have h := J.spectral_resolution_at_rank x
  rw [hr] at h
  obtain ⟨F, a, hx'⟩ := h
  change x = F.diagonal a at hx'
  have ht := hx
  rw [hx', F.trace_diagonal, Fin.sum_univ_two] at ht
  have hdiag : L x x = (a 0 ^ 2) • J.unit := by
    rw [hx', F.diagonal_square, ← F.sum_eq_unit, Finset.smul_sum, Frame.diagonal]
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i
    · rfl
    · congr 1
      change a 1 ^ 2 = a 0 ^ 2
      rw [show a 1 = -a 0 by linarith]
      ring
  rw [traceForm, hdiag, map_smul, smul_eq_mul, J.trace_unit, hr, Nat.cast_ofNat,
    show a 0 ^ 2 * 2 / 2 = a 0 ^ 2 by ring]

theorem rankTwo_traceless_product (hr : J.rank = 2) {x y : E}
    (hx : J.trace x = 0) (hy : J.trace y = 0) :
    L x y = (J.traceForm x y / 2) • J.unit := by
  have ha : J.trace (x + y) = 0 := by rw [map_add, hx, hy, zero_add]
  have h := rankTwo_traceless_square (J := J) hr ha
  have h₁ := rankTwo_traceless_square (J := J) hr hx
  have h₂ := rankTwo_traceless_square (J := J) hr hy
  simp only [traceForm, map_add, LinearMap.add_apply, J.product.commutative y x] at h h₁ h₂ ⊢
  linear_combination (norm := module) (1 / 2 : ℝ) • (h - h₁ - h₂)

/-- The lower bound for the Lorentz cone in real dimension `1 + m`, using
its simple rank-two Jordan product. -/
theorem spin_embedding_dim_lower {d : ℕ} (e : FaithfulHermitianJordanEmbedding J.product d)
    (hJ : J.IsSimple) (hr : J.rank = 2) : 2 ^ ((finrank ℝ E - 1) / 2) ≤ d := by
  let b := stdOrthonormalBasis ℝ J.traceless
  let c := ⟪J.unit, J.unit⟫_ℝ
  have hc : 0 < c := real_inner_self_pos.mpr hJ.1
  let x (i : Fin (finrank ℝ J.traceless)) : E := Real.sqrt c • (b i).val
  have hxt (i : Fin (finrank ℝ J.traceless)) : J.trace (x i) = 0 := by
    have hm : J.trace (b i).val = 0 := (b i).property
    simp only [x, map_smul, hm, smul_zero]
  have hform (i j : Fin (finrank ℝ J.traceless)) : J.traceForm (x i) (x j) / 2 = if i = j then 1 else 0 := by
    have h := J.inner_eq_unitScale_traceForm hJ (x i) (x j)
    have hb := (orthonormal_iff_ite.mp b.orthonormal) i j
    change ⟪(b i).val, (b j).val⟫_ℝ = _ at hb
    rw [J.trace_unit, hr, Nat.cast_ofNat] at h
    change ⟪Real.sqrt c • (b i).val, Real.sqrt c • (b j).val⟫_ℝ =
      (c / 2) * J.traceForm (x i) (x j) at h
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hc.le, hb] at h
    apply (mul_left_cancel₀ hc.ne')
    calc
      c * (J.traceForm (x i) (x j) / 2) = (c / 2) * J.traceForm (x i) (x j) := by ring
      _ = _ := h.symm
  have hs (i : Fin (finrank ℝ J.traceless)) : L (x i) (x i) = J.unit := by
    rw [rankTwo_traceless_product hr (hxt i) (hxt i), hform]
    simp
  have ho (i j : Fin (finrank ℝ J.traceless)) (hij : i ≠ j) : L (x i) (x j) = 0 := by
    rw [rankTwo_traceless_product hr (hxt i) (hxt j), hform]
    simp [hij]
  have h := embedding_dim_lower_of_clifford e hJ x hs ho
  rwa [Nat.sub_eq_of_eq_add (J.finrank_traceless_add_one hJ).symm]

end FiniteMemory.Jordan.EuclideanJordanData
