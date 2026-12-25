module

public import FiniteMemory.Lift.Triangular

/-! Block diagonal scaling of the lift of size twelve. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential
open scoped Matrix BigOperators

def blockScale (a b c : ℝ) : NativeLiftMatrix :=
  Matrix.diagonal fun r : BlockIndex => r.elim (fun _ => (a : ℂ))
    (Sum.elim (fun _ => (b : ℂ)) (fun _ => (c : ℂ)))

theorem blockScale_conjTranspose (a b c : ℝ) : (blockScale a b c)ᴴ = blockScale a b c := by
  apply Matrix.ext
  intro r s
  by_cases h : r = s
  · subst s
    rcases r with ⟨⟩ | r | r <;> simp [blockScale]
  · simp [blockScale, h, Ne.symm h]

theorem blockScale_mul_rankOneX (a b c : ℝ) (w v : Octonion) (t : ℝ) :
    blockScale a b c * rankOneX w v t = rankOneX (a • w) (b • v) (c*t) := by
  apply Matrix.ext
  intro r k
  rw [blockScale, Matrix.diagonal_mul]
  rcases r with ⟨⟩ | r | r
  · exact (rowC_smul a w k).symm
  · simp [rankOneX, blockA, octonionMul_smul_right, rowC_smul]
  · by_cases h : r = k <;> simp [rankOneX,h]

theorem rankOneYAdjoint_mul_blockScale (a b c ell : ℝ) (u v : Octonion) :
    rankOneYAdjoint ell u v * blockScale a b c =
      rankOneYAdjoint (ell*a) (b • u) (c • v) := by
  apply Matrix.ext
  intro k r
  rw [blockScale, Matrix.mul_diagonal]
  rcases r with ⟨⟩ | r | r
  · simp [rankOneYAdjoint]
  · simp only [rankOneYAdjoint, Sum.elim_inr, Sum.elim_inl, octonionConj_smul, rowB_smul]
    rw [mul_comm]
  · simp only [rankOneYAdjoint, Sum.elim_inr, octonionConj_smul, rowC_smul]
    rw [mul_comm]

private theorem blockScale_rankOneR (a b c : ℝ) (r : RowParameters) :
    blockScale a b c * rankOneR r.1 r.2.1 r.2.2 * (blockScale a b c)ᴴ =
      rankOneR (a • r.1) (b • r.2.1) (c*r.2.2) := by
  simp only [rankOneR, ← blockScale_mul_rankOneX, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem blockScale_rankOneQ (a b c : ℝ) (r : ColumnParameters) :
    (blockScale a b c)ᴴ * rankOneQ r.1 r.2.1 r.2.2 * blockScale a b c =
      rankOneQ (r.1*a) (b • r.2.1) (c • r.2.2) := by
  simp only [rankOneQ, ← rankOneYAdjoint_mul_blockScale, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem blockScale_preserves_rawSlice (a b c : ℝ) (X : rawSlice) :
    blockCongruence (blockScale a b c) X.val ∈ rawSlice :=
  blockCongruence_mem_rawSlice _ (fun r =>
    ⟨(a • r.1,b • r.2.1,c*r.2.2),blockScale_rankOneR a b c r⟩) X

def blockScaleAction (a b c : ℝ) : Module.End ℝ rawSlice :=
  blockSliceAction (blockScale a b c) (blockScale_preserves_rawSlice a b c)

theorem blockScaleAction_preserves_kernel (a b c : ℝ) :
    LinearMap.ker blockProjection ≤ LinearMap.ker (blockProjection.comp (blockScaleAction a b c)) :=
  blockSliceAction_preserves_kernel _ _ (fun r =>
    ⟨(r.1*a,b • r.2.1,c • r.2.2),blockScale_rankOneQ a b c r⟩)

def nativeBlockScale (a b c : ℝ) : Module.End ℝ Albert :=
  blockProjection.liftOfSurjective blockProjection_surjective
    ⟨blockProjection.comp (blockScaleAction a b c),blockScaleAction_preserves_kernel a b c⟩

theorem nativeBlockScale_intertwines (a b c : ℝ) (X : rawSlice) :
    nativeBlockScale a b c (blockProjection X) = blockProjection (blockScaleAction a b c X) :=
  LinearMap.equivOfSurjective_apply blockProjection_surjective _

theorem nativeBlockScale_rowDyad (a b c : ℝ) (r : RowParameters) :
    nativeBlockScale a b c (rowDyad r) = rowDyad (a • r.1,b • r.2.1,c*r.2.2) := by
  let X : rawSlice := ⟨rankOneR r.1 r.2.1 r.2.2, Submodule.subset_span ⟨r,rfl⟩⟩
  rw [← blockProjection_rankOneR X r rfl,nativeBlockScale_intertwines]
  exact blockProjection_rankOneR _ (a • r.1,b • r.2.1,c*r.2.2) (blockScale_rankOneR a b c r)

theorem blockScale_mul (a b c a' b' c' : ℝ) :
    blockScale a b c * blockScale a' b' c' = blockScale (a*a') (b*b') (c*c') := by
  simp only [blockScale, Matrix.diagonal_mul_diagonal]
  congr 1
  funext r
  rcases r with ⟨⟩ | r | r <;> simp

theorem blockScale_one : blockScale 1 1 1 = 1 := by
  change Matrix.diagonal _ = Matrix.diagonal (fun _ => (1 : ℂ))
  congr 1
  funext r
  rcases r with ⟨⟩ | r | r <;> simp

def blockScaleUnit (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : NativeLiftMatrixˣ where
  val := blockScale a b c
  inv := blockScale a⁻¹ b⁻¹ c⁻¹
  val_inv := by rw [blockScale_mul,mul_inv_cancel₀ ha,mul_inv_cancel₀ hb,mul_inv_cancel₀ hc,blockScale_one]
  inv_val := by rw [blockScale_mul,inv_mul_cancel₀ ha,inv_mul_cancel₀ hb,inv_mul_cancel₀ hc,blockScale_one]

/-- The real diagonal and octonionic shear factors have the exact
upper block-triangular semidirect product rule. -/
theorem blockScale_mul_triangularShear (a b c : ℝ)
    (hb : b ≠ 0) (hc : c ≠ 0) (u z y : Octonion) :
    blockScale a b c * triangularShear u z y =
      triangularShear ((a/b) • u) ((a/c) • z) ((b/c) • y) * blockScale a b c := by
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  apply Matrix.ext
  intro r s
  simp only [blockScale,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rcases r with ⟨⟩ | r | r <;> rcases s with ⟨⟩ | s | s <;>
    simp [triangularShear,rowB_smul,rowC_smul,blockA_smul,mul_comm]
  all_goals field_simp [hbc,hcc]

end FiniteMemory.Lift
