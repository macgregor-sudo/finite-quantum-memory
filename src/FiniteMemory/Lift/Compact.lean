module

public import FiniteMemory.Lift.CompactRows
public import Mathlib.Data.Matrix.Block

/-! The unitary lift, of size twelve, of the oriented-plane related-triple action. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Jordan
open scoped Matrix BigOperators

private theorem rowB_vecMul_blockA (u v : Octonion) :
    rowB u ᵥ* blockA v = rowC (octonionMul u v) := by
  funext k
  exact rowB_mul_blockA u v k

private theorem triality_blockA_covariance (g : PlaneTriality) (v : Octonion) :
    trialityMatrixB g * blockA (g.slot23 v) = blockA v * trialityMatrixC g := by
  apply Matrix.ext_of_single_vecMul
  intro j
  rw [← rowB_leftBasis j, ← Matrix.vecMul_vecMul, rowB_vecMul_trialityMatrixB,
    rowB_vecMul_blockA, g.slot_product, ← Matrix.vecMul_vecMul,
    rowB_vecMul_blockA,rowC_vecMul_trialityMatrixC]

private theorem triality_blockA_action (g : PlaneTriality) (v : Octonion) :
    (trialityMatrixB g)ᴴ * blockA v = blockA (g.slot23 v) * (trialityMatrixC g)ᴴ := by
  calc
    _ = (trialityMatrixB g)ᴴ * (blockA v * trialityMatrixC g) * (trialityMatrixC g)ᴴ := by
      simp [Matrix.mul_assoc,trialityMatrixC_mul_conjTranspose]
    _ = _ := by
      rw [← triality_blockA_covariance, ← Matrix.mul_assoc (trialityMatrixB g)ᴴ,
        trialityMatrixB_conjTranspose_mul]
      simp

/-- The pinned unitary congruence implementing the intrinsic compact subgroup. -/
def compactLiftMatrix (g : PlaneTriality) : NativeLiftMatrix :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0
    (Matrix.fromBlocks (trialityMatrixB g)ᴴ 0 0 (trialityMatrixC g)ᴴ)

theorem compactLiftMatrix_mul_conjTranspose (g : PlaneTriality) :
    compactLiftMatrix g * (compactLiftMatrix g)ᴴ = 1 := by
  simp [compactLiftMatrix,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_one,trialityMatrixB_conjTranspose_mul,trialityMatrixC_conjTranspose_mul]

theorem compactLiftMatrix_conjTranspose_mul (g : PlaneTriality) :
    (compactLiftMatrix g)ᴴ * compactLiftMatrix g = 1 :=
  mul_eq_one_comm.mp (compactLiftMatrix_mul_conjTranspose g)

theorem compactLiftMatrix_mul_rankOneX (g : PlaneTriality) (w v : Octonion) (t : ℝ) :
    compactLiftMatrix g * rankOneX w v t =
      rankOneX (g.slot13 w) (g.slot23 v) t * (trialityMatrixC g)ᴴ := by
  have hC : rowC (g.slot13 w) ᵥ* (trialityMatrixC g)ᴴ = rowC w := by
    rw [← rowC_vecMul_trialityMatrixC, Matrix.vecMul_vecMul, trialityMatrixC_mul_conjTranspose,
      Matrix.vecMul_one]
  have hA := triality_blockA_action g v
  apply Matrix.ext
  intro r k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rcases r with ⟨⟩ | r | r
  · simp only [Fintype.sum_sum_type, Fintype.sum_unique, compactLiftMatrix, Matrix.fromBlocks,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.one_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, rankOneX]
    simp only [ite_true,one_mul]
    change rowC w k = (rowC (g.slot13 w) ᵥ* (trialityMatrixC g)ᴴ) k
    exact (congrFun hC k).symm
  · simp only [Fintype.sum_sum_type, compactLiftMatrix, Matrix.fromBlocks,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, rankOneX]
    exact congrFun (congrFun hA r) k
  · simp only [Fintype.sum_sum_type, compactLiftMatrix, Matrix.fromBlocks,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, rankOneX]
    simp [ite_mul, mul_comm]

theorem compactLiftMatrix_rankOneR (g : PlaneTriality) (w v : Octonion) (t : ℝ) :
    compactLiftMatrix g * rankOneR w v t * (compactLiftMatrix g)ᴴ =
      rankOneR (g.slot13 w) (g.slot23 v) t := by
  let G := compactLiftMatrix g
  let X := rankOneX (g.slot13 w) (g.slot23 v) t
  let V := trialityMatrixC g
  calc
    _ = (G * rankOneX w v t) * (G * rankOneX w v t)ᴴ := by
      simp [G,rankOneR,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = (X * Vᴴ) * (X * Vᴴ)ᴴ := by rw [compactLiftMatrix_mul_rankOneX]
    _ = _ := by
      simp [rankOneR,X,V,Matrix.conjTranspose_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc (trialityMatrixC g)ᴴ,trialityMatrixC_conjTranspose_mul]

theorem planeTrialityNative_apply (g : PlaneTriality) (x : Albert) :
    (planeTrialityNative g).linearEquiv x =
      (x.1, ![g.slot12 (x.2 0),g.slot13 (x.2 1),g.slot23 (x.2 2)]) := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

theorem planeTrialityNative_rowDyad (g : PlaneTriality) (w v : Octonion) (t : ℝ) :
    (planeTrialityNative g).linearEquiv (rowDyad (w,v,t)) =
      rowDyad (g.slot13 w,g.slot23 v,t) := by
  rw [planeTrialityNative_apply]
  apply Prod.ext
  · funext i
    fin_cases i
    · change octNormSq w = octNormSq (g.slot13 w)
      exact (g.slot13_norm w).symm
    · change octNormSq v = octNormSq (g.slot23 v)
      exact (g.slot23_norm v).symm
    · rfl
  · funext i
    fin_cases i
    · exact (g.related.cross01 w v).symm
    · change g.slot13 (octonionMul w (octonionConj (octonionScalar t))) =
        octonionMul (g.slot13 w) (octonionConj (octonionScalar t))
      rw [octonionConj_scalar, octonionMul_scalar_right, octonionMul_scalar_right, map_smul]
    · change g.slot23 (octonionMul v (octonionConj (octonionScalar t))) =
        octonionMul (g.slot23 v) (octonionConj (octonionScalar t))
      rw [octonionConj_scalar, octonionMul_scalar_right, octonionMul_scalar_right, map_smul]

theorem compactLift_preserves_slice (g : PlaneTriality) (X : rawSlice) :
    blockCongruence (compactLiftMatrix g) X.val ∈ rawSlice :=
  blockCongruence_mem_rawSlice _ (fun r =>
    ⟨(g.slot13 r.1,g.slot23 r.2.1,r.2.2),compactLiftMatrix_rankOneR g r.1 r.2.1 r.2.2⟩) X

def compactSliceAction (g : PlaneTriality) : Module.End ℝ rawSlice :=
  blockSliceAction (compactLiftMatrix g) (compactLift_preserves_slice g)

/-- The unitary action intertwines the original frame-fixing Albert
automorphism on the entire real slice, including its projection kernel. -/
theorem compactLift_intertwines (g : PlaneTriality) (X : rawSlice) :
    blockProjection (compactSliceAction g X) = (planeTrialityNative g).linearEquiv (blockProjection X) := by
  let S := blockProjection.comp (compactSliceAction g)
  let T := (planeTrialityNative g).linearEquiv.toLinearMap.comp blockProjection
  change S X = T X
  refine Submodule.span_induction (p := fun Y hY => S ⟨Y,hY⟩ = T ⟨Y,hY⟩) ?_ ?_ ?_ ?_ X.prop
  · rintro _ ⟨r,rfl⟩
    let Y : rawSlice := ⟨gramX r * (gramX r)ᴴ, Submodule.subset_span ⟨r,rfl⟩⟩
    have h₁ : blockProjection Y = rowDyad r := blockProjection_rankOneR Y r rfl
    have h₂ : blockProjection (compactSliceAction g Y) =
        rowDyad (g.slot13 r.1,g.slot23 r.2.1,r.2.2) :=
      blockProjection_rankOneR _ _ (compactLiftMatrix_rankOneR g r.1 r.2.1 r.2.2)
    change blockProjection (compactSliceAction g Y) =
      (planeTrialityNative g).linearEquiv (blockProjection Y)
    rw [h₁,h₂,planeTrialityNative_rowDyad]
  · change S 0 = T 0
    rw [map_zero,map_zero]
  · intro x y hx hy h₁ h₂
    change S (⟨x,hx⟩ + ⟨y,hy⟩) = T (⟨x,hx⟩ + ⟨y,hy⟩)
    rw [map_add,map_add,h₁,h₂]
  · intro a x hx h
    change S (a • ⟨x,hx⟩) = T (a • ⟨x,hx⟩)
    rw [map_smul,map_smul,h]

theorem compactLift_preserves_kernel (g : PlaneTriality) :
    LinearMap.ker blockProjection ≤ LinearMap.ker (blockProjection.comp (compactSliceAction g)) := by
  intro X hX
  apply LinearMap.mem_ker.mpr
  change blockProjection (compactSliceAction g X) = 0
  rw [compactLift_intertwines, LinearMap.mem_ker.mp hX, map_zero]

private theorem trialityMatrixC_comp (g h : PlaneTriality) :
    trialityMatrixC (g.comp h) = trialityMatrixC h * trialityMatrixC g := by
  apply Matrix.ext_of_single_vecMul
  intro i
  obtain ⟨x,hx⟩ := rowCCoordinates.surjective (Pi.single i 1)
  change rowC x = Pi.single i 1 at hx
  rw [← hx, rowC_vecMul_trialityMatrixC, ← Matrix.vecMul_vecMul,
    rowC_vecMul_trialityMatrixC,rowC_vecMul_trialityMatrixC,PlaneTriality.comp_slot13]

private theorem trialityMatrixB_comp (g h : PlaneTriality) :
    trialityMatrixB (g.comp h) = trialityMatrixB h * trialityMatrixB g := by
  apply Matrix.ext_of_single_vecMul
  intro i
  rw [← rowB_leftBasis i, rowB_vecMul_trialityMatrixB, ← Matrix.vecMul_vecMul,
    rowB_vecMul_trialityMatrixB,rowB_vecMul_trialityMatrixB,PlaneTriality.comp_slot12]

/-- The compact congruence matrices multiply in the order of the
associated frame-fixing automorphisms. -/
theorem compactLiftMatrix_comp (g h : PlaneTriality) :
    compactLiftMatrix (g.comp h) = compactLiftMatrix g * compactLiftMatrix h := by
  simp [compactLiftMatrix, trialityMatrixB_comp, trialityMatrixC_comp,
    Matrix.conjTranspose_mul,Matrix.fromBlocks_multiply]

theorem planeTrialityNative_comp (g h : PlaneTriality) (x : Albert) :
    (planeTrialityNative (g.comp h)).linearEquiv x =
      (planeTrialityNative g).linearEquiv ((planeTrialityNative h).linearEquiv x) := by
  let y : Albert := (x.1, ![h.slot12 (x.2 0),h.slot13 (x.2 1),h.slot23 (x.2 2)])
  have h₁ : (planeTrialityNative h).linearEquiv x = y := planeTrialityNative_apply h x
  rw [h₁]
  exact (planeTrialityNative_apply (g.comp h) x).trans (planeTrialityNative_apply g y).symm

private theorem reindex_mul (X Y : NativeLiftMatrix) :
    nativeReindex (X*Y) = nativeReindex X * nativeReindex Y :=
  (Matrix.submatrix_mul_equiv X Y blockIndexEquiv.symm
    blockIndexEquiv.symm blockIndexEquiv.symm).symm

private theorem reindex_conjTranspose (X : NativeLiftMatrix) :
    nativeReindex Xᴴ = (nativeReindex X)ᴴ := rfl

private theorem reindex_one : nativeReindex 1 = 1 := by
  apply Matrix.ext
  intro i j
  change (1 : NativeLiftMatrix) (blockIndexEquiv.symm i) (blockIndexEquiv.symm j) =
    (1 : ComplexMatrix 12) i j
  simp [Matrix.one_apply,blockIndexEquiv.symm.injective.eq_iff]

def compactLiftTwelve (g : PlaneTriality) : ComplexMatrix 12 :=
  nativeReindex (compactLiftMatrix g)

theorem compactLiftTwelve_unitary (g : PlaneTriality) :
    compactLiftTwelve g * (compactLiftTwelve g)ᴴ = 1 ∧
      (compactLiftTwelve g)ᴴ * compactLiftTwelve g = 1 := by
  unfold compactLiftTwelve
  rw [← reindex_conjTranspose, ← reindex_mul, ← reindex_mul,
    compactLiftMatrix_mul_conjTranspose,compactLiftMatrix_conjTranspose_mul,reindex_one]
  exact ⟨rfl,rfl⟩

theorem compactLiftTwelve_comp (g h : PlaneTriality) :
    compactLiftTwelve (g.comp h) = compactLiftTwelve g * compactLiftTwelve h := by
  rw [compactLiftTwelve,compactLiftMatrix_comp,reindex_mul]
  rfl

/-- The unitary is a lift on the same slice as the psd lift of `twelveProjectedCone_certificate`. -/
theorem compactLiftTwelve_intertwines (g : PlaneTriality) (X : twelveSlice) :
    ∃ Y : twelveSlice, Y.val = compactLiftTwelve g * X.val * (compactLiftTwelve g)ᴴ ∧
      twelveProjection Y = (planeTrialityNative g).linearEquiv (twelveProjection X) := by
  let Z := reindexSlice.symm X
  have hz : reindexSlice Z = X := reindexSlice.apply_symm_apply X
  have hzval : nativeReindex Z.val = X.val := congrArg Subtype.val hz
  refine ⟨reindexSlice (compactSliceAction g Z),?_,?_⟩
  · change nativeReindex
        (compactLiftMatrix g * Z.val * (compactLiftMatrix g)ᴴ) = _
    rw [reindex_mul,reindex_mul,reindex_conjTranspose,hzval]
    rfl
  · have h := compactLift_intertwines g Z
    change twelveProjection (reindexSlice (compactSliceAction g Z)) =
      (planeTrialityNative g).linearEquiv (twelveProjection (reindexSlice Z)) at h
    rwa [hz] at h

end FiniteMemory.Lift
