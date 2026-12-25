module

public import FiniteMemory.Lift.SlicePolarization

/-! The upper triangular octonionic shear on the lift blocks. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential
open scoped Matrix BigOperators

/-- The upper triangular shear with the (1+7+4) diagonal blocks equal to identity. -/
def triangularShear (u z y : Octonion) : NativeLiftMatrix := fun r c =>
  match r,c with
  | .inl _, .inl _ => 1
  | .inl _, .inr (.inl c) => rowB u c
  | .inl _, .inr (.inr c) => rowC z c
  | .inr (.inl r), .inr (.inl c) => if r = c then 1 else 0
  | .inr (.inl r), .inr (.inr c) => blockA y r c
  | .inr (.inr r), .inr (.inr c) => if r = c then 1 else 0
  | _, _ => 0

private theorem blockA_add (x y : Octonion) (j : Fin 7) (k : Fin 4) :
    blockA (x + y) j k = blockA x j k + blockA y j k := by
  simp only [blockA, octonionMul_add_right, rowC_add]

theorem blockA_smul (t : ℝ) (x : Octonion) (j : Fin 7) (k : Fin 4) :
    blockA (t • x) j k = (t : ℂ) * blockA x j k := by
  simp only [blockA, octonionMul_smul_right, rowC_smul]

/-- The shear changes the two octonion coordinates `w`, `v` of the Gram factor
`rankOneX w v t`. The last coordinate `t` is real (the real pivot). -/
theorem triangularShear_mul_rankOneX (u z y w v : Octonion) (t : ℝ) :
    triangularShear u z y * rankOneX w v t =
      rankOneX (w + octonionMul u v + t • z) (v + t • y) t := by
  ext j k
  rw [Matrix.mul_apply]
  rcases j with ⟨⟩ | j | j
  · simp only [Fintype.sum_sum_type, Fintype.sum_unique, triangularShear,
      rankOneX, Sum.elim_inl, Sum.elim_inr, one_mul, rowC_add, rowC_smul, rowB_mul_blockA]
    rw [Finset.sum_eq_single k]
    · simp [add_assoc, mul_comm]
    · intro c _ hc
      simp [hc]
    · simp
  · simp only [Fintype.sum_sum_type, Fintype.sum_unique, triangularShear,
      rankOneX, Sum.elim_inl, Sum.elim_inr, zero_mul, zero_add, blockA_add, blockA_smul]
    rw [Finset.sum_eq_single j, Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro c _ hc
      simp [hc]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  · simp only [Fintype.sum_sum_type, triangularShear,
      rankOneX, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp

/-- Congruence lifts every elementary row shear on the generators, which represent rank-one
elements `xx*`. -/
theorem triangularShear_rankOneR (u z y w v : Octonion) (t : ℝ) :
    triangularShear u z y * rankOneR w v t * (triangularShear u z y)ᴴ =
      rankOneR (w + octonionMul u v + t • z) (v + t • y) t := by
  calc
    _ = (triangularShear u z y * rankOneX w v t) *
        (triangularShear u z y * rankOneX w v t)ᴴ := by
      simp [rankOneR, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [triangularShear_mul_rankOneX]; rfl


@[local simp] private theorem fst_add (x y : Octonion) : (x+y).1 = x.1 + y.1 := rfl
@[local simp] private theorem snd_add (x y : Octonion) : (x+y).2 = x.2 + y.2 := rfl
@[local simp] private theorem fst_smul (t : ℝ) (x : Octonion) : (t • x).1 = t • x.1 := rfl
@[local simp] private theorem snd_smul (t : ℝ) (x : Octonion) : (t • x).2 = t • x.2 := rfl

theorem rowB_add (u v : Octonion) (j : Fin 7) :
    rowB (u + v) j = rowB u j + rowB v j := by
  fin_cases j <;> apply Complex.ext <;> simp [rowB, add_comm]

theorem rowB_smul (t : ℝ) (u : Octonion) (j : Fin 7) :
    rowB (t • u) j = (t : ℂ) * rowB u j := by
  fin_cases j <;> apply Complex.ext <;> simp [rowB, mul_neg]

/-- The dual family, with real first coordinate, is closed under the same action on its row
factors. -/
theorem rankOneYAdjoint_mul_triangularShear (u z y w v : Octonion) (a : ℝ) :
    rankOneYAdjoint a w v * triangularShear u z y =
      rankOneYAdjoint a (w + a • octonionConj u)
        (v + octonionMul (octonionConj y) w + a • octonionConj z) := by
  ext r j
  rw [Matrix.mul_apply]
  rcases r with ⟨⟩
  rcases j with ⟨⟩ | j | j
  · simp [Fintype.sum_sum_type, rankOneYAdjoint, triangularShear]
  · simp only [Fintype.sum_sum_type, Fintype.sum_unique, rankOneYAdjoint,
      triangularShear, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero,
      octonionConj_add, octonionConj_smul, octonionConj_conj, rowB_add, rowB_smul]
    rw [Finset.sum_eq_single j]
    · simp [add_comm]
    · intro b _ hb
      simp [hb]
    · simp
  · simp only [Fintype.sum_sum_type, Fintype.sum_unique, rankOneYAdjoint, triangularShear,
      Sum.elim_inl, Sum.elim_inr, rowB_mul_blockA, octonionConj_add, octonionConj_smul,
      octonionConj_conj, octonionConj_mul, rowC_add, rowC_smul]
    rw [Finset.sum_eq_single j]
    · simp [add_comm]
    · intro b _ hb
      simp [hb]
    · simp

def blockCongruence (G : NativeLiftMatrix) : NativeLiftMatrix →ₗ[ℝ] NativeLiftMatrix where
  toFun X := G * X * Gᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

theorem blockCongruence_mem_rawSlice (G : NativeLiftMatrix)
    (h : ∀ r : RowParameters, ∃ s : RowParameters,
      G * rankOneR r.1 r.2.1 r.2.2 * Gᴴ = rankOneR s.1 s.2.1 s.2.2) (X : rawSlice) :
    blockCongruence G X.val ∈ rawSlice := by
  have hmap : rawSlice ≤ rawSlice.comap (blockCongruence G) := by
    unfold rawSlice
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    obtain ⟨s,hs⟩ := h r
    change G * rankOneR r.1 r.2.1 r.2.2 * Gᴴ ∈ rawSlice
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self
      (f := fun q : RowParameters => gramX q * (gramX q)ᴴ) s)
  exact hmap X.prop

abbrev triangularCongruence (u z y : Octonion) := blockCongruence (triangularShear u z y)

/-- The complete real slice is invariant under the upper triangular shear. -/
theorem triangularCongruence_mem_rawSlice (u z y : Octonion) (X : rawSlice) :
    triangularCongruence u z y X.val ∈ rawSlice :=
  blockCongruence_mem_rawSlice _ (fun r =>
    ⟨(r.1 + octonionMul u r.2.1 + r.2.2 • z,r.2.1 + r.2.2 • y,r.2.2),
      triangularShear_rankOneR u z y r.1 r.2.1 r.2.2⟩) X

theorem rawSlice_reindex : rawSlice.map nativeReindex.toLinearMap = twelveSlice := by
  rw [rawSlice_eq, twelveSlice_span_coeffs, Submodule.map_span, ← Set.range_comp]
  rfl

def reindexSlice : rawSlice ≃ₗ[ℝ] twelveSlice :=
  (nativeReindex.submoduleMap rawSlice).trans (LinearEquiv.ofEq _ _ rawSlice_reindex)

/-- The lift projection expressed in the unreindexed block coordinates. -/
def blockProjection : rawSlice →ₗ[ℝ] Albert :=
  twelveProjection.comp reindexSlice.toLinearMap

theorem blockProjection_surjective : Function.Surjective blockProjection :=
  twelveProjection_surjective.comp reindexSlice.surjective

theorem blockProjection_rankOneR (X : rawSlice) (r : RowParameters)
    (hX : X.val = rankOneR r.1 r.2.1 r.2.2) : blockProjection X = rowDyad r := by
  have h : reindexSlice X = ⟨rowMatrix r, Submodule.subset_span (Set.mem_range_self r)⟩ := by
    apply Subtype.ext
    change nativeReindex X.val = rowMatrix r
    rw [hX]
    rfl
  change twelveProjection (reindexSlice X) = _
  rw [h]
  exact twelveProjection_row r

private theorem blockProjection_pairing (X : rawSlice) (c : ColumnParameters) :
    pairAlbert (blockProjection X) c =
      ((rankOneQ c.1 c.2.1 c.2.2) * X.val).trace.re := by
  have h := congrFun (pairProjection (reindexSlice X)) c
  change pairAlbert (blockProjection X) c =
    ((colMatrix c * nativeReindex X.val).trace).re at h
  rw [h]
  unfold colMatrix
  change (((rankOneQ c.1 c.2.1 c.2.2).submatrix blockIndexEquiv.symm blockIndexEquiv.symm *
      X.val.submatrix blockIndexEquiv.symm blockIndexEquiv.symm).trace).re = _
  rw [Matrix.submatrix_mul_equiv _ _ blockIndexEquiv.symm blockIndexEquiv.symm blockIndexEquiv.symm]
  exact congrArg Complex.re (Equiv.sum_comp blockIndexEquiv.symm
    (fun i => (((rankOneQ c.1 c.2.1 c.2.2) * X.val) i i)))

def blockSliceAction (G : NativeLiftMatrix)
    (hG : ∀ X : rawSlice, blockCongruence G X.val ∈ rawSlice) : Module.End ℝ rawSlice :=
  ((blockCongruence G).comp rawSlice.subtype).codRestrict rawSlice hG

theorem blockSliceAction_preserves_kernel (G : NativeLiftMatrix)
    (hG : ∀ X : rawSlice, blockCongruence G X.val ∈ rawSlice)
    (h : ∀ c : ColumnParameters, ∃ d : ColumnParameters,
      Gᴴ * rankOneQ c.1 c.2.1 c.2.2 * G = rankOneQ d.1 d.2.1 d.2.2) :
    LinearMap.ker blockProjection ≤
      LinearMap.ker (blockProjection.comp (blockSliceAction G hG)) := by
  intro X hX
  have hx : blockProjection X = 0 := LinearMap.mem_ker.mp hX
  apply LinearMap.mem_ker.mpr
  change blockProjection (blockSliceAction G hG X) = 0
  apply pairAlbert_injective
  apply funext
  intro c
  obtain ⟨d,hd⟩ := h c
  rw [blockProjection_pairing, map_zero]
  change ((rankOneQ c.1 c.2.1 c.2.2 * (G * X.val * Gᴴ)).trace).re = 0
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ Gᴴ]
  simp only [← Matrix.mul_assoc]
  rw [hd, ← blockProjection_pairing X d, hx, map_zero]
  rfl

/-- A shear acts as a real endomorphism of the block-coordinate slice. -/
def triangularSliceAction (u z y : Octonion) : Module.End ℝ rawSlice :=
  blockSliceAction (triangularShear u z y) (triangularCongruence_mem_rawSlice u z y)

private theorem triangularShear_dual_effect (u z y : Octonion) (c : ColumnParameters) :
    (triangularShear u z y)ᴴ * rankOneQ c.1 c.2.1 c.2.2 * triangularShear u z y =
      rankOneQ c.1 (c.2.1 + c.1 • octonionConj u)
        (c.2.2 + octonionMul (octonionConj y) c.2.1 + c.1 • octonionConj z) := by
  unfold rankOneQ
  rw [← rankOneYAdjoint_mul_triangularShear u z y]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The shear preserves the 21-dimensional projection kernel because
its contragredient action preserves the family of dual factors with real first coordinate. -/
theorem triangularSliceAction_preserves_kernel (u z y : Octonion) :
    LinearMap.ker blockProjection ≤ LinearMap.ker (blockProjection.comp
      (triangularSliceAction u z y)) :=
  blockSliceAction_preserves_kernel _ _ (fun c =>
    ⟨(c.1, c.2.1 + c.1 • octonionConj u,
      c.2.2 + octonionMul (octonionConj y) c.2.1 + c.1 • octonionConj z),
      triangularShear_dual_effect u z y c⟩)

/-- The unique map induced by an upper triangular shear. -/
def nativeTriangularAction (u z y : Octonion) : Module.End ℝ Albert :=
  blockProjection.liftOfSurjective blockProjection_surjective
    ⟨blockProjection.comp (triangularSliceAction u z y),
      triangularSliceAction_preserves_kernel u z y⟩

theorem nativeTriangularAction_intertwines (u z y : Octonion) (X : rawSlice) :
    nativeTriangularAction u z y (blockProjection X) =
      blockProjection (triangularSliceAction u z y X) :=
  LinearMap.equivOfSurjective_apply blockProjection_surjective _


theorem triangularShear_mul (u z y u' z' y' : Octonion) :
    triangularShear u z y * triangularShear u' z' y' =
      triangularShear (u+u') (z+z'+octonionMul u y') (y+y') := by
  ext r c
  rw [Matrix.mul_apply]
  rcases r with ⟨⟩ | r | r <;> rcases c with ⟨⟩ | c | c <;>
    simp [Fintype.sum_sum_type, triangularShear, rowB_add, rowC_add, blockA_add,
      rowB_mul_blockA, mul_ite, ite_mul, add_comm, add_left_comm]

private theorem rowC_zero (k : Fin 4) : rowC 0 k = 0 := by
  simpa using rowC_smul 0 0 k

private theorem rowB_zero (j : Fin 7) : rowB 0 j = 0 := by
  simpa using rowB_smul 0 0 j

theorem triangularShear_zero : triangularShear 0 0 0 = 1 := by
  ext r c
  rcases r with ⟨⟩ | r | r <;> rcases c with ⟨⟩ | c | c <;>
    simp [triangularShear, Matrix.one_apply, rowC_zero, rowB_zero, blockA, octonionMul_zero_right]

/-- The upper triangular matrices form an invertible family. -/
def triangularShearUnit (u z y : Octonion) : NativeLiftMatrixˣ where
  val := triangularShear u z y
  inv := triangularShear (-u) (-z + octonionMul u y) (-y)
  val_inv := by
    rw [triangularShear_mul, octonionMul_neg_right]
    simp [← add_assoc, triangularShear_zero]
  inv_val := by
    rw [triangularShear_mul, octonionMul_neg_left]
    have h : -z + octonionMul u y + z + - octonionMul u y = 0 := by abel
    rw [h]
    simp [triangularShear_zero]

/-- The induced shear acts by the corresponding octonionic
row transformation on rank-one elements `xx*` with the last coordinate of `x` real. -/
theorem nativeTriangularAction_rowDyad (u z y w v : Octonion) (t : ℝ) :
    nativeTriangularAction u z y (rowDyad (w,v,t)) =
      rowDyad (w + octonionMul u v + t • z,v + t • y,t) := by
  let X : rawSlice := ⟨rankOneR w v t, Submodule.subset_span ⟨(w,v,t),rfl⟩⟩
  have hX : blockProjection X = rowDyad (w,v,t) :=
    blockProjection_rankOneR X (w,v,t) rfl
  rw [← hX,nativeTriangularAction_intertwines]
  exact blockProjection_rankOneR _ (w + octonionMul u v + t • z,v + t • y,t)
    (triangularShear_rankOneR u z y w v t)

theorem nativeTriangularAction_mul (u z y u' z' y' : Octonion) :
    nativeTriangularAction u z y * nativeTriangularAction u' z' y' =
      nativeTriangularAction (u+u') (z+z'+octonionMul u y') (y+y') := by
  apply LinearMap.ext
  intro x
  obtain ⟨X,rfl⟩ := blockProjection_surjective x
  rw [mul_apply_eq_comp, nativeTriangularAction_intertwines, nativeTriangularAction_intertwines,
    nativeTriangularAction_intertwines]
  apply congrArg blockProjection
  apply Subtype.ext
  change triangularShear u z y *
      (triangularShear u' z' y' * X.val * (triangularShear u' z' y')ᴴ) *
        (triangularShear u z y)ᴴ =
    triangularShear (u+u') (z+z'+octonionMul u y') (y+y') * X.val *
      (triangularShear (u+u') (z+z'+octonionMul u y') (y+y'))ᴴ
  rw [← triangularShear_mul, Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]

private theorem rowDyad_one_slot02 (w v : Octonion) : (rowDyad (w,v,1)).2 1 = w := by
  change octonionMul w (octonionConj (octonionScalar 1)) = w
  rw [← octOne_eq_scalar, octonionConj_one, octonionMul_one_right]

private theorem rowDyad_one_slot12 (w v : Octonion) : (rowDyad (w,v,1)).2 2 = v := by
  change octonionMul v (octonionConj (octonionScalar 1)) = v
  rw [← octOne_eq_scalar, octonionConj_one, octonionMul_one_right]

/-- The projected actions distinguish every triple of triangular shear parameters. -/
theorem nativeTriangularAction_injective :
    Function.Injective (fun p : Octonion × Octonion × Octonion =>
      nativeTriangularAction p.1 p.2.1 p.2.2) := by
  rintro ⟨u,z,y⟩ ⟨u',z',y'⟩ h
  change nativeTriangularAction u z y = nativeTriangularAction u' z' y' at h
  have hzero := LinearMap.congr_fun h (rowDyad (0,0,1))
  simp only [nativeTriangularAction_rowDyad, octonionMul_zero_right,
    zero_add, one_smul] at hzero
  have hz := congrArg (fun x : Albert => x.2 1) hzero
  have hy := congrArg (fun x : Albert => x.2 2) hzero
  rw [rowDyad_one_slot02,rowDyad_one_slot02] at hz
  rw [rowDyad_one_slot12,rowDyad_one_slot12] at hy
  have hone := LinearMap.congr_fun h (rowDyad (0,octOne,1))
  simp only [nativeTriangularAction_rowDyad, octonionMul_one_right,
    zero_add, one_smul] at hone
  have hu := congrArg (fun x : Albert => x.2 1) hone
  rw [rowDyad_one_slot02,rowDyad_one_slot02, hz, add_left_inj] at hu
  exact Prod.ext hu (Prod.ext hz hy)

end FiniteMemory.Lift
