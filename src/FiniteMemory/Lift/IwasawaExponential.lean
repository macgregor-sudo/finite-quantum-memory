module

public import FiniteMemory.Lift.IwasawaRoots
public import FiniteMemory.Lift.Diagonal
public import FiniteMemory.Jordan.ConeGroup
public import FiniteMemory.Albert.Cubic

/-! Polynomial exponentials of the positive frame roots and their lifted shears. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Jordan FiniteMemory.Tools Module
open scoped BigOperators

private theorem expEnd_eq_quadratic_of_cube_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (X : End ℝ E) (hX : X^3 = 0) :
    expEnd X = 1 + X + (1/2 : ℝ) • X^2 := by
  let e := End.toContinuousLinearMap (𝕜 := ℝ) E
  let Y := e X
  have hY : Y^3 = 0 := by
    change (e X)^3 = 0
    rw [← map_pow,hX,map_zero]
  apply e.injective
  rw [map_add,map_add,map_one,map_smul,map_pow]
  change NormedSpace.exp Y = 1 + Y + (1/2 : ℝ) • Y^2
  rw [NormedSpace.exp_eq_tsum ℝ]
  change (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • Y^n) = 1 + Y + (1/2 : ℝ) • Y^2
  rw [tsum_eq_sum (s := Finset.range 3)]
  · norm_num [Finset.sum_range_succ, Nat.factorial, add_assoc]
  · intro n hn
    have h := Nat.le_of_not_lt (fun ht => hn (Finset.mem_range.mpr ht))
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,hY,zero_mul,smul_zero]

private theorem arg_of_nativeRaise_sq (i j : Fin 3) (z x : Albert) :
    Native.coordinateEquiv (nativeRaise i j z (nativeRaise i j z x)) =
      ((Native.standardFrame.raise i j (Native.coordinateEquiv z))^2)
        (Native.coordinateEquiv x) := by
  rw [pow_two,mul_apply_eq_comp,nativeRaise_transport,nativeRaise_transport]

set_option maxHeartbeats 800000 in
private theorem nativeRaise_cube_transfer (i j : Fin 3) (z : Albert)
    (h : ∀ x : Albert, nativeRaise i j z (nativeRaise i j z (nativeRaise i j z x)) = 0) :
    (Native.standardFrame.raise i j (Native.coordinateEquiv z))^3 = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := Native.coordinateEquiv.surjective x
  rw [pow_succ',mul_apply_eq_comp,pow_two,mul_apply_eq_comp]
  rw [← nativeRaise_transport,← nativeRaise_transport,← nativeRaise_transport]
  rw [h,map_zero]
  rfl

private theorem albert_ext' {x y : Albert}
    (d0 : x.1 0 = y.1 0) (d1 : x.1 1 = y.1 1) (d2 : x.1 2 = y.1 2)
    (s0 : x.2 0 = y.2 0) (s1 : x.2 1 = y.2 1) (s2 : x.2 2 = y.2 2) : x = y := by
  apply Prod.ext
  · funext i
    fin_cases i <;> assumption
  · funext i
    fin_cases i <;> assumption

private theorem add_diag (x y : Albert) (i : Fin 3) : (x+y).1 i = x.1 i + y.1 i := rfl
private theorem add_slot (x y : Albert) (i : Fin 3) : (x+y).2 i = x.2 i + y.2 i := rfl

private theorem smul_diag (c : ℝ) (x : Albert) (i : Fin 3) : (c • x).1 i = c * x.1 i := rfl
private theorem smul_slot (c : ℝ) (x : Albert) (i : Fin 3) : (c • x).2 i = c • x.2 i := rfl

private theorem native_smul_zero (c : ℝ) : c • (0 : Albert) = 0 := by
  apply albert_ext' <;> simp only [smul_diag,smul_slot]
  all_goals first | exact mul_zero _ | exact smul_zero _

private theorem nativeRaise_01_literal (u : Octonion) (x : Albert) :
    nativeRaise 0 1 (slotElem01 u) x =
      (![2 * octDot u (x.2 0),0,0], ![(x.1 1) • u,octonionMul u (x.2 2),0]) := by
  rw [nativeRaise_01]
  apply albert_ext'
  all_goals
    simp only [add_diag,add_slot,smul_diag,smul_slot]
    simp [diagAtom,slotElem01,slotElem02,slotElem12,upperSlot]

private theorem nativeRaise_01_sq (u : Octonion) (x : Albert) :
    nativeRaise 0 1 (slotElem01 u) (nativeRaise 0 1 (slotElem01 u) x) =
      (2 * x.1 1 * octNormSq u) • diagAtom 0 := by
  rw [nativeRaise_01_literal u (nativeRaise 0 1 (slotElem01 u) x),nativeRaise_01_literal u x]
  apply albert_ext'
  all_goals
    simp only [smul_diag,smul_slot]
    simp [diagAtom,octDot_smul_right,octDot_self,octonionConj_zero,
      octonionMul_zero_right,octonionMul_zero_left,mul_comm,mul_left_comm,mul_assoc]

private theorem nativeRaise_02_literal (u : Octonion) (x : Albert) :
    nativeRaise 0 2 (slotElem02 u) x =
      (![2 * octDot u (x.2 1),0,0], ![octonionMul u (octonionConj (x.2 2)),(x.1 2) • u,0]) := by
  rw [nativeRaise_02]
  apply albert_ext'
  all_goals
    simp only [add_diag,add_slot,smul_diag,smul_slot]
    simp [diagAtom,slotElem01,slotElem02,slotElem12,upperSlot]

private theorem nativeRaise_02_sq (u : Octonion) (x : Albert) :
    nativeRaise 0 2 (slotElem02 u) (nativeRaise 0 2 (slotElem02 u) x) =
      (2 * x.1 2 * octNormSq u) • diagAtom 0 := by
  rw [nativeRaise_02_literal u (nativeRaise 0 2 (slotElem02 u) x),nativeRaise_02_literal u x]
  apply albert_ext'
  all_goals
    simp only [smul_diag,smul_slot]
    simp [diagAtom,octDot_smul_right,octDot_self,octonionConj_zero,
      octonionMul_zero_right,octonionMul_zero_left,mul_comm,mul_left_comm,mul_assoc]

private theorem nativeRaise_12_literal (u : Octonion) (x : Albert) :
    nativeRaise 1 2 (slotElem12 u) x =
      (![0,2 * octDot u (x.2 2),0], ![octonionMul (x.2 1) (octonionConj u),0,(x.1 2) • u]) := by
  rw [nativeRaise_12]
  apply albert_ext'
  all_goals
    simp only [add_diag,add_slot,smul_diag,smul_slot]
    simp [diagAtom,slotElem01,slotElem02,slotElem12,upperSlot]

private theorem nativeRaise_12_sq (u : Octonion) (x : Albert) :
    nativeRaise 1 2 (slotElem12 u) (nativeRaise 1 2 (slotElem12 u) x) =
      (2 * x.1 2 * octNormSq u) • diagAtom 1 := by
  rw [nativeRaise_12_literal u (nativeRaise 1 2 (slotElem12 u) x),nativeRaise_12_literal u x]
  apply albert_ext'
  all_goals
    simp only [smul_diag,smul_slot]
    simp [diagAtom,octDot_smul_right,octDot_self,octonionConj_zero,
      octonionMul_zero_right,octonionMul_zero_left,mul_comm,mul_left_comm,mul_assoc]

private theorem root_01_cube (u : Octonion) :
    (Native.standardFrame.raise 0 1 (Native.coordinateEquiv (slotElem01 u)))^3 = 0 := by
  apply nativeRaise_cube_transfer
  intro x
  rw [nativeRaise_01_sq u x,map_smul,nativeRaise_01_literal u (diagAtom 0)]
  have hz : ((![0,0,0], ![0,0,0]) : Albert) = 0 := by
    apply albert_ext' <;> rfl
  simp only [diagAtom]
  simp [octDot_zero_right,octonionConj_zero,octonionMul_zero_right,octonionMul_zero_left, hz]
  exact native_smul_zero _

private theorem root_02_cube (u : Octonion) :
    (Native.standardFrame.raise 0 2 (Native.coordinateEquiv (slotElem02 u)))^3 = 0 := by
  apply nativeRaise_cube_transfer
  intro x
  rw [nativeRaise_02_sq u x,map_smul,nativeRaise_02_literal u (diagAtom 0)]
  have hz : ((![0,0,0], ![0,0,0]) : Albert) = 0 := by
    apply albert_ext' <;> rfl
  simp only [diagAtom]
  simp [octDot_zero_right,octonionConj_zero,octonionMul_zero_right,octonionMul_zero_left, hz]
  exact native_smul_zero _

private theorem root_12_cube (u : Octonion) :
    (Native.standardFrame.raise 1 2 (Native.coordinateEquiv (slotElem12 u)))^3 = 0 := by
  apply nativeRaise_cube_transfer
  intro x
  rw [nativeRaise_12_sq u x,map_smul,nativeRaise_12_literal u (diagAtom 1)]
  have hz : ((![0,0,0], ![0,0,0]) : Albert) = 0 := by
    apply albert_ext' <;> rfl
  simp only [diagAtom]
  simp [octDot_zero_right,octonionConj_zero,octonionMul_zero_right,octonionMul_zero_left, hz]
  exact native_smul_zero _

private theorem dyad_right_slot01 (w v : Octonion) (t : ℝ) :
    (rowDyad (w,v,t)).2 0 = octonionMul w (octonionConj v) := rfl

private theorem dyad_right_slot02 (w v : Octonion) (t : ℝ) :
    (rowDyad (w,v,t)).2 1 = t • w := by
  change octonionMul w (octonionConj (octonionScalar t)) = t • w
  rw [octonionConj_scalar,octonionMul_scalar_right]

private theorem dyad_right_slot12 (w v : Octonion) (t : ℝ) :
    (rowDyad (w,v,t)).2 2 = t • v := by
  change octonionMul v (octonionConj (octonionScalar t)) = t • v
  rw [octonionConj_scalar,octonionMul_scalar_right]


private theorem dyad_add_first (a w v : Octonion) (t : ℝ) :
    rowDyad (w+a,v,t) = rowDyad (w,v,t) +
      (2*octDot w a + octNormSq a) • diagAtom 0 +
      slotElem01 (octonionMul a (octonionConj v)) + slotElem02 (t • a) := by
  rw [map_smul (slotElem02)]
  apply albert_ext'
  all_goals
    simp only [add_diag,add_slot,smul_diag,smul_slot]
    simp [rowDyad,octDyad,diagAtom,
      slotElem01,slotElem02,upperSlot,octNormSq_add,octonionMul_add_left,
      octonionConj_scalar,octonionMul_scalar_right,smul_add] <;> ring

private theorem dyad_add_second (a w v : Octonion) (t : ℝ) :
    rowDyad (w,v+a,t) = rowDyad (w,v,t) +
      (2*octDot v a + octNormSq a) • diagAtom 1 +
      slotElem01 (octonionMul w (octonionConj a)) + slotElem12 (t • a) := by
  rw [map_smul (slotElem12)]
  apply albert_ext'
  all_goals
    simp only [add_diag,add_slot,smul_diag,smul_slot]
    simp [rowDyad,octDyad,diagAtom,
      slotElem01,slotElem12,upperSlot,octNormSq_add,octonionConj_add,
      octonionMul_add_right,octonionConj_scalar,octonionMul_scalar_right,smul_add] <;> ring

private theorem native_root_01_dyad_polynomial (u w v : Octonion) (t : ℝ) :
    let R := nativeRaise 0 1 (slotElem01 u)
    let x := rowDyad (w,v,t)
    rowDyad (w+octonionMul u v,v,t) = x + R x + (1/2 : ℝ) • R (R x) := by
  dsimp only
  rw [nativeRaise_01_sq,nativeRaise_01,dyad_add_first,dyad_right_slot01,dyad_right_slot12,
    octonionMul_smul_right,octMul_conj_right_cancel,octNormSq_mul]
  have hd : octDot u (octonionMul w (octonionConj v)) = octDot w (octonionMul u v) := by
    rw [octDot_comm u,octDot_mul_right,octonionConj_conj]
  rw [hd]
  have hξ : (rowDyad (w,v,t)).1 1 = octNormSq v := rfl
  rw [hξ]
  rw [map_smul (slotElem01)]
  module

private theorem native_root_02_dyad_polynomial (u w v : Octonion) (t : ℝ) :
    let R := nativeRaise 0 2 (slotElem02 u)
    let x := rowDyad (w,v,t)
    rowDyad (w+t • u,v,t) = x + R x + (1/2 : ℝ) • R (R x) := by
  dsimp only
  rw [nativeRaise_02_sq,nativeRaise_02,dyad_add_first,dyad_right_slot02,dyad_right_slot12,
    octonionConj_smul,octonionMul_smul_right,octonionMul_smul_left,
    octDot_smul_right,octDot_smul_right,octDot_comm w u,octNormSq_smul,smul_smul]
  have hξ : (rowDyad (w,v,t)).1 2 = t^2 := by
    change octNormSq (octonionScalar t) = t^2
    rw [octonionScalar_eq_smul,← octOne_eq_scalar,octNormSq_smul,octNormSq_one,mul_one]
  rw [hξ,map_smul (slotElem02),pow_two]
  module

private theorem native_root_12_dyad_polynomial (u w v : Octonion) (t : ℝ) :
    let R := nativeRaise 1 2 (slotElem12 u)
    let x := rowDyad (w,v,t)
    rowDyad (w,v+t • u,t) = x + R x + (1/2 : ℝ) • R (R x) := by
  dsimp only
  rw [nativeRaise_12_sq,nativeRaise_12,dyad_add_second,dyad_right_slot12,dyad_right_slot02,
    octonionConj_smul,octonionMul_smul_right,octonionMul_smul_left,
    octDot_smul_right,octDot_smul_right,octDot_comm v u,octNormSq_smul,smul_smul]
  have hξ : (rowDyad (w,v,t)).1 2 = t^2 := by
    change octNormSq (octonionScalar t) = t^2
    rw [octonionScalar_eq_smul,← octOne_eq_scalar,octNormSq_smul,octNormSq_one,mul_one]
  rw [hξ,map_smul (slotElem12),pow_two]
  module

private theorem nativeRaise_exp_action (i j : Fin 3) (z : Albert)
    (h : (Native.standardFrame.raise i j (Native.coordinateEquiv z))^3 = 0) (x : Albert) :
    expEnd (Native.standardFrame.raise i j (Native.coordinateEquiv z)) (Native.coordinateEquiv x) =
      Native.coordinateEquiv (x + nativeRaise i j z x +
        (1/2 : ℝ) • nativeRaise i j z (nativeRaise i j z x)) := by
  rw [expEnd_eq_quadratic_of_cube_eq_zero _ h]
  simp only [LinearMap.add_apply,one_apply_eq_self,LinearMap.smul_apply,map_add,map_smul,
    nativeRaise_transport,pow_two,mul_apply_eq_comp]

private theorem eq_on_rowDyads {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S T : Albert →ₗ[ℝ] E) (h : ∀ r : RowParameters, S (rowDyad r) = T (rowDyad r)) :
    S = T := by
  have htop : (⊤ : Submodule ℝ Albert) ≤ (S-T).ker := by
    rw [← native_span_atoms_eq_top]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨w,v,t,ht⟩ := atom_right_real_pivot x hx
    rw [ht]
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h (w,v,t)))
  apply LinearMap.ext
  intro x
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (htop (Submodule.mem_top : x ∈ ⊤)))

/-- The first elementary octonionic shear induces the exponential of the positive 01 root. -/
theorem positiveRoot01_exp (u : Octonion) (x : Albert) :
    expEnd (Native.standardFrame.raise 0 1 (Native.coordinateEquiv (slotElem01 u)))
        (Native.coordinateEquiv x) =
      Native.coordinateEquiv (nativeTriangularAction u 0 0 x) := by
  have h := eq_on_rowDyads
    ((expEnd (Native.standardFrame.raise 0 1 (Native.coordinateEquiv (slotElem01 u)))).comp
      Native.coordinateEquiv.toLinearMap)
    (Native.coordinateEquiv.toLinearMap.comp (nativeTriangularAction u 0 0)) ?_
  · exact LinearMap.congr_fun h x
  · rintro ⟨w,v,t⟩
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [nativeRaise_exp_action _ _ _ (root_01_cube u), nativeTriangularAction_rowDyad,
      smul_zero,add_zero,add_zero]
    exact congrArg Native.coordinateEquiv (native_root_01_dyad_polynomial u w v t).symm

/-- The central elementary octonionic shear induces the exponential of the positive 02 root. -/
theorem positiveRoot02_exp (u : Octonion) (x : Albert) :
    expEnd (Native.standardFrame.raise 0 2 (Native.coordinateEquiv (slotElem02 u)))
        (Native.coordinateEquiv x) =
      Native.coordinateEquiv (nativeTriangularAction 0 u 0 x) := by
  have h := eq_on_rowDyads
    ((expEnd (Native.standardFrame.raise 0 2 (Native.coordinateEquiv (slotElem02 u)))).comp
      Native.coordinateEquiv.toLinearMap)
    (Native.coordinateEquiv.toLinearMap.comp (nativeTriangularAction 0 u 0)) ?_
  · exact LinearMap.congr_fun h x
  · rintro ⟨w,v,t⟩
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [nativeRaise_exp_action _ _ _ (root_02_cube u),nativeTriangularAction_rowDyad,
      octonionMul_zero_left,smul_zero,add_zero,add_zero]
    exact congrArg Native.coordinateEquiv (native_root_02_dyad_polynomial u w v t).symm

/-- The final elementary octonionic shear induces the exponential of the positive 12 root. -/
theorem positiveRoot12_exp (u : Octonion) (x : Albert) :
    expEnd (Native.standardFrame.raise 1 2 (Native.coordinateEquiv (slotElem12 u)))
        (Native.coordinateEquiv x) =
      Native.coordinateEquiv (nativeTriangularAction 0 0 u x) := by
  have h := eq_on_rowDyads
    ((expEnd (Native.standardFrame.raise 1 2 (Native.coordinateEquiv (slotElem12 u)))).comp
      Native.coordinateEquiv.toLinearMap)
    (Native.coordinateEquiv.toLinearMap.comp (nativeTriangularAction 0 0 u)) ?_
  · exact LinearMap.congr_fun h x
  · rintro ⟨w,v,t⟩
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [nativeRaise_exp_action _ _ _ (root_12_cube u),nativeTriangularAction_rowDyad,
      octonionMul_zero_left,smul_zero,add_zero,add_zero]
    exact congrArg Native.coordinateEquiv (native_root_12_dyad_polynomial u w v t).symm

private theorem quadratic_diagonal_rowDyad (d : Fin 3 → ℝ) (w v : Octonion) (t : ℝ) :
    quadraticMap (diagonalElement d) (rowDyad (w,v,t)) =
      rowDyad (d 0 • w,d 1 • v,d 2*t) := by
  have hn (r : ℝ) : octNormSq (octonionScalar r) = r^2 := by
    rw [octonionScalar_eq_smul,← octOne_eq_scalar,octNormSq_smul,octNormSq_one,mul_one]
  rw [FiniteMemory.Albert.quadraticMap_diagonal_coords]
  apply albert_ext'
  · change (d 0)^2 * octNormSq w = octNormSq (d 0 • w)
    rw [octNormSq_smul]
  · change (d 1)^2 * octNormSq v = octNormSq (d 1 • v)
    rw [octNormSq_smul]
  · change (d 2)^2 * octNormSq (octonionScalar t) = octNormSq (octonionScalar (d 2*t))
    rw [hn,hn,mul_pow]
  · change (d 0*d 1) • octonionMul w (octonionConj v) =
      octonionMul (d 0 • w) (octonionConj (d 1 • v))
    rw [octonionConj_smul,octonionMul_smul_left,octonionMul_smul_right,smul_smul]
  · change (d 0*d 2) • (rowDyad (w,v,t)).2 1 =
      (rowDyad (d 0 • w,d 1 • v,d 2*t)).2 1
    rw [dyad_right_slot02,dyad_right_slot02,smul_smul,smul_smul]
    congr 1
    ring
  · change (d 1*d 2) • (rowDyad (w,v,t)).2 2 =
      (rowDyad (d 0 • w,d 1 • v,d 2*t)).2 2
    rw [dyad_right_slot12,dyad_right_slot12,smul_smul,smul_smul]
    congr 1
    ring

private theorem frame_diagonal_transport (d : Fin 3 → ℝ) :
    Native.coordinateEquiv (diagonalElement d) = Native.standardFrame.diagonal d := by
  rw [diagonalElement_eq_sum_atoms,EuclideanJordanData.Frame.diagonal,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

/-- The independent positive scalar blocks induce the diagonal multiplication exponential. -/
theorem diagonal_exp (d : Fin 3 → ℝ) (x : Albert) :
    expEnd ((2 : ℝ) • Native.data.product.product (Native.standardFrame.diagonal d))
        (Native.coordinateEquiv x) =
      Native.coordinateEquiv (nativeBlockScale (Real.exp (d 0)) (Real.exp (d 1)) (Real.exp (d 2)) x) := by
  have h := eq_on_rowDyads
    ((expEnd ((2 : ℝ) • Native.data.product.product (Native.standardFrame.diagonal d))).comp
      Native.coordinateEquiv.toLinearMap)
    (Native.coordinateEquiv.toLinearMap.comp
      (nativeBlockScale (Real.exp (d 0)) (Real.exp (d 1)) (Real.exp (d 2)))) ?_
  · exact LinearMap.congr_fun h x
  · rintro ⟨w,v,t⟩
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [Native.standardFrame.exp_twice_multiplication_diagonal,
      ← frame_diagonal_transport,← Native.map_quadratic,nativeBlockScale_rowDyad,
      quadratic_diagonal_rowDyad]

end FiniteMemory.Lift
