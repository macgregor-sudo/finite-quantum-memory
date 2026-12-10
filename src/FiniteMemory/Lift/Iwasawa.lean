module

public import FiniteMemory.Lift.IwasawaExponential

/-! The faithful block-triangular lift of the positive diagonal and root groups. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Jordan FiniteMemory.Tools Module
open scoped Matrix

/-- Normal form with the diagonal factor on the right. -/
def iwasawaMatrix (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u z y : Octonion) : NativeLiftMatrixˣ :=
  triangularShearUnit u z y * blockScaleUnit a b c ha.ne' hb.ne' hc.ne'

theorem iwasawaMatrix_one : iwasawaMatrix 1 1 1 one_pos one_pos one_pos 0 0 0 = 1 := by
  apply Units.ext
  change triangularShear 0 0 0 * blockScale 1 1 1 = 1
  rw [triangularShear_zero,blockScale_one,one_mul]

private theorem iwasawaMatrix_mul (a b c a' b' c' : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ha' : 0 < a') (hb' : 0 < b') (hc' : 0 < c')
    (u z y u' z' y' : Octonion) :
    iwasawaMatrix a b c ha hb hc u z y * iwasawaMatrix a' b' c' ha' hb' hc' u' z' y' =
      iwasawaMatrix (a*a') (b*b') (c*c') (mul_pos ha ha') (mul_pos hb hb') (mul_pos hc hc')
        (u + (a/b) • u') (z + (a/c) • z' + octonionMul u ((b/c) • y')) (y + (b/c) • y') := by
  apply Units.ext
  change (triangularShear u z y * blockScale a b c) *
    (triangularShear u' z' y' * blockScale a' b' c') = _
  calc
    _ = triangularShear u z y * (blockScale a b c * triangularShear u' z' y') *
        blockScale a' b' c' := by simp only [mul_assoc]
    _ = (triangularShear u z y * triangularShear ((a/b) • u') ((a/c) • z') ((b/c) • y')) *
        (blockScale a b c * blockScale a' b' c') := by
      rw [blockScale_mul_triangularShear a b c hb.ne' hc.ne']
      simp only [mul_assoc]
    _ = _ := by rw [triangularShear_mul,blockScale_mul]; rfl

/-- The invertible block-triangular matrices with positive scalar diagonal blocks. -/
def blockIwasawaGroup : Subgroup NativeLiftMatrixˣ where
  carrier := {G | ∃ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (u z y : Octonion),
    G = iwasawaMatrix a b c ha hb hc u z y}
  one_mem' := ⟨1,1,1,one_pos,one_pos,one_pos,0,0,0,iwasawaMatrix_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,c,ha,hb,hc,u,z,y,rfl⟩ ⟨a',b',c',ha',hb',hc',u',z',y',rfl⟩
    exact ⟨_,_,_,mul_pos ha ha',mul_pos hb hb',mul_pos hc hc',_,_,_,
      iwasawaMatrix_mul a b c a' b' c' ha hb hc ha' hb' hc' u z y u' z' y'⟩
  inv_mem' := by
    rintro _ ⟨a,b,c,ha,hb,hc,u,z,y,rfl⟩
    refine ⟨a⁻¹,b⁻¹,c⁻¹,inv_pos.mpr ha,inv_pos.mpr hb,inv_pos.mpr hc,
      (a⁻¹/b⁻¹) • (-u),(a⁻¹/c⁻¹) • (-z + octonionMul u y),(b⁻¹/c⁻¹) • (-y),?_⟩
    apply Units.ext
    change blockScale a⁻¹ b⁻¹ c⁻¹ * triangularShear (-u) (-z + octonionMul u y) (-y) = _
    exact blockScale_mul_triangularShear _ _ _ (inv_ne_zero hb.ne') (inv_ne_zero hc.ne') _ _ _

private theorem blockCongruence_mul (G H : NativeLiftMatrix) (X : NativeLiftMatrix) :
    blockCongruence (G*H) X = blockCongruence G (blockCongruence H X) := by
  change (G*H)*X*(G*H)ᴴ = G*(H*X*Hᴴ)*Gᴴ
  simp only [Matrix.conjTranspose_mul,mul_assoc]

theorem blockIwasawa_lifts (G : blockIwasawaGroup) :
    ∃ T : End ℝ Albert, ∀ X : rawSlice, ∃ Y : rawSlice,
      Y.val = blockCongruence G.val.val X.val ∧ T (blockProjection X) = blockProjection Y := by
  obtain ⟨G,hG⟩ := G
  rcases hG with ⟨a,b,c,ha,hb,hc,u,z,y,rfl⟩
  refine ⟨nativeTriangularAction u z y * nativeBlockScale a b c, fun X =>
    ⟨triangularSliceAction u z y (blockScaleAction a b c X), ?_, ?_⟩⟩
  · exact (blockCongruence_mul _ _ _).symm
  · rw [mul_apply_eq_comp,nativeBlockScale_intertwines,nativeTriangularAction_intertwines]

/-- The induced order-preserving action on the projected cone. -/
def iwasawaProjectedAction : blockIwasawaGroup →* End ℝ Albert where
  toFun G := (blockIwasawa_lifts G).choose
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨X,rfl⟩ := blockProjection_surjective x
    obtain ⟨Y,hY,h⟩ := (blockIwasawa_lifts (1 : blockIwasawaGroup)).choose_spec X
    have hYX : Y = X := by
      apply Subtype.ext
      change Y.val = blockCongruence (1 : NativeLiftMatrix) X.val at hY
      simpa [blockCongruence] using hY
    exact h.trans (congrArg blockProjection hYX)
  map_mul' := by
    intro G H
    apply LinearMap.ext
    intro x
    obtain ⟨X,rfl⟩ := blockProjection_surjective x
    obtain ⟨Y,hY,hH⟩ := (blockIwasawa_lifts H).choose_spec X
    obtain ⟨Z,hZ,hG⟩ := (blockIwasawa_lifts G).choose_spec Y
    obtain ⟨W,hW,hGH⟩ := (blockIwasawa_lifts (G*H)).choose_spec X
    have hWZ : W = Z := by
      apply Subtype.ext
      rw [hW,hZ,hY]
      exact blockCongruence_mul _ _ _
    rw [mul_apply_eq_comp,hH,hG,hGH,hWZ]

/-- The induced action intertwines the projection and matrix congruence. -/
theorem iwasawaProjectedAction_intertwines (G : blockIwasawaGroup) (X : rawSlice) :
    ∃ Y : rawSlice, Y.val = blockCongruence G.val.val X.val ∧
      iwasawaProjectedAction G (blockProjection X) = blockProjection Y :=
  (blockIwasawa_lifts G).choose_spec X

/-- The action of a normal form has exactly the two known triangular and scalar factors. -/
theorem iwasawaProjectedAction_matrix {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u z y : Octonion) :
    iwasawaProjectedAction ⟨iwasawaMatrix a b c ha hb hc u z y,
      ⟨a,b,c,ha,hb,hc,u,z,y,rfl⟩⟩ = nativeTriangularAction u z y * nativeBlockScale a b c := by
  apply LinearMap.ext
  intro x
  obtain ⟨X,rfl⟩ := blockProjection_surjective x
  obtain ⟨Y,hY,h⟩ := iwasawaProjectedAction_intertwines
    ⟨iwasawaMatrix a b c ha hb hc u z y,⟨a,b,c,ha,hb,hc,u,z,y,rfl⟩⟩ X
  have hYY : Y = triangularSliceAction u z y (blockScaleAction a b c X) := by
    apply Subtype.ext
    rw [hY]
    exact blockCongruence_mul _ _ _
  rw [h,hYY,mul_apply_eq_comp,nativeBlockScale_intertwines,nativeTriangularAction_intertwines]

/-- The group homomorphism to invertible operators on the Albert Hilbert space. -/
def iwasawaHilbertAction : blockIwasawaGroup →* (End ℝ Glennie.Albert)ˣ :=
  (((Native.coordinateEquiv.conjAlgEquiv ℝ).toMonoidHom).comp iwasawaProjectedAction).toHomUnits

private theorem nativeBlockScale_one : nativeBlockScale 1 1 1 = 1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨X,rfl⟩ := blockProjection_surjective x
  rw [nativeBlockScale_intertwines]
  apply congrArg blockProjection
  apply Subtype.ext
  change blockCongruence (blockScale 1 1 1) X.val = X.val
  rw [blockScale_one]
  simp [blockCongruence]

private theorem nativeTriangularAction_zero : nativeTriangularAction 0 0 0 = 1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨X,rfl⟩ := blockProjection_surjective x
  rw [nativeTriangularAction_intertwines]
  apply congrArg blockProjection
  apply Subtype.ext
  change blockCongruence (triangularShear 0 0 0) X.val = X.val
  rw [triangularShear_zero]
  simp [blockCongruence]

/-- The normal form parameters can all be recovered from the induced Albert action. -/
theorem iwasawaHilbertAction_injective : Function.Injective iwasawaHilbertAction := by
  apply (injective_iff_map_eq_one iwasawaHilbertAction).mpr
  rintro ⟨G,hG⟩ h
  rcases hG with ⟨a,b,c,ha,hb,hc,u,z,y,rfl⟩
  let f := nativeTriangularAction u z y * nativeBlockScale a b c
  have hf : f = 1 := by
    have h' := congrArg Units.val h
    change (Native.coordinateEquiv.conjAlgEquiv ℝ) (iwasawaProjectedAction _) = 1 at h'
    rw [iwasawaProjectedAction_matrix, ← map_one (Native.coordinateEquiv.conjAlgEquiv ℝ)] at h'
    exact (Native.coordinateEquiv.conjAlgEquiv ℝ).injective h'
  have he (w v : Octonion) (t : ℝ) :
      rowDyad (a • w + octonionMul u (b • v) + (c*t) • z,
        b • v + (c*t) • y,c*t) = rowDyad (w,v,t) := by
    have hh := LinearMap.congr_fun hf (rowDyad (w,v,t))
    change (nativeTriangularAction u z y * nativeBlockScale a b c) (rowDyad (w,v,t)) = _ at hh
    rw [mul_apply_eq_comp,nativeBlockScale_rowDyad,nativeTriangularAction_rowDyad] at hh
    exact hh
  have d0 (w v : Octonion) (t : ℝ) : (rowDyad (w,v,t)).1 0 = octNormSq w := rfl
  have d1 (w v : Octonion) (t : ℝ) : (rowDyad (w,v,t)).1 1 = octNormSq v := rfl
  have d2 (w v : Octonion) (t : ℝ) : (rowDyad (w,v,t)).1 2 = t^2 := by
    change octNormSq (octonionScalar t) = t^2
    rw [octonionScalar_eq_smul,← octOne_eq_scalar,octNormSq_smul,octNormSq_one,mul_one]
  have ha1 := congrArg (fun x : Albert => x.1 0) (he octOne 0 0)
  rw [d0,d0,smul_zero,octonionMul_zero_right,mul_zero,zero_smul,add_zero,add_zero,
    octNormSq_smul,octNormSq_one,mul_one] at ha1
  have hb1 := congrArg (fun x : Albert => x.1 1) (he 0 octOne 0)
  rw [d1,d1,mul_zero,zero_smul,add_zero,octNormSq_smul,octNormSq_one,mul_one] at hb1
  have hc1 := congrArg (fun x : Albert => x.1 2) (he 0 0 1)
  rw [d2,d2,mul_one,one_pow] at hc1
  have had : a = 1 := by nlinarith
  have hbd : b = 1 := by nlinarith
  have hcd : c = 1 := by nlinarith
  subst a b c
  change nativeTriangularAction u z y * nativeBlockScale 1 1 1 = 1 at hf
  rw [nativeBlockScale_one,mul_one,← nativeTriangularAction_zero] at hf
  have hp := nativeTriangularAction_injective (a₁ := (u,z,y)) (a₂ := (0,0,0)) hf
  have hu := congrArg Prod.fst hp
  have hz := congrArg (fun p : Octonion × Octonion × Octonion => p.2.1) hp
  have hy := congrArg (fun p : Octonion × Octonion × Octonion => p.2.2) hp
  dsimp only at hu hz hy
  subst u z y
  apply Subtype.ext
  exact iwasawaMatrix_one

/-- Positive block scalings in the matrix group, parametrized by their real logarithms. -/
def iwasawaDiagonal (d : Fin 3 → ℝ) : blockIwasawaGroup :=
  ⟨iwasawaMatrix (Real.exp (d 0)) (Real.exp (d 1)) (Real.exp (d 2))
    (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) 0 0 0,
    ⟨_,_,_,Real.exp_pos _,Real.exp_pos _,Real.exp_pos _,0,0,0,rfl⟩⟩

def iwasawaRoot (u z y : Octonion) : blockIwasawaGroup :=
  ⟨iwasawaMatrix 1 1 1 one_pos one_pos one_pos u z y,
    ⟨1,1,1,one_pos,one_pos,one_pos,u,z,y,rfl⟩⟩

def nativeIwasawaDiagonal (d : Fin 3 → ℝ) : (End ℝ Glennie.Albert)ˣ :=
  expEndUnit ((2 : ℝ) • Native.data.product.product (Native.standardFrame.diagonal d))

def nativeIwasawaRoot01 (u : Octonion) : (End ℝ Glennie.Albert)ˣ :=
  expEndUnit (Native.standardFrame.raise 0 1 (Native.coordinateEquiv (slotElem01 u)))

def nativeIwasawaRoot02 (u : Octonion) : (End ℝ Glennie.Albert)ˣ :=
  expEndUnit (Native.standardFrame.raise 0 2 (Native.coordinateEquiv (slotElem02 u)))

def nativeIwasawaRoot12 (u : Octonion) : (End ℝ Glennie.Albert)ˣ :=
  expEndUnit (Native.standardFrame.raise 1 2 (Native.coordinateEquiv (slotElem12 u)))

private theorem iwasawaHilbertAction_apply (G : blockIwasawaGroup) (x : Albert) :
    (iwasawaHilbertAction G).val (Native.coordinateEquiv x) =
      Native.coordinateEquiv (iwasawaProjectedAction G x) := by
  change ((Native.coordinateEquiv.conjAlgEquiv ℝ) (iwasawaProjectedAction G))
    (Native.coordinateEquiv x) = _
  simp only [LinearEquiv.conjAlgEquiv_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

theorem iwasawaHilbertAction_diagonal (d : Fin 3 → ℝ) :
    iwasawaHilbertAction (iwasawaDiagonal d) = nativeIwasawaDiagonal d := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := Native.coordinateEquiv.surjective v
  rw [iwasawaHilbertAction_apply,iwasawaDiagonal,iwasawaProjectedAction_matrix,
    nativeTriangularAction_zero,one_mul,nativeIwasawaDiagonal,coe_expEndUnit,diagonal_exp]

theorem iwasawaHilbertAction_root01 (u : Octonion) :
    iwasawaHilbertAction (iwasawaRoot u 0 0) = nativeIwasawaRoot01 u := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := Native.coordinateEquiv.surjective v
  rw [iwasawaHilbertAction_apply,iwasawaRoot,iwasawaProjectedAction_matrix,
    nativeBlockScale_one,mul_one,nativeIwasawaRoot01,coe_expEndUnit,positiveRoot01_exp]

theorem iwasawaHilbertAction_root02 (u : Octonion) :
    iwasawaHilbertAction (iwasawaRoot 0 u 0) = nativeIwasawaRoot02 u := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := Native.coordinateEquiv.surjective v
  rw [iwasawaHilbertAction_apply,iwasawaRoot,iwasawaProjectedAction_matrix,
    nativeBlockScale_one,mul_one,nativeIwasawaRoot02,coe_expEndUnit,positiveRoot02_exp]

theorem iwasawaHilbertAction_root12 (u : Octonion) :
    iwasawaHilbertAction (iwasawaRoot 0 0 u) = nativeIwasawaRoot12 u := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := Native.coordinateEquiv.surjective v
  rw [iwasawaHilbertAction_apply,iwasawaRoot,iwasawaProjectedAction_matrix,
    nativeBlockScale_one,mul_one,nativeIwasawaRoot12,coe_expEndUnit,positiveRoot12_exp]

private theorem iwasawa_normal_form {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u z y : Octonion) :
    ⟨iwasawaMatrix a b c ha hb hc u z y,⟨a,b,c,ha,hb,hc,u,z,y,rfl⟩⟩ =
      iwasawaRoot 0 0 y * iwasawaRoot 0 z 0 * iwasawaRoot u 0 0 *
        iwasawaDiagonal ![Real.log a,Real.log b,Real.log c] := by
  apply Subtype.ext
  apply Units.ext
  have ha' : Real.exp (![Real.log a,Real.log b,Real.log c] (0 : Fin 3)) = a := Real.exp_log ha
  have hb' : Real.exp (![Real.log a,Real.log b,Real.log c] (1 : Fin 3)) = b := Real.exp_log hb
  have hc' : Real.exp (![Real.log a,Real.log b,Real.log c] (2 : Fin 3)) = c := Real.exp_log hc
  simp only [iwasawaRoot,iwasawaDiagonal,iwasawaMatrix,Subgroup.coe_mul,Units.val_mul,
    triangularShearUnit,blockScaleUnit,blockScale_one,triangularShear_zero,mul_one,one_mul,ha',hb',hc']
  rw [triangularShear_mul,triangularShear_mul]
  simp only [zero_add,add_zero,octonionMul_zero_left]

/-- The subgroup generated by the diagonal and the three positive-root families. -/
def nativeIwasawaGroup : Subgroup (End ℝ Glennie.Albert)ˣ :=
  Subgroup.closure (Set.range nativeIwasawaDiagonal ∪ Set.range nativeIwasawaRoot01 ∪
    Set.range nativeIwasawaRoot02 ∪ Set.range nativeIwasawaRoot12)

theorem iwasawaHilbertAction_range : iwasawaHilbertAction.range = nativeIwasawaGroup := by
  have hd (d : Fin 3 → ℝ) : nativeIwasawaDiagonal d ∈ nativeIwasawaGroup :=
    Subgroup.subset_closure (Or.inl (Or.inl (Or.inl (Set.mem_range_self d))))
  have h01 (u : Octonion) : nativeIwasawaRoot01 u ∈ nativeIwasawaGroup :=
    Subgroup.subset_closure (Or.inl (Or.inl (Or.inr (Set.mem_range_self u))))
  have h02 (u : Octonion) : nativeIwasawaRoot02 u ∈ nativeIwasawaGroup :=
    Subgroup.subset_closure (Or.inl (Or.inr (Set.mem_range_self u)))
  have h12 (u : Octonion) : nativeIwasawaRoot12 u ∈ nativeIwasawaGroup :=
    Subgroup.subset_closure (Or.inr (Set.mem_range_self u))
  apply le_antisymm
  · rintro _ ⟨⟨G,hG⟩,rfl⟩
    rcases hG with ⟨a,b,c,ha,hb,hc,u,z,y,rfl⟩
    rw [iwasawa_normal_form ha hb hc u z y,map_mul,map_mul,map_mul,
      iwasawaHilbertAction_diagonal,iwasawaHilbertAction_root01,
      iwasawaHilbertAction_root02,iwasawaHilbertAction_root12]
    exact nativeIwasawaGroup.mul_mem
      (nativeIwasawaGroup.mul_mem (nativeIwasawaGroup.mul_mem (h12 y) (h02 z)) (h01 u)) (hd _)
  · apply (Subgroup.closure_le _).mpr
    simp only [Set.union_subset_iff,Set.range_subset_iff]
    exact ⟨⟨⟨fun d => ⟨iwasawaDiagonal d,iwasawaHilbertAction_diagonal d⟩,
      fun u => ⟨iwasawaRoot u 0 0,iwasawaHilbertAction_root01 u⟩⟩,
      fun u => ⟨iwasawaRoot 0 u 0,iwasawaHilbertAction_root02 u⟩⟩,
      fun u => ⟨iwasawaRoot 0 0 u,iwasawaHilbertAction_root12 u⟩⟩

/-- The inverse equivalence is the faithful upper block-triangular lift. -/
def iwasawaCongruenceEquiv : blockIwasawaGroup ≃* nativeIwasawaGroup := by
  let f : blockIwasawaGroup →* nativeIwasawaGroup :=
    iwasawaHilbertAction.codRestrict nativeIwasawaGroup fun g =>
      iwasawaHilbertAction_range ▸ ⟨g,rfl⟩
  refine MulEquiv.ofBijective f ⟨fun g h e => iwasawaHilbertAction_injective (congrArg Subtype.val e), ?_⟩
  intro h
  have hh : h.val ∈ iwasawaHilbertAction.range := iwasawaHilbertAction_range.symm ▸ h.property
  obtain ⟨g,hg⟩ := hh
  exact ⟨g,Subtype.ext hg⟩

/-- The faithful group lift acts on the same `Fin 12` slice as the projected cone certificate. -/
theorem iwasawaTwelve_intertwines (G : blockIwasawaGroup) (X : twelveSlice) :
    ∃ Y : twelveSlice,
      Y.val = nativeReindex G.val.val * X.val * (nativeReindex G.val.val)ᴴ ∧
      Native.coordinateEquiv (twelveProjection Y) =
        (iwasawaCongruenceEquiv G).val.val (Native.coordinateEquiv (twelveProjection X)) := by
  let Z := reindexSlice.symm X
  have hz : reindexSlice Z = X := reindexSlice.apply_symm_apply X
  have hzval : nativeReindex Z.val = X.val := congrArg Subtype.val hz
  obtain ⟨Y,hY,h⟩ := iwasawaProjectedAction_intertwines G Z
  refine ⟨reindexSlice Y,?_,?_⟩
  · change nativeReindex Y.val = _
    rw [hY]
    change nativeReindex (G.val.val * Z.val * G.val.valᴴ) = _
    have hm (A B : NativeLiftMatrix) : nativeReindex (A*B) = nativeReindex A * nativeReindex B :=
      (Matrix.submatrix_mul_equiv A B blockIndexEquiv.symm
        blockIndexEquiv.symm blockIndexEquiv.symm).symm
    rw [hm,hm,hzval]
    rfl
  · change Native.coordinateEquiv (blockProjection Y) =
      (iwasawaHilbertAction G).val (Native.coordinateEquiv (twelveProjection X))
    rw [iwasawaHilbertAction_apply,← hz]
    exact congrArg Native.coordinateEquiv h.symm

end FiniteMemory.Lift
